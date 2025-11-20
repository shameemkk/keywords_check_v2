import 'dotenv/config';
import cluster from 'cluster';
import os from 'os';
import express from 'express';
import cors from 'cors';
import { chromium } from 'playwright'; // Import Playwright directly
import * as cheerio from 'cheerio'; // Import Cheerio
import axios from 'axios'; // Import Axios for light HTTP requests

const PORT = process.env.PORT || 3000;
const NUM_WORKERS = parseInt(process.env.NUM_WORKERS, 10) || Math.max(8, (os.cpus().length || 4) * 2);

// Create Express app
const app = express();

// Configuration
const MAX_DEPTH = Math.max(1, parseInt(process.env.MAX_DEPTH, 10) || 2);
const parsedSubpageConcurrency = parseInt(process.env.SUBPAGE_CONCURRENCY, 10);
const SUBPAGE_CONCURRENCY = Math.max(
  1,
  Number.isFinite(parsedSubpageConcurrency) ? parsedSubpageConcurrency : 4
); 
const parsedPlaywrightContexts = parseInt(process.env.PLAYWRIGHT_MAX_CONTEXTS, 10);
const PLAYWRIGHT_MAX_CONTEXTS = Math.max(
  1,
  Number.isFinite(parsedPlaywrightContexts) ? parsedPlaywrightContexts : 6
);
const rawScrapeDelayMin = parseInt(process.env.SCRAPE_DELAY_MIN_MS, 10);
const rawScrapeDelayMax = parseInt(process.env.SCRAPE_DELAY_MAX_MS, 10);
const SCRAPE_DELAY_MIN_MS = Math.max(0, Number.isFinite(rawScrapeDelayMin) ? rawScrapeDelayMin : 0);
const SCRAPE_DELAY_MAX_MS = Math.max(
  SCRAPE_DELAY_MIN_MS,
  Number.isFinite(rawScrapeDelayMax) ? rawScrapeDelayMax : Math.max(SCRAPE_DELAY_MIN_MS, 100)
);
const REQUEST_TIMEOUT_MS = 5000; // 5 seconds for initial HTTP request
const HTTP_MAX_RETRIES = Math.max(0, parseInt(process.env.HTTP_MAX_RETRIES, 10) || 2);
const RETRY_BACKOFF_BASE_MS = Math.max(100, parseInt(process.env.RETRY_BACKOFF_BASE_MS, 10) || 500);
const MAX_LINKS_PER_PAGE = Math.max(1, parseInt(process.env.MAX_LINKS_PER_PAGE, 10) || 50);
const MAX_STORED_VISITED_URLS = Math.max(1, parseInt(process.env.MAX_STORED_VISITED_URLS, 10) || 200);
const MAX_SUBPAGE_CRAWLS = Math.max(1, parseInt(process.env.MAX_SUBPAGE_CRAWLS, 10) || 20);
const PLAYWRIGHT_BLOCKED_RESOURCE_TYPES = new Set(['image', 'media', 'font', 'stylesheet']);

// =========================================================================
// KEYWORD CONFIGURATION
// =========================================================================
const TARGET_KEYWORDS = [
  "commercial",
  "commercial clean",
  "commercial janitorial",
  "corporate clean",
  "workplace clean",
  "business clean",
  "property clean",
  "building clean",
];

const USER_AGENTS = [
  'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36',
  'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.0 Safari/605.1.15',
  'Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/118.0.0.0 Safari/537.36',
  'Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:118.0) Gecko/20100101 Firefox/118.0'
];

const ACCEPT_LANGUAGES = [
  'en-US,en;q=0.9',
  'en-GB,en;q=0.9',
  'en-US,en;q=0.8,fr;q=0.6',
  'en-US,en;q=0.8,es;q=0.6'
];

const LOCALES = ['en-US', 'en-GB', 'en-CA', 'en-AU'];

const VIEWPORTS = [
  { width: 1920, height: 1080 },
  { width: 1536, height: 864 },
  { width: 1440, height: 900 },
  { width: 1366, height: 768 }
];

const REFERERS = [
  'https://www.google.com/',
  'https://www.bing.com/',
  'https://duckduckgo.com/',
  'https://search.yahoo.com/'
];

const proxyPool = (process.env.PROXY_URLS || '')
  .split(',')
  .map((value) => value.trim())
  .filter(Boolean);

let identityCursor = 0;
let proxyCursor = 0;

function getNextIdentity() {
  const fallbackViewport = { width: 1366, height: 768 };
  const index = identityCursor++;

  return {
    userAgent: USER_AGENTS[index % USER_AGENTS.length] || USER_AGENTS[0],
    acceptLanguage: ACCEPT_LANGUAGES[index % ACCEPT_LANGUAGES.length] || 'en-US,en;q=0.9',
    locale: LOCALES[index % LOCALES.length] || 'en-US',
    viewport: VIEWPORTS[index % VIEWPORTS.length] || fallbackViewport,
    referer: REFERERS[index % REFERERS.length] || 'https://www.google.com/'
  };
}

function getNextProxyUrl() {
  if (!proxyPool.length) {
    return null;
  }

  const proxyUrl = proxyPool[proxyCursor % proxyPool.length];
  proxyCursor = (proxyCursor + 1) % proxyPool.length;
  return proxyUrl;
}

function buildAxiosProxyConfig(proxyUrl) {
  if (!proxyUrl) {
    return undefined;
  }

  try {
    const parsed = new URL(proxyUrl);
    const auth = parsed.username
      ? {
          username: decodeURIComponent(parsed.username),
          password: decodeURIComponent(parsed.password || '')
        }
      : undefined;

    const protocol = parsed.protocol.replace(':', '');
    const port = parsed.port
      ? parseInt(parsed.port, 10)
      : protocol === 'https' ? 443 : 80;

    return {
      protocol,
      host: parsed.hostname,
      port,
      auth
    };
  } catch (error) {
    console.warn(`[Proxy] Failed to parse proxy URL "${proxyUrl}":`, error?.message || error);
    return undefined;
  }
}

const COMMON_PAGE_PATHS = [
  '/about/',
  '/contact/',
  '/services/',
  '/about-us/',
  '/contact-us/',
  '/cleaning-services/',
];

// Shared Playwright browser management
const PLAYWRIGHT_LAUNCH_ARGS = [
  '--disable-dev-shm-usage',
  '--disable-gpu',
  '--no-zygote',
  '--no-sandbox',
];

let sharedBrowserInstance = null;
let sharedBrowserPromise = null;

async function getSharedBrowser() {
  if (sharedBrowserInstance) {
    return sharedBrowserInstance;
  }

  if (!sharedBrowserPromise) {
    sharedBrowserPromise = chromium.launch({
      headless: true,
      args: PLAYWRIGHT_LAUNCH_ARGS,
    });
  }

  try {
    sharedBrowserInstance = await sharedBrowserPromise;
    sharedBrowserInstance.once('disconnected', () => {
      sharedBrowserInstance = null;
      sharedBrowserPromise = null;
    });
    return sharedBrowserInstance;
  } catch (error) {
    sharedBrowserPromise = null;
    throw error;
  }
}

async function resetSharedBrowser() {
  if (sharedBrowserInstance) {
    try {
      await sharedBrowserInstance.close();
    } catch (error) {
      console.error('[Playwright] Error closing shared browser:', error.message);
    }
  }
  sharedBrowserInstance = null;
  sharedBrowserPromise = null;
}

async function closeSharedBrowser() {
  if (sharedBrowserPromise || sharedBrowserInstance) {
    await resetSharedBrowser();
  }
}


// Middleware
app.use(cors());
app.use(express.json());

// =========================================================================
// KEYWORD CHECKING FUNCTION
// =========================================================================

/**
 * Checks if any of the target keywords exist in the text.
 * Stops immediately upon finding the first match.
 * @param {string} text 
 * @returns {boolean}
 */
function checkForKeywords(text) {
  if (!text || typeof text !== 'string') return false;
  
  const lowerText = text.toLowerCase();
  
  for (const keyword of TARGET_KEYWORDS) {
    // Check if the keyword exists in the text
    if (lowerText.includes(keyword)) {
      return true; // Stop checking immediately
    }
  }
  
  return false;
}

// URL cleaning function to remove hash fragments
function cleanUrl(url) {
  try {
    const urlObj = new URL(url);
    urlObj.hash = ''; // Remove the hash fragment
    return urlObj.href;
  } catch (error) {
    // If URL parsing fails, try simple string replacement
    return url.split('#')[0];
  }
}

function generateCommonPageVariants(pagePath) {
  const variants = new Set();
  if (typeof pagePath !== 'string') {
    return variants;
  }

  const trimmed = pagePath.trim();
  if (!trimmed) {
    return variants;
  }

  const ensureTrailingSlash = (value) =>
    value && !value.endsWith('/') ? `${value}/` : value;

  const withoutLeadingSlash = trimmed.replace(/^\/+/, '');

  variants.add(trimmed);
  variants.add(ensureTrailingSlash(trimmed));

  if (withoutLeadingSlash) {
    variants.add(withoutLeadingSlash);
    variants.add(ensureTrailingSlash(withoutLeadingSlash));

    const withLeadingSlash = `/${withoutLeadingSlash}`;
    variants.add(withLeadingSlash);
    variants.add(ensureTrailingSlash(withLeadingSlash));
  }

  return variants;
}

function createSameDomainLinkCollector(baseUrlHref) {
  const baseUrl = new URL(baseUrlHref);
  const normalizedCurrentUrl = cleanUrl(baseUrl.href);
  const prioritizedLinks = [];
  const seenLinks = new Set();
  const canAddMore = () => prioritizedLinks.length < MAX_LINKS_PER_PAGE;

  const addCandidateLink = (candidate) => {
    if (!candidate || !canAddMore()) {
      return;
    }
    try {
      const linkUrl = new URL(candidate, baseUrl.href);
      if (linkUrl.origin !== baseUrl.origin) {
        return;
      }
      const finalUrl = cleanUrl(linkUrl.href);
      if (finalUrl === normalizedCurrentUrl || seenLinks.has(finalUrl)) {
        return;
      }
      seenLinks.add(finalUrl);
      prioritizedLinks.push(finalUrl);
    } catch {
      // Skip invalid URLs
    }
  };

  const addCommonPages = () => {
    if (!canAddMore()) {
      return;
    }
    for (const pagePath of COMMON_PAGE_PATHS) {
      if (!canAddMore()) {
        break;
      }
      const variants = generateCommonPageVariants(pagePath);
      for (const variant of variants) {
        if (!canAddMore()) {
          break;
        }
        addCandidateLink(variant);
      }
    }
  };

  return {
    addCandidateLink,
    addCommonPages,
    getLinks: () => prioritizedLinks,
  };
}

/**
 * Utility to run async tasks with a fixed concurrency limit.
 */
async function runWithConcurrency(items, limit, iteratee) {
  if (!Array.isArray(items) || items.length === 0) {
    return;
  }
  
  const normalizedLimit = Math.max(1, Number.isFinite(limit) ? limit : 1);
  let currentIndex = 0;
  
  const worker = async () => {
    while (currentIndex < items.length) {
      const index = currentIndex++;
      await iteratee(items[index], index);
    }
  };
  
  const workers = Array.from(
    { length: Math.min(normalizedLimit, items.length) },
    () => worker()
  );
  
  await Promise.all(workers);
}

const delay = (ms) => new Promise((resolve) => setTimeout(resolve, ms));

class AsyncSemaphore {
  constructor(limit) {
    this.limit = Math.max(1, Number.isFinite(limit) ? limit : 1);
    this.active = 0;
    this.queue = [];
  }

  async acquire() {
    if (this.active < this.limit) {
      this.active++;
      return;
    }

    await new Promise(resolve => this.queue.push(resolve));
    this.active++;
  }

  release() {
    if (this.active > 0) {
      this.active--;
    }

    if (this.queue.length > 0 && this.active < this.limit) {
      const resolve = this.queue.shift();
      resolve();
    }
  }
}

const playwrightContextSemaphore = new AsyncSemaphore(PLAYWRIGHT_MAX_CONTEXTS);


// =========================================================================
// Core Functions
// =========================================================================

/**
 * Scrapes a single URL using the Cheerio-first, Playwright-fallback strategy.
 * Checks for keywords .
 */
async function scrapeUrl(url, depth, visitedUrls) {
  const result = {
    keywordsFound: false,
    newUrls: [],
  };

  if (visitedUrls.has(url)) {
    return result;
  }
  visitedUrls.add(url);

  if (SCRAPE_DELAY_MAX_MS > 0) {
    const scrapeDelay = SCRAPE_DELAY_MIN_MS + Math.random() * (SCRAPE_DELAY_MAX_MS - SCRAPE_DELAY_MIN_MS);
    if (scrapeDelay > 0) {
      await delay(scrapeDelay);
    }
  }

  let htmlContent = '';
  let isJsRendered = false;
  let activeIdentity = getNextIdentity();
  let activeProxy = getNextProxyUrl();

  // --- 1. Cheerio-First (Light/Fast HTTP Request) ---
  try {
    let response = null;
    let fetchError = null;

    for (let attempt = 0; attempt <= HTTP_MAX_RETRIES; attempt++) {
      const attemptIdentity = attempt === 0 ? activeIdentity : getNextIdentity();
      const attemptProxy = attempt === 0 ? activeProxy : (getNextProxyUrl() || activeProxy);
      const axiosProxyConfig = buildAxiosProxyConfig(attemptProxy);

      try {
        response = await axios.get(url, {
          timeout: REQUEST_TIMEOUT_MS,
          validateStatus: (status) => status >= 200 && status < 400, 
          headers: {
            'User-Agent': attemptIdentity.userAgent,
            'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,image/webp,image/apng,*/*;q=0.8',
            'Accept-Language': attemptIdentity.acceptLanguage,
            'Accept-Encoding': 'gzip, deflate, br',
            'Connection': 'keep-alive',
            'Upgrade-Insecure-Requests': '1',
            'Sec-Fetch-Dest': 'document',
            'Sec-Fetch-Mode': 'navigate',
            'Sec-Fetch-Site': 'none',
            'Cache-Control': 'max-age=0',
            ...(attemptIdentity.referer ? { Referer: attemptIdentity.referer } : {})
          },
          maxRedirects: 5,
          decompress: true,
          maxContentLength: 512 * 1024,
          maxBodyLength: 512 * 1024,
          responseType: 'text',
          transformResponse: [(data) => data],
          ...(axiosProxyConfig ? { proxy: axiosProxyConfig } : {})
        });

        activeIdentity = attemptIdentity;
        activeProxy = attemptProxy;
        fetchError = null;
        break;
      } catch (error) {
        fetchError = error;
        const status = error?.response?.status;
        const shouldRetry = status === 403 || status === 429 || error?.code === 'ECONNABORTED';

        if (!shouldRetry || attempt === HTTP_MAX_RETRIES) {
          if (shouldRetry) {
            isJsRendered = true;
          }
          break;
        }

        const backoffMs = RETRY_BACKOFF_BASE_MS * Math.pow(2, attempt);
        await delay(backoffMs);
      }
    }

    if (!response) {
      if (fetchError && !isJsRendered) {
        throw fetchError;
      }
      isJsRendered = true;
    } else {
      htmlContent = typeof response.data === 'string' ? response.data : '';
    }

    if (!htmlContent) {
      isJsRendered = true;
    } else {
      // Load HTML into Cheerio
      const $ = cheerio.load(htmlContent);
      
      // Extract text from the body and check for keywords
      const textContent = $('body').text().replace(/\s+/g, ' ').trim();
      const hasKeywords = checkForKeywords(textContent);

      if (hasKeywords) {
        result.keywordsFound = true;
        console.log(`[Cheerio] Match found for keywords in ${url}.`);
        return result; // Early exit if successful
      } else {
        // If not found, gather next targets from navigation
        const linkCollector = createSameDomainLinkCollector(url);
        linkCollector.addCommonPages();

        const navLinks = $('nav a, header a, .navbar a, .nav a, .navigation a, .menu a, .main-menu a, .primary-menu a, .top-menu a, [role="navigation"] a, .site-nav a, .main-nav a')
          .map((i, el) => {
            const href = $(el).attr('href');
            if (!href || href.startsWith('#') || href.startsWith('javascript:')) return null;
            try {
              return new URL(href, url).href;
            } catch {
              return null;
            }
          })
          .get()
          .filter(Boolean);

        for (const link of navLinks) {
          linkCollector.addCandidateLink(link);
        }

        const collectedLinks = linkCollector.getLinks();
        if (collectedLinks.length > 0) {
          result.newUrls.push(...collectedLinks);
        }
      }
    }

  } catch (error) {
    const message = error && error.message ? error.message : 'Unknown error';
    if (/maxcontentlength|maxbodylength/i.test(message)) {
      console.log(`[Cheerio Fallback] Response exceeded static fetch limit for ${url}. Escalating to Playwright.`);
    } else {
      console.log(`[Cheerio Fallback] HTTP request or initial Cheerio attempt failed for ${url}: ${message}`);
    }
    isJsRendered = true; 
  }


  // --- 2. Playwright-Fallback (Full Browser Rendering) ---
  // Run this if Cheerio failed/timed out OR if Cheerio loaded but didn't find keywords
  if (isJsRendered || !result.keywordsFound) {
    console.log(`[Playwright] Falling back to browser rendering for ${url}...`);
    let browser;
    let context;
    let page;
    let semaphoreAcquired = false;
    try {
      browser = await getSharedBrowser();
      await playwrightContextSemaphore.acquire();
      semaphoreAcquired = true;

      const contextOptions = {
        userAgent: activeIdentity.userAgent,
        locale: activeIdentity.locale,
        viewport: activeIdentity.viewport,
        ...(activeProxy ? { proxy: { server: activeProxy } } : {})
      };

      context = await browser.newContext(contextOptions);
      await context.setExtraHTTPHeaders({
        'Accept-Language': activeIdentity.acceptLanguage,
        ...(activeIdentity.referer ? { Referer: activeIdentity.referer } : {})
      });
      
      await context.route('**/*', async (route) => {
        try {
          if (PLAYWRIGHT_BLOCKED_RESOURCE_TYPES.has(route.request().resourceType())) {
            await route.abort();
            return;
          }
        } catch {
          // ignore
        }
        await route.continue();
      });
      
      page = await context.newPage();
      await page.goto(url, { waitUntil: 'domcontentloaded', timeout: 15000 }); 
      await page.waitForTimeout(300); 

      // Evaluate inside the browser
      const evaluationResult = await page.evaluate((params) => {
        const { keywords, candidateLimit } = params;
        
        const toAbsolute = (href) => {
          try {
            return new URL(href, window.location.href).href;
          } catch {
            return null;
          }
        };

        // Check Body Text
        const bodyText = document.body ? document.body.innerText : '';
        const lowerBody = bodyText.toLowerCase();
        let found = false;
        
        for (const k of keywords) {
          if (lowerBody.includes(k)) {
            found = true;
            break;
          }
        }

        // Collect links if not found
        const candidateSet = new Set();
        if (!found) {
            const anchors = Array.from(document.querySelectorAll('a[href]'));
            anchors.forEach((anchor) => {
                const rawHref = anchor.getAttribute('href') || '';
                if (!rawHref || rawHref.startsWith('#') || rawHref.toLowerCase().startsWith('javascript:')) return;
                const absoluteHref = toAbsolute(rawHref);
                if (absoluteHref && candidateSet.size < candidateLimit) {
                    candidateSet.add(absoluteHref);
                }
            });
        }

        return {
          keywordsFound: found,
          candidateLinks: Array.from(candidateSet)
        };
      }, { keywords: TARGET_KEYWORDS, candidateLimit: MAX_LINKS_PER_PAGE });

      if (evaluationResult.keywordsFound) {
          result.keywordsFound = true;
          console.log(`[Playwright] Match found for keywords in ${url}.`);
      }

      const candidateLinks = evaluationResult.candidateLinks || [];

      if (depth < MAX_DEPTH && !result.keywordsFound && candidateLinks.length > 0) {
        const linkCollector = createSameDomainLinkCollector(url);
        linkCollector.addCommonPages();
        for (const link of candidateLinks) {
          linkCollector.addCandidateLink(link);
        }
        const collectedLinks = linkCollector.getLinks();
        if (collectedLinks.length > 0) {
          result.newUrls.push(...collectedLinks);
        }
      }
      
    } catch (error) {
      console.error(`[Playwright Error] Failed to process ${url}:`, error);
      if (!browser || !browser.isConnected()) {
        await resetSharedBrowser();
      }
      throw error;
    } finally {
      if (page) { try { await page.close(); } catch (e) {} }
      if (context) { try { await context.close(); } catch (e) {} }
      if (semaphoreAcquired) { playwrightContextSemaphore.release(); }
    }
  }

  return result;
}


// =========================================================================
// Direct scraping function
// =========================================================================
async function scrapeWebsite(url) {
  console.log(`Starting scrape for URL: ${url}`);
  
  let keywordsDetected = false;
  const visitedUrls = new Set();

  try {
    // Step 1: Scrape the primary URL (depth 0)
    const primaryResult = await scrapeUrl(url, 0, visitedUrls);
    
    if (primaryResult.keywordsFound) {
        keywordsDetected = true;
    }

    // Step 2: Optionally scrape subpages ONLY if keywords not found yet
    if (MAX_DEPTH > 1 && !keywordsDetected) {
      const baseOrigin = new URL(url).origin;
      const subpageLimit = Math.min(MAX_SUBPAGE_CRAWLS, MAX_LINKS_PER_PAGE);
      
      const candidateLinks = (primaryResult.newUrls || [])
        .filter(link => {
          try {
            const linkUrl = new URL(link);
            return linkUrl.origin === baseOrigin && !visitedUrls.has(link);
          } catch {
            return false;
          }
        })
        .slice(0, subpageLimit);

      await runWithConcurrency(candidateLinks, SUBPAGE_CONCURRENCY, async (link) => {
        // Stop processing other links if we already found the keywords
        if (keywordsDetected) return;

        try {
          const subResult = await scrapeUrl(link, 1, visitedUrls);
          if (subResult.keywordsFound) {
              keywordsDetected = true;
          }
        } catch (e) {
          console.error(`Error during scraping ${link}: ${e && e.message ? e.message : e}`);
        }
      });
    }

    console.log(`Completed scrape: Keywords found: ${keywordsDetected}`);

    return {
      success: true,
      keywords_found: keywordsDetected,
      crawled_urls: Array.from(visitedUrls).slice(0, MAX_STORED_VISITED_URLS),
      pages_crawled: visitedUrls.size
    };

  } catch (error) {
    console.error(`Scrape failed for ${url}:`, error);
    throw error;
  }
}

// =========================================================================
// ENDPOINTS
// =========================================================================

app.post('/extract-keyword', async (req, res) => {
  try {
    const { url } = req.body;
    
    if (!url) {
      return res.status(400).json({ 
        error: 'URL is required',
        message: 'Please provide a URL in the request body'
      });
    }

    try {
      new URL(url);
    } catch (error) {
      return res.status(400).json({ 
        error: 'Invalid URL format',
        message: 'Please provide a valid URL'
      });
    }

    const result = await scrapeWebsite(url);
    res.json(result);

  } catch (error) {
    console.error('Error scraping:', error);
    res.status(500).json({
      success: false,
      error: 'Internal server error',
      message: error.message || 'Failed to scrape the website'
    });
  }
});

app.get('/health', (req, res) => {
  res.json({ 
    status: 'OK', 
    message: 'Keyword Extraction API is running'
  });
});

app.get('/', (req, res) => {
  res.json({
    message: 'Keyword Extraction API',
    endpoints: {
      'POST /extract-keyword': 'Check website for specific commercial cleaning keywords',
      'GET /health': 'Health check'
    },
    keywords: TARGET_KEYWORDS
  });
});

// Initialize and start the server
async function startServer() {
  try {
    app.listen(PORT, () => {
      console.log(`[Worker ${process.pid}] API running on port ${PORT}`);
    });
    
  } catch (error) {
    console.error(`[Worker ${process.pid}] Failed to start server:`, error);
    await closeSharedBrowser();
    process.exit(1);
  }
}

// =========================================================================
// CLUSTERING SETUP
// =========================================================================

if (cluster.isPrimary) {
  console.log(`[Master ${process.pid}] Starting ${NUM_WORKERS} workers...`);
  
  for (let i = 0; i < NUM_WORKERS; i++) {
    cluster.fork();
  }
  
  cluster.on('exit', (worker, code, signal) => {
    console.log(`[Master] Worker ${worker.process.pid} died. Restarting...`);
    cluster.fork();
  });
  
  const shutdown = async () => {
    console.log('[Master] Shutting down gracefully...');
    for (const id in cluster.workers) {
      if (cluster.workers[id]) cluster.workers[id].disconnect();
    }
    setTimeout(() => {
      process.exit(0);
    }, 5000);
  };
  
  process.on('SIGINT', shutdown);
  process.on('SIGTERM', shutdown);
  
} else {
  startServer();
  
  const shutdown = async () => {
    console.log(`[Worker ${process.pid}] Shutting down gracefully...`);
    await closeSharedBrowser();
    process.exit(0);
  };
  
  process.on('SIGINT', shutdown);
  process.on('SIGTERM', shutdown);
  
  process.on('disconnect', async () => {
    await closeSharedBrowser();
    process.exit(0);
  });
}