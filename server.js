'use strict';

const express = require('express');
const fs = require('fs');
const fsp = fs.promises;
const os = require('os');
const path = require('path');
const si = require('systeminformation');

const PORT = Number(process.env.PORT) || 8080;
const HOST = process.env.HOST || '0.0.0.0';
const POLL_INTERVAL_MS = Math.min(10000, Math.max(5000, Number(process.env.POLL_INTERVAL_MS) || 5000));
const WINDOW_MS = 30000;
const MAX_SAMPLES = Math.ceil(WINDOW_MS / POLL_INTERVAL_MS) + 2;
const CORETEMP_MAX_AGE_MS = Number(process.env.CORETEMP_MAX_AGE_MS) || 120000;
const CORETEMP_DISCOVERY_TTL_MS = 30000;
const SI_TEMP_RETRY_BACKOFF_MS = 30000;
const SI_TEMP_ACTIVE_INTERVAL_MS = 10000;
const BYTES_PER_GIB = 1024 ** 3;
const TAIL_READ_BYTES = 8192;
const HEADER_READ_BYTES = 8192;

// Safe static asset extensions allowed from the root directory (never expose server.js, package.json, logs, or dotfiles)
const ALLOWED_STATIC_EXTENSIONS = new Set([
  '.css', '.png', '.jpg', '.jpeg', '.gif', '.svg', '.ico', '.webp', '.woff', '.woff2'
]);

// --- Rolling window state (bounded O(1) memory) ---
const samples = [];
let prevCpuSnapshot = captureCpuTimes();
let cachedCoreTempFile = { path: null, checkedAt: 0 };
let lastSiTempAttempt = { time: 0, value: null, available: true };
let pollTimer = null;
let isPolling = false;

/**
 * Snapshot aggregate CPU times across all logical cores using native os.cpus().
 * Zero child-process overhead on Windows and Linux.
 */
function captureCpuTimes() {
  const cpus = os.cpus();
  let idle = 0;
  let total = 0;

  for (let i = 0; i < cpus.length; i++) {
    const t = cpus[i].times;
    // On Windows, libuv's sys time includes irq time
    const sys = process.platform === 'win32' ? Math.max(0, t.sys - t.irq) : t.sys;
    idle += t.idle;
    total += t.user + t.nice + sys + t.irq + t.idle;
  }

  return { idle, total };
}

/**
 * Compute CPU load percentage since the previous snapshot.
 */
function sampleCpuLoad() {
  const current = captureCpuTimes();
  const deltaTotal = current.total - prevCpuSnapshot.total;
  const deltaIdle = current.idle - prevCpuSnapshot.idle;
  prevCpuSnapshot = current;

  if (deltaTotal <= 0) {
    return null;
  }

  const busy = Math.max(0, Math.min(deltaTotal, deltaTotal - deltaIdle));
  return (busy / deltaTotal) * 100;
}

/**
 * Sample RAM usage without spawning PowerShell/WMIC.
 * - Windows: os.totalmem() and os.freemem() use GlobalMemoryStatusEx directly.
 * - Linux: reads /proc/meminfo MemAvailable to accurately exclude reclaimable page cache.
 */
async function sampleMemory() {
  const totalBytes = os.totalmem();
  let availableBytes = os.freemem();

  if (process.platform === 'linux') {
    try {
      const meminfo = await fsp.readFile('/proc/meminfo', 'utf8');
      const match = meminfo.match(/^MemAvailable:\s+(\d+)\s+kB/m);
      if (match) {
        availableBytes = Number(match[1]) * 1024;
      }
    } catch {
      // Fall back to os.freemem()
    }
  }

  const usedBytes = Math.max(0, totalBytes - availableBytes);
  const totalGB = totalBytes / BYTES_PER_GIB;
  const usedGB = usedBytes / BYTES_PER_GIB;
  const usedPercent = totalBytes > 0 ? (usedBytes / totalBytes) * 100 : 0;

  return { usedGB, totalGB, usedPercent };
}

/**
 * Split a single CSV line safely, handling optional double-quoted fields.
 */
function parseCsvLine(line) {
  const fields = [];
  let current = '';
  let inQuotes = false;

  for (let i = 0; i < line.length; i++) {
    const ch = line[i];
    if (ch === '"') {
      if (inQuotes && line[i + 1] === '"') {
        current += '"';
        i++;
      } else {
        inQuotes = !inQuotes;
      }
    } else if (ch === ',' && !inQuotes) {
      fields.push(current.trim());
      current = '';
    } else {
      current += ch;
    }
  }
  fields.push(current.trim());
  return fields;
}

/**
 * Identify candidate temperature columns in a Core Temp CSV header row.
 * Returns { indices, mode, isFahrenheit } or null if the line is not a temp header.
 */
function parseCoreTempHeader(line, isFahrenheitHint) {
  if (!line || !line.includes(',')) {
    return null;
  }

  const cols = parseCsvLine(line);
  if (cols.length < 2) {
    return null;
  }

  // Skip Core Temp metadata lines such as "Core Temp version:,1.18.1" or "Processor:,..."
  if (/:$/.test(cols[0]) || /^core\s+temp\b/i.test(cols[0])) {
    return null;
  }

  const excludeRe = /\b(low|high|max|min|tj\.?\s*max|load|speed|freq|power|vid|volt|version|processor|model)\b/i;
  const packageRe = /\b(package|pkg|cpu(?:\s*#?\d+)?|tctl|tdie)\b/i;
  const coreRe = /\bcore\s*#?\d+\b/i;

  const packageIndices = [];
  const coreIndices = [];
  const genericTempIndices = [];
  let isFahrenheit = Boolean(isFahrenheitHint);

  for (let i = 0; i < cols.length; i++) {
    const col = cols[i];
    if (!col || excludeRe.test(col)) {
      continue;
    }

    const hasTempWord = /temp/i.test(col) || /\b(tctl|tdie)\b/i.test(col);
    if (!hasTempWord) {
      continue;
    }

    if (/\(°?f\)|°f\b/i.test(col)) {
      isFahrenheit = true;
    }

    if (packageRe.test(col)) {
      packageIndices.push(i);
    } else if (coreRe.test(col)) {
      coreIndices.push(i);
    } else {
      genericTempIndices.push(i);
    }
  }

  if (packageIndices.length > 0) {
    return { indices: packageIndices, mode: 'package', isFahrenheit };
  }
  if (coreIndices.length > 0) {
    return { indices: coreIndices, mode: 'cores', isFahrenheit };
  }
  if (genericTempIndices.length > 0) {
    return { indices: genericTempIndices, mode: 'generic', isFahrenheit };
  }

  return null;
}

/**
 * Extract the latest valid CPU package temperature (°C) from Core Temp CSV header + tail text.
 */
function extractCoreTempFromChunks(headerText, tailText) {
  const isFahrenheitHint = /fahrenheit/i.test(headerText);
  const headerLines = headerText.split(/\r?\n/);
  const tailLines = tailText.split(/\r?\n/);

  // Prefer the most recent header in case Core Temp appended a new session into the same log
  let headerSpec = null;
  for (let i = tailLines.length - 1; i >= 0; i--) {
    const parsed = parseCoreTempHeader(tailLines[i], isFahrenheitHint);
    if (parsed) {
      headerSpec = parsed;
      break;
    }
  }

  if (!headerSpec) {
    for (let i = 0; i < headerLines.length; i++) {
      const parsed = parseCoreTempHeader(headerLines[i], isFahrenheitHint);
      if (parsed) {
        headerSpec = parsed;
        break;
      }
    }
  }

  if (!headerSpec) {
    return null;
  }

  const numericTempRe = /^[+-]?\d+(?:\.\d+)?(?:\s*°?[cf])?$/i;

  // Walk backwards from the end of the file to find the latest valid data row
  for (let i = tailLines.length - 1; i >= 0; i--) {
    const rawLine = tailLines[i].trim();
    if (!rawLine || !rawLine.includes(',')) {
      continue;
    }
    if (/^(time|date|timestamp|session|core temp|processor|tj\.)/i.test(rawLine)) {
      continue;
    }

    const fields = parseCsvLine(rawLine);
    const values = [];

    for (let j = 0; j < headerSpec.indices.length; j++) {
      const idx = headerSpec.indices[j];
      if (idx >= fields.length) {
        continue;
      }
      const rawVal = fields[idx];
      if (!numericTempRe.test(rawVal)) {
        continue;
      }
      const num = parseFloat(rawVal);
      if (!Number.isFinite(num)) {
        continue;
      }
      const tempC = headerSpec.isFahrenheit ? ((num - 32) * 5) / 9 : num;
      if (tempC > 0 && tempC < 130) {
        values.push(tempC);
      }
    }

    if (values.length > 0) {
      // Package sensor: average if multiple sockets; core sensors: max core closely matches package temp
      if (headerSpec.mode === 'cores') {
        return Math.max(...values);
      }
      const sum = values.reduce((acc, v) => acc + v, 0);
      return sum / values.length;
    }
  }

  return null;
}

/**
 * Candidate directories where Core Temp commonly stores CoreTempLog.csv or CT-Log *.csv.
 */
function getCoreTempSearchDirs() {
  const dirs = [__dirname];

  if (process.platform === 'win32') {
    dirs.push(
      'C:\\Program Files\\Core Temp',
      'C:\\Program Files (x86)\\Core Temp'
    );
    if (process.env.LOCALAPPDATA) {
      dirs.push(path.join(process.env.LOCALAPPDATA, 'Core Temp'));
    }
    if (process.env.APPDATA) {
      dirs.push(path.join(process.env.APPDATA, 'Core Temp'));
    }
  }

  const home = os.homedir();
  if (home) {
    dirs.push(path.join(home, 'Documents', 'Core Temp'));
    dirs.push(path.join(home, 'Documents'));
  }

  return [...new Set(dirs)];
}

/**
 * Locate the freshest active Core Temp CSV log file.
 * Supports CORETEMP_LOG_PATH (file or directory) or automatic discovery of CoreTempLog.csv / CT-Log*.csv.
 */
async function findCoreTempLogFile(forceRefresh = false) {
  const now = Date.now();
  if (!forceRefresh && cachedCoreTempFile.path && now - cachedCoreTempFile.checkedAt < CORETEMP_DISCOVERY_TTL_MS) {
    return cachedCoreTempFile.path;
  }

  const customPath = process.env.CORETEMP_LOG_PATH;
  const candidateFiles = [];
  const logNameRe = /^(coretemplog|ct-log.*)\.csv$/i;

  if (customPath) {
    try {
      const stat = await fsp.stat(customPath);
      if (stat.isFile()) {
        cachedCoreTempFile = { path: customPath, checkedAt: now };
        return customPath;
      }
      if (stat.isDirectory()) {
        const entries = await fsp.readdir(customPath);
        for (const name of entries) {
          if (/\.csv$/i.test(name)) {
            const fullPath = path.join(customPath, name);
            try {
              const s = await fsp.stat(fullPath);
              if (s.isFile()) {
                candidateFiles.push({ path: fullPath, mtimeMs: s.mtimeMs });
              }
            } catch {
              // Ignore inaccessible entries
            }
          }
        }
      }
    } catch {
      cachedCoreTempFile = { path: null, checkedAt: now };
      return null;
    }
  } else {
    const dirs = getCoreTempSearchDirs();
    for (const dir of dirs) {
      let entries;
      try {
        entries = await fsp.readdir(dir);
      } catch {
        continue;
      }

      for (const name of entries) {
        if (!logNameRe.test(name)) {
          continue;
        }
        const fullPath = path.join(dir, name);
        try {
          const s = await fsp.stat(fullPath);
          if (s.isFile()) {
            candidateFiles.push({ path: fullPath, mtimeMs: s.mtimeMs });
          }
        } catch {
          // Ignore unreadable files
        }
      }
    }
  }

  if (candidateFiles.length === 0) {
    cachedCoreTempFile = { path: null, checkedAt: now };
    return null;
  }

  candidateFiles.sort((a, b) => b.mtimeMs - a.mtimeMs);
  const newest = candidateFiles[0];
  cachedCoreTempFile = { path: newest.path, checkedAt: now };
  return newest.path;
}

/**
 * Read only the header and tail chunks of a Core Temp CSV file to stay O(1) even on huge logs.
 * Returns temperature in °C or null if missing, stale, or unparseable.
 */
async function readCoreTempFromFile(filePath, maxAgeMs = CORETEMP_MAX_AGE_MS) {
  let fh;
  try {
    fh = await fsp.open(filePath, 'r');
    const stat = await fh.stat();

    if (stat.size === 0) {
      return null;
    }
    if (maxAgeMs > 0 && Date.now() - stat.mtimeMs > maxAgeMs) {
      return null;
    }

    const headerLen = Math.min(stat.size, HEADER_READ_BYTES);
    const headerBuf = Buffer.allocUnsafe(headerLen);
    const { bytesRead: headerRead } = await fh.read(headerBuf, 0, headerLen, 0);
    // Decode as latin1 so Windows-1252 degree symbols (° = 0xB0) never corrupt text parsing
    const headerText = headerBuf.subarray(0, headerRead).toString('latin1');

    let tailText = headerText;
    if (stat.size > HEADER_READ_BYTES) {
      const tailLen = Math.min(stat.size, TAIL_READ_BYTES);
      const tailOffset = Math.max(0, stat.size - tailLen);
      const tailBuf = Buffer.allocUnsafe(tailLen);
      const { bytesRead: tailRead } = await fh.read(tailBuf, 0, tailLen, tailOffset);
      tailText = tailBuf.subarray(0, tailRead).toString('latin1');
      if (tailOffset > 0) {
        const firstNewline = tailText.indexOf('\n');
        if (firstNewline !== -1) {
          tailText = tailText.slice(firstNewline + 1);
        }
      }
    }

    return extractCoreTempFromChunks(headerText, tailText);
  } catch {
    return null;
  } finally {
    if (fh) {
      await fh.close().catch(() => {});
    }
  }
}

/**
 * Read CPU package temperature:
 * 1. Core Temp CSV log (zero subprocesses, O(1) tail read)
 * 2. Fallback to systeminformation/WMI (throttled to avoid Windows PowerShell CPU churn)
 */
async function sampleCpuTemperature() {
  let logPath = await findCoreTempLogFile(false);
  if (logPath) {
    const coreTemp = await readCoreTempFromFile(logPath);
    if (coreTemp !== null) {
      return { tempC: coreTemp, source: 'coretemp' };
    }
    // File may have rotated (new CT-Log file) or become stale; re-check once
    const refreshedPath = await findCoreTempLogFile(true);
    if (refreshedPath && refreshedPath !== logPath) {
      const refreshedTemp = await readCoreTempFromFile(refreshedPath);
      if (refreshedTemp !== null) {
        return { tempC: refreshedTemp, source: 'coretemp' };
      }
    }
  }

  // Fallback to systeminformation / WMI with gentle throttling
  const now = Date.now();
  const minInterval = lastSiTempAttempt.available
    ? SI_TEMP_ACTIVE_INTERVAL_MS
    : SI_TEMP_RETRY_BACKOFF_MS;

  if (now - lastSiTempAttempt.time < minInterval) {
    return {
      tempC: lastSiTempAttempt.value,
      source: lastSiTempAttempt.value !== null ? 'systeminformation' : 'unavailable'
    };
  }

  try {
    const data = await si.cpuTemperature();
    let tempC = null;

    if (typeof data.main === 'number' && Number.isFinite(data.main) && data.main > 0 && data.main < 130) {
      tempC = data.main;
    } else if (typeof data.max === 'number' && Number.isFinite(data.max) && data.max > 0 && data.max < 130) {
      tempC = data.max;
    } else if (Array.isArray(data.cores) && data.cores.length > 0) {
      const valid = data.cores.filter((v) => typeof v === 'number' && Number.isFinite(v) && v > 0 && v < 130);
      if (valid.length > 0) {
        tempC = Math.max(...valid);
      }
    }

    lastSiTempAttempt = {
      time: now,
      value: tempC,
      available: tempC !== null
    };

    return {
      tempC,
      source: tempC !== null ? 'systeminformation' : 'unavailable'
    };
  } catch {
    lastSiTempAttempt = { time: now, value: null, available: false };
    return { tempC: null, source: 'unavailable' };
  }
}

/**
 * Record one sample and prune entries outside the 30-second rolling window.
 */
function recordSample(sample) {
  samples.push(sample);
  const cutoff = sample.ts - WINDOW_MS;

  while (samples.length > 1 && (samples[0].ts < cutoff || samples.length > MAX_SAMPLES)) {
    samples.shift();
  }
}

function round1(value) {
  return Math.round(value * 10) / 10;
}

/**
 * Compute the 30-second rolling averages from the current window buffer.
 */
function getRollingVitals() {
  const now = Date.now();
  const cutoff = now - WINDOW_MS;
  const active = samples.filter((s) => s.ts >= cutoff);
  const windowSamples = active.length > 0 ? active : samples.slice(-1);

  if (windowSamples.length === 0) {
    return {
      timestamp: new Date(now).toISOString(),
      windowSeconds: WINDOW_MS / 1000,
      sampleCount: 0,
      cpu: {
        loadPercent: null,
        tempC: null,
        tempSource: 'unavailable'
      },
      memory: {
        usedGB: null,
        totalGB: null,
        usedPercent: null
      }
    };
  }

  let cpuSum = 0;
  let cpuCount = 0;
  let tempSum = 0;
  let tempCount = 0;
  let memUsedSum = 0;
  let memPctSum = 0;
  let latestTempSource = 'unavailable';

  for (let i = 0; i < windowSamples.length; i++) {
    const s = windowSamples[i];
    if (typeof s.cpuLoad === 'number') {
      cpuSum += s.cpuLoad;
      cpuCount++;
    }
    if (typeof s.tempC === 'number') {
      tempSum += s.tempC;
      tempCount++;
      latestTempSource = s.tempSource;
    }
    memUsedSum += s.memUsedGB;
    memPctSum += s.memUsedPercent;
  }

  const latest = windowSamples[windowSamples.length - 1];

  return {
    timestamp: new Date(latest.ts).toISOString(),
    windowSeconds: WINDOW_MS / 1000,
    sampleCount: windowSamples.length,
    cpu: {
      loadPercent: cpuCount > 0 ? round1(cpuSum / cpuCount) : null,
      tempC: tempCount > 0 ? round1(tempSum / tempCount) : null,
      tempSource: tempCount > 0 ? latestTempSource : 'unavailable'
    },
    memory: {
      usedGB: round1(memUsedSum / windowSamples.length),
      totalGB: round1(latest.memTotalGB),
      usedPercent: round1(memPctSum / windowSamples.length)
    }
  };
}

/**
 * Collect a single vitals snapshot safely (non-overlapping).
 */
async function collectSample() {
  if (isPolling) {
    return;
  }
  isPolling = true;

  try {
    const [mem, tempResult] = await Promise.all([
      sampleMemory(),
      sampleCpuTemperature()
    ]);
    const cpuLoad = sampleCpuLoad();

    recordSample({
      ts: Date.now(),
      cpuLoad,
      tempC: tempResult.tempC,
      tempSource: tempResult.source,
      memUsedGB: mem.usedGB,
      memTotalGB: mem.totalGB,
      memUsedPercent: mem.usedPercent
    });
  } catch (err) {
    console.error('[vitals] Poll error:', err.message);
  } finally {
    isPolling = false;
  }
}

function startPolling() {
  // Take an initial sample shortly after boot (500ms) so CPU delta is immediately meaningful
  const scheduleNext = (delayMs) => {
    pollTimer = setTimeout(async () => {
      await collectSample();
      scheduleNext(POLL_INTERVAL_MS);
    }, delayMs);
    if (typeof pollTimer.unref === 'function') {
      pollTimer.unref();
    }
  };

  scheduleNext(500);
}

function stopPolling() {
  if (pollTimer) {
    clearTimeout(pollTimer);
    pollTimer = null;
  }
}

// --- Sibling static sites (relative to hub/ inside rgfamily_web/) ---
const SIBLING_SITES = {
  lgs: {
    folder: 'littleguysimulator',
    envVar: 'LGS_DIR',
    subdomains: new Set(['lgs', 'littleguysimulator'])
  },
  chess: {
    folder: 'chess',
    envVar: 'CHESS_DIR',
    subdomains: new Set(['chess'])
  }
};

function resolveSiteDir(siteConfig) {
  const custom = process.env[siteConfig.envVar];
  const baseDir = custom
    ? path.resolve(custom)
    : path.resolve(__dirname, '..', siteConfig.folder);

  if (fs.existsSync(path.join(baseDir, 'index.html'))) {
    return baseDir;
  }
  const distDir = path.join(baseDir, 'dist');
  if (fs.existsSync(path.join(distDir, 'index.html'))) {
    return distDir;
  }
  const publicDir = path.join(baseDir, 'public');
  if (fs.existsSync(path.join(publicDir, 'index.html'))) {
    return publicDir;
  }
  return baseDir;
}

function createSiblingSiteMiddleware(siteConfig) {
  const siteDir = resolveSiteDir(siteConfig);
  const staticHandler = express.static(siteDir, {
    dotfiles: 'ignore',
    index: 'index.html'
  });

  const middleware = (req, res, next) => {
    let cleanPath;
    try {
      cleanPath = decodeURIComponent(req.path || '');
    } catch {
      return res.status(400).send('Bad Request');
    }

    const segments = cleanPath.split('/').filter(Boolean);
    if (
      segments.some(
        (s) =>
          s.startsWith('.') ||
          s === 'node_modules' ||
          s === 'package.json' ||
          s === 'package-lock.json' ||
          s === 'server.js'
      )
    ) {
      return res.status(404).send('Not Found');
    }

    return staticHandler(req, res, next);
  };

  middleware.siteDir = siteDir;
  return middleware;
}

// --- Express App ---
function createApp() {
  const app = express();
  app.disable('x-powered-by');

  const siblingMiddlewares = {
    lgs: createSiblingSiteMiddleware(SIBLING_SITES.lgs),
    chess: createSiblingSiteMiddleware(SIBLING_SITES.chess)
  };

  // Host-based routing for sibling apps (e.g. lgs.rgfamily.app, chess.rgfamily.app)
  app.use((req, res, next) => {
    const rawHost = (req.headers.host || '').split(':')[0].toLowerCase();
    const firstLabel = rawHost.split('.')[0];

    if (SIBLING_SITES.lgs.subdomains.has(firstLabel)) {
      return siblingMiddlewares.lgs(req, res, () => res.status(404).send('Not Found'));
    }
    if (SIBLING_SITES.chess.subdomains.has(firstLabel)) {
      return siblingMiddlewares.chess(req, res, () => res.status(404).send('Not Found'));
    }
    return next();
  });

  // Subpath routing for direct access or local testing (/lgs/, /chess/)
  app.use('/lgs', siblingMiddlewares.lgs);
  app.use('/chess', siblingMiddlewares.chess);

  app.get('/api/vitals', (_req, res) => {
    res.set('Cache-Control', 'no-store');
    res.json(getRollingVitals());
  });

  app.get(['/', '/index.html'], (_req, res) => {
    res.sendFile(path.join(__dirname, 'index.html'));
  });

  // Serve optional static assets from ./public if present
  const publicDir = path.join(__dirname, 'public');
  if (fs.existsSync(publicDir)) {
    app.use(express.static(publicDir, { dotfiles: 'ignore' }));
  }

  // Allow safe static assets in root without ever exposing server code, config, logs, or CSVs
  app.use((req, res, next) => {
    if (req.method !== 'GET' && req.method !== 'HEAD') {
      return next();
    }
    let cleanPath;
    try {
      cleanPath = decodeURIComponent(req.path || '');
    } catch {
      return next();
    }
    const segments = cleanPath.split('/').filter(Boolean);
    if (segments.length === 0 || segments.some((s) => s.startsWith('.') || s === 'node_modules')) {
      return next();
    }
    const ext = path.extname(cleanPath).toLowerCase();
    if (!ALLOWED_STATIC_EXTENSIONS.has(ext)) {
      return next();
    }
    const resolved = path.resolve(__dirname, '.' + cleanPath);
    if (!resolved.startsWith(__dirname + path.sep)) {
      return next();
    }
    return res.sendFile(resolved, (err) => {
      if (err) {
        next();
      }
    });
  });

  return app;
}

if (require.main === module) {
  const app = createApp();
  startPolling();

  const server = app.listen(PORT, HOST, () => {
    console.log(`RG Family Hub listening on http://localhost:${PORT} (polling every ${POLL_INTERVAL_MS / 1000}s)`);
    console.log(`  lgs   -> ${resolveSiteDir(SIBLING_SITES.lgs)}`);
    console.log(`  chess -> ${resolveSiteDir(SIBLING_SITES.chess)}`);
  });

  const shutdown = () => {
    stopPolling();
    server.close(() => process.exit(0));
  };

  process.on('SIGINT', shutdown);
  process.on('SIGTERM', shutdown);
}

module.exports = {
  createApp,
  extractCoreTempFromChunks,
  parseCoreTempHeader,
  readCoreTempFromFile,
  getRollingVitals,
  collectSample
};
