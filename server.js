import 'dotenv/config';
import dns from 'dns';
import fs from 'fs';
import https from 'https';
import express from 'express';
import crypto from 'crypto';
import path from 'path';
import zlib from 'zlib';
import { Readable } from 'stream';
import { fileURLToPath } from 'url';

dns.setDefaultResultOrder('ipv4first');

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const app = express();
app.set('trust proxy', 1);
const PORT = Number(process.env.PORT) || 3000;

const OWNER_EMAIL = 'ashutoshs123445@gmail.com';
function resolveSessionSecret() {
  if (process.env.SESSION_SECRET && process.env.SESSION_SECRET.trim().length >= 16) {
    return process.env.SESSION_SECRET.trim();
  }
  const secretPath = path.join(__dirname, 'data', '.session-secret');
  try {
    if (fs.existsSync(secretPath)) {
      const saved = fs.readFileSync(secretPath, 'utf8').trim();
      if (saved.length >= 32) return saved;
    }
    const generated = crypto.randomBytes(32).toString('hex');
    fs.mkdirSync(path.dirname(secretPath), { recursive: true });
    fs.writeFileSync(secretPath, generated, { mode: 0o600 });
    return generated;
  } catch {
    return crypto.randomBytes(32).toString('hex');
  }
}
const SESSION_SECRET = resolveSessionSecret();
const COOKIE_NAME = 'flux_session';
const OTP_TTL_MS = 10 * 60 * 1000;
const RESEND_COOLDOWN_MS = 30 * 1000;
const RATE_WINDOW_MS = 15 * 60 * 1000;
const MAX_OTP_PER_EMAIL = 5;
const MAX_OTP_PER_IP = 20;
const MAX_VERIFY_ATTEMPTS = 5;
const WALLET_RATE = 100000;
const WALLET_LIFETIME_CAP = 1000000;
const WALLET_MAX_GAIN = 25000;

const KNOWN_UPI_HANDLES = new Set([
  'okaxis', 'oksbi', 'okicici', 'okhdfcbank', 'ybl', 'ibl', 'axl', 'paytm',
  'ptyes', 'ptaxis', 'ptsbi', 'pthdfc', 'upi', 'apl', 'rapl', 'slice',
  'jupiteraxis', 'ikwik', 'barodampay', 'kotak', 'indus', 'sbi', 'icici',
  'hdfcbank', 'axisbank', 'federal', 'yesbank', 'idfcbank', 'fbl', 'waicici',
  'wahdfcbank', 'waaxis', 'wasbi', 'pingpay', 'freecharge', 'airtel', 'jio',
  'postbank', 'sib', 'cnrb', 'pnb', 'bob', 'unionbank', 'citi', 'hsbc'
]);

const otpStore = new Map();
const emailSendRate = new Map();
const ipSendRate = new Map();
const userProfiles = new Map();
const walletStore = new Map();
const withdrawalStore = [];
const poolLedger = {
  balance: 0,
  totalFunded: 0,
  totalPaidOut: 0,
  history: [],
};

let cachedBrevoSender = '';

app.use(express.json({ limit: '32kb' }));

function getAdminSet() {
  const raw = process.env.ADMIN_EMAILS || '';
  const set = new Set(
    raw
      .split(',')
      .map((s) => s.trim().toLowerCase())
      .filter(Boolean)
  );
  set.add(OWNER_EMAIL);
  return set;
}

function normalizeEmail(raw) {
  if (typeof raw !== 'string') return '';
  return raw.trim().toLowerCase();
}

function isValidEmail(email) {
  if (!email || email.length > 254) return false;
  return /^[a-z0-9._%+-]+@[a-z0-9.-]+\.[a-z]{2,}$/i.test(email);
}

function parseUpi(raw) {
  if (typeof raw !== 'string') return null;
  const upi = raw.trim().toLowerCase();
  const match = upi.match(/^([a-z0-9._-]{2,64})@([a-z]{2,32})$/);
  if (!match) return null;
  return { upi, local: match[1], handle: match[2] };
}

function parseCookies(req) {
  const header = req.headers.cookie || '';
  const out = {};
  for (const part of header.split(';')) {
    const idx = part.indexOf('=');
    if (idx === -1) continue;
    const k = part.slice(0, idx).trim();
    const v = part.slice(idx + 1).trim();
    if (k) out[k] = decodeURIComponent(v);
  }
  return out;
}

function signSession(payload) {
  const data = Buffer.from(JSON.stringify(payload), 'utf8').toString('base64url');
  const sig = crypto.createHmac('sha256', SESSION_SECRET).update(data).digest('base64url');
  return `${data}.${sig}`;
}

function verifySessionToken(token) {
  if (typeof token !== 'string') return null;
  const parts = token.split('.');
  if (parts.length !== 2) return null;
  const [data, sig] = parts;
  if (!data || !sig) return null;
  const expected = crypto.createHmac('sha256', SESSION_SECRET).update(data).digest('base64url');
  const a = Buffer.from(sig, 'utf8');
  const b = Buffer.from(expected, 'utf8');
  if (a.length !== b.length || !crypto.timingSafeEqual(a, b)) return null;
  try {
    const parsed = JSON.parse(Buffer.from(data, 'base64url').toString('utf8'));
    if (!parsed || typeof parsed.email !== 'string' || typeof parsed.exp !== 'number') return null;
    if (Date.now() > parsed.exp) return null;
    return parsed;
  } catch {
    return null;
  }
}

function getSessionUser(req) {
  const cookies = parseCookies(req);
  let token = cookies[COOKIE_NAME];
  if (!token) {
    const authz = req.headers.authorization || '';
    if (authz.startsWith('Bearer ')) token = authz.slice(7).trim();
  }
  const session = verifySessionToken(token);
  if (!session) return null;
  return {
    email: session.email,
    isAdmin: Boolean(session.isAdmin) || getAdminSet().has(session.email),
  };
}

function setSessionCookie(res, token) {
  res.setHeader(
    'Set-Cookie',
    `${COOKIE_NAME}=${encodeURIComponent(token)}; Path=/; HttpOnly; Secure; SameSite=None; Partitioned; Max-Age=604800`
  );
}

function clearSessionCookie(res) {
  res.setHeader(
    'Set-Cookie',
    `${COOKIE_NAME}=; Path=/; HttpOnly; Secure; SameSite=None; Partitioned; Max-Age=0`
  );
}

function verifyCsrf(req, res, next) {
  const origin = req.get('origin');
  const expectedHost = (req.get('x-forwarded-host') || req.get('host') || '').toLowerCase();
  if (origin) {
    try {
      const originHost = new URL(origin).host.toLowerCase();
      if (!expectedHost || originHost !== expectedHost) {
        return res.status(403).json({ ok: false, error: 'Invalid request origin.' });
      }
    } catch {
      return res.status(403).json({ ok: false, error: 'Invalid request origin.' });
    }
  } else if (req.get('x-requested-with') !== 'XMLHttpRequest') {
    return res.status(403).json({ ok: false, error: 'Missing required request header.' });
  }
  next();
}

function requireAuth(req, res, next) {
  const user = getSessionUser(req);
  if (!user) return res.status(401).json({ ok: false, error: 'Sign in with Gmail OTP first.' });
  req.user = user;
  next();
}

function requireAdmin(req, res, next) {
  const user = getSessionUser(req);
  if (!user) return res.status(401).json({ ok: false, error: 'Authentication required.' });
  if (!user.isAdmin) return res.status(403).json({ ok: false, error: 'Admin access required.' });
  req.user = user;
  next();
}

function checkRateLimit(store, key, maxCount) {
  const now = Date.now();
  const list = (store.get(key) || []).filter((ts) => now - ts < RATE_WINDOW_MS);
  if (list.length >= maxCount) return false;
  list.push(now);
  store.set(key, list);
  return true;
}

function hashOtp(salt, email, otp) {
  return crypto.createHmac('sha256', SESSION_SECRET).update(`${salt}:${email}:${otp}`).digest();
}

function getOrCreateProfile(email) {
  let profile = userProfiles.get(email);
  if (!profile) {
    profile = {
      email,
      displayName: '',
      profileCompleted: false,
      verifiedUpi: '',
      verifiedHandle: '',
      upiVerifiedAt: null,
      updatedAt: Date.now(),
    };
    userProfiles.set(email, profile);
  }
  return profile;
}

function getOrCreateWallet(email) {
  let w = walletStore.get(email);
  if (!w) {
    w = { points: 0, withdrawn: 0, best: {} };
    walletStore.set(email, w);
  }
  return w;
}

function getPendingRupeesTotal() {
  return withdrawalStore
    .filter((x) => x.status === 'pending')
    .reduce((sum, x) => sum + (Number(x.rupees) || 0), 0);
}

function brevoHttpsRequest(method, apiPath, apiKey, payload) {
  return new Promise((resolve, reject) => {
    const bodyStr = payload ? JSON.stringify(payload) : '';
    const headers = {
      'api-key': apiKey,
      accept: 'application/json',
    };
    if (payload) {
      headers['content-type'] = 'application/json';
      headers['content-length'] = Buffer.byteLength(bodyStr);
    }
    const req = https.request(
      {
        hostname: 'api.brevo.com',
        port: 443,
        path: apiPath,
        method,
        family: 4,
        headers,
      },
      (res) => {
        let raw = '';
        res.setEncoding('utf8');
        res.on('data', (chunk) => { raw += chunk; });
        res.on('end', () => {
          let json = null;
          try { json = JSON.parse(raw); } catch {}
          resolve({ ok: res.statusCode >= 200 && res.statusCode < 300, status: res.statusCode || 500, json, raw });
        });
      }
    );
    req.on('error', reject);
    req.setTimeout(12000, () => req.destroy(new Error('Brevo API request timed out')));
    if (bodyStr) req.write(bodyStr);
    req.end();
  });
}

async function resolveBrevoSender(apiKey) {
  const configured = (process.env.BREVO_SENDER_EMAIL || '').trim();
  if (configured) return { email: configured, error: '' };
  if (cachedBrevoSender) return { email: cachedBrevoSender, error: '' };

  const res = await brevoHttpsRequest('GET', '/v3/senders', apiKey, null);
  const data = res.json || {};
  if (!res.ok) {
    return { email: '', error: data?.message || `Brevo senders lookup failed (${res.status})` };
  }
  const senders = Array.isArray(data?.senders) ? data.senders : [];
  const active = senders.find((s) => s && s.active && s.email) || senders.find((s) => s && s.email);
  if (active?.email) {
    cachedBrevoSender = active.email;
    return { email: cachedBrevoSender, error: '' };
  }
  return { email: '', error: 'No verified sender found in your Brevo account.' };
}

async function sendOtpViaBrevo(toEmail, otp) {
  const apiKey = (process.env.BREVO_API_KEY || '').trim();
  if (!apiKey) {
    return {
      ok: false,
      status: 503,
      configured: false,
      error: 'Brevo API key (BREVO_API_KEY) is not configured in Secrets yet.',
    };
  }
  if (apiKey.startsWith('xsmtpsib-')) {
    return {
      ok: false,
      status: 400,
      configured: true,
      error: 'You added a Brevo SMTP key (xsmtpsib-). Please use a Brevo REST API v3 key (starts with xkeysib-) in BREVO_API_KEY.',
    };
  }

  const senderInfo = await resolveBrevoSender(apiKey);
  if (!senderInfo.email) {
    return {
      ok: false,
      status: 502,
      configured: true,
      error: `Brevo error: ${senderInfo.error}`,
    };
  }

  const senderName = (process.env.BREVO_SENDER_NAME || 'Flux').trim() || 'Flux';
  const htmlContent = `
    <div style="font-family:system-ui,sans-serif;max-width:480px;margin:0 auto;padding:24px;border:1px solid #e2e8f0;border-radius:16px;background:#ffffff;color:#0f172a">
      <h2 style="margin:0 0 8px;font-size:20px;color:#0d9488">FLUX Verification Code</h2>
      <p style="margin:0 0 18px;font-size:14px;color:#475569">Use this one-time password to sign in to FLUX Academic Hub &amp; Flux Launcher:</p>
      <div style="font-size:32px;font-weight:700;letter-spacing:8px;text-align:center;padding:16px;border-radius:12px;background:#f1f5f9;color:#0f172a">${otp}</div>
      <p style="margin:18px 0 0;font-size:12px;color:#64748b">This code expires in 10 minutes. If you did not request this, you can safely ignore this email.</p>
    </div>
  `;

  const response = await brevoHttpsRequest('POST', '/v3/smtp/email', apiKey, {
    sender: { name: senderName, email: senderInfo.email },
    to: [{ email: toEmail }],
    subject: `${otp} is your FLUX login verification code`,
    htmlContent,
    textContent: `Your FLUX verification code is ${otp}. It expires in 10 minutes.`,
  });

  if (!response.ok) {
    const errMsg = response.json?.message || `HTTP ${response.status}`;
    console.error('Brevo email send failed:', response.status, errMsg);
    return {
      ok: false,
      status: 502,
      configured: true,
      error: `Brevo rejected send: ${errMsg}`,
    };
  }

  return { ok: true };
}

// --- Auth Routes ---

app.get('/api/auth/me', (req, res) => {
  const user = getSessionUser(req);
  const brevoConfigured = Boolean((process.env.BREVO_API_KEY || '').trim());
  if (!user) {
    return res.json({
      authenticated: false,
      email: null,
      isAdmin: false,
      profile: null,
      brevoConfigured,
    });
  }
  const profile = getOrCreateProfile(user.email);
  return res.json({
    authenticated: true,
    email: user.email,
    isAdmin: user.isAdmin,
    profile,
    brevoConfigured,
  });
});

app.post('/api/auth/send-otp', verifyCsrf, async (req, res) => {
  const email = normalizeEmail(req.body?.email);
  if (!isValidEmail(email)) {
    return res.status(400).json({ ok: false, error: 'Enter a valid Gmail address.' });
  }

  const existing = otpStore.get(email);
  if (existing && Date.now() - existing.createdAt < RESEND_COOLDOWN_MS) {
    const waitSec = Math.ceil((RESEND_COOLDOWN_MS - (Date.now() - existing.createdAt)) / 1000);
    return res.status(429).json({ ok: false, error: `Wait ${waitSec}s before requesting another OTP.` });
  }

  const ip = req.ip || 'unknown';
  if (!checkRateLimit(emailSendRate, email, MAX_OTP_PER_EMAIL) || !checkRateLimit(ipSendRate, ip, MAX_OTP_PER_IP)) {
    return res.status(429).json({ ok: false, error: 'Too many OTP requests. Try again in 15 minutes.' });
  }

  const otp = crypto.randomInt(100000, 1000000).toString();
  const salt = crypto.randomBytes(16).toString('hex');
  const hash = hashOtp(salt, email, otp);

  try {
    const sendResult = await sendOtpViaBrevo(email, otp);
    if (!sendResult.ok) {
      return res.status(sendResult.status).json({
        ok: false,
        configured: sendResult.configured,
        error: sendResult.error,
      });
    }
  } catch (err) {
    console.error('Brevo request error:', err);
    return res.status(502).json({ ok: false, error: 'Could not reach Brevo email service.' });
  }

  otpStore.set(email, {
    hash,
    salt,
    createdAt: Date.now(),
    expiresAt: Date.now() + OTP_TTL_MS,
    attempts: 0,
  });

  return res.json({
    ok: true,
    message: `6-digit OTP sent to ${email}. Valid for 10 minutes.`,
  });
});

app.post('/api/auth/verify-otp', verifyCsrf, (req, res) => {
  const email = normalizeEmail(req.body?.email);
  const otp = typeof req.body?.otp === 'string' ? req.body.otp.trim() : '';

  if (!isValidEmail(email) || !/^\d{6}$/.test(otp)) {
    return res.status(400).json({ ok: false, error: 'Enter your Gmail and the 6-digit OTP.' });
  }

  const entry = otpStore.get(email);
  if (!entry) {
    return res.status(400).json({ ok: false, error: 'No active OTP found. Request a new code.' });
  }
  if (Date.now() > entry.expiresAt) {
    otpStore.delete(email);
    return res.status(400).json({ ok: false, error: 'OTP expired. Request a new code.' });
  }

  entry.attempts += 1;
  if (entry.attempts > MAX_VERIFY_ATTEMPTS) {
    otpStore.delete(email);
    return res.status(429).json({ ok: false, error: 'Too many wrong attempts. Request a new OTP.' });
  }

  const candidateHash = hashOtp(entry.salt, email, otp);
  if (candidateHash.length !== entry.hash.length || !crypto.timingSafeEqual(candidateHash, entry.hash)) {
    return res.status(401).json({ ok: false, error: 'Invalid OTP code.' });
  }

  otpStore.delete(email);
  const isAdmin = getAdminSet().has(email);
  const profile = getOrCreateProfile(email);
  const token = signSession({
    email,
    isAdmin,
    exp: Date.now() + 7 * 24 * 60 * 60 * 1000,
  });

  setSessionCookie(res, token);
  return res.json({ ok: true, user: { email, isAdmin, profile } });
});

app.post('/api/auth/logout', verifyCsrf, (_req, res) => {
  clearSessionCookie(res);
  return res.json({ ok: true });
});

// --- User Profile Routes ---

app.get('/api/user/profile', requireAuth, (req, res) => {
  return res.json({ ok: true, profile: getOrCreateProfile(req.user.email) });
});

app.post('/api/user/profile', verifyCsrf, requireAuth, (req, res) => {
  const displayName = typeof req.body?.displayName === 'string' ? req.body.displayName.trim() : '';
  if (displayName.length < 2 || displayName.length > 40) {
    return res.status(400).json({ ok: false, error: 'Display name must be 2 to 40 characters.' });
  }
  const profile = getOrCreateProfile(req.user.email);
  profile.displayName = displayName;
  profile.profileCompleted = true;
  profile.updatedAt = Date.now();
  return res.json({ ok: true, profile });
});

// --- Public Pool Summary ---

app.get('/api/pool/status', (_req, res) => {
  const availablePool = Math.max(0, poolLedger.balance - getPendingRupeesTotal());
  return res.json({
    ok: true,
    poolBalance: availablePool,
    grossPoolBalance: poolLedger.balance,
    rate: WALLET_RATE,
  });
});

// --- Wallet & UPI Verification + Manual UPI Queue ---

app.get('/api/wallet/me', requireAuth, (req, res) => {
  const w = getOrCreateWallet(req.user.email);
  const profile = getOrCreateProfile(req.user.email);
  const withdrawals = withdrawalStore
    .filter((x) => x.email === req.user.email)
    .slice(-20)
    .reverse();

  return res.json({
    ok: true,
    email: req.user.email,
    profile,
    points: w.points,
    withdrawn: w.withdrawn,
    best: w.best,
    poolBalance: Math.max(0, poolLedger.balance - getPendingRupeesTotal()),
    withdrawals,
  });
});

app.post('/api/wallet/add', verifyCsrf, requireAuth, (req, res) => {
  const rawGain = Number(req.body?.gain);
  if (!Number.isFinite(rawGain) || rawGain < 0 || rawGain > WALLET_MAX_GAIN) {
    return res.status(400).json({ ok: false, error: 'Invalid score gain.' });
  }
  const gain = Math.floor(rawGain);
  const w = getOrCreateWallet(req.user.email);
  w.points = Math.min(WALLET_LIFETIME_CAP, w.points + gain);

  const incomingBest = req.body?.best;
  if (incomingBest && typeof incomingBest === 'object' && !Array.isArray(incomingBest)) {
    const cleanBest = { ...w.best };
    for (const [k, v] of Object.entries(incomingBest)) {
      if (/^\d{1,2}$/.test(k) && typeof v === 'number' && Number.isFinite(v) && v >= 0 && v <= 100000) {
        cleanBest[k] = Math.max(cleanBest[k] || 0, Math.floor(v));
      }
    }
    w.best = cleanBest;
  }

  return res.json({
    ok: true,
    points: w.points,
    withdrawn: w.withdrawn,
    best: w.best,
    poolBalance: Math.max(0, poolLedger.balance - getPendingRupeesTotal()),
  });
});

app.post('/api/wallet/verify-upi', verifyCsrf, requireAuth, (req, res) => {
  const parsed = parseUpi(req.body?.upi);
  if (!parsed) {
    return res.status(400).json({ ok: false, error: 'Enter a valid UPI ID (e.g. name@okaxis, phone@ybl).' });
  }
  if (!KNOWN_UPI_HANDLES.has(parsed.handle)) {
    return res.status(400).json({
      ok: false,
      error: `Unrecognized UPI handle "@${parsed.handle}". Use a standard handle like @okaxis, @oksbi, @ybl, @paytm, or @upi.`,
    });
  }

  const profile = getOrCreateProfile(req.user.email);
  profile.verifiedUpi = parsed.upi;
  profile.verifiedHandle = parsed.handle;
  profile.upiVerifiedAt = Date.now();
  return res.json({
    ok: true,
    profile,
    message: `UPI verified (${parsed.upi}). You can submit your withdrawal request now.`,
  });
});

app.post('/api/wallet/withdraw', verifyCsrf, requireAuth, (req, res) => {
  const parsed = parseUpi(req.body?.upi);
  if (!parsed) {
    return res.status(400).json({ ok: false, error: 'Enter a valid UPI ID like name@okaxis.' });
  }

  const profile = getOrCreateProfile(req.user.email);
  if (profile.verifiedUpi !== parsed.upi) {
    return res.status(400).json({ ok: false, error: 'Verify this UPI ID first before withdrawing.' });
  }

  const w = getOrCreateWallet(req.user.email);
  const avail = w.points - w.withdrawn;
  const rs = Math.floor(avail / WALLET_RATE);
  if (rs < 1) {
    return res.status(400).json({
      ok: false,
      error: `You need 1,00,000 points for ₹1. You have ${avail.toLocaleString()} pts available.`,
    });
  }

  const availablePool = Math.max(0, poolLedger.balance - getPendingRupeesTotal());
  if (availablePool < rs) {
    return res.status(409).json({
      ok: false,
      error: `Admin payout pool currently has ₹${availablePool} available. Cannot request ₹${rs} until admin adds funds.`,
    });
  }

  const pts = rs * WALLET_RATE;
  w.withdrawn += pts;

  const record = {
    id: crypto.randomUUID(),
    email: req.user.email,
    displayName: profile.displayName,
    upi: parsed.upi,
    points: pts,
    rupees: rs,
    status: 'pending',
    utr: '',
    ts: Date.now(),
    paidAt: null,
  };
  withdrawalStore.push(record);

  return res.json({
    ok: true,
    withdrawn: w.withdrawn,
    poolBalance: Math.max(0, poolLedger.balance - getPendingRupeesTotal()),
    record,
    message: `Withdrawal request submitted: ₹${rs} to ${parsed.upi}. Admin will pay via UPI and mark it paid.`,
  });
});

// --- Admin Pool & Withdrawal Routes ---

app.get('/api/admin/overview', requireAdmin, (_req, res) => {
  return res.json({
    ok: true,
    poolBalance: poolLedger.balance,
    totalFunded: poolLedger.totalFunded,
    totalPaidOut: poolLedger.totalPaidOut,
    poolHistory: poolLedger.history.slice(0, 20),
    items: withdrawalStore.slice().reverse(),
  });
});

app.post('/api/admin/pool/fund', verifyCsrf, requireAdmin, (req, res) => {
  const amount = Math.floor(Number(req.body?.amount));
  if (!Number.isFinite(amount) || amount < 1 || amount > 1000000) {
    return res.status(400).json({ ok: false, error: 'Enter a valid amount between ₹1 and ₹10,00,000.' });
  }
  poolLedger.balance += amount;
  poolLedger.totalFunded += amount;
  poolLedger.history.unshift({
    id: crypto.randomUUID(),
    type: 'fund',
    amount,
    note: `Admin added ₹${amount} to pool`,
    ts: Date.now(),
  });
  return res.json({
    ok: true,
    poolBalance: poolLedger.balance,
    totalFunded: poolLedger.totalFunded,
    totalPaidOut: poolLedger.totalPaidOut,
    poolHistory: poolLedger.history.slice(0, 20),
  });
});

app.get('/api/admin/withdrawals', requireAdmin, (_req, res) => {
  return res.json({ ok: true, items: withdrawalStore });
});

app.post('/api/admin/withdrawals/:id', verifyCsrf, requireAdmin, (req, res) => {
  const item = withdrawalStore.find((x) => x.id === req.params.id);
  if (!item || item.status !== 'pending') {
    return res.status(404).json({ ok: false, error: 'Pending withdrawal not found.' });
  }
  const action = req.body?.action;
  if (action === 'paid') {
    if (poolLedger.balance < item.rupees) {
      return res.status(409).json({ ok: false, error: `Pool balance (₹${poolLedger.balance}) is less than ₹${item.rupees}.` });
    }
    poolLedger.balance -= item.rupees;
    poolLedger.totalPaidOut += item.rupees;
    item.status = 'paid';
    item.paidAt = Date.now();
    item.utr = `UPI-${crypto.randomBytes(3).toString('hex').toUpperCase()}`;
    poolLedger.history.unshift({
      id: crypto.randomUUID(),
      type: 'payout',
      amount: item.rupees,
      note: `Paid ₹${item.rupees} via UPI to ${item.upi}`,
      ts: Date.now(),
    });
    return res.json({ ok: true, item, poolBalance: poolLedger.balance });
  }
  if (action === 'reject') {
    item.status = 'rejected';
    const w = getOrCreateWallet(item.email);
    w.withdrawn = Math.max(0, w.withdrawn - item.points);
    return res.json({ ok: true, item, poolBalance: poolLedger.balance });
  }
  return res.status(400).json({ ok: false, error: 'Invalid action.' });
});

// --- Private Notes Library Catalog & Streaming Proxy ---

const CATALOG_PATH = path.join(__dirname, 'data', 'notes-catalog.json');
const COURSE_ORDER = [
  'B.Tech',
  'B.Pharm',
  'MBA',
  'MCA',
  'BBA',
  'BCA',
  'M.Tech',
  'M.Pharm',
  'MBA (Integrated)',
  'MCA (Integrated)',
  'M.Tech (Integrated)',
  'B.Arch',
  'BHMCT',
  'BFA',
  'BFAD',
  'B.Voc',
];
const BRANCH_ORDER = [
  'First Year (2026-27)',
  'First Year (Common)',
  'CSE',
  'IT',
  'AI & ML',
  'CSE (AI)',
  'Data Science',
  'Cyber Security',
  'ECE',
  'EEE',
  'Electrical (EE)',
  'Mechanical (ME)',
  'Civil (CE)',
  'Chemical',
  'Biotech',
  'Pharmacy',
  'MBA Core',
  'MCA Core',
  'BBA Core',
  'BCA Core',
  'Architecture',
];
const TYPE_ORDER = ['Unit Notes', 'PYQ Papers', 'Syllabus', 'Unit Bank', 'Quantum', 'Lab Manual', 'Study Material'];
const UUID_RE = /^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$/i;
const DEFAULT_DL_BASE = Buffer.from('aHR0cHM6Ly93d3cuYWt0dW5vdGVzLmluL2FwaS9kb3dubG9hZC8=', 'base64').toString('utf8');

let libraryItems = [];
const libraryById = new Map();
const searchIndex = new Map();
const dlResolveCache = new Map(); // upstreamId -> { url, exp }
const libraryQueryCache = new Map(); // queryString -> { json, gz }
const QUERY_CACHE_MAX = 150;
let metaCache = null; // { json, gz, etag }

function typeRank(t) {
  const idx = TYPE_ORDER.indexOf(t);
  return idx === -1 ? 99 : idx;
}

function courseRank(c) {
  const idx = COURSE_ORDER.indexOf(c || 'B.Tech');
  return idx === -1 ? 99 : idx;
}

function defaultItemCompare(a, b) {
  const cCmp = courseRank(a.course) - courseRank(b.course);
  if (cCmp !== 0) return cCmp;
  const semCmp = (Number(a.semester) || 0) - (Number(b.semester) || 0);
  if (semCmp !== 0) return semCmp;
  const subCmp = String(a.subject).localeCompare(String(b.subject));
  if (subCmp !== 0) return subCmp;
  const tCmp = typeRank(a.type) - typeRank(b.type);
  if (tCmp !== 0) return tCmp;
  return String(a.unit || a.title).localeCompare(String(b.unit || b.title), undefined, { numeric: true });
}

function invalidateLibraryCaches() {
  metaCache = null;
  libraryQueryCache.clear();
}

function sendMaybeGzip(req, res, payloadBuf, gzBuf, contentType, cacheControl = 'public, max-age=120', etag = '') {
  if (etag) {
    res.setHeader('ETag', etag);
    const inm = req.headers['if-none-match'];
    if (inm && inm === etag) {
      return res.status(304).end();
    }
  }
  res.setHeader('Content-Type', contentType);
  res.setHeader('Cache-Control', cacheControl);
  res.setHeader('Vary', 'Accept-Encoding');
  const acceptEnc = String(req.headers['accept-encoding'] || '');
  if (gzBuf && /\bgzip\b/i.test(acceptEnc)) {
    res.setHeader('Content-Encoding', 'gzip');
    return res.send(gzBuf);
  }
  return res.send(payloadBuf);
}

const SEARCH_SYNONYMS = {
  bpharma: ['bpharm', 'b pharm', 'pharmacy'],
  bpharmacy: ['bpharm', 'b pharm', 'pharmacy'],
  bpharm: ['b pharm', 'bpharma', 'pharmacy'],
  mpharma: ['mpharm', 'm pharm'],
  mpharm: ['m pharm', 'mpharma'],
  btech: ['b tech'],
  mtech: ['m tech'],
  barch: ['b arch', 'architecture'],
  bvoc: ['b voc'],
  dsa: ['data structure', 'data structures'],
  dbms: ['database management', 'database'],
  os: ['operating system', 'operating systems'],
  cn: ['computer network', 'computer networks'],
  coa: ['computer organization', 'computer organisation'],
  daa: ['design and analysis of algorithm', 'design analysis of algorithm', 'algorithm'],
  oop: ['object oriented'],
  oops: ['object oriented'],
  pps: ['programming for problem solving'],
  ai: ['artificial intelligence'],
  ml: ['machine learning'],
  dl: ['deep learning'],
  cd: ['compiler design'],
  se: ['software engineering'],
  tafl: ['automata', 'formal language'],
  toc: ['automata', 'theory of computation'],
  uhv: ['human values', 'universal human'],
  uhvpe: ['human values', 'universal human'],
  tc: ['technical communication'],
  maths: ['math', 'mathematics'],
  math: ['maths', 'mathematics'],
  hap: ['human anatomy'],
  poc: ['pharmaceutical organic'],
  pyqs: ['pyq'],
  qb: ['question bank'],
  imp: ['important'],
  sem: ['semester'],
  semester: ['sem'],
  notes: ['note', 'unit notes', 'study material'],
  note: ['notes', 'unit notes'],
  'webtech': ['web technology', 'web designing'],
};

function normalizeSearchText(raw) {
  return String(raw || '')
    .toLowerCase()
    .replace(/[–—−]/g, ' ')
    .replace(/[.,:/\\()[\]{}'"&+]+/g, ' ')
    .replace(/[-_]+/g, ' ')
    .replace(/\s+/g, ' ')
    .trim();
}

function compactAlphaNum(raw) {
  return String(raw || '').toLowerCase().replace(/[^a-z0-9]+/g, '');
}

function buildSearchEntry(item) {
  const branches = Array.isArray(item.branches) ? item.branches.join(' ') : (item.branch || '');
  const courseNorm = normalizeSearchText(item.course || 'B.Tech');
  const courseCompact = compactAlphaNum(item.course || 'B.Tech');
  const codeCompact = compactAlphaNum(item.subjectCode || '');
  const subjectNorm = normalizeSearchText(item.subject || '');
  const titleNorm = normalizeSearchText(item.title || '');
  const metaNorm = normalizeSearchText(`${item.branch || ''} ${branches} ${item.type || ''} ${item.unit || ''} ${item.year || ''} sem ${item.semester || ''} semester ${item.semester || ''}`);
  const descNorm = normalizeSearchText(item.description || '');
  const fullNorm = `${titleNorm} ${subjectNorm} ${codeCompact} ${courseNorm} ${courseCompact} ${metaNorm} ${descNorm}`.replace(/\s+/g, ' ').trim();
  const fullWords = ` ${fullNorm} `;
  const titleWords = ` ${titleNorm} `;
  const subjectWords = ` ${subjectNorm} `;
  const compactAll = compactAlphaNum(`${item.subjectCode || ''} ${item.course || 'B.Tech'} ${item.title || ''} ${item.subject || ''}`);
  const isLatest = /2026|2027/.test(`${item.title || ''} ${item.description || ''}`) ? 2 : (/2025/.test(`${item.title || ''} ${item.description || ''}`) ? 1 : 0);
  // Pre-build folded code tokens (e.g., "bcs-301" -> "bcs301" already in codeCompact)
  const wordSet = new Set(fullNorm.split(' ').filter(Boolean));
  return {
    fullWords,
    titleWords,
    subjectWords,
    metaWords: ` ${metaNorm} `,
    courseNorm,
    courseCompact,
    codeCompact,
    compactAll,
    wordSet,
    isLatest,
  };
}

function parseSearchTokens(rawQ) {
  const norm = normalizeSearchText(rawQ);
  if (!norm) return { tokens: [], mergedCode: '' };
  const rawParts = norm.split(' ').filter(Boolean).slice(0, 8);
  // Merge adjacent letter-prefix + number code pairs like ["bcs", "301"] -> ["bcs301"], ["bp", "101t"] -> ["bp101t"], ["kmbn", "101"] -> ["kmbn101"]
  const tokens = [];
  for (let i = 0; i < rawParts.length; i++) {
    const cur = rawParts[i];
    const next = rawParts[i + 1];
    if (next && /^[a-z]{2,6}$/.test(cur) && /^\d{3}[a-z]?$/.test(next)) {
      tokens.push(cur + next);
      i++;
      continue;
    }
    // Also merge single-letter degree prefixes: "b tech" -> "btech", "b pharm" -> "bpharm", "b arch" -> "barch", "m tech" -> "mtech", "m pharm" -> "mpharm"
    if (next && (cur === 'b' || cur === 'm') && /^(tech|pharm|pharma|pharmacy|arch|voc)$/.test(next)) {
      const merged = cur + (next.startsWith('pharm') ? 'pharm' : next);
      tokens.push(merged);
      i++;
      continue;
    }
    // Merge "2026 27" / "2025 26" into single year-range check
    if (next && /^20\d{2}$/.test(cur) && /^\d{2}$/.test(next)) {
      tokens.push(`${cur} ${next}`);
      i++;
      continue;
    }
    tokens.push(cur);
  }
  const mergedCode = rawParts.length === 2 && /^[a-z]{2,6}$/.test(rawParts[0]) && /^\d{3}[a-z]?$/.test(rawParts[1])
    ? rawParts[0] + rawParts[1]
    : (rawParts.length === 1 && /^[a-z]{2,6}\d{3}[a-z]?$/.test(rawParts[0]) ? rawParts[0] : '');
  return { tokens, mergedCode };
}

function scoreTokenMatch(entry, tok) {
  // Check year range like "2026 27" or "2025 26"
  if (tok.includes(' ')) {
    if (entry.fullWords.includes(` ${tok} `)) return 25;
    const parts = tok.split(' ');
    if (entry.fullWords.includes(` ${parts[0]} `)) return 10;
    return -1;
  }

  // Exact subject code match
  if (entry.codeCompact && entry.codeCompact === tok) return 120;
  // Course exact match (e.g., "bca", "mba", "bpharm", "btech", "barch")
  if (entry.courseCompact === tok || entry.courseNorm === tok) return 75;
  // Subject code prefix match (e.g., "bcs30" or "bp101")
  if (entry.codeCompact && /^[a-z]{2,6}\d{1,3}[a-z]?$/.test(tok) && entry.codeCompact.startsWith(tok)) return 65;

  // Whole-word matches
  if (entry.wordSet.has(tok)) {
    if (entry.subjectWords.includes(` ${tok} `)) return 42;
    if (entry.titleWords.includes(` ${tok} `)) return 32;
    if (entry.metaWords.includes(` ${tok} `)) return 18;
    return 12;
  }

  // Synonym expansion (dsa -> data structure, bpharma -> bpharm, os -> operating system, etc.)
  const syns = SEARCH_SYNONYMS[tok];
  if (syns) {
    for (let i = 0; i < syns.length; i++) {
      const s = syns[i];
      if (s.includes(' ')) {
        if (entry.subjectWords.includes(` ${s} `)) return 44;
        if (entry.titleWords.includes(` ${s} `)) return 34;
        if (entry.fullWords.includes(` ${s} `)) return 16;
      } else {
        if (entry.courseCompact === s || entry.courseNorm === s) return 70;
        if (entry.wordSet.has(s)) {
          if (entry.subjectWords.includes(` ${s} `)) return 38;
          if (entry.titleWords.includes(` ${s} `)) return 28;
          if (entry.metaWords.includes(` ${s} `)) return 15;
          return 10;
        }
      }
    }
  }

  // Word-prefix match ONLY for tokens >= 3 chars (prevents "os" matching "most", "ai" matching "paint", "cn" matching "scan")
  if (tok.length >= 3) {
    if (entry.subjectWords.includes(` ${tok}`)) return 20;
    if (entry.titleWords.includes(` ${tok}`)) return 15;
    if (entry.fullWords.includes(` ${tok}`)) return 8;
  }

  // Compact match for code-like tokens with >= 4 chars (e.g., "bcs301" inside title/code)
  if (tok.length >= 4 && entry.compactAll.includes(tok)) {
    // Avoid "btech" matching unrelated substring, and avoid "bcai501" when searching "bca" (handled above since length < 4)
    return 10;
  }

  return -1;
}

function matchAndScoreItem(entry, parsed) {
  let score = 0;
  for (let i = 0; i < parsed.tokens.length; i++) {
    const s = scoreTokenMatch(entry, parsed.tokens[i]);
    if (s < 0) return -1;
    score += s;
  }
  if (parsed.mergedCode && entry.codeCompact === parsed.mergedCode) score += 80;
  score += entry.isLatest * 6;
  return score;
}

function loadLibraryCatalog() {
  try {
    if (!fs.existsSync(CATALOG_PATH)) {
      libraryItems = [];
      libraryById.clear();
      searchIndex.clear();
      invalidateLibraryCaches();
      return;
    }
    const raw = JSON.parse(fs.readFileSync(CATALOG_PATH, 'utf8'));
    if (!Array.isArray(raw)) {
      libraryItems = [];
      libraryById.clear();
      searchIndex.clear();
      invalidateLibraryCaches();
      return;
    }
    libraryItems = raw;
    // Pre-sort once at load so default /api/library queries skip sorting 11,855 items
    libraryItems.sort(defaultItemCompare);
    libraryById.clear();
    searchIndex.clear();
    for (const item of libraryItems) {
      if (item && item.id) {
        const key = String(item.id);
        libraryById.set(key, item);
        searchIndex.set(key, buildSearchEntry(item));
      }
    }
    invalidateLibraryCaches();
  } catch (err) {
    console.error('Failed to load notes catalog:', err?.message || err);
    libraryItems = [];
    libraryById.clear();
    searchIndex.clear();
    invalidateLibraryCaches();
  }
}

function saveLibraryCatalog() {
  const dir = path.dirname(CATALOG_PATH);
  if (!fs.existsSync(dir)) fs.mkdirSync(dir, { recursive: true });
  const tmpPath = `${CATALOG_PATH}.tmp`;
  fs.writeFileSync(tmpPath, JSON.stringify(libraryItems), 'utf8');
  fs.renameSync(tmpPath, CATALOG_PATH);
  invalidateLibraryCaches();
}

function sanitizeLibraryItem(it) {
  const id = String(it.id);
  const enc = encodeURIComponent(id);
  return {
    id,
    title: String(it.title || 'Untitled Material'),
    subject: String(it.subject || 'General'),
    subjectCode: String(it.subjectCode || ''),
    course: String(it.course || 'B.Tech'),
    branch: String(it.branch || 'General'),
    branches: Array.isArray(it.branches) && it.branches.length ? it.branches.map(String) : [String(it.branch || 'General')],
    year: String(it.year || ''),
    semester: Number(it.semester) || 0,
    type: String(it.type || 'Study Material'),
    unit: String(it.unit || ''),
    format: String(it.format || 'PDF').toUpperCase(),
    description: String(it.description || ''),
    directExternal: it.upstreamKind === 'url',
    viewUrl: `/api/library/download/${enc}?view=1`,
    downloadUrl: `/api/library/download/${enc}`,
  };
}

function buildSafeFilename(item, fallbackExt = 'pdf', forcedExt = '') {
  const rawExt = (forcedExt || item.format || fallbackExt).toLowerCase();
  const ext = rawExt === 'zip' ? 'zip' : 'pdf';
  const parts = [item.subjectCode, item.subject, item.title].filter(Boolean);
  let base = parts[0] && parts[2]
    ? `${parts[0]}_${parts[2]}`
    : (parts[2] || parts[1] || 'study_material');
  base = base
    .replace(/[^a-zA-Z0-9._ -]+/g, ' ')
    .replace(/\s+/g, '_')
    .replace(/^_+|_+$/g, '')
    .slice(0, 96);
  if (!base) base = 'study_material';
  return `${base}.${ext}`;
}

function extractDriveFileId(rawUrl) {
  try {
    const u = new URL(String(rawUrl));
    if (!/drive\.google\.com$/i.test(u.hostname)) return '';
    if (/\/drive\/folders\//i.test(u.pathname)) return '';
    const m = u.pathname.match(/\/file\/d\/([a-zA-Z0-9_-]{10,})/);
    if (m) return m[1];
    const idParam = u.searchParams.get('id');
    if (idParam && /^[a-zA-Z0-9_-]{10,}$/.test(idParam)) return idParam;
    return '';
  } catch {
    return '';
  }
}

function resolveExternalUrls(rawUrl) {
  const driveId = extractDriveFileId(rawUrl);
  if (driveId) {
    return {
      isDriveFile: true,
      viewUrl: `https://drive.google.com/file/d/${driveId}/view`,
      previewUrl: `https://drive.google.com/file/d/${driveId}/preview`,
      downloadUrl: `https://drive.google.com/uc?export=download&id=${driveId}`,
    };
  }
  return {
    isDriveFile: false,
    viewUrl: rawUrl,
    previewUrl: rawUrl,
    downloadUrl: rawUrl,
  };
}

function sniffFormatFromBytes(bytes, fallbackFormat, rawCt = '') {
  if (bytes && bytes.length >= 4) {
    if (bytes[0] === 0x25 && bytes[1] === 0x50 && bytes[2] === 0x44 && bytes[3] === 0x46) return 'PDF'; // %PDF
    if (bytes[0] === 0x50 && bytes[1] === 0x4b && (bytes[2] === 0x03 || bytes[2] === 0x05 || bytes[2] === 0x07)) return 'ZIP'; // PK..
  }
  const ct = String(rawCt || '').toLowerCase();
  if (ct.includes('zip') || ct.includes('x-zip')) return 'ZIP';
  if (ct.includes('pdf')) return 'PDF';
  return String(fallbackFormat || 'PDF').toUpperCase() === 'ZIP' ? 'ZIP' : 'PDF';
}

function semesterToYear(sem) {
  const s = Number(sem) || 1;
  if (s <= 2) return '1st Year';
  if (s <= 4) return '2nd Year';
  if (s <= 6) return '3rd Year';
  return '4th Year';
}

function isSafeExternalUrl(raw) {
  try {
    const u = new URL(String(raw));
    if (u.protocol !== 'https:' && u.protocol !== 'http:') return false;
    const host = u.hostname.toLowerCase();
    if (host === 'localhost' || host === '127.0.0.1' || host === '0.0.0.0' || host === '::1' || host.endsWith('.local')) {
      return false;
    }
    if (/^(10\.|192\.168\.|169\.254\.|172\.(1[6-9]|2\d|3[0-1])\.)/.test(host)) {
      return false;
    }
    return true;
  } catch {
    return false;
  }
}

function itemMatchesBranch(item, branch) {
  if (!branch || branch === 'All') return true;
  if (item.branch === branch) return true;
  return Array.isArray(item.branches) && item.branches.includes(branch);
}

function sortByOrder(list, orderArr, keyFn = (x) => x.name) {
  return list.sort((a, b) => {
    const ka = keyFn(a);
    const kb = keyFn(b);
    const ia = orderArr.indexOf(ka);
    const ib = orderArr.indexOf(kb);
    if (ia !== -1 && ib !== -1) return ia - ib;
    if (ia !== -1) return -1;
    if (ib !== -1) return 1;
    return String(ka).localeCompare(String(kb));
  });
}

function itemMatchesCourse(item, course) {
  if (!course || course === 'All') return true;
  return String(item.course || 'B.Tech') === course;
}

loadLibraryCatalog();

app.get('/api/library/meta', (req, res) => {
  if (metaCache) {
    return sendMaybeGzip(req, res, metaCache.json, metaCache.gz, 'application/json; charset=utf-8', 'public, max-age=300', metaCache.etag);
  }

  const courseMap = new Map();
  const branchMap = new Map();
  const typeMap = new Map();
  const formatMap = new Map();
  const semMap = new Map();

  for (const item of libraryItems) {
    const course = String(item.course || 'B.Tech');
    const branches = Array.isArray(item.branches) && item.branches.length ? item.branches : [item.branch];
    const sem = Number(item.semester) || 0;

    if (!courseMap.has(course)) {
      courseMap.set(course, {
        name: course,
        count: 0,
        semesters: new Set(),
        subjects: new Set(),
        branchCounts: new Map(),
      });
    }
    const cEntry = courseMap.get(course);
    cEntry.count += 1;
    if (sem > 0) cEntry.semesters.add(sem);
    if (item.subject) cEntry.subjects.add(item.subject);

    for (const b of new Set(branches)) {
      if (!b) continue;
      cEntry.branchCounts.set(b, (cEntry.branchCounts.get(b) || 0) + 1);
      if (!branchMap.has(b)) {
        branchMap.set(b, { name: b, count: 0, semesters: new Set(), subjects: new Set() });
      }
      const entry = branchMap.get(b);
      entry.count += 1;
      if (sem > 0) entry.semesters.add(sem);
      if (item.subject) entry.subjects.add(item.subject);
    }

    const t = item.type || 'Study Material';
    typeMap.set(t, (typeMap.get(t) || 0) + 1);

    const fmt = String(item.format || 'PDF').toUpperCase();
    formatMap.set(fmt, (formatMap.get(fmt) || 0) + 1);

    if (sem > 0) {
      if (!semMap.has(sem)) {
        semMap.set(sem, { semester: sem, year: item.year || semesterToYear(sem), count: 0 });
      }
      semMap.get(sem).count += 1;
    }
  }

  const courses = sortByOrder(
    Array.from(courseMap.values()).map((c) => ({
      name: c.name,
      count: c.count,
      branchCount: c.branchCounts.size,
      subjectCount: c.subjects.size,
      semesters: Array.from(c.semesters).sort((a, z) => a - z),
      branches: sortByOrder(
        Array.from(c.branchCounts.entries()).map(([name, count]) => ({ name, count })),
        BRANCH_ORDER
      ),
    })),
    COURSE_ORDER
  );

  const branches = sortByOrder(
    Array.from(branchMap.values()).map((b) => ({
      name: b.name,
      count: b.count,
      subjectCount: b.subjects.size,
      semesters: Array.from(b.semesters).sort((a, z) => a - z),
    })),
    BRANCH_ORDER
  );

  const types = Array.from(typeMap.entries())
    .map(([name, count]) => ({ name, count }))
    .sort((a, b) => {
      const ia = TYPE_ORDER.indexOf(a.name);
      const ib = TYPE_ORDER.indexOf(b.name);
      if (ia !== -1 && ib !== -1) return ia - ib;
      if (ia !== -1) return -1;
      if (ib !== -1) return 1;
      return b.count - a.count;
    });

  const formats = Array.from(formatMap.entries())
    .map(([name, count]) => ({ name, count }))
    .sort((a, b) => b.count - a.count);

  const semesters = Array.from(semMap.values()).sort((a, b) => a.semester - b.semester);

  const payload = JSON.stringify({
    ok: true,
    total: libraryItems.length,
    courses,
    branches,
    types,
    formats,
    semesters,
  });
  const jsonBuf = Buffer.from(payload, 'utf8');
  const gzBuf = zlib.gzipSync(jsonBuf);
  const etag = `"meta-${crypto.createHash('sha1').update(jsonBuf).digest('hex').slice(0, 14)}"`;
  metaCache = { json: jsonBuf, gz: gzBuf, etag };

  return sendMaybeGzip(req, res, jsonBuf, gzBuf, 'application/json; charset=utf-8', 'public, max-age=300', etag);
});

app.get('/api/library', (req, res) => {
  const course = typeof req.query.course === 'string' ? req.query.course.trim() : '';
  const branch = typeof req.query.branch === 'string' ? req.query.branch.trim() : '';
  const year = typeof req.query.year === 'string' ? req.query.year.trim() : '';
  const semRaw = Number(req.query.semester);
  const semester = Number.isFinite(semRaw) && semRaw > 0 ? Math.floor(semRaw) : 0;
  const subject = typeof req.query.subject === 'string' ? req.query.subject.trim() : '';
  const type = typeof req.query.type === 'string' ? req.query.type.trim() : '';
  const unit = typeof req.query.unit === 'string' ? req.query.unit.trim() : '';
  const format = typeof req.query.format === 'string' ? req.query.format.trim().toUpperCase() : '';
  const q = typeof req.query.q === 'string' ? req.query.q.trim().toLowerCase() : '';
  const parsedQ = parseSearchTokens(q);
  const sort = typeof req.query.sort === 'string' ? req.query.sort.trim() : 'default';
  const pageRaw = Number(req.query.page);
  const limitRaw = Number(req.query.limit);
  const page = Number.isFinite(pageRaw) && pageRaw >= 1 ? Math.floor(pageRaw) : 1;
  const limit = Number.isFinite(limitRaw) && limitRaw >= 1 ? Math.min(100, Math.floor(limitRaw)) : 24;

  const cacheKey = `${course}|${branch}|${year}|${semester}|${subject}|${type}|${unit}|${format}|${q}|${sort}|${page}|${limit}`;
  const cached = libraryQueryCache.get(cacheKey);
  if (cached) {
    libraryQueryCache.delete(cacheKey);
    libraryQueryCache.set(cacheKey, cached);
    return sendMaybeGzip(req, res, cached.json, cached.gz, 'application/json; charset=utf-8', 'public, max-age=60');
  }

  // Step 1: Course scope -> build available branches
  const scopeForBranches = course && course !== 'All'
    ? libraryItems.filter((it) => itemMatchesCourse(it, course))
    : libraryItems;

  const branchCountMap = new Map();
  for (const it of scopeForBranches) {
    const bList = Array.isArray(it.branches) && it.branches.length ? it.branches : [it.branch];
    for (const b of new Set(bList)) {
      if (!b) continue;
      branchCountMap.set(b, (branchCountMap.get(b) || 0) + 1);
    }
  }
  const branches = sortByOrder(
    Array.from(branchCountMap.entries()).map(([name, count]) => ({ name, count })),
    BRANCH_ORDER
  );

  // Step 2: Course + Branch scope -> build available semesters
  const scopeForSemesters = scopeForBranches.filter((it) => itemMatchesBranch(it, branch));
  const semCountMap = new Map();
  for (const it of scopeForSemesters) {
    const s = Number(it.semester) || 0;
    if (s > 0) semCountMap.set(s, (semCountMap.get(s) || 0) + 1);
  }
  const semesters = Array.from(semCountMap.entries())
    .map(([sem, count]) => ({ semester: sem, count }))
    .sort((a, b) => a.semester - b.semester);

  // Step 3: Course + Branch + Year + Semester scope -> build available subjects
  const scopeForSubjects = scopeForSemesters.filter((it) => {
    if (year && year !== 'All' && it.year !== year) return false;
    if (semester > 0 && Number(it.semester) !== semester) return false;
    return true;
  });

  const subjectMap = new Map();
  for (const it of scopeForSubjects) {
    const s = it.subject || 'General';
    if (!subjectMap.has(s)) {
      subjectMap.set(s, { name: s, code: it.subjectCode || '', count: 0, semester: Number(it.semester) || 0 });
    }
    subjectMap.get(s).count += 1;
  }
  const subjects = Array.from(subjectMap.values()).sort((a, b) => a.name.localeCompare(b.name));

  // Step 4: Apply subject/unit/format/normalized search -> compute live type counts & relevance scores
  const relevanceScores = parsedQ.tokens.length ? new Map() : null;
  const scopeForTypes = scopeForSubjects.filter((it) => {
    if (subject && subject !== 'All' && it.subject !== subject) return false;
    if (unit && unit !== 'All' && it.unit !== unit) return false;
    if (format && format !== 'ALL' && String(it.format || 'PDF').toUpperCase() !== format) return false;
    if (parsedQ.tokens.length) {
      const entry = searchIndex.get(String(it.id));
      if (!entry) return false;
      const sc = matchAndScoreItem(entry, parsedQ);
      if (sc < 0) return false;
      relevanceScores.set(it.id, sc);
    }
    return true;
  });

  const typeCounts = { All: scopeForTypes.length };
  for (const it of scopeForTypes) {
    const t = it.type || 'Study Material';
    typeCounts[t] = (typeCounts[t] || 0) + 1;
  }

  // Step 5: Filter by type
  let filtered = scopeForTypes;
  if (type && type !== 'All') {
    filtered = scopeForTypes.filter((it) => it.type === type);
  }

  // Step 6: Sort (use relevance ranking when searching, otherwise skip sort for pre-sorted 'default')
  let sorted = filtered;
  if (sort !== 'default') {
    sorted = filtered.slice().sort((a, b) => {
      if (sort === 'title') return String(a.title).localeCompare(String(b.title));
      if (sort === 'subject') {
        const sCmp = String(a.subject).localeCompare(String(b.subject));
        if (sCmp !== 0) return sCmp;
        return typeRank(a.type) - typeRank(b.type);
      }
      if (sort === 'semester') {
        const semCmp = (Number(a.semester) || 0) - (Number(b.semester) || 0);
        if (semCmp !== 0) return semCmp;
        return String(a.subject).localeCompare(String(b.subject));
      }
      return defaultItemCompare(a, b);
    });
  } else if (relevanceScores) {
    sorted = filtered.slice().sort((a, b) => {
      const sDiff = (relevanceScores.get(b.id) || 0) - (relevanceScores.get(a.id) || 0);
      if (sDiff !== 0) return sDiff;
      return defaultItemCompare(a, b);
    });
  }

  const total = sorted.length;
  const totalPages = Math.max(1, Math.ceil(total / limit));
  const safePage = Math.min(page, totalPages);
  const start = (safePage - 1) * limit;
  const items = sorted.slice(start, start + limit).map(sanitizeLibraryItem);

  const jsonBuf = Buffer.from(JSON.stringify({
    ok: true,
    items,
    total,
    page: safePage,
    limit,
    totalPages,
    branches,
    semesters,
    subjects,
    typeCounts,
  }), 'utf8');
  const gzBuf = jsonBuf.length > 1024 ? zlib.gzipSync(jsonBuf) : null;

  if (libraryQueryCache.size >= QUERY_CACHE_MAX) {
    const oldest = libraryQueryCache.keys().next().value;
    if (oldest !== undefined) libraryQueryCache.delete(oldest);
  }
  libraryQueryCache.set(cacheKey, { json: jsonBuf, gz: gzBuf });

  return sendMaybeGzip(req, res, jsonBuf, gzBuf, 'application/json; charset=utf-8', 'public, max-age=60');
});

async function resolveDlTarget(upstreamId) {
  const now = Date.now();
  const cached = dlResolveCache.get(upstreamId);
  if (cached && cached.exp > now) return { url: cached.url, directResp: null };

  const base = (process.env.LIBRARY_DL_BASE || DEFAULT_DL_BASE).replace(/\/?$/, '/');
  const resolveResp = await fetch(`${base}${encodeURIComponent(upstreamId)}`, {
    method: 'GET',
    redirect: 'manual',
    signal: AbortSignal.timeout(12000),
  });
  const loc = resolveResp.headers.get('location');
  if (loc && isSafeExternalUrl(loc)) {
    if (dlResolveCache.size > 400) {
      const oldest = dlResolveCache.keys().next().value;
      if (oldest !== undefined) dlResolveCache.delete(oldest);
    }
    dlResolveCache.set(upstreamId, { url: loc, exp: now + 45000 });
    return { url: loc, directResp: null };
  }
  return { url: '', directResp: resolveResp };
}

function sendSniffedStream(res, item, upstreamResp, wantsInline) {
  const rawCt = (upstreamResp.headers.get('content-type') || '').toLowerCase();
  const rawCe = upstreamResp.headers.get('content-encoding');
  const len = rawCe ? null : upstreamResp.headers.get('content-length');
  const nodeStream = Readable.fromWeb(upstreamResp.body);

  let headerSent = false;
  let initialChunks = [];
  let initialBytes = 0;

  const flushHeaders = (probeBuf) => {
    if (headerSent) return;
    headerSent = true;
    const realFormat = sniffFormatFromBytes(probeBuf, item.format, rawCt);
    if (realFormat && String(item.format || '').toUpperCase() !== 'FOLDER' && String(item.format || '').toUpperCase() !== realFormat) {
      item.format = realFormat;
      invalidateLibraryCaches();
    }
    const isZip = realFormat === 'ZIP';
    const isPdf = realFormat === 'PDF';
    const contentType = isZip ? 'application/zip' : (isPdf ? 'application/pdf' : (rawCt || 'application/octet-stream'));
    const safeFilename = buildSafeFilename(item, isZip ? 'zip' : 'pdf', isZip ? 'zip' : 'pdf');
    const disp = (wantsInline && isPdf) ? 'inline' : 'attachment';

    res.setHeader('Content-Type', contentType);
    res.setHeader('Content-Disposition', `${disp}; filename="${safeFilename}"; filename*=UTF-8''${encodeURIComponent(safeFilename)}`);
    res.setHeader('Access-Control-Expose-Headers', 'Content-Disposition');
    res.setHeader('X-Content-Type-Options', 'nosniff');
    res.setHeader('Referrer-Policy', 'no-referrer');
    res.setHeader('Accept-Ranges', 'none');
    res.setHeader('Cache-Control', 'private, max-age=600');
    if (len && /^\d+$/.test(len)) res.setHeader('Content-Length', len);

    for (const chunk of initialChunks) res.write(chunk);
    initialChunks = [];
  };

  nodeStream.on('data', (chunk) => {
    if (!headerSent) {
      const buf = Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk);
      initialChunks.push(buf);
      initialBytes += buf.length;
      if (initialBytes >= 8) {
        flushHeaders(Buffer.concat(initialChunks).subarray(0, 8));
      }
    } else if (!res.write(chunk)) {
      nodeStream.pause();
      res.once('drain', () => nodeStream.resume());
    }
  });

  nodeStream.on('end', () => {
    if (!headerSent) {
      flushHeaders(initialChunks.length ? Buffer.concat(initialChunks).subarray(0, 8) : Buffer.alloc(0));
    }
    res.end();
  });

  nodeStream.on('error', (err) => {
    console.error('Stream read error:', err?.message || err);
    if (!res.headersSent) {
      res.status(502).json({ ok: false, error: 'File stream interrupted. Please try again.' });
    } else {
      res.end();
    }
  });

  res.on('close', () => {
    if (!res.writableEnded) nodeStream.destroy();
  });
}

app.get('/api/library/download/:id', async (req, res) => {
  const id = String(req.params.id || '').trim();
  const item = libraryById.get(id);
  if (!item) {
    return res.status(404).json({ ok: false, error: 'Material not found.' });
  }

  const wantsMeta = req.query.meta === '1';
  const wantsInline = req.query.view === '1';
  const wantsPreview = req.query.preview === '1';

  // Fast metadata probe so frontend handles redirects vs streams with zero bounce-back
  if (wantsMeta) {
    const fmt = String(item.format || 'PDF').toUpperCase();
    const enc = encodeURIComponent(id);
    if (item.upstreamKind === 'url' && item.upstreamUrl && isSafeExternalUrl(item.upstreamUrl)) {
      const ext = resolveExternalUrls(item.upstreamUrl);
      return res.json({
        ok: true,
        id,
        mode: 'redirect',
        format: fmt,
        isFolder: fmt === 'FOLDER',
        isDriveFile: ext.isDriveFile,
        filename: buildSafeFilename(item),
        viewUrl: ext.viewUrl,
        previewUrl: ext.previewUrl,
        downloadUrl: ext.downloadUrl,
      });
    }
    return res.json({
      ok: true,
      id,
      mode: 'stream',
      format: fmt,
      isFolder: false,
      isDriveFile: false,
      filename: buildSafeFilename(item),
      viewUrl: `/api/library/download/${enc}?view=1`,
      previewUrl: `/api/library/download/${enc}?view=1`,
      downloadUrl: `/api/library/download/${enc}`,
    });
  }

  let targetUrl = '';

  try {
    if (item.upstreamKind === 'dl') {
      const upstreamId = String(item.upstreamId || '').trim();
      if (!UUID_RE.test(upstreamId)) {
        return res.status(404).json({ ok: false, error: 'Document link unavailable.' });
      }
      const { url, directResp } = await resolveDlTarget(upstreamId);
      if (url) {
        targetUrl = url;
      } else if (directResp && directResp.ok && directResp.body) {
        return sendSniffedStream(res, item, directResp, wantsInline);
      } else {
        return res.status(502).json({ ok: false, error: 'File is temporarily unavailable. Please try again.' });
      }
    } else if (item.upstreamKind === 'proxy_url') {
      const candidate = String(item.upstreamUrl || '').trim();
      if (!isSafeExternalUrl(candidate)) {
        return res.status(400).json({ ok: false, error: 'Invalid document URL.' });
      }
      targetUrl = candidate;
    } else if (item.upstreamKind === 'url') {
      const candidate = String(item.upstreamUrl || '').trim();
      if (!isSafeExternalUrl(candidate)) {
        return res.status(400).json({ ok: false, error: 'Invalid document URL.' });
      }
      const ext = resolveExternalUrls(candidate);
      const dest = wantsPreview ? ext.previewUrl : (wantsInline ? ext.viewUrl : ext.downloadUrl);
      res.setHeader('Referrer-Policy', 'no-referrer');
      return res.redirect(302, dest);
    } else {
      return res.status(404).json({ ok: false, error: 'Document link unavailable.' });
    }

    const fileResp = await fetch(targetUrl, {
      method: 'GET',
      redirect: 'follow',
      signal: AbortSignal.timeout(25000),
    });
    if (!fileResp.ok || !fileResp.body) {
      return res.status(502).json({ ok: false, error: 'Could not retrieve file right now. Please try again.' });
    }

    return sendSniffedStream(res, item, fileResp, wantsInline);
  } catch (err) {
    console.error('Library download proxy error:', err?.message || err);
    if (!res.headersSent) {
      return res.status(502).json({ ok: false, error: 'Download timed out or failed. Please try again.' });
    }
    res.end();
  }
});

app.post('/api/admin/library', verifyCsrf, requireAdmin, (req, res) => {
  const title = typeof req.body?.title === 'string' ? req.body.title.trim() : '';
  const subject = typeof req.body?.subject === 'string' ? req.body.subject.trim() : '';
  const subjectCode = typeof req.body?.subjectCode === 'string' ? req.body.subjectCode.trim().toUpperCase().slice(0, 20) : '';
  const courseRaw = typeof req.body?.course === 'string' ? req.body.course.trim() : 'B.Tech';
  const course = COURSE_ORDER.includes(courseRaw) ? courseRaw : 'B.Tech';
  const branch = typeof req.body?.branch === 'string' ? req.body.branch.trim() : 'CSE';
  const semester = Math.max(1, Math.min(10, Math.floor(Number(req.body?.semester) || 1)));
  const type = typeof req.body?.type === 'string' ? req.body.type.trim() : 'Study Material';
  const unit = typeof req.body?.unit === 'string' ? req.body.unit.trim().slice(0, 24) : '';
  const format = String(req.body?.format || 'PDF').trim().toUpperCase() === 'ZIP' ? 'ZIP' : 'PDF';
  const description = typeof req.body?.description === 'string' ? req.body.description.trim().slice(0, 300) : '';
  const rawUrl = typeof req.body?.url === 'string' ? req.body.url.trim() : '';

  if (title.length < 3 || subject.length < 2) {
    return res.status(400).json({ ok: false, error: 'Enter a valid title and subject name.' });
  }
  if (!isSafeExternalUrl(rawUrl)) {
    return res.status(400).json({ ok: false, error: 'Enter a valid public https:// PDF link.' });
  }

  const newItem = {
    id: `custom_${crypto.randomBytes(6).toString('hex')}`,
    upstreamKind: 'url',
    upstreamUrl: rawUrl,
    title: title.slice(0, 140),
    subject: subject.slice(0, 100),
    subjectCode,
    course,
    branch: branch.slice(0, 40),
    branches: [branch.slice(0, 40)],
    year: semesterToYear(semester),
    semester,
    type: TYPE_ORDER.includes(type) ? type : 'Study Material',
    unit,
    format,
    description: description || `${type} for ${subject}.`,
  };

  libraryItems.unshift(newItem);
  libraryItems.sort(defaultItemCompare);
  libraryById.set(newItem.id, newItem);
  searchIndex.set(newItem.id, buildSearchEntry(newItem));
  invalidateLibraryCaches();
  try {
    saveLibraryCatalog();
  } catch (err) {
    console.error('Failed to persist custom library item:', err?.message || err);
  }

  return res.json({ ok: true, item: sanitizeLibraryItem(newItem) });
});

app.delete('/api/admin/library/:id', verifyCsrf, requireAdmin, (req, res) => {
  const id = String(req.params.id || '').trim();
  if (!libraryById.has(id)) {
    return res.status(404).json({ ok: false, error: 'Material not found.' });
  }
  libraryById.delete(id);
  searchIndex.delete(id);
  libraryItems = libraryItems.filter((it) => it.id !== id);
  invalidateLibraryCaches();
  try {
    saveLibraryCatalog();
  } catch (err) {
    console.error('Failed to save catalog after delete:', err?.message || err);
  }
  return res.json({ ok: true });
});

// --- Public Static Pages (strict allowlist + gzip + ETag cache; never expose /data or server files) ---

const PUBLIC_FILES = new Map([
  ['/', 'index.html'],
  ['/index.html', 'index.html'],
  ['/game.html', 'game.html'],
  ['/admin.html', 'admin.html'],
  ['/wallet.js', 'wallet.js'],
]);
const staticAssetCache = new Map();

function servePublicAsset(req, res, filename) {
  const fullPath = path.join(__dirname, filename);
  let stat;
  try {
    stat = fs.statSync(fullPath);
  } catch {
    return res.status(404).send('Not found');
  }
  let entry = staticAssetCache.get(filename);
  if (!entry || entry.mtimeMs !== stat.mtimeMs) {
    const raw = fs.readFileSync(fullPath);
    const gz = zlib.gzipSync(raw);
    const etag = `"st-${crypto.createHash('sha1').update(raw).digest('hex').slice(0, 14)}"`;
    const contentType = filename.endsWith('.js')
      ? 'application/javascript; charset=utf-8'
      : 'text/html; charset=utf-8';
    entry = { mtimeMs: stat.mtimeMs, raw, gz, etag, contentType };
    staticAssetCache.set(filename, entry);
  }
  const cacheCtl = filename.endsWith('.js') ? 'public, max-age=300' : 'public, max-age=60';
  return sendMaybeGzip(req, res, entry.raw, entry.gz, entry.contentType, cacheCtl, entry.etag);
}

app.use((req, res, next) => {
  if (req.path.startsWith('/api/')) return next();
  const target = PUBLIC_FILES.get(req.path);
  if (target) {
    return servePublicAsset(req, res, target);
  }
  return res.status(404).send('Not found');
});

app.listen(PORT, '0.0.0.0', () => {
  console.log(`Flux server running at http://0.0.0.0:${PORT} (${libraryItems.length} library items loaded)`);
});
