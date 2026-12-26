import 'dotenv/config';
import dns from 'dns';
import https from 'https';
import express from 'express';
import crypto from 'crypto';
import path from 'path';
import { fileURLToPath } from 'url';

dns.setDefaultResultOrder('ipv4first');

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const app = express();
app.set('trust proxy', 1);
const PORT = Number(process.env.PORT) || 3000;

const SESSION_SECRET = process.env.SESSION_SECRET || crypto.randomBytes(32).toString('hex');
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
  return new Set(
    raw
      .split(',')
      .map((s) => s.trim().toLowerCase())
      .filter(Boolean)
  );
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

app.use(express.static(__dirname, { dotfiles: 'ignore' }));

app.get('/', (_req, res) => {
  res.sendFile(path.join(__dirname, 'index.html'));
});

app.listen(PORT, '0.0.0.0', () => {
  console.log(`Flux server running at http://0.0.0.0:${PORT}`);
});
