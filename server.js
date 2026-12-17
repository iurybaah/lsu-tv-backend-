import express from 'express';
import cors from 'cors';
import multer from 'multer';
import dotenv from 'dotenv';
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import { fileURLToPath } from 'node:url';

dotenv.config();

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);

const PORT = Number(process.env.PORT) || 3000;
const DATA_DIR = path.resolve(__dirname, 'data');
const UPLOADS_DIR = path.resolve(__dirname, 'uploads');
const DB_FILE = path.join(DATA_DIR, 'playlist.json');
const ADMIN_FILE = path.join(DATA_DIR, 'admin.json');
const SESSION_SECRET = process.env.SESSION_SECRET || crypto.randomBytes(32).toString('hex');
const TOKEN_TTL_MS = 1000 * 60 * 60 * 8; // 8 horas

fs.mkdirSync(DATA_DIR, { recursive: true });
fs.mkdirSync(UPLOADS_DIR, { recursive: true });

// Verifica se o Cloudinary está configurado para persistência 100% gratuita na nuvem
function getCloudinaryConfig() {
  const cloudName = (process.env.CLOUDINARY_CLOUD_NAME || '').trim();
  const apiKey = (process.env.CLOUDINARY_API_KEY || '').trim();
  const apiSecret = (process.env.CLOUDINARY_API_SECRET || '').trim();
  if (cloudName && apiKey && apiSecret) {
    return { cloudName, apiKey, apiSecret };
  }
  return null;
}

// ============================================================================
// UTILITÁRIOS DE SEGURANÇA E ARQUIVO MP4
// ============================================================================

function sha256(text) {
  return crypto.createHash('sha256').update(String(text)).digest();
}

function timingSafeTextEqual(a, b) {
  return crypto.timingSafeEqual(sha256(a), sha256(b));
}

function getAdminAuthMode() {
  const envPass = (process.env.ADMIN_PASSWORD || '').trim();
  if (envPass.length > 0) return 'env';
  if (fs.existsSync(ADMIN_FILE)) return 'claimed';
  return 'unclaimed';
}

function verifyAdminPassword(candidate) {
  if (typeof candidate !== 'string' || candidate.length === 0) return false;
  const envPass = (process.env.ADMIN_PASSWORD || '').trim();
  if (envPass.length > 0) {
    return timingSafeTextEqual(candidate, envPass);
  }
  if (!fs.existsSync(ADMIN_FILE)) return false;
  try {
    const saved = JSON.parse(fs.readFileSync(ADMIN_FILE, 'utf8'));
    if (!saved || typeof saved.salt !== 'string' || typeof saved.hash !== 'string') {
      return false;
    }
    const derived = crypto.scryptSync(candidate, saved.salt, 64);
    const stored = Buffer.from(saved.hash, 'hex');
    if (derived.length !== stored.length) return false;
    return crypto.timingSafeEqual(derived, stored);
  } catch {
    return false;
  }
}

function createAdminToken() {
  const payload = Buffer.from(
    JSON.stringify({ role: 'admin', exp: Date.now() + TOKEN_TTL_MS })
  ).toString('base64url');
  const sig = crypto
    .createHmac('sha256', SESSION_SECRET)
    .update(payload)
    .digest('base64url');
  return `${payload}.${sig}`;
}

function verifyAdminToken(token) {
  if (typeof token !== 'string' || !token.includes('.')) return false;
  const [payload, sig] = token.split('.');
  if (!payload || !sig) return false;
  const expectedSig = crypto
    .createHmac('sha256', SESSION_SECRET)
    .update(payload)
    .digest('base64url');
  if (!timingSafeTextEqual(sig, expectedSig)) return false;
  try {
    const parsed = JSON.parse(Buffer.from(payload, 'base64url').toString('utf8'));
    return parsed && parsed.role === 'admin' && typeof parsed.exp === 'number' && parsed.exp > Date.now();
  } catch {
    return false;
  }
}

function isRequestAuthenticated(req, bodyPassword) {
  const authHeader = req.get('authorization') || '';
  if (authHeader.startsWith('Bearer ')) {
    const token = authHeader.slice(7).trim();
    if (verifyAdminToken(token)) return true;
  }
  const headerPass = req.get('x-admin-password');
  if (typeof headerPass === 'string' && verifyAdminPassword(headerPass)) {
    return true;
  }
  if (typeof bodyPassword === 'string' && verifyAdminPassword(bodyPassword)) {
    return true;
  }
  return false;
}

// Lê assinatura MP4 (ftyp) e extrai duração exata do átomo mvhd em Node.js puro
function extractMp4Info(filePath) {
  const fd = fs.openSync(filePath, 'r');
  try {
    const stat = fs.fstatSync(fd);
    const fileSize = stat.size;
    if (fileSize < 24) return { valid: false, duration: 0 };

    const headBuf = Buffer.alloc(32);
    fs.readSync(fd, headBuf, 0, Math.min(32, fileSize), 0);
    const hasFtyp = headBuf.subarray(4, 8).toString('ascii') === 'ftyp';
    if (!hasFtyp) return { valid: false, duration: 0 };

    const headerBuf = Buffer.alloc(16);
    let offset = 0;

    while (offset + 8 <= fileSize) {
      const bytesRead = fs.readSync(fd, headerBuf, 0, Math.min(16, fileSize - offset), offset);
      if (bytesRead < 8) break;

      let boxSize = headerBuf.readUInt32BE(0);
      const boxType = headerBuf.subarray(4, 8).toString('ascii');
      let headerSize = 8;

      if (boxSize === 1) {
        if (bytesRead < 16) break;
        boxSize = Number(headerBuf.readBigUInt64BE(8));
        headerSize = 16;
      } else if (boxSize === 0) {
        boxSize = fileSize - offset;
      }

      if (boxSize < headerSize || offset + boxSize > fileSize) break;

      if (boxType === 'moov') {
        let innerOffset = offset + headerSize;
        const moovEnd = offset + boxSize;
        while (innerOffset + 8 <= moovEnd) {
          const innerRead = fs.readSync(fd, headerBuf, 0, Math.min(16, moovEnd - innerOffset), innerOffset);
          if (innerRead < 8) break;

          let subSize = headerBuf.readUInt32BE(0);
          const subType = headerBuf.subarray(4, 8).toString('ascii');
          let subHeader = 8;
          if (subSize === 1) {
            if (innerRead < 16) break;
            subSize = Number(headerBuf.readBigUInt64BE(8));
            subHeader = 16;
          } else if (subSize === 0) {
            subSize = moovEnd - innerOffset;
          }

          if (subSize < subHeader || innerOffset + subSize > moovEnd) break;

          if (subType === 'mvhd') {
            const payloadLen = Math.min(36, subSize - subHeader);
            if (payloadLen >= 20) {
              const mvhdBuf = Buffer.alloc(payloadLen);
              fs.readSync(fd, mvhdBuf, 0, payloadLen, innerOffset + subHeader);
              const version = mvhdBuf[0];
              let timescale = 0;
              let durationUnits = 0;
              if (version === 0 && payloadLen >= 20) {
                timescale = mvhdBuf.readUInt32BE(12);
                durationUnits = mvhdBuf.readUInt32BE(16);
              } else if (version === 1 && payloadLen >= 32) {
                timescale = mvhdBuf.readUInt32BE(20);
                durationUnits = Number(mvhdBuf.readBigUInt64BE(24));
              }
              if (timescale > 0 && durationUnits > 0) {
                return {
                  valid: true,
                  duration: Math.max(1, Number((durationUnits / timescale).toFixed(2))),
                };
              }
            }
          }
          innerOffset += subSize;
        }
      }
      offset += boxSize;
    }

    return { valid: true, duration: 0 };
  } finally {
    fs.closeSync(fd);
  }
}

// ============================================================================
// INTEGRAÇÃO OPCIONAL COM CLOUDINARY (100% GRÁTIS E PERSISTENTE)
// ============================================================================

async function uploadToCloudinary(filePath, title, durationSec) {
  const cfg = getCloudinaryConfig();
  if (!cfg) return null;

  const timestamp = Math.floor(Date.now() / 1000);
  const safeCaption = title.replace(/[|=]/g, ' ').trim().slice(0, 120) || 'Vídeo LSU TV';
  const context = `caption=${safeCaption}|duration=${durationSec.toFixed(2)}`;
  const folder = 'lsu-tv';

  const paramsToSign = `context=${context}&folder=${folder}&timestamp=${timestamp}${cfg.apiSecret}`;
  const signature = crypto.createHash('sha1').update(paramsToSign).digest('hex');

  const blob = await fs.openAsBlob(filePath, { type: 'video/mp4' });
  const form = new FormData();
  form.append('file', blob, path.basename(filePath));
  form.append('api_key', cfg.apiKey);
  form.append('timestamp', String(timestamp));
  form.append('folder', folder);
  form.append('context', context);
  form.append('signature', signature);

  const endpoint = `https://api.cloudinary.com/v1_1/${encodeURIComponent(cfg.cloudName)}/video/upload`;
  const resp = await fetch(endpoint, { method: 'POST', body: form });
  if (!resp.ok) {
    const errText = await resp.text();
    throw new Error(`Falha no upload para nuvem: ${resp.status} ${errText}`);
  }
  const data = await resp.json();
  return {
    publicId: data.public_id,
    url: data.secure_url,
    duration: Number(data.duration) || durationSec,
    sizeBytes: Number(data.bytes) || 0,
  };
}

async function fetchVideosFromCloudinary() {
  const cfg = getCloudinaryConfig();
  if (!cfg) return null;

  const auth = Buffer.from(`${cfg.apiKey}:${cfg.apiSecret}`).toString('base64');
  const endpoint = `https://api.cloudinary.com/v1_1/${encodeURIComponent(cfg.cloudName)}/resources/video?type=upload&prefix=lsu-tv/&max_results=500&context=true`;
  const resp = await fetch(endpoint, {
    headers: { Authorization: `Basic ${auth}` },
  });
  if (!resp.ok) {
    throw new Error(`Erro ao listar vídeos na nuvem: ${resp.status}`);
  }
  const json = await resp.json();
  const resources = Array.isArray(json.resources) ? json.resources : [];
  return resources
    .map((item) => {
      const ctx = item.context && item.context.custom ? item.context.custom : {};
      const parsedDuration = Number(ctx.duration) || Number(item.duration) || 30;
      const title = ctx.caption || path.basename(item.public_id || 'Vídeo LSU');
      return {
        id: crypto.createHash('sha1').update(item.public_id).digest('hex').slice(0, 16),
        publicId: item.public_id,
        title: String(title).slice(0, 140),
        filename: path.basename(item.public_id) + '.mp4',
        url: item.secure_url,
        duration: Math.max(1, parsedDuration),
        sizeBytes: Number(item.bytes) || 0,
        uploadedAt: item.created_at || new Date().toISOString(),
      };
    })
    .filter((v) => v.url);
}

async function deleteFromCloudinary(publicId) {
  const cfg = getCloudinaryConfig();
  if (!cfg || !publicId) return;

  const timestamp = Math.floor(Date.now() / 1000);
  const paramsToSign = `public_id=${publicId}&timestamp=${timestamp}${cfg.apiSecret}`;
  const signature = crypto.createHash('sha1').update(paramsToSign).digest('hex');

  const form = new FormData();
  form.append('public_id', publicId);
  form.append('api_key', cfg.apiKey);
  form.append('timestamp', String(timestamp));
  form.append('signature', signature);

  const endpoint = `https://api.cloudinary.com/v1_1/${encodeURIComponent(cfg.cloudName)}/video/destroy`;
  await fetch(endpoint, { method: 'POST', body: form });
}

// ============================================================================
// MOTOR DE TRANSMISSÃO 24/7 EM ORDEM ALEATÓRIA
// ============================================================================

function shuffleIds(ids, avoidFirstId = null) {
  const arr = [...ids];
  for (let i = arr.length - 1; i > 0; i--) {
    const j = crypto.randomInt(0, i + 1);
    [arr[i], arr[j]] = [arr[j], arr[i]];
  }
  if (arr.length > 1 && avoidFirstId && arr[0] === avoidFirstId) {
    const swapIdx = crypto.randomInt(1, arr.length);
    [arr[0], arr[swapIdx]] = [arr[swapIdx], arr[0]];
  }
  return arr;
}

const state = {
  videos: [],
  queue: [],
  nextQueue: [],
  currentIndex: 0,
  trackStartedAt: Date.now(),
};

function saveState() {
  try {
    const payload = JSON.stringify(state, null, 2);
    const tmpFile = `${DB_FILE}.tmp`;
    fs.writeFileSync(tmpFile, payload, 'utf8');
    fs.renameSync(tmpFile, DB_FILE);
  } catch (err) {
    console.error('Erro ao salvar estado da programação:', err);
  }
}

function getVideoMap() {
  const map = new Map();
  for (const v of state.videos) {
    map.set(v.id, v);
  }
  return map;
}

function ensureQueuesValid(nowMs = Date.now()) {
  const validIds = state.videos.map((v) => v.id);
  const validSet = new Set(validIds);

  if (validIds.length === 0) {
    state.queue = [];
    state.nextQueue = [];
    state.currentIndex = 0;
    state.trackStartedAt = nowMs;
    return;
  }

  state.queue = state.queue.filter((id) => validSet.has(id));
  state.nextQueue = state.nextQueue.filter((id) => validSet.has(id));

  if (state.queue.length === 0) {
    state.queue = shuffleIds(validIds);
    state.currentIndex = 0;
    state.trackStartedAt = nowMs;
  }
  if (state.currentIndex >= state.queue.length) {
    state.currentIndex = 0;
    state.trackStartedAt = nowMs;
  }
  if (state.nextQueue.length === 0) {
    const lastOfCurrent = state.queue[state.queue.length - 1];
    state.nextQueue = shuffleIds(validIds, lastOfCurrent);
  }
}

function advanceBroadcastClock(nowMs = Date.now()) {
  ensureQueuesValid(nowMs);
  if (state.videos.length === 0) return null;

  const map = getVideoMap();
  let changed = false;
  let safetyCounter = 0;

  while (state.queue.length > 0 && safetyCounter < 5000) {
    safetyCounter++;
    const currentId = state.queue[state.currentIndex];
    const currentVideo = map.get(currentId);

    if (!currentVideo) {
      state.queue.splice(state.currentIndex, 1);
      if (state.currentIndex >= state.queue.length) {
        state.currentIndex = 0;
      }
      changed = true;
      ensureQueuesValid(nowMs);
      continue;
    }

    const durationMs = Math.max(1000, currentVideo.duration * 1000);
    const elapsedMs = nowMs - state.trackStartedAt;

    if (elapsedMs < 0) {
      state.trackStartedAt = nowMs;
      changed = true;
      break;
    }

    if (elapsedMs < durationMs) {
      const currentTime = Number((elapsedMs / 1000).toFixed(3));
      const remainingSec = Number(((durationMs - elapsedMs) / 1000).toFixed(3));
      if (changed) saveState();
      return {
        video: currentVideo,
        currentTime,
        remainingSec,
      };
    }

    // Vídeo atual terminou: avança para o próximo segundo o relógio exato
    state.trackStartedAt += durationMs;
    state.currentIndex++;
    changed = true;

    if (state.currentIndex >= state.queue.length) {
      const lastPlayedId = currentVideo.id;
      const allIds = state.videos.map((v) => v.id);
      if (state.nextQueue.length > 0) {
        state.queue = state.nextQueue;
      } else {
        state.queue = shuffleIds(allIds, lastPlayedId);
      }
      const nextLast = state.queue[state.queue.length - 1];
      state.nextQueue = shuffleIds(allIds, nextLast);
      state.currentIndex = 0;
    }
  }

  if (changed) saveState();
  return null;
}

function getUpNextList(remainingSec, limit = 6) {
  const map = getVideoMap();
  const combinedIds = [
    ...state.queue.slice(state.currentIndex + 1),
    ...state.nextQueue,
  ];

  const upNext = [];
  let offsetSec = Math.max(0, remainingSec);

  for (const id of combinedIds) {
    if (upNext.length >= limit) break;
    const vid = map.get(id);
    if (!vid) continue;
    upNext.push({
      id: vid.id,
      title: vid.title,
      duration: vid.duration,
      startsInSec: Number(offsetSec.toFixed(1)),
    });
    offsetSec += vid.duration;
  }

  return upNext;
}

async function initBroadcastEngine() {
  if (fs.existsSync(DB_FILE)) {
    try {
      const saved = JSON.parse(fs.readFileSync(DB_FILE, 'utf8'));
      if (saved && Array.isArray(saved.videos)) {
        state.videos = saved.videos;
        state.queue = Array.isArray(saved.queue) ? saved.queue : [];
        state.nextQueue = Array.isArray(saved.nextQueue) ? saved.nextQueue : [];
        state.currentIndex = Number(saved.currentIndex) || 0;
        state.trackStartedAt = Number(saved.trackStartedAt) || Date.now();
      }
    } catch (err) {
      console.error('Erro ao carregar playlist.json:', err);
    }
  }

  // Se Cloudinary estiver ativo, sincroniza o catálogo da nuvem automaticamente ao reiniciar
  if (getCloudinaryConfig()) {
    try {
      const cloudVideos = await fetchVideosFromCloudinary();
      if (cloudVideos) {
        state.videos = cloudVideos;
      }
    } catch (err) {
      console.error('Aviso ao sincronizar vídeos do Cloudinary:', err.message);
    }
  } else {
    // Em modo disco local, remove entradas cujo arquivo não exista mais
    state.videos = state.videos.filter((v) => {
      if (!v.filename) return false;
      const resolved = path.resolve(UPLOADS_DIR, path.basename(v.filename));
      return resolved.startsWith(UPLOADS_DIR + path.sep) && fs.existsSync(resolved);
    });
  }

  ensureQueuesValid(Date.now());
  advanceBroadcastClock(Date.now());
  saveState();
}

// ============================================================================
// CONFIGURAÇÃO EXPRESS, CORS E MULTER
// ============================================================================

const app = express();
app.set('trust proxy', 1);
app.use(express.json({ limit: '1mb' }));

// CORS para rotas públicas da TV (qualquer espectador no GitHub Pages)
const publicCors = cors({
  origin: true,
  methods: ['GET', 'HEAD', 'OPTIONS'],
});

// CORS restrito para rotas administrativas
const allowedOriginsEnv = (process.env.ALLOWED_ORIGINS || '')
  .split(',')
  .map((s) => s.trim())
  .filter(Boolean);

const adminCors = cors({
  origin(origin, callback) {
    if (!origin) return callback(null, true);
    if (allowedOriginsEnv.length > 0) {
      if (allowedOriginsEnv.includes(origin)) return callback(null, true);
      return callback(new Error('Origem não autorizada pelo CORS administrativo'));
    }
    try {
      const parsed = new URL(origin);
      const host = parsed.hostname.toLowerCase();
      if (
        host === 'localhost' ||
        host === '127.0.0.1' ||
        host.endsWith('.github.io') ||
        host.endsWith('.run.app')
      ) {
        return callback(null, true);
      }
    } catch {
      return callback(new Error('Origem inválida'));
    }
    return callback(null, true);
  },
  methods: ['GET', 'POST', 'DELETE', 'OPTIONS'],
  allowedHeaders: ['Content-Type', 'Authorization', 'X-Admin-Password'],
});

const storage = multer.diskStorage({
  destination: (_req, _file, cb) => cb(null, UPLOADS_DIR),
  filename: (_req, _file, cb) => cb(null, `${crypto.randomUUID()}.mp4`),
});

const upload = multer({
  storage,
  limits: { fileSize: 500 * 1024 * 1024 }, // 500 MB por vídeo
  fileFilter: (_req, file, cb) => {
    const ext = path.extname(file.originalname || '').toLowerCase();
    const mimeOk = file.mimetype === 'video/mp4' || file.mimetype === 'application/mp4';
    if (ext === '.mp4' && mimeOk) {
      cb(null, true);
    } else {
      cb(new Error('Apenas arquivos de vídeo .mp4 são permitidos.'));
    }
  },
});

// Servir vídeos locais com suporte nativo a Range (seek para segundo exato)
app.use('/videos', publicCors, express.static(UPLOADS_DIR, {
  acceptRanges: true,
  maxAge: '1d',
}));

// Rota raiz para health check automático do Render / nuvem
app.get('/', publicCors, (_req, res) => {
  res.status(200).json({ ok: true, channel: 'LSU TV', status: 'online' });
});

// Saúde da emissora (útil para UptimeRobot / cron-job.org manter 24/7 grátis)
app.get('/api/health', publicCors, (_req, res) => {
  res.json({ ok: true, channel: 'LSU TV', timestamp: Date.now() });
});

// Endpoint principal da TV Ao Vivo
app.get('/api/tv/now', publicCors, (_req, res) => {
  const now = Date.now();
  const current = advanceBroadcastClock(now);

  if (!current) {
    return res.json({
      online: true,
      serverTime: now,
      channelName: 'LSU TV',
      status: 'standby',
      totalVideos: 0,
      nowPlaying: null,
      upNext: [],
    });
  }

  return res.json({
    online: true,
    serverTime: now,
    channelName: 'LSU TV',
    status: 'playing',
    totalVideos: state.videos.length,
    nowPlaying: {
      id: current.video.id,
      title: current.video.title,
      url: current.video.url,
      duration: current.video.duration,
      currentTime: current.currentTime,
      remainingSec: current.remainingSec,
    },
    upNext: getUpNextList(current.remainingSec, 6),
  });
});

// Status de configuração da senha administrativa (não expõe segredos)
app.use('/api/admin', adminCors);

app.get('/api/admin/status', adminCors, (_req, res) => {
  const mode = getAdminAuthMode();
  res.json({
    configured: mode !== 'unclaimed',
    mode,
    storageMode: getCloudinaryConfig() ? 'cloudinary' : 'local',
  });
});

// Configuração inicial de senha caso ADMIN_PASSWORD ainda não esteja definida no .env
app.post('/api/admin/setup', adminCors, (req, res) => {
  if (getAdminAuthMode() !== 'unclaimed') {
    return res.status(409).json({ error: 'A senha de administrador já foi configurada.' });
  }
  const password = typeof req.body?.password === 'string' ? req.body.password.trim() : '';
  if (password.length < 6) {
    return res.status(400).json({ error: 'A senha deve ter pelo menos 6 caracteres.' });
  }
  const salt = crypto.randomBytes(16).toString('hex');
  const hash = crypto.scryptSync(password, salt, 64).toString('hex');
  try {
    fs.writeFileSync(ADMIN_FILE, JSON.stringify({ salt, hash }, null, 2), { flag: 'wx' });
  } catch {
    return res.status(409).json({ error: 'A senha já foi definida por outro acesso.' });
  }
  const token = createAdminToken();
  return res.status(201).json({ ok: true, token });
});

app.post('/api/admin/login', adminCors, (req, res) => {
  const password = typeof req.body?.password === 'string' ? req.body.password : '';
  if (!verifyAdminPassword(password)) {
    return res.status(401).json({ error: 'Senha de administrador incorreta.' });
  }
  const token = createAdminToken();
  return res.json({ ok: true, token });
});

// Pré-validação de autenticação antes do streaming de upload se o header for enviado
function preCheckAuthBeforeUpload(req, res, next) {
  const hasHeaderAuth = Boolean(req.get('authorization') || req.get('x-admin-password'));
  if (hasHeaderAuth && !isRequestAuthenticated(req)) {
    return res.status(401).json({ error: 'Senha de administrador inválida.' });
  }
  return next();
}

// Upload de vídeo .mp4 e inclusão imediata na rotação aleatória
app.post(
  '/api/admin/upload',
  adminCors,
  preCheckAuthBeforeUpload,
  upload.single('video'),
  async (req, res) => {
    const file = req.file;
    try {
      if (!isRequestAuthenticated(req, req.body?.password)) {
        if (file?.path && fs.existsSync(file.path)) fs.unlinkSync(file.path);
        return res.status(401).json({ error: 'Senha de administrador inválida.' });
      }

      if (!file) {
        return res.status(400).json({ error: 'Selecione um arquivo de vídeo .mp4.' });
      }

      const titleRaw = typeof req.body?.title === 'string' ? req.body.title.trim() : '';
      const title = (titleRaw || path.basename(file.originalname, '.mp4')).slice(0, 140);

      const mp4Info = extractMp4Info(file.path);
      if (!mp4Info.valid) {
        if (fs.existsSync(file.path)) fs.unlinkSync(file.path);
        return res.status(400).json({ error: 'O arquivo enviado não é um MP4 válido.' });
      }

      const fallbackDuration = Number(req.body?.duration) || 0;
      const duration = mp4Info.duration > 0 ? mp4Info.duration : Math.max(1, fallbackDuration || 30);

      let videoEntry;
      if (getCloudinaryConfig()) {
        const cloudResult = await uploadToCloudinary(file.path, title, duration);
        if (fs.existsSync(file.path)) fs.unlinkSync(file.path);
        videoEntry = {
          id: crypto.createHash('sha1').update(cloudResult.publicId).digest('hex').slice(0, 16),
          publicId: cloudResult.publicId,
          title,
          filename: path.basename(cloudResult.publicId) + '.mp4',
          url: cloudResult.url,
          duration: Math.max(1, cloudResult.duration),
          sizeBytes: cloudResult.sizeBytes || file.size,
          uploadedAt: new Date().toISOString(),
        };
      } else {
        videoEntry = {
          id: crypto.randomUUID(),
          title,
          filename: file.filename,
          url: `/videos/${encodeURIComponent(file.filename)}`,
          duration,
          sizeBytes: file.size,
          uploadedAt: new Date().toISOString(),
        };
      }

      const now = Date.now();
      advanceBroadcastClock(now);
      state.videos.push(videoEntry);

      if (state.queue.length === 0) {
        state.queue = [videoEntry.id];
        state.nextQueue = [videoEntry.id];
        state.currentIndex = 0;
        state.trackStartedAt = now;
      } else {
        // Insere em posição aleatória futura da fila atual e da próxima fila
        const minInsert = Math.min(state.currentIndex + 1, state.queue.length);
        const insertAt = crypto.randomInt(minInsert, state.queue.length + 1);
        state.queue.splice(insertAt, 0, videoEntry.id);

        const nextInsertAt = crypto.randomInt(0, state.nextQueue.length + 1);
        state.nextQueue.splice(nextInsertAt, 0, videoEntry.id);
      }

      saveState();
      return res.status(201).json({ ok: true, video: videoEntry });
    } catch (err) {
      if (file?.path && fs.existsSync(file.path)) {
        try { fs.unlinkSync(file.path); } catch {}
      }
      console.error('Erro no upload:', err);
      return res.status(500).json({ error: err.message || 'Erro interno ao processar vídeo.' });
    }
  }
);

app.get('/api/admin/videos', adminCors, (req, res) => {
  if (!isRequestAuthenticated(req)) {
    return res.status(401).json({ error: 'Não autorizado.' });
  }
  const current = advanceBroadcastClock(Date.now());
  return res.json({
    videos: state.videos,
    nowPlayingId: current ? current.video.id : null,
  });
});

app.post('/api/admin/reshuffle', adminCors, (req, res) => {
  if (!isRequestAuthenticated(req, req.body?.password)) {
    return res.status(401).json({ error: 'Não autorizado.' });
  }
  const now = Date.now();
  const current = advanceBroadcastClock(now);
  const currentId = current ? current.video.id : null;
  const upcomingIds = state.videos.map((v) => v.id).filter((id) => id !== currentId);
  const shuffledUpcoming = shuffleIds(upcomingIds);

  if (currentId) {
    state.queue = [currentId, ...shuffledUpcoming];
    state.currentIndex = 0;
  } else {
    state.queue = shuffleIds(state.videos.map((v) => v.id));
    state.currentIndex = 0;
    state.trackStartedAt = now;
  }
  state.nextQueue = shuffleIds(state.videos.map((v) => v.id), state.queue[state.queue.length - 1]);
  saveState();
  return res.json({ ok: true });
});

app.delete('/api/admin/videos/:id', adminCors, async (req, res) => {
  if (!isRequestAuthenticated(req, req.body?.password)) {
    return res.status(401).json({ error: 'Não autorizado.' });
  }
  const targetId = req.params.id;
  const idx = state.videos.findIndex((v) => v.id === targetId);
  if (idx === -1) {
    return res.status(404).json({ error: 'Vídeo não encontrado.' });
  }

  const [removed] = state.videos.splice(idx, 1);
  if (removed.publicId && getCloudinaryConfig()) {
    try {
      await deleteFromCloudinary(removed.publicId);
    } catch (err) {
      console.error('Aviso ao remover do Cloudinary:', err.message);
    }
  } else if (removed.filename) {
    const resolved = path.resolve(UPLOADS_DIR, path.basename(removed.filename));
    if (resolved.startsWith(UPLOADS_DIR + path.sep) && fs.existsSync(resolved)) {
      fs.unlinkSync(resolved);
    }
  }

  const now = Date.now();
  const wasPlaying = state.queue[state.currentIndex] === targetId;
  state.queue = state.queue.filter((id) => id !== targetId);
  state.nextQueue = state.nextQueue.filter((id) => id !== targetId);
  if (wasPlaying) {
    state.trackStartedAt = now;
  }
  ensureQueuesValid(now);
  saveState();
  return res.json({ ok: true });
});

// Tratamento de erros do Multer/CORS
app.use((err, _req, res, _next) => {
  if (err instanceof multer.MulterError) {
    return res.status(400).json({ error: `Erro no upload: ${err.message}` });
  }
  return res.status(400).json({ error: err.message || 'Erro na requisição.' });
});

async function startServer() {
  try {
    await initBroadcastEngine();
  } catch (err) {
    console.error('Aviso na inicialização do catálogo:', err);
  }

  // Mantém a programação avançando continuamente 24/7 mesmo sem espectadores
  setInterval(() => {
    advanceBroadcastClock(Date.now());
  }, 5000);

  app.listen(PORT, '0.0.0.0', () => {
    console.log(`📺 Servidor LSU TV 24/7 rodando na porta ${PORT}`);
  });
}

startServer().catch((err) => {
  console.error('Erro fatal ao iniciar servidor:', err);
  process.exit(1);
});
