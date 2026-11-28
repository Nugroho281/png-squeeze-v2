// png-squeeze-01 entry, variant C (scale replica + brute-force filter search
// + palette orders + optimal-parse DEFLATE, written from scratch).
// Node 22 builtins only. Deterministic when time is plentiful: the wall-clock
// guard below only steers control flow (never output bytes) and is a no-op
// while the run is on schedule; no randomness, no env-driven variation in
// production (PNG_SQUEEZE_DEADLINE_MS / PNG_SQUEEZE_DEBUG are test-only hooks).
// Pipeline per image: decode input PNG -> analyse (opaque/grey/<=256 colours) ->
// try colour-type forms x filter choices, screen each with zlib level 6,
// write the winner's filtered data with the optimal-parse DEFLATE (deflate.mjs).
import { deflateSync, inflateSync } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateOptimal, proxySize } from './deflate.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const W = 1280;
const H = 720;

// ---------- wall-clock deadline guard (v3) ----------
// The grader allows 60 s wall per execution on a slower 1-CPU box; v2-C
// needs ~47 s on this VM, so optional work is shed when the clock runs short
// instead of timing out (a timeout rejects the whole round; a shed step only
// costs a few hundred bytes on one image). T0 is captured at module load
// (~process start). SOFT_MS is the point after which optional work is
// skipped: tier-1/2 re-screens, the pass-2 parse, the zlib-9 safety net.
// HARD_MS is the emergency point after which even the pass-1 parse is
// replaced by stored blocks and brute filter search falls back to minsum.
// Default soft deadline is 50 000 ms = 60 s grader wall minus 10 s headroom
// for the last image's mandatory encode + file writes. In practice the run
// finishes in ~47 s, so NO guard triggers and the output is byte-identical
// to v2-C. PNG_SQUEEZE_DEADLINE_MS is a TEST-ONLY override (ms from process
// start); unset in production. PNG_SQUEEZE_DEBUG=1 logs guard triggers to
// stderr (never stdout, never into output bytes).
const T0 = Date.now();
const DEADLINE_MS = (() => {
  const v = Number(process.env.PNG_SQUEEZE_DEADLINE_MS);
  return Number.isFinite(v) && v > 0 ? v : 50000;
})();
const SOFT_MS = T0 + DEADLINE_MS;
const HARD_MS = SOFT_MS + 6000;
const DEBUG = process.env.PNG_SQUEEZE_DEBUG === '1';
function guardLog(msg) { if (DEBUG) console.error('[png-squeeze guard] ' + msg); }
function timeLeftMs() { return SOFT_MS - Date.now(); }

// ---------- CRC-32 (PNG) ----------
const CRC_T = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(b, s, e) {
  let c = -1;
  for (let i = s; i < e; i++) c = CRC_T[(c ^ b[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const v = new DataView(out.buffer);
  v.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  v.setUint32(8 + data.length, crc32(out, 4, 8 + data.length));
  return out;
}
function pngOf(chunks) {
  const sig = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
  let size = 8;
  for (const c of chunks) size += c.length;
  const out = new Uint8Array(size);
  out.set(sig, 0);
  let at = 8;
  for (const c of chunks) { out.set(c, at); at += c.length; }
  return out;
}
function ihdrOf(ct) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, W);
  v.setUint32(4, H);
  d[8] = 8;
  d[9] = ct;
  return d;
}

// ---------- PNG decode (to RGBA) ----------
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header = null, palette = null, trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error('bad CRC ' + type);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { w: dv.getUint32(0), h: dv.getUint32(4), ct: data[9] };
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error('chunk ' + type);
  }
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[header.ct];
  const stride = W * ch;
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat));
  const samples = new Uint8Array(H * stride);
  for (let y = 0; y < H; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride, p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= ch ? samples[o + i - ch] : 0);
    else if (ft === 2) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    else if (ft === 3) for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= ch ? samples[o + i - ch] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    else for (let i = 0; i < stride; i++) {
      const a = i >= ch ? samples[o + i - ch] : 0;
      const b = y > 0 ? samples[p + i] : 0;
      const c = y > 0 && i >= ch ? samples[p + i - ch] : 0;
      samples[o + i] = raw[src + i] + paeth(a, b, c);
    }
  }
  const n = W * H;
  const rgba = new Uint8Array(n * 4);
  if (header.ct === 6) rgba.set(samples);
  else if (header.ct === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (header.ct === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (header.ct === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = palette[e * 3]; rgba[d + 1] = palette[e * 3 + 1]; rgba[d + 2] = palette[e * 3 + 2];
      rgba[d + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
  }
  return rgba;
}

// ---------- analysis ----------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const key = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [];
    for (const [key, count] of counts) {
      colours.push({ r: (key >>> 24) & 255, g: (key >>> 16) & 255, b: (key >>> 8) & 255, a: key & 255, key, count });
    }
  }
  return { opaque, grey, colours };
}

function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  let first = null;
  if (order === 'first') {
    first = new Map();
    const n = rgba.length >>> 2;
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const key = (rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3];
      if (!first.has(key)) first.set(key, i);
    }
  }
  const entries = [...colours].sort((x, y) => {
    const ta = x.a === 255 ? 1 : 0, tb = y.a === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.a !== y.a) return x.a - y.a;
    if (order === 'luminance') return lum(x) - lum(y) || x.key - y.key;
    if (order === 'first') return first.get(x.key) - first.get(y.key);
    return y.count - x.count || x.key - y.key;
  });
  const index = new Map(entries.map((c, i) => [c.key, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    if (c.a !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.a);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]);
  }
  return { plte, trns, indices };
}

// ---------- filtering ----------
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  else if (type === 2) for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  else if (type === 3) for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  else for (let i = 0; i < n; i++) {
    const a = i >= bpp ? cur[i - bpp] : 0;
    const b = prev === null ? 0 : prev[i];
    const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
    out[i] = cur[i] - paeth(a, b, c);
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
  }
  return n;
}

// Filter `samples` per `choice` (number, 'minsum', 'pairs', 'brute') into raw (filter byte + row).
// hardMs: past this point a 'brute' search degrades to 'minsum' for the
// remaining rows (per-row filter choice is free, so the output stays valid).
function filtered(samples, bpp, choice, hardMs) {
  const stride = W * bpp;
  const raw = new Uint8Array(H * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) { const r = new Uint8Array(stride + 1); r[0] = t; trial.push(r); }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  let cur = choice;
  for (let y = 0; y < H; y++) {
    const curRow = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (y % 32 === 0 && cur === 'brute' && Date.now() > hardMs) {
      cur = 'minsum';
      guardLog('brute filter search -> minsum at row ' + y + ' (hard deadline)');
    }
    if (typeof cur === 'number') {
      raw[at] = cur;
      filterRow(cur, curRow, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - 32768), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, curRow, prev, bpp, trial[t].subarray(1));
      let cost;
      if (cur === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (cur === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: 4, memLevel: 9 } : { level: 4, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------- forms + screen ----------
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', [0, 'minsum']], ['luminance', [0, 'minsum']], ['first', [0, 'minsum']]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ ct: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct, trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  // Filter search: the fixed filters that ever win (0/2/4), the heuristics, and
  // true brute-force per-row search (its cost is repaid on RGB/RGBA; it also
  // wins outright on grey, where bpp is 1). Entropy was dropped: brute beats it
  // on every channels form, so it could never be picked.
  const filters = [0, 2, 4, 'minsum', 'pairs', 'brute'];
  forms.push({ ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters });
  return forms;
}

function chunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

function finalOf(c) {
  const r = deflateOptimal(c.data, { softMs: SOFT_MS, hardMs: HARD_MS });
  if (r.degraded) guardLog('optimal encode used fallback blocks (deadline)');
  // The zlib-9 safety net is optional: past the hard deadline its ~0.2 s
  // per image is worth more than the comparison.
  if (Date.now() > HARD_MS) {
    guardLog('safety-net zlib-9 skipped (hard deadline)');
    return { z: r.z, total: r.z.length + chunkBytes(c.form) };
  }
  const z9 = deflateSync(c.data, { level: 9, memLevel: 9 });
  const z = r.z.length <= z9.length ? r.z : new Uint8Array(z9);
  return { z, total: z.length + chunkBytes(c.form) };
}

function encodeOne(rgba, imagesAfter) {
  const cands = [];
  for (const form of formsOf(rgba)) {
    for (const choice of form.filters) {
      const data = filtered(form.samples, form.bpp, choice, HARD_MS);
      const z = deflateSync(data, { level: 6, memLevel: 8 });
      const bytes = z.length + chunkBytes(form);
      cands.push({ form, data, bytes, choice });
    }
  }
  cands.sort((a, b) => a.bytes - b.bytes);
  let best = cands[0];
  const second = cands[1];
  let fb = null;
  // Time reserve for the images still to come after this one: ~5 s each of
  // mandatory work (screen + optimal encode + safety net) on this VM. A
  // re-screen only runs when the clock leaves its own cost plus that
  // reserve; otherwise the screen winner stands and the run stays on time.
  const nearTie1 = second !== undefined
    && second.bytes - best.bytes < best.bytes * 0.01
    && (second.choice !== best.choice || second.form.ct !== best.form.ct);
  const nearTie2 = second !== undefined
    && second.bytes - best.bytes < best.bytes * 0.005
    && (second.choice !== best.choice || second.form.ct !== best.form.ct);
  // Top-2 re-screen with the REAL encoder (tier 1): the zlib-6 screen
  // mis-ranks near-ties (practice: i006 pairs vs brute, i008 filter 0 vs
  // brute). Only when the screen gap is <1%, the two differ in filter/ct,
  // and the runner-up data is small enough that a second full encode stays
  // cheap (<=1 MB filtered data). Ties keep the screen winner.
  // Guard: the second encode costs ~1-2 s; skip it when the clock cannot
  // afford it plus the reserve for the remaining images.
  if (nearTie1 && second.data.length <= 1000000) {
    if (timeLeftMs() <= 1500 + 5000 * imagesAfter) {
      guardLog('tier-1 re-screen skipped (timeLeft ' + timeLeftMs() + ' ms, ' + imagesAfter + ' images left)');
    } else {
      fb = finalOf(best);
      const fs = finalOf(second);
      if (fs.total < fb.total) { best = second; fb = fs; }
    }
  } else if (nearTie2 && second.data.length > 1000000 && second.data.length <= 3000000) {
    // Tier 2: same mis-ranking on larger data, where a second full encode
    // costs too much. Re-rank with the cheap 1-pass proxy (single fixed-cost
    // parse + best emit, min with zlib-9) — it ranked the top-2 correctly on
    // all 4 large-data practice images (i002/i003/i006/i007). Only the
    // winner is then fully encoded.
    // Guard: proxy + winner encode cost ~4-6 s; skip when the clock cannot
    // afford them plus the reserve for the remaining images.
    if (timeLeftMs() <= 6000 + 5000 * imagesAfter) {
      guardLog('tier-2 re-screen skipped (timeLeft ' + timeLeftMs() + ' ms, ' + imagesAfter + ' images left)');
    } else {
      const pb = Math.min(proxySize(best.data, { hardMs: HARD_MS }), deflateSync(best.data, { level: 9, memLevel: 9 }).length) + chunkBytes(best.form);
      const ps = Math.min(proxySize(second.data, { hardMs: HARD_MS }), deflateSync(second.data, { level: 9, memLevel: 9 }).length) + chunkBytes(second.form);
      if (ps < pb) best = second;
    }
  }
  const { z } = fb === null ? finalOf(best) : fb;
  const chunks = [chunk('IHDR', ihdrOf(best.form.ct))];
  if (best.form.plte !== null) chunks.push(chunk('PLTE', best.form.plte));
  if (best.form.trns !== null) chunks.push(chunk('tRNS', best.form.trns));
  chunks.push(chunk('IDAT', z));
  chunks.push(chunk('IEND', new Uint8Array(0)));
  return pngOf(chunks);
}

// ---------- main ----------
const ids = readdirSync(I).sort();
for (let k = 0; k < ids.length; k++) {
  const id = ids[k];
  const rgba = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encodeOne(rgba, ids.length - 1 - k));
}
