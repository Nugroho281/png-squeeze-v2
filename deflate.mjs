// Optimal-parsing DEFLATE encoder, written from scratch (Node builtins only).
// LZ77 hash chains + shortest-path (dynamic programming) parse, two cost-model
// passes (fixed Huffman, then dynamic Huffman from pass 1 frequencies), dynamic
// or fixed blocks whichever is smaller, one zlib stream out. Deterministic.
import { inflateSync } from 'node:zlib';

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

// Length-code index (0..28) for a match length 3..258.
const LEN_CODE = new Uint8Array(259);
for (let L = 3; L <= 258; L++) {
  let c = 0;
  while (c < 28 && LEN_BASE[c + 1] <= L) c++;
  LEN_CODE[L] = c;
}
// Distance-code index (0..29) for a distance 1..32768.
const DIST_CODE = new Uint8Array(32769);
for (let d = 1; d <= 32768; d++) {
  let c = 0;
  while (c < 29 && DIST_BASE[c + 1] <= d) c++;
  DIST_CODE[d] = c;
}
// First length of each length-code interval, plus 258: the lengths worth trying
// in the DP (the bit cost of a match is constant inside one interval).
const TRIED = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];

// Fixed-Huffman bit lengths.
const FIXED_LIT = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST = new Uint8Array(30).fill(5);

const CHAIN = 128; // hash-chain candidates visited per position
const GOOD = 258; // stop the chain walk once a match this long is found
const BLOCK = 131072; // input bytes per DEFLATE block

function adler32(data) {
  let a = 1, b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) { a += data[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------- Huffman lengths (heap tree + zlib-style length limiting) ----------
function huffmanLengths(freq, maxLen) {
  const n = freq.length;
  const len = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return len;
  if (syms.length === 1) {
    len[syms[0]] = 1;
    len[syms[0] === 0 ? 1 : 0] = 1;
    return len;
  }
  const nf = [], ns = [], nl = [], nr = [];
  for (const s of syms) { nf.push(freq[s]); ns.push(s); nl.push(-1); nr.push(-1); }
  const heap = syms.map((_, i) => i);
  const less = (a, b) => nf[a] < nf[b] || (nf[a] === nf[b] && a < b);
  const down = (i) => {
    for (;;) {
      const l = 2 * i + 1, r = l + 1;
      let m = i;
      if (l < heap.length && less(heap[l], heap[m])) m = l;
      if (r < heap.length && less(heap[r], heap[m])) m = r;
      if (m === i) break;
      const t = heap[i]; heap[i] = heap[m]; heap[m] = t;
      i = m;
    }
  };
  const up = (i) => {
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (!less(heap[i], heap[p])) break;
      const t = heap[i]; heap[i] = heap[p]; heap[p] = t;
      i = p;
    }
  };
  for (let i = (heap.length >> 1) - 1; i >= 0; i--) down(i);
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) { heap[0] = last; down(0); }
    return top;
  };
  const push = (v) => { heap.push(v); up(heap.length - 1); };
  while (heap.length > 1) {
    const a = pop(), b = pop();
    nf.push(nf[a] + nf[b]); ns.push(-1); nl.push(a); nr.push(b);
    push(nf.length - 1);
  }
  const root = heap[0];
  const depth = new Uint8Array(nf.length);
  const stack = [[root, 0]];
  while (stack.length) {
    const [v, d] = stack.pop();
    depth[v] = d;
    if (nl[v] >= 0) { stack.push([nl[v], d + 1]); stack.push([nr[v], d + 1]); }
  }
  const blCount = new Uint16Array(maxLen + 1);
  let overflow = 0;
  for (let j = 0; j < syms.length; j++) {
    const d = depth[j]; // leaf node j holds symbol syms[j]
    if (d > maxLen) { overflow++; blCount[maxLen]++; }
    else blCount[d]++;
  }
  while (overflow > 0) {
    let bits = maxLen - 1;
    while (blCount[bits] === 0) bits--;
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxLen]--;
    overflow -= 2;
  }
  // Reassign lengths by frequency order (most frequent gets the shortest).
  const order = [...syms].sort((a, b) => freq[b] - freq[a] || a - b);
  let k = 0;
  for (let b = 1; b <= maxLen; b++) {
    for (let j = 0; j < blCount[b]; j++) len[order[k++]] = b;
  }
  return len;
}

// Canonical Huffman codes from lengths (MSB-first code values).
function codesFromLengths(len) {
  let maxBits = 0;
  for (const l of len) if (l > maxBits) maxBits = l;
  const blCount = new Uint16Array(maxBits + 1);
  for (const l of len) if (l) blCount[l]++;
  const next = new Uint16Array(maxBits + 1);
  let code = 0;
  for (let b = 1; b <= maxBits; b++) { code = (code + blCount[b - 1]) << 1; next[b] = code; }
  const codes = new Uint16Array(len.length);
  for (let i = 0; i < len.length; i++) if (len[i]) codes[i] = next[len[i]]++;
  return codes;
}
function revBits(code, n) {
  let r = 0;
  for (let i = 0; i < n; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

// ---------- bit writer ----------
class BitW {
  constructor(cap) { this.buf = new Uint8Array(cap); this.pos = 0; this.bitbuf = 0; this.bitcnt = 0; }
  grow() {
    const nb = new Uint8Array(this.buf.length * 2);
    nb.set(this.buf.subarray(0, this.pos));
    this.buf = nb;
  }
  write(val, cnt) {
    this.bitbuf |= (val & ((1 << cnt) - 1)) << this.bitcnt;
    this.bitcnt += cnt;
    while (this.bitcnt >= 8) {
      if (this.pos >= this.buf.length) this.grow();
      this.buf[this.pos++] = this.bitbuf & 255;
      this.bitbuf >>>= 8;
      this.bitcnt -= 8;
    }
  }
  align() {
    if (this.bitcnt > 0) {
      if (this.pos >= this.buf.length) this.grow();
      this.buf[this.pos++] = this.bitbuf & 255;
      this.bitbuf = 0; this.bitcnt = 0;
    }
  }
  bytes() { return this.buf.subarray(0, this.pos); }
}

// Relax one match (length mLen, distance mDist) from position i into the DP:
// every tried length up to mLen, plus mLen itself when it is not a tried one.
function relaxMatch(cost, prevPos, prevLen, prevDist, i, ci, lenCost, dc, mLen, mDist) {
  if (mLen < 3) return;
  let tried = false;
  for (let t = 0; t < TRIED.length && TRIED[t] <= mLen; t++) {
    const L = TRIED[t];
    if (L === mLen) tried = true;
    const c = ci + lenCost[L] + dc;
    if (c < cost[i + L]) { cost[i + L] = c; prevPos[i + L] = i; prevLen[i + L] = L; prevDist[i + L] = mDist; }
  }
  if (!tried) {
    const c = ci + lenCost[mLen] + dc;
    if (c < cost[i + mLen]) { cost[i + mLen] = c; prevPos[i + mLen] = i; prevLen[i + mLen] = mLen; prevDist[i + mLen] = mDist; }
  }
}

function parseBlock(data, start, end, litBits, distBits, head, prev, chainLimit = CHAIN, deadlineMs = Infinity) {
  const bl = end - start;
  const cost = new Float64Array(bl + 1);
  cost.fill(Infinity);
  cost[0] = 0;
  const prevPos = new Int32Array(bl + 1);
  const prevLen = new Uint16Array(bl + 1);
  const prevDist = new Uint16Array(bl + 1);
  const lenCost = new Float64Array(259);
  for (let L = 3; L <= 258; L++) {
    const c = LEN_CODE[L];
    lenCost[L] = litBits[257 + c] + LEN_EXTRA[c];
  }
  for (let i = 0; i < bl; i++) {
    // Deadline check, cheap (once per 4096 positions): returns null so the
    // caller can fall back gracefully (pass-1 symbols, or stored blocks).
    // The parse state left behind (partial hash-chain inserts) stays valid:
    // every inserted position is a real earlier position with a valid
    // 3-byte hash, so later blocks can still match against it.
    if ((i & 4095) === 0 && Date.now() > deadlineMs) return null;
    const ci = cost[i];
    if (ci === Infinity) continue;
    const a = start + i;
    // Literal.
    const lc = ci + litBits[data[a]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; prevPos[i + 1] = i; prevLen[i + 1] = 1; prevDist[i + 1] = 0; }
    // Longest match (and best cheap-distance match) via the hash chain.
    if (a + 2 < end) {
      const h = ((data[a] << 10) ^ (data[a + 1] << 5) ^ data[a + 2]) & 0x7fff;
      const maxPossible = Math.min(258, end - a);
      let cand = head[h];
      let bestLen = 0, bestDist = 0, cheapLen = 0, cheapDist = 0;
      let chain = 0;
      while (cand >= 0 && chain < chainLimit) {
        const dist = a - cand;
        if (dist > 32768) break;
        if (bestLen < maxPossible && data[cand + bestLen] === data[a + bestLen]) {
          let l = 0;
          while (l < maxPossible && data[cand + l] === data[a + l]) l++;
          if (l > bestLen) { bestLen = l; bestDist = dist; }
          if (dist <= 256 && l > cheapLen) { cheapLen = l; cheapDist = dist; }
        }
        cand = prev[cand];
        chain++;
        if (bestLen >= GOOD) break;
      }
      if (bestLen >= 3) {
        const dc = distBits[DIST_CODE[bestDist]] + DIST_EXTRA[DIST_CODE[bestDist]];
        relaxMatch(cost, prevPos, prevLen, prevDist, i, ci, lenCost, dc, bestLen, bestDist);
      }
      // A shorter match at a much closer distance can beat a long far one;
      // when the best match is already close, its own length relaxations cover it.
      if (cheapDist !== 0 && cheapDist !== bestDist && bestDist > 256 && cheapLen >= 3) {
        const dc = distBits[DIST_CODE[cheapDist]] + DIST_EXTRA[DIST_CODE[cheapDist]];
        relaxMatch(cost, prevPos, prevLen, prevDist, i, ci, lenCost, dc, cheapLen, cheapDist);
      }
    }
    // Insert this position into the chain (its 3-byte hash must exist in the
    // full input, even when the position is at the end of this block: a later
    // block may still match against it).
    if (a + 2 < data.length) {
      const h = ((data[a] << 10) ^ (data[a + 1] << 5) ^ data[a + 2]) & 0x7fff;
      prev[a] = head[h];
      head[h] = a;
    }
  }
  // Backtrack into symbols (stored reversed, then flipped by the caller via index).
  const sLit = new Int32Array(bl);
  const sLen = new Uint16Array(bl);
  const sDist = new Uint16Array(bl);
  let count = 0;
  let j = bl;
  while (j > 0) {
    const i = prevPos[j];
    const L = prevLen[j];
    sLit[count] = L === 1 ? data[start + i] : -1;
    sLen[count] = L;
    sDist[count] = prevDist[j];
    count++;
    j = i;
  }
  return { sLit, sLen, sDist, count, start };
}

function freqsOf(sym) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  for (let k = sym.count - 1; k >= 0; k--) {
    if (sym.sLit[k] >= 0) litFreq[sym.sLit[k]]++;
    else {
      litFreq[257 + LEN_CODE[sym.sLen[k]]]++;
      distFreq[DIST_CODE[sym.sDist[k]]]++;
    }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}

// ---------- block emission ----------
function emitSymbols(bw, sym, litCodes, litLen, distCodes, distLen) {
  for (let k = sym.count - 1; k >= 0; k--) {
    if (sym.sLit[k] >= 0) {
      const s = sym.sLit[k];
      bw.write(revBits(litCodes[s], litLen[s]), litLen[s]);
    } else {
      const L = sym.sLen[k];
      const lc = LEN_CODE[L];
      const s = 257 + lc;
      bw.write(revBits(litCodes[s], litLen[s]), litLen[s]);
      if (LEN_EXTRA[lc]) bw.write(L - LEN_BASE[lc], LEN_EXTRA[lc]);
      const d = sym.sDist[k];
      const dc = DIST_CODE[d];
      bw.write(revBits(distCodes[dc], distLen[dc]), distLen[dc]);
      if (DIST_EXTRA[dc]) bw.write(d - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  bw.write(revBits(litCodes[256], litLen[256]), litLen[256]);
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function emitDynamic(bw, sym, isFinal) {
  const { litFreq, distFreq } = freqsOf(sym);
  const litLen = huffmanLengths(litFreq, 15);
  const distLen = huffmanLengths(distFreq, 15);
  let hlit = 288;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  // RLE of the code lengths.
  const seq = [];
  for (let i = 0; i < hlit; i++) seq.push(litLen[i]);
  for (let i = 0; i < hdist; i++) seq.push(distLen[i]);
  const tokens = [];
  const clFreq = new Uint32Array(19);
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    if (v === 0) {
      let run = 0;
      while (i + run < seq.length && seq[i + run] === 0) run++;
      let r = run;
      while (r >= 11) { const take = Math.min(r, 138); tokens.push([18, take - 11, 7]); clFreq[18]++; r -= take; }
      if (r >= 3) { tokens.push([17, r - 3, 3]); clFreq[17]++; r = 0; }
      while (r > 0) { tokens.push([0, 0, 0]); clFreq[0]++; r--; }
      i += run;
    } else {
      tokens.push([v, 0, 0]); clFreq[v]++;
      let run = 1;
      while (i + run < seq.length && seq[i + run] === v) run++;
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); tokens.push([16, take - 3, 2]); clFreq[16]++; r -= take; }
      while (r > 0) { tokens.push([v, 0, 0]); clFreq[v]++; r--; }
      i += run;
    }
  }
  const clLen = huffmanLengths(clFreq, 7);
  let hc = 19;
  while (hc > 4 && clLen[CL_ORDER[hc - 1]] === 0) hc--;
  const clCodes = codesFromLengths(clLen);
  const litCodes = codesFromLengths(litLen);
  const distCodes = codesFromLengths(distLen);
  bw.write(isFinal ? 1 : 0, 1);
  bw.write(2, 2);
  bw.write(hlit - 257, 5);
  bw.write(hdist - 1, 5);
  bw.write(hc - 4, 4);
  for (let k = 0; k < hc; k++) bw.write(clLen[CL_ORDER[k]], 3);
  for (const [s, extra, ebits] of tokens) {
    bw.write(revBits(clCodes[s], clLen[s]), clLen[s]);
    if (ebits) bw.write(extra, ebits);
  }
  emitSymbols(bw, sym, litCodes, litLen, distCodes, distLen);
}

function emitFixed(bw, sym, isFinal) {
  const litCodes = codesFromLengths(FIXED_LIT);
  const distCodes = codesFromLengths(FIXED_DIST);
  bw.write(isFinal ? 1 : 0, 1);
  bw.write(1, 2);
  emitSymbols(bw, sym, litCodes, FIXED_LIT, distCodes, FIXED_DIST);
}

function emitStored(bw, data, start, end, isFinal) {
  for (let at = start; at < end;) {
    const len = Math.min(65535, end - at);
    const last = at + len >= end;
    bw.write(last && isFinal ? 1 : 0, 1);
    bw.write(0, 2);
    bw.align();
    if (bw.pos + 5 + len > bw.buf.length) bw.grow();
    bw.buf[bw.pos++] = len & 255;
    bw.buf[bw.pos++] = len >>> 8;
    bw.buf[bw.pos++] = ~len & 255;
    bw.buf[bw.pos++] = (~len >>> 8) & 255;
    bw.buf.set(data.subarray(at, at + len), bw.pos);
    bw.pos += len;
    at += len;
  }
}

// ---------- top level: one zlib stream for `data` ----------
// Candidates are compared by emitting into the shared bit writer with its
// state (pos/bitbuf/bitcnt) saved and restored between tries.
// opts: { softMs, hardMs } — absolute Date.now() deadlines (Infinity = off).
// Past softMs the expensive pass-2 parse is skipped and the pass-1 symbols
// are emitted instead; past hardMs (or if pass 1 itself aborts) the block is
// emitted stored. Either way the stream stays valid and the function always
// returns. Returns { z, degraded } where degraded is true when any block
// used a deadline fallback.
export function deflateOptimal(data, opts = {}) {
  const softMs = opts.softMs ?? Infinity;
  const hardMs = opts.hardMs ?? Infinity;
  const debug = process.env.PNG_SQUEEZE_DEBUG === '1';
  const log = (m) => { if (debug) console.error('[png-squeeze guard] ' + m); };
  let degraded = false;
  const n = data.length;
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const bw = new BitW(n + 65536);
  const fixedLitBits = new Float64Array(288);
  for (let i = 0; i < 288; i++) fixedLitBits[i] = FIXED_LIT[i];
  const fixedDistBits = new Float64Array(30).fill(5);
  const save = () => [bw.pos, bw.bitbuf, bw.bitcnt];
  const restore = (s) => { bw.pos = s[0]; bw.bitbuf = s[1]; bw.bitcnt = s[2]; };
  const sizeAfter = (s) => (bw.pos - s[0]) + (bw.bitcnt > 0 ? 1 : 0) - (s[2] > 0 ? 1 : 0);
  for (let bs = 0; bs < n; bs += BLOCK) {
    const be = Math.min(n, bs + BLOCK);
    const isFinal = be === n;
    const headSnap = head.slice();
    if (Date.now() > hardMs) {
      // Even a pass-1 parse is unaffordable: emit the block stored (valid,
      // just uncompressed) and move on. Bounded to a memcpy.
      emitStored(bw, data, bs, be, isFinal);
      degraded = true;
      log('block ' + bs + ': stored (hard deadline)');
      continue;
    }
    const r1 = parseBlock(data, bs, be, fixedLitBits, fixedDistBits, head, prev, 32, hardMs);
    head.set(headSnap);
    if (r1 === null) {
      // Pass 1 aborted mid-block (hard deadline hit inside the parse).
      emitStored(bw, data, bs, be, isFinal);
      degraded = true;
      log('block ' + bs + ': stored (pass-1 aborted)');
      continue;
    }
    const { litFreq, distFreq } = freqsOf(r1);
    const litLen = huffmanLengths(litFreq, 15);
    const distLen = huffmanLengths(distFreq, 15);
    const dynLitBits = new Float64Array(288);
    const dynDistBits = new Float64Array(30);
    // A symbol unused in pass 1 has length 0; costing it at 0 would let the
    // DP emit it "for free". Cost it at its fixed-Huffman length instead.
    for (let i = 0; i < 288; i++) dynLitBits[i] = litLen[i] > 0 ? litLen[i] : FIXED_LIT[i];
    for (let i = 0; i < 30; i++) dynDistBits[i] = distLen[i] > 0 ? distLen[i] : 5;
    // Pass 2 (chain 128, dynamic costs) is the expensive half of the parse;
    // past the soft deadline the pass-1 symbols are good enough to emit.
    // When pass 2 is skipped entirely its chain inserts never happened, so
    // seed the hash chains with this block's positions to keep cross-block
    // matching alive for later blocks. (When pass 2 aborts mid-block its
    // partial inserts already stand, so no seeding: re-inserting a position
    // would corrupt the chain into a self-loop.)
    let r2 = r1;
    if (Date.now() <= softMs) {
      const p2 = parseBlock(data, bs, be, dynLitBits, dynDistBits, head, prev, CHAIN, softMs);
      if (p2 !== null) r2 = p2;
      else { degraded = true; log('block ' + bs + ': pass-2 aborted, using pass-1 symbols'); }
    } else {
      degraded = true;
      log('block ' + bs + ': pass-2 skipped (soft deadline)');
      for (let a = bs; a < be && a + 2 < data.length; a++) {
        const h = ((data[a] << 10) ^ (data[a + 1] << 5) ^ data[a + 2]) & 0x7fff;
        prev[a] = head[h];
        head[h] = a;
      }
    }
    const rawLen = be - bs;
    const s0 = save();
    emitDynamic(bw, r2, isFinal);
    const dynBytes = sizeAfter(s0);
    restore(s0);
    emitFixed(bw, r1, isFinal);
    const fixBytes = sizeAfter(s0);
    restore(s0);
    if (dynBytes <= fixBytes && dynBytes <= rawLen + 11) emitDynamic(bw, r2, isFinal);
    else if (fixBytes <= rawLen + 11) emitFixed(bw, r1, isFinal);
    else emitStored(bw, data, bs, be, isFinal);
  }
  bw.align();
  const out = new Uint8Array(2 + bw.pos + 4);
  out[0] = 0x78; out[1] = 0xda;
  out.set(bw.bytes(), 2);
  const ad = adler32(data);
  out[2 + bw.pos] = (ad >>> 24) & 255;
  out[3 + bw.pos] = (ad >>> 16) & 255;
  out[4 + bw.pos] = (ad >>> 8) & 255;
  out[5 + bw.pos] = ad & 255;
  return { z: out, degraded };
}

// Cheap ranking proxy: ONE parse pass (fixed Huffman costs, chain 32) +
// best of fixed/dynamic emit from those symbols. Returns the byte size only.
// Used to re-rank near-tied screen candidates without a full optimal encode.
// opts: { hardMs } — if the parse aborts past the hard deadline, returns
// MAX_SAFE_INTEGER so the caller treats this candidate as unranked (and
// falls back to its zlib-9 size in the min() comparison).
export function proxySize(data, opts = {}) {
  const hardMs = opts.hardMs ?? Infinity;
  const n = data.length;
  const head = new Int32Array(32768).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const bw = new BitW(n + 65536);
  const fixedLitBits = new Float64Array(288);
  for (let i = 0; i < 288; i++) fixedLitBits[i] = FIXED_LIT[i];
  const fixedDistBits = new Float64Array(30).fill(5);
  const save = () => [bw.pos, bw.bitbuf, bw.bitcnt];
  const restore = (s) => { bw.pos = s[0]; bw.bitbuf = s[1]; bw.bitcnt = s[2]; };
  const sizeAfter = (s) => (bw.pos - s[0]) + (bw.bitcnt > 0 ? 1 : 0) - (s[2] > 0 ? 1 : 0);
  for (let bs = 0; bs < n; bs += BLOCK) {
    const be = Math.min(n, bs + BLOCK);
    const isFinal = be === n;
    if (Date.now() > hardMs) return Number.MAX_SAFE_INTEGER;
    const r1 = parseBlock(data, bs, be, fixedLitBits, fixedDistBits, head, prev, 32, hardMs);
    if (r1 === null) return Number.MAX_SAFE_INTEGER;
    const rawLen = be - bs;
    const s0 = save();
    emitDynamic(bw, r1, isFinal);
    const dynBytes = sizeAfter(s0);
    restore(s0);
    emitFixed(bw, r1, isFinal);
    const fixBytes = sizeAfter(s0);
    restore(s0);
    if (dynBytes <= fixBytes && dynBytes <= rawLen + 11) emitDynamic(bw, r1, isFinal);
    else if (fixBytes <= rawLen + 11) emitFixed(bw, r1, isFinal);
    else emitStored(bw, data, bs, be, isFinal);
  }
  bw.align();
  return bw.pos + 6; // + zlib header/adler like deflateOptimal's wrapper
}

// Quick self-test hook (not used by main.ts): round-trip check.
export function selfTest() {
  const data = new Uint8Array(200000);
  for (let i = 0; i < data.length; i++) data[i] = (i * 7 + ((i >> 8) & 3)) & 255;
  const z = deflateOptimal(data).z;
  const back = inflateSync(z);
  if (back.length !== data.length) throw new Error('length mismatch');
  for (let i = 0; i < data.length; i++) if (back[i] !== data[i]) throw new Error('byte mismatch at ' + i);
  return z.length;
}
