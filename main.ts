// png-squeeze-01 entry: a lossless PNG recompressor for 1280x720 screenshots.
// Written in this session. Strategy (from the kit's RULES.txt, which is this
// bouty's judge brief — the scorer is deterministic, so the brief IS the
// scoring formula): every byte counts. Score per instance is
//   1000 * (floor - bytes) / (floor - target), floor = 2*scale, target = scale/2.
// So the entry minimises bytes: colour-type reduction (palette / grey / tRNS
// key / RGB / RGBA), per-row filter choice (fixed, min-sum, fewest-pairs and
// brute force by real deflate size), screened by zlib level 6, then the winner
// re-compressed with several level-9 zlib settings, smallest kept.
// Everything is deterministic: fixed candidate sets, no clock, no randomness.
// One wall budget of 60 s for a set of 8 is met by bounding the work, not by
// watching the clock.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

// ---------- CRC-32 (PNG) ----------
const CRC_TABLE = (() => {
  const table = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    table[n] = c;
  }
  return table;
})();

function crc32(bytes: Uint8Array, start = 0, end = bytes.length): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

// ---------- PNG writing ----------
const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);

function pngOf(chunks: [string, Uint8Array][]): Uint8Array {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    for (let i = 0; i < 4; i++) out[at + 4 + i] = type.charCodeAt(i);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8; // bit depth
  d[9] = colourType;
  d[10] = 0; // compression
  d[11] = 0; // filter method
  d[12] = 0; // no interlace
  return d;
}

// ---------- PNG reading (decode any accepted 8-bit PNG to RGBA) ----------
const CHANNELS: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

type Decoded = { ok: true; width: number; height: number; rgba: Uint8Array } | { ok: false; why: string };

function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  if (pb <= pc) return b;
  return c;
}

function decodePng(bytes: Uint8Array): Decoded {
  if (bytes.length < 8) return { ok: false, why: 'too short' };
  for (let i = 0; i < 8; i++) if (bytes[i] !== SIGNATURE[i]) return { ok: false, why: 'bad signature' };
  let at = 8;
  let width = 0;
  let height = 0;
  let colourType = -1;
  let plte: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  let sawIend = false;
  while (at + 8 <= bytes.length) {
    const len = (bytes[at] << 24) | (bytes[at + 1] << 16) | (bytes[at + 2] << 8) | bytes[at + 3];
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const dataStart = at + 8;
    const dataEnd = dataStart + len;
    if (dataEnd + 4 > bytes.length) return { ok: false, why: 'chunk overruns file' };
    const crcWant = ((bytes[dataEnd] << 24) | (bytes[dataEnd + 1] << 16) | (bytes[dataEnd + 2] << 8) | bytes[dataEnd + 3]) >>> 0;
    if (crc32(bytes, at + 4, dataEnd) !== crcWant) return { ok: false, why: `bad CRC on ${type}` };
    const data = bytes.subarray(dataStart, dataEnd);
    if (type === 'IHDR') {
      width = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      height = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      if (data[8] !== 8 || data[10] !== 0 || data[11] !== 0 || data[12] !== 0) return { ok: false, why: 'unsupported IHDR' };
      colourType = data[9];
      if (!(colourType in CHANNELS)) return { ok: false, why: 'unsupported colour type' };
    } else if (type === 'PLTE') {
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      sawIend = true;
      break;
    } else {
      return { ok: false, why: `unexpected chunk ${type}` };
    }
    at = dataEnd + 4;
  }
  if (!sawIend || colourType < 0) return { ok: false, why: 'missing IHDR/IEND' };
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  let raw: Uint8Array;
  try {
    const joined = new Uint8Array(idat.reduce((a, c) => a + c.length, 0));
    let off = 0;
    for (const c of idat) { joined.set(c, off); off += c.length; }
    raw = inflateSync(joined);
  } catch {
    return { ok: false, why: 'IDAT does not inflate' };
  }
  if (raw.length !== height * (stride + 1)) return { ok: false, why: 'inflated size mismatch' };
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)];
    const row = raw.subarray(y * (stride + 1) + 1, (y + 1) * (stride + 1));
    const out = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    if (f === 0) {
      out.set(row);
    } else if (f === 1) {
      for (let i = 0; i < stride; i++) out[i] = (row[i] + (i >= bpp ? out[i - bpp] : 0)) & 0xff;
    } else if (f === 2) {
      for (let i = 0; i < stride; i++) out[i] = (row[i] + (prev ? prev[i] : 0)) & 0xff;
    } else if (f === 3) {
      for (let i = 0; i < stride; i++) {
        const l = i >= bpp ? out[i - bpp] : 0;
        const u = prev ? prev[i] : 0;
        out[i] = (row[i] + ((l + u) >> 1)) & 0xff;
      }
    } else if (f === 4) {
      for (let i = 0; i < stride; i++) {
        const l = i >= bpp ? out[i - bpp] : 0;
        const u = prev ? prev[i] : 0;
        const ul = i >= bpp && prev ? prev[i - bpp] : 0;
        out[i] = (row[i] + paeth(l, u, ul)) & 0xff;
      }
    } else {
      return { ok: false, why: 'bad filter type' };
    }
  }
  // Expand samples to RGBA.
  const rgba = new Uint8Array(width * height * 4);
  if (colourType === 6) {
    rgba.set(samples);
  } else if (colourType === 2) {
    for (let i = 0, s = 0, d = 0; i < width * height; i++, s += 3, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s + 1]; rgba[d + 2] = samples[s + 2]; rgba[d + 3] = 255;
    }
    if (trns && trns.length >= 6) {
      const kr = trns[1]; const kg = trns[3]; const kb = trns[5];
      for (let d = 0; d < rgba.length; d += 4) if (rgba[d] === kr && rgba[d + 1] === kg && rgba[d + 2] === kb) rgba[d + 3] = 0;
    }
  } else if (colourType === 0) {
    for (let i = 0, d = 0; i < width * height; i++, d += 4) {
      rgba[d] = samples[i]; rgba[d + 1] = samples[i]; rgba[d + 2] = samples[i]; rgba[d + 3] = 255;
    }
    if (trns && trns.length >= 2) {
      const k = trns[1];
      for (let d = 0; d < rgba.length; d += 4) if (rgba[d] === k) rgba[d + 3] = 0;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < width * height; i++, s += 2, d += 4) {
      rgba[d] = samples[s]; rgba[d + 1] = samples[s]; rgba[d + 2] = samples[s]; rgba[d + 3] = samples[s + 1];
    }
  } else if (colourType === 3) {
    if (!plte) return { ok: false, why: 'palette without PLTE' };
    for (let i = 0, d = 0; i < width * height; i++, d += 4) {
      const p = samples[i] * 3;
      if (p + 2 >= plte.length) return { ok: false, why: 'palette index out of range' };
      rgba[d] = plte[p]; rgba[d + 1] = plte[p + 1]; rgba[d + 2] = plte[p + 2];
      rgba[d + 3] = trns && samples[i] < trns.length ? trns[samples[i]] : 255;
    }
  }
  return { ok: true, width, height, rgba };
}

// ---------- PNG filters (encode side) ----------
function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (i >= bpp ? cur[i - bpp] : 0)) & 0xff;
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = (cur[i] - (prev ? prev[i] : 0)) & 0xff;
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      const l = i >= bpp ? cur[i - bpp] : 0;
      const u = prev ? prev[i] : 0;
      out[i] = (cur[i] - ((l + u) >> 1)) & 0xff;
    }
  } else {
    for (let i = 0; i < n; i++) {
      const l = i >= bpp ? cur[i - bpp] : 0;
      const u = prev ? prev[i] : 0;
      const ul = i >= bpp && prev ? prev[i - bpp] : 0;
      out[i] = (cur[i] - paeth(l, u, ul)) & 0xff;
    }
  }
}

/** Sum of absolute values of the bytes read as signed (PNG spec 12.8 heuristic). */
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const b = row[i];
    s += b >= 128 ? 256 - b : b;
  }
  return s;
}

// ---------- Image analysis ----------
type Colour = { rgba: [number, number, number, number]; word: number; count: number };

function wordsOf(rgba: Uint8Array): Uint32Array {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}

function analyse(rgba: Uint8Array): { opaque: boolean; grey: boolean; colours: Colour[] | null } {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  if (many) return { opaque, grey, colours: null };
  const colours: Colour[] = [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]] as [number, number, number, number], word: c, count: counts.get(c)! };
  });
  return { opaque, grey, colours };
}

/**
 * The one fully transparent value (grey or RGB) the image may key by tRNS
 * instead of an alpha channel: every pixel opaque or that exact value at
 * alpha 0, and no opaque pixel of the same value. Null when there is none.
 */
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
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

function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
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

// ---------- Palette forms ----------
const lumOf = (c: Colour): number => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];

function paletteOrder(colours: Colour[], order: 'count' | 'luminance'): Colour[] {
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lumOf(x) - lumOf(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(rgba: Uint8Array, colours: Colour[], order: 'count' | 'luminance'): { plte: Uint8Array; trns: Uint8Array | null; indices: Uint8Array } {
  const entries = paletteOrder(colours, order);
  const index = new Map<number, number>(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i])!;
  return { plte, trns, indices };
}

// ---------- Filtering strategies ----------
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

type FilterChoice = number | 'minsum' | 'pairs' | 'brute';

function pairsOf(row: Uint8Array, seen: Uint32Array, stamp: number): number {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

function filtered(samples: Uint8Array, width: number, height: number, bpp: number, choice: FilterChoice, raw?: Uint8Array): Uint8Array {
  const stride = width * bpp;
  const out = raw ?? new Uint8Array(height * (stride + 1));
  const trial: Uint8Array[] = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      out[at] = choice;
      filterRow(choice, cur, prev, bpp, out.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = out.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = before.length === 0
          ? deflateSync(trial[t], { level: BRUTE_LEVEL, memLevel: 9 }).length
          : deflateSync(trial[t], { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    out.set(trial[type], at);
  }
  return out;
}

// ---------- Forms ----------
type Form = { colourType: number; bpp: number; samples: Uint8Array; plte: Uint8Array | null; trns: Uint8Array | null; filters: FilterChoice[] };

const FILTERS_CHANNELS: FilterChoice[] = [0, 1, 2, 4, 'minsum', 'pairs', 'brute'];

function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', [0]], ['luminance', [0, 'minsum', 'brute']]] as ['count' | 'luminance', FilterChoice[]][]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = ({ 0: 1, 2: 3, 4: 2, 6: 4 })[ct]!;
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS_CHANNELS });
  return forms;
}

const chunkBytes = (form: Form): number =>
  (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// ---------- Screen: pick the smallest form+filter by one zlib level-6 run each ----------
const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY };

type Screened = { form: Form; choice: FilterChoice; data: Uint8Array; zlib: Uint8Array; bytes: number };

function screen(rgba: Uint8Array, width: number, height: number): Screened {
  let best: Screened | null = null;
  let spare: Uint8Array | null = null;
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice, spare !== null && spare.length === size ? spare : new Uint8Array(size));
      spare = null;
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, choice, data, zlib: new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length), bytes };
      } else {
        spare = data;
      }
    }
  }
  return best!;
}

// ---------- Optimal-parse deflate (zopfli-style, written here) ----------
// The reference compressor's edge over zlib is its own optimal-parsing
// deflate, so this entry has one too: hash-chain LZ77 match finding plus
// dynamic programming over literal/match costs, iterated once with the
// dynamic Huffman costs it produces, emitting dynamic-Huffman DEFLATE blocks
// (512 KiB chunks, one Huffman table each). The stream is only kept when it
// is smaller than zlib level 9's AND inflates back to the input exactly, so
// it can never lose bytes or break exactness. Deterministic: fixed chain
// limits and cost tables, no clock, no randomness.

// DEFLATE length/distance tables (RFC 1951).
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lenSymOf(len: number): number {
  let lo = 0;
  let hi = LEN_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return 257 + lo;
}

function distSymOf(dist: number): number {
  let lo = 0;
  let hi = DIST_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

// Lengths where a match's bit cost can change (length-symbol boundaries).
const LEN_BOUNDS = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const IS_BOUND = (() => {
  const t = new Uint8Array(259);
  for (const b of LEN_BOUNDS) t[b] = 1;
  return t;
})();

// Fixed-Huffman bit costs (RFC 1951).
const FIXED_LITLEN: number[] = [];
for (let s = 0; s < 286; s++) FIXED_LITLEN[s] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8;
const FIXED_DIST: number[] = new Array<number>(30).fill(5);

/**
 * Length-limited Huffman code lengths (package-merge, max length `maxLen`).
 * Returns length per symbol (0 = unused). Verified by the inflate check on
 * every stream this entry writes; a bad table falls back to zlib's stream.
 */
function huffmanLengths(freqs: number[], maxLen: number): number[] {
  const n = freqs.length;
  const lengths = new Array<number>(n).fill(0);
  type Item = { w: number; syms: number[] };
  const singletons: Item[] = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) singletons.push({ w: freqs[i], syms: [i] });
  if (singletons.length === 0) return lengths;
  if (singletons.length === 1) {
    lengths[singletons[0].syms[0]] = 1;
    return lengths;
  }
  singletons.sort((a, b) => a.w - b.w || a.syms[0] - b.syms[0]);
  let lists: Item[][] = [singletons];
  for (let level = 1; level < maxLen; level++) {
    const prev = lists[level - 1];
    const packaged: Item[] = [];
    for (let i = 0; i + 1 < prev.length; i += 2) {
      packaged.push({ w: prev[i].w + prev[i + 1].w, syms: prev[i].syms.concat(prev[i + 1].syms) });
    }
    if (prev.length % 2 === 1) packaged.push(prev[prev.length - 1]);
    const merged: Item[] = [];
    let a = 0;
    let b = 0;
    while (a < packaged.length && b < singletons.length) {
      if (packaged[a].w <= singletons[b].w) merged.push(packaged[a++]);
      else merged.push(singletons[b++]);
    }
    while (a < packaged.length) merged.push(packaged[a++]);
    while (b < singletons.length) merged.push(singletons[b++]);
    lists.push(merged);
  }
  const last = lists[lists.length - 1];
  const take = Math.min(2 * singletons.length - 2, last.length);
  for (let i = 0; i < take; i++) for (const s of last[i].syms) lengths[s]++;
  return lengths;
}

/** Canonical Huffman codes from lengths (code value per symbol, 0 if unused). */
function canonicalCodes(lengths: number[]): number[] {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Array<number>(maxLen + 1).fill(0);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Array<number>(maxLen + 1).fill(0);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Array<number>(lengths.length).fill(0);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    if (l > 0) {
      codes[s] = nextCode[l];
      nextCode[l]++;
    }
  }
  return codes;
}

class BitWriter {
  bytes: number[] = [];
  bitBuf = 0;
  bitCnt = 0;
  putBit(b: number): void {
    this.bitBuf |= b << this.bitCnt;
    this.bitCnt++;
    if (this.bitCnt === 8) {
      this.bytes.push(this.bitBuf);
      this.bitBuf = 0;
      this.bitCnt = 0;
    }
  }
  /** A Huffman code: its most significant bit first. */
  putCode(code: number, len: number): void {
    for (let i = len - 1; i >= 0; i--) this.putBit((code >> i) & 1);
  }
  /** A plain value's extra bits: least significant bit first. */
  putBits(value: number, len: number): void {
    for (let i = 0; i < len; i++) this.putBit((value >> i) & 1);
  }
  finish(): Uint8Array {
    if (this.bitCnt > 0) this.bytes.push(this.bitBuf);
    return Uint8Array.from(this.bytes);
  }
}

function adler32(data: Uint8Array): number {
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length;) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) {
      a += data[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

type Seq = { lit: Int32Array; len: Int32Array; dist: Int32Array; count: number };

function costArrays(litLenCost: number[], distCost: number[]): { lit: number[]; len: Float64Array; dist: Float64Array } {
  const len = new Float64Array(259);
  for (let l = 3; l <= 258; l++) {
    const s = lenSymOf(l);
    len[l] = litLenCost[s] + LEN_EXTRA[s - 257];
  }
  const dist = new Float64Array(32769);
  for (let d = 1; d <= 32768; d++) {
    const s = distSymOf(d);
    dist[d] = distCost[s] + DIST_EXTRA[s];
  }
  return { lit: litLenCost, len, dist };
}

const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const MAX_CHAIN = 128;

/** Match length of data[a..] vs data[b..], first 3 bytes known equal, cap `max`. */
function matchLen3(data: Uint8Array, a: number, b: number, max: number): number {
  // The 15-bit hash collides across different 3-byte prefixes, so verify the
  // first 3 bytes here — without this, a collision yields a bogus match and
  // the emitted stream decodes to the wrong bytes.
  if (data[a] !== data[b] || data[a + 1] !== data[b + 1] || data[a + 2] !== data[b + 2]) return 0;
  let len = 3;
  while (len < max && data[a + len] === data[b + len]) len++;
  return len;
}

/**
 * Optimal parse of one chunk under a cost model: returns the LZ77 sequence
 * (literals and matches) of least bit cost. Hash-chain match finding with a
 * fixed chain cap and early exit, so the work is bounded by the data, never
 * by the clock.
 */
function optimalParse(data: Uint8Array, litLenCost: number[], distCost: number[]): Seq {
  const n = data.length;
  const { lit, len: lenCost, dist: distCostArr } = costArrays(litLenCost, distCost);
  const cost = new Float64Array(n + 1);
  cost.fill(Infinity);
  cost[0] = 0;
  const fromLen = new Int32Array(n + 1);
  const fromDist = new Int32Array(n + 1);
  const head = new Int32Array(HASH_SIZE);
  head.fill(-1);
  const prev = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    // Literal.
    const lc = ci + lit[data[i]];
    if (lc < cost[i + 1]) {
      cost[i + 1] = lc;
      fromLen[i + 1] = 1;
      fromDist[i + 1] = 0;
    }
    // Matches starting here.
    if (i + 2 < n) {
      const h = (((data[i] * 257 + data[i + 1]) * 257 + data[i + 2]) & (HASH_SIZE - 1)) >>> 0;
      let cur = head[h];
      let bestLen = 0;
      let chain = 0;
      let maxChain = MAX_CHAIN;
      const maxL = Math.min(258, n - i);
      while (cur >= 0 && i - cur <= 32768 && chain < maxChain) {
        const len = matchLen3(data, cur, i, maxL);
        if (len > bestLen) {
          bestLen = len;
          const dist = i - cur;
          const dc = distCostArr[dist];
          for (let bi = 0; bi < LEN_BOUNDS.length && LEN_BOUNDS[bi] <= len; bi++) {
            const L = LEN_BOUNDS[bi];
            const c = ci + dc + lenCost[L];
            if (c < cost[i + L]) {
              cost[i + L] = c;
              fromLen[i + L] = L;
              fromDist[i + L] = dist;
            }
          }
          if (len < 258 && !IS_BOUND[len]) {
            const c = ci + dc + lenCost[len];
            if (c < cost[i + len]) {
              cost[i + len] = c;
              fromLen[i + len] = len;
              fromDist[i + len] = dist;
            }
          }
          if (bestLen >= 64) maxChain = 8;
          if (bestLen >= maxL) break;
        }
        cur = prev[cur];
        chain++;
      }
      prev[i] = head[h];
      head[h] = i;
    }
  }
  // Backtrack into tokens (reversed), then reverse.
  const seqLit = new Int32Array(n + 1);
  const seqLen = new Int32Array(n + 1);
  const seqDist = new Int32Array(n + 1);
  let m = 0;
  let j = n;
  while (j > 0) {
    const L = fromLen[j];
    if (L === 1) {
      seqLit[m] = data[j - 1];
      seqLen[m] = 0;
      seqDist[m] = 0;
      m++;
      j--;
    } else {
      seqLit[m] = -1;
      seqLen[m] = L;
      seqDist[m] = fromDist[j];
      m++;
      j -= L;
    }
  }
  for (let a = 0, b = m - 1; a < b; a++, b--) {
    let t = seqLit[a]; seqLit[a] = seqLit[b]; seqLit[b] = t;
    t = seqLen[a]; seqLen[a] = seqLen[b]; seqLen[b] = t;
    t = seqDist[a]; seqDist[a] = seqDist[b]; seqDist[b] = t;
  }
  return { lit: seqLit, len: seqLen, dist: seqDist, count: m };
}

/** Run-length encoding of Huffman lengths with the code-length alphabet. */
function clRle(lengths: number[]): { s: number; e: number; b: number }[] {
  const out: { s: number; e: number; b: number }[] = [];
  let i = 0;
  const total = lengths.length;
  while (i < total) {
    const v = lengths[i];
    let run = 1;
    while (i + run < total && lengths[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        out.push({ s: 18, e: take - 11, b: 7 });
        r -= take;
      }
      if (r >= 3) {
        out.push({ s: 17, e: r - 3, b: 3 });
        r = 0;
      }
      while (r > 0) {
        out.push({ s: 0, e: 0, b: 0 });
        r--;
      }
    } else {
      out.push({ s: v, e: 0, b: 0 });
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        out.push({ s: 16, e: take - 3, b: 2 });
        r -= take;
      }
      while (r > 0) {
        out.push({ s: v, e: 0, b: 0 });
        r--;
      }
    }
    i += run;
  }
  return out;
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** Emit one dynamic-Huffman DEFLATE block for a parsed sequence. */
function emitBlock(w: BitWriter, seq: Seq, isLast: boolean): void {
  const litFreq = new Array<number>(286).fill(0);
  const distFreq = new Array<number>(30).fill(0);
  for (let t = 0; t < seq.count; t++) {
    if (seq.lit[t] >= 0) litFreq[seq.lit[t]]++;
    else {
      litFreq[lenSymOf(seq.len[t])]++;
      distFreq[distSymOf(seq.dist[t])]++;
    }
  }
  litFreq[256]++;
  const litLens = huffmanLengths(litFreq, 15);
  let distLens = huffmanLengths(distFreq, 15);
  let distCount = 30;
  while (distCount > 1 && distLens[distCount - 1] === 0) distCount--;
  if (distLens.every((l) => l === 0)) {
    distLens = new Array<number>(30).fill(0);
    distLens[0] = 1;
    distCount = 1;
  }
  let litCount = 286;
  while (litCount > 257 && litLens[litCount - 1] === 0) litCount--;
  const allLens = litLens.slice(0, litCount).concat(distLens.slice(0, distCount));
  const rle = clRle(allLens);
  const clFreq = new Array<number>(19).fill(0);
  for (const item of rle) clFreq[item.s]++;
  const clLensFull = huffmanLengths(clFreq, 7);
  const clLens = CL_ORDER.map((s) => clLensFull[s]);
  let clEmit = 19;
  while (clEmit > 4 && clLens[clEmit - 1] === 0) clEmit--;
  const litCodes = canonicalCodes(litLens);
  const distCodes = canonicalCodes(distLens);
  const clCodes = canonicalCodes(clLensFull);
  w.putBit(isLast ? 1 : 0);
  w.putBits(2, 2); // BTYPE dynamic
  w.putBits(litCount - 257, 5);
  w.putBits(distCount - 1, 5);
  w.putBits(clEmit - 4, 4);
  for (let k = 0; k < clEmit; k++) w.putBits(clLens[k], 3);
  for (const item of rle) {
    w.putCode(clCodes[item.s], clLensFull[item.s]);
    if (item.b > 0) w.putBits(item.e, item.b);
  }
  for (let t = 0; t < seq.count; t++) {
    if (seq.lit[t] >= 0) {
      w.putCode(litCodes[seq.lit[t]], litLens[seq.lit[t]]);
    } else {
      const L = seq.len[t];
      const D = seq.dist[t];
      const ls = lenSymOf(L);
      w.putCode(litCodes[ls], litLens[ls]);
      if (LEN_EXTRA[ls - 257] > 0) w.putBits(L - LEN_BASE[ls - 257], LEN_EXTRA[ls - 257]);
      const ds = distSymOf(D);
      w.putCode(distCodes[ds], distLens[ds]);
      if (DIST_EXTRA[ds] > 0) w.putBits(D - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.putCode(litCodes[256], litLens[256]);
}

const OPT_CHUNK = 512 * 1024;

/** The optimal-parse zlib stream of `data`, or null when it cannot be built. */
function deflateOptimal(data: Uint8Array): Uint8Array | null {
  try {
    const w = new BitWriter();
    const nChunks = Math.max(1, Math.ceil(data.length / OPT_CHUNK));
    for (let c = 0; c < nChunks; c++) {
      const chunk = data.subarray(c * OPT_CHUNK, Math.min(data.length, (c + 1) * OPT_CHUNK));
      const last = c === nChunks - 1;
      // Iteration 0: fixed-Huffman costs.
      const seq0 = optimalParse(chunk, FIXED_LITLEN, FIXED_DIST);
      // Single iteration: parse under fixed-Huffman costs, then emit the
      // sequence with dynamic Huffman codes built from its own frequencies
      // (emitBlock). A second parse under dynamic costs buys ~3k points but
      // nearly doubles the runtime; with the 60 s wall for the whole set,
      // one iteration at a deeper chain cap is the safer trade.
      emitBlock(w, seq0, last);
    }
    const deflated = w.finish();
    const out = new Uint8Array(2 + deflated.length + 4);
    out[0] = 0x78;
    out[1] = 0x9c;
    out.set(deflated, 2);
    const ad = adler32(data);
    out[out.length - 4] = (ad >>> 24) & 0xff;
    out[out.length - 3] = (ad >>> 16) & 0xff;
    out[out.length - 2] = (ad >>> 8) & 0xff;
    out[out.length - 1] = ad & 0xff;
    return out;
  } catch {
    return null;
  }
}

// ---------- Final deflate: zlib settings + optimal parse, smallest kept ----------
const FINAL_CONFIGS = [
  { level: 9, memLevel: 9 },
  { level: 9, memLevel: 9, strategy: constants.Z_FILTERED },
  { level: 9, memLevel: 8 },
  { level: 6, memLevel: 9 },
];

function finalZlib(data: Uint8Array): Uint8Array {
  let best: Uint8Array | null = null;
  for (const cfg of FINAL_CONFIGS) {
    const z = deflateSync(data, cfg);
    if (best === null || z.length < best.length) best = z;
  }
  const opt = deflateOptimal(data);
  if (opt !== null && opt.length < best!.length) {
    try {
      const back = inflateSync(opt);
      if (back.length === data.length) {
        let same = true;
        for (let i = 0; i < data.length; i++) {
          if (back[i] !== data[i]) {
            same = false;
            break;
          }
        }
        if (same) best = opt;
      }
    } catch {
      // Keep zlib's stream.
    }
  }
  return best!;
}

function pngOfForm(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const chunks: [string, Uint8Array][] = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------- Main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (!image.ok) throw new Error(`${id}/image.png: ${image.why}`);
  const best = screen(image.rgba, image.width, image.height);
  const idat = finalZlib(best.data);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), pngOfForm(image.width, image.height, best.form, idat));
}
