// Fast drop-in for makefun-diff 1.0.0: returns the identical patch string for every
// { old, new } input, computed with an interned-id Myers search on typed arrays.
//
// Lines are cut after every "\n"; a trailing bare line (no "\n") is its own line and
// differs from the same text with a newline. The edit script is the common prefix,
// then the common suffix of what is left, then Myers's greedy furthest-reaching
// search between them where a deletion wins an equal reach against an insertion.
// The patch groups each change run's deletions before its insertions and shows up
// to 3 kept lines around a run; runs at most 6 kept lines apart share a hunk.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

// Split a text into its line bodies (without the "\n") and intern each line to an
// integer id. The id encodes the body and whether the line carried its newline,
// so two lines share an id exactly when they are the same code units, newline
// included. Only the last line of a text can lack the newline.
function internLines(text, map, nextId) {
  const parts = text.split('\n');
  const count = parts.length - 1 + (parts[parts.length - 1] !== '' ? 1 : 0);
  const ids = new Int32Array(count);
  for (let i = 0; i < count; i++) {
    const body = parts[i];
    let id = map.get(body);
    if (id === undefined) {
      id = nextId.value++;
      map.set(body, id);
    }
    ids[i] = id * 2 + (i === parts.length - 1 ? 1 : 0);
  }
  if (count < parts.length) parts.length = count;
  return { parts, ids };
}

// Banded Myers distance only: the edit distance of a[a0..a0+n) into b[b0..b0+m)
// over paths whose diagonal k = x - y stays in [kLo, kHi]. Any in-band path's
// length is an upper bound on the true distance.
function bandedDistance(a, a0, n, b, b0, m, kLo, kHi) {
  const v = new Int32Array(kHi - kLo + 3).fill(-1);
  const base = 1 - kLo;
  let x = 0;
  while (x < n && x < m && a[a0 + x] === b[b0 + x]) x++;
  v[base] = x;
  if (x >= n && x >= m) return 0;
  const maxD = n + m;
  for (let d = 1; d <= maxD; d++) {
    let k = Math.max(-d, kLo);
    if (((k - d) & 1) !== 0) k++;
    const kEnd = Math.min(d, kHi);
    for (; k <= kEnd; k += 2) {
      const idx = base + k;
      const vDel = v[idx - 1];
      const vIns = v[idx + 1];
      const canDel = vDel >= 0 && vDel < n;
      const canIns = vIns >= 0 && vIns - k - 1 < m;
      if (!canDel && !canIns) {
        v[idx] = -1;
        continue;
      }
      x = (canDel ? vDel + 1 : -1) >= (canIns ? vIns : -1) ? vDel + 1 : vIns;
      let y = x - k;
      while (x < n && y < m && a[a0 + x] === b[b0 + y]) {
        x++;
        y++;
      }
      v[idx] = x;
      if (x >= n && y >= m) return d;
    }
  }
  return maxD;
}

// Myers's greedy search over a[a0..a0+n) into b[b0..b0+m), appending the edit
// runs to out as [kind, count, ...]. V holds, per diagonal k = x - y, the
// furthest x reached with d edits; on an equal reach the deletion predecessor
// wins. Only diagonals that can still reach the end within dub edits are
// visited (|k - (n-m)| <= dub - d, with dub an upper bound on the distance):
// every point of the true script satisfies that bound, as do both of its
// candidate predecessors, so the visited choices are the full search's. A
// trace of V's visited segment per d lets the backtrack replay those choices.
function editRuns(a, a0, n, b, b0, m, out) {
  if (n === 0) {
    if (m > 0) out.push(INSERT, m);
    return;
  }
  if (m === 0) {
    out.push(DELETE, n);
    return;
  }
  const k0 = n - m;
  const dub = n + m > 2000
    ? bandedDistance(a, a0, n, b, b0, m, Math.min(0, k0) - 320, Math.max(0, k0) + 320)
    : n + m;
  const aa = a.subarray(a0, a0 + n);
  const bb = b.subarray(b0, b0 + m);

  const maxD = n + m;
  const off = maxD + 1;
  const v = new Int32Array(2 * maxD + 3).fill(-1);
  // Trace segment for d is v[off+kLo(d) .. off+kHi(d)] copied at tBase[d].
  const tBase = new Int32Array(dub + 2);
  const kLoOf = (d) => Math.max(-d, k0 - (dub - d));
  const kHiOf = (d) => Math.min(d, k0 + (dub - d));
  let trace = new Int32Array(1 << 16);

  let x = 0;
  while (x < n && x < m && aa[x] === bb[x]) x++;
  v[off] = x;
  trace[0] = x;
  tBase[1] = 1;
  let foundD = -1;
  if (x >= n && x >= m) {
    foundD = 0;
  } else {
    outer: for (let d = 1; d <= dub; d++) {
      const kLo = kLoOf(d);
      const kHi = kHiOf(d);
      const segLen = kHi - kLo + 1;
      const need = tBase[d] + segLen;
      if (need > trace.length) {
        const grown = new Int32Array(Math.max(need, trace.length * 2));
        grown.set(trace);
        trace = grown;
      }
      tBase[d + 1] = need;
      let k = kLo;
      if (((k - d) & 1) !== 0) k++;
      for (let idx = off + k; k <= kHi; k += 2, idx += 2) {
        const vDel = v[idx - 1];
        const vIns = v[idx + 1];
        const canDel = vDel >= 0 && vDel < n;
        const canIns = vIns >= 0 && vIns - k - 1 < m;
        if (!canDel && !canIns) {
          v[idx] = -1;
          continue;
        }
        x = (canDel ? vDel + 1 : -1) >= (canIns ? vIns : -1) ? vDel + 1 : vIns;
        let y = x - k;
        while (x < n && y < m && aa[x] === bb[y]) {
          x++;
          y++;
        }
        v[idx] = x;
        if (x >= n && y >= m) {
          foundD = d;
          break outer;
        }
      }
      trace.set(v.subarray(off + kLo, off + kHi + 1), tBase[d]);
    }
  }
  if (foundD < 0) throw new Error('diff: search ended without reaching both ends');

  // Backtrack from (n, m), replaying the forward tie-break at each d. Segments
  // are collected in reverse: a snake (KEEP) then the single edit before it.
  const rev = [];
  let cx = n;
  let cy = m;
  for (let d = foundD; d >= 1; d--) {
    const k = cx - cy;
    const base = tBase[d - 1];
    const lo = kLoOf(d - 1);
    const hi = kHiOf(d - 1);
    const vDel = k - 1 >= lo && k - 1 <= hi ? trace[base + (k - 1 - lo)] : -1;
    const vIns = k + 1 >= lo && k + 1 <= hi ? trace[base + (k + 1 - lo)] : -1;
    const canDel = vDel >= 0 && vDel < n;
    const canIns = vIns >= 0 && vIns - k - 1 < m;
    const xDel = canDel ? vDel + 1 : -1;
    const xIns = canIns ? vIns : -1;
    if (xDel >= xIns) {
      const snake = cx - xDel;
      if (snake > 0) rev.push(KEEP, snake);
      rev.push(DELETE, 1);
      cx = vDel;
      cy = vDel - (k - 1);
    } else {
      const snake = cx - xIns;
      if (snake > 0) rev.push(KEEP, snake);
      rev.push(INSERT, 1);
      cx = vIns;
      cy = vIns - (k + 1);
    }
  }
  if (cx > 0) rev.push(KEEP, cx);
  for (let i = rev.length - 2; i >= 0; i -= 2) {
    const kind = rev[i];
    const count = rev[i + 1];
    if (out.length >= 2 && out[out.length - 2] === kind) out[out.length - 1] += count;
    else out.push(kind, count);
  }
}

/** makefun-diff 1.0.0's patch of input.old into input.new, as one string. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const map = new Map();
  const nextId = { value: 0 };
  const oldT = internLines(input.old, map, nextId);
  const newT = internLines(input.new, map, nextId);
  const a = oldT.ids;
  const b = newT.ids;
  const n = a.length;
  const m = b.length;

  let prefix = 0;
  const pMax = n < m ? n : m;
  while (prefix < pMax && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push(KEEP, prefix);
  editRuns(a, prefix, n - prefix - suffix, b, prefix, m - prefix - suffix, runs);
  if (suffix > 0) {
    if (runs.length >= 2 && runs[runs.length - 2] === KEEP) runs[runs.length - 1] += suffix;
    else runs.push(KEEP, suffix);
  }

  // Change runs: stretches of deletions/insertions between kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (let i = 0; i < runs.length; i += 2) {
    const kind = runs[i];
    const count = runs[i + 1];
    if (kind === KEEP) {
      o += count;
      p += count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (kind === DELETE) {
      c.dels += count;
      o += count;
      deleted += count;
    } else {
      c.ins += count;
      p += count;
      inserted += count;
    }
  }

  // Hunks: change runs at most 6 kept lines apart share one.
  let hunks = 0;
  for (let i = 0; i < changes.length; i++) {
    if (i === 0 || changes[i].o - (changes[i - 1].o + changes[i - 1].dels) > 6) hunks++;
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks} deleted=${deleted} inserted=${inserted}\n`];
  const aParts = oldT.parts;
  const bParts = newT.parts;
  const aBare = n > 0 && !input.old.endsWith('\n');
  const bBare = m > 0 && !input.new.endsWith('\n');
  const writeOld = (op, i) => {
    out.push(op, aParts[i], i === n - 1 && aBare ? '\n%\n' : '\n');
  };
  const writeNew = (op, i) => {
    out.push(op, bParts[i], i === m - 1 && bBare ? '\n%\n' : '\n');
  };

  let ci = 0;
  while (ci < changes.length) {
    let cj = ci;
    while (cj + 1 < changes.length && changes[cj + 1].o - (changes[cj].o + changes[cj].dels) <= 6) cj++;
    const first = changes[ci];
    const last = changes[cj];
    const oldStart = first.o > 3 ? first.o - 3 : 0;
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let t = ci; t <= cj; t++) {
      const c = changes[t];
      for (; at < c.o; at++) writeOld('=', at);
      for (let i = 0; i < c.dels; i++) writeOld('-', c.o + i);
      for (let i = 0; i < c.ins; i++) writeNew('+', c.p + i);
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) writeOld('=', at);
    ci = cj + 1;
  }
  return out.join('');
}
