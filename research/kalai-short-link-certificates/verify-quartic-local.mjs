// Necessary word-level constraints only: no global sphere existence is claimed.
import assert from 'node:assert/strict';
const maxDegree = 4;
const reverseGirth = 4;
const match = new Map();
const witnesses = new Map();
const key = (a, b) => a < b ? a + ',' + b : b + ',' + a;
const sorted = xs => [...xs].sort((a, b) => a - b).join(',');
function distance(edges, x, y) {
  const queue = [[x, 0]];
  const seen = new Set([x]);
  for (const [z, n] of queue) {
    if (z === y) return n;
    for (const [a, b] of edges) {
      const w = a === z ? b : b === z ? a : -1;
      if (w >= 0 && !seen.has(w)) {
        seen.add(w);
        queue.push([w, n + 1]);
      }
    }
  }
  return Infinity;
}
function addEdge(edges, x, y) {
  if (edges.some(e => key(...e) === key(x, y))) return true;
  if (distance(edges, x, y) < reverseGirth - 1) return false;
  edges.push([x, y]);
  return true;
}
for (const length of [4, 5, 6]) {
  function enumerate(pairs, nextLabel, faces) {
    const last = pairs.at(-1);
    if (pairs.length < length) {
      for (let a = 0; a <= nextLabel; ++a) for (let b = a + 1; b <= nextLabel; ++b) {
        const face = sorted(new Set([...last, a, b]));
        if (face.split(',').length !== 3 || faces.has(face)) continue;
        faces.add(face);
        enumerate([...pairs, [a, b]], Math.max(nextLabel, b + 1), faces);
        faces.delete(face);
      }
      return;
    }
    const face = sorted(new Set([...last, ...pairs[0]]));
    if (face.split(',').length !== 3 || faces.has(face)) return;
    const order = [...pairs[0]];
    const used = [];
    const motion = new Set();
    const movers = [], chronologicalMotion = [];
    for (let i = 0; i < length; ++i) {
      const p = pairs[i], q = pairs[(i + 1) % length];
      const x = p.find(a => !q.includes(a)), y = q.find(a => !p.includes(a));
      const j = order.indexOf(x);
      order[j] = y;
      movers.push(j); chronologicalMotion.push(key(x,y));
      const id = key(x, y);
      if (motion.has(id)) motion.delete(id); else motion.add(id);
      if (!addEdge(used, x, y)) return;
    }
    if (!motion.size || (order[0] !== 0) !== Boolean(length % 2)) return;
    for (let mask = 0; mask < (1 << length); ++mask) {
      const edges = [...used], centers = [];
      let firstCount = 0, parity = 0, okay = true;
      for (let j = 0; j < length; ++j) {
        if ((mask >> j) & 1) {
          if (!addEdge(edges, ...pairs[j])) { okay = false; break; }
          parity ^= 1;
        }
        firstCount += movers[j] ^ parity; centers.push(movers[j] ^ parity);
      }
      if (!okay || parity !== length % 2) continue;
      if (firstCount > maxDegree - 1 || length - firstCount > maxDegree - 1) continue;
      if (Array.from({length: nextLabel}, (_, x) => edges.filter(e => e.includes(x)).length)
          .some(degree => degree > maxDegree)) continue;
      const anchored = pairs[0].some(x => pairs.every(e => e.includes(x)));
      if (length===6 && motion.size===4) {
        const repeated=chronologicalMotion.find((v,i)=>chronologicalMotion.indexOf(v)!==i);
        assert(repeated);
        assert.equal(new Set(chronologicalMotion.flatMap((v,i)=>v===repeated?[centers[i]]:[])).size,2);
      }
      const shape = [length, motion.size, nextLabel, Number(anchored)].join(',');
      match.set(shape, (match.get(shape) ?? 0) + 1);
      if (!witnesses.has(shape)) witnesses.set(shape, {pairs, mask, edges});
    }
  }
  enumerate([[0, 1]], 2, new Set());
}
assert.deepEqual(Object.fromEntries(match), {'4,4,5,1': 4, '6,6,7,1': 6, '6,4,6,0': 42});
console.log(JSON.stringify({match: Object.fromEntries(match), witnesses: Object.fromEntries(witnesses)}));
