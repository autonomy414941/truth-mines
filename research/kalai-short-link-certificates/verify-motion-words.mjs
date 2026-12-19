// Finite check only; geometric conditions and exhaustion proof in edge-motion.md.
import assert from 'node:assert/strict';
const key = xs => [...xs].sort((a, b) => a - b).join(',');
function union(a, b) { return key(new Set([...a, ...b])); }
const enumLengths = new Map();
for (let length = 3; length <= 6; ++length) {
  const summary = new Map();
  const witness = new Map();
  const simple = new Map();
  function extend(pairs, nextLabel, faces) {
    const last = pairs.at(-1);
    const initial = pairs[0];
    if (pairs.length < length) {
      for (let x = 0; x <= nextLabel; ++x) for (let y = x + 1; y <= nextLabel; ++y) {
        const candidate = [x, y];
        const face = union(last, candidate);
        if (face.split(',').length !== 3 || faces.has(face)) continue;
        faces.add(face);
        extend([...pairs, candidate], Math.max(nextLabel, y + 1), faces);
        faces.delete(face);
      }
      return;
    }
    const closingFace = union(last, initial);
    if (closingFace.split(',').length !== 3 || faces.has(closingFace)) return;
    let sign = 1;
    const motion = new Set();
    for (let i = 0; i < length; ++i) {
      const a = pairs[i];
      const b = pairs[(i + 1) % length];
      const pivot = a.find(x => b.includes(x));
      sign *= a.indexOf(pivot) === b.indexOf(pivot) ? -1 : 1;
      const edge = key([...a.filter(x => x !== pivot), ...b.filter(x => x !== pivot)]);
      if (motion.has(edge)) motion.delete(edge); else motion.add(edge);
    }
    if (sign !== 1 || motion.size === 0) return;
    const anchored = initial.some(x => pairs.every(e => e.includes(x)));
    const repeats = new Set(pairs.map(key)).size !== length;
    const shape = [nextLabel, Number(anchored), motion.size, Number(repeats)].join(',');
    summary.set(shape, (summary.get(shape) ?? 0) + 1);
    if (!witness.has(shape)) witness.set(shape, pairs.map(key));
    const incidence = new Map();
    for (const edge of motion) {
      const [x, y] = edge.split(',').map(Number);
      if (!incidence.has(x)) incidence.set(x, []);
      if (!incidence.has(y)) incidence.set(y, []);
      incidence.get(x).push(y);
      incidence.get(y).push(x);
    }
    const visited = new Set();
    function visit(x) {
      if (visited.has(x)) return;
      visited.add(x);
      for (const y of incidence.get(x)) visit(y);
    }
    visit(incidence.keys().next().value);
    if (visited.size === incidence.size && [...incidence.values()].every(row => row.length === 2)) {
      simple.set(shape, (simple.get(shape) ?? 0) + 1);
    }
  }
  extend([[0, 1]], 2, new Set());
  enumLengths.set(length, Object.fromEntries(summary));
  if (length === 6) assert.deepEqual(Object.fromEntries(simple), {'6,0,4,0': 18, '7,1,6,0': 2});
  console.log(JSON.stringify({length, simple: Object.fromEntries(simple)}));
  console.log(JSON.stringify({length, summary: Object.fromEntries(summary), witness: Object.fromEntries(witness)}));
}
assert.deepEqual(enumLengths.get(3), {});
assert.deepEqual(enumLengths.get(4), {'5,1,4,0': 2});
assert.deepEqual(enumLengths.get(5), {'5,0,5,0': 12});
assert.deepEqual(enumLengths.get(6), {'6,1,6,1': 6, '6,0,6,1': 6, '7,1,6,0': 2, '6,0,4,0': 18, '6,0,6,0': 14});
