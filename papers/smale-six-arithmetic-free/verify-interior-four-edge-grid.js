"use strict";
const assert = require("node:assert/strict");
// Vertices of the strongest-edge graph are occupied cells; an edge is
// present exactly when both coordinates change. Empty rows/columns allowed.
const counts = {};
const triangleSigns = {};
for (let mask = 1; mask < 1 << 16; ++mask) {
  const v = Array.from({length: 16}, (_, i) => [i >> 2, i & 3])
    .filter((_, i) => mask & (1 << i));
  if (v.length > 6) continue;
  const e = [];
  for (let a = 0; a < v.length; ++a)
    for (let b = a + 1; b < v.length; ++b)
      if (v[a][0] !== v[b][0] && v[a][1] !== v[b][1]) e.push([a,b]);
  if (e.length !== 4 || new Set(e.flat()).size !== v.length) continue;
  const sides = [0, 1].map(j => {
    const mult = {}, deg = {};
    for (const [a,b] of e) {
      const x = v[a][j], y = v[b][j];
      const key = [x,y].sort().join(",");
      mult[key] = (mult[key] ?? 0) + 1;
      for (const i of [x,y]) deg[i] = (deg[i] ?? 0) + 1;
    }
    return { pattern: Object.values(mult).sort().join(""),
      min: Math.min(...Object.values(deg)) };
  });
  if (sides.some(s => s.min < 2)) continue;
  const p = sides.map(s => s.pattern).join("-");
  counts[p] = (counts[p] ?? 0) + 1;
  if (p === "112-112") {
    const cycles = [0,1].map(j => [...new Set(v.map(w => w[j]))].sort());
    assert.ok(cycles.every(c => c.length === 3));
    const s = (a,b,j) => (cycles[j].indexOf(v[b][j]) -
      cycles[j].indexOf(v[a][j]) + 3) % 3;
    const k = e.filter(([a,b]) => s(a,b,0) === s(a,b,1)).length;
    assert.ok(k === 1 || k === 3);
    triangleSigns[k] = (triangleSigns[k] ?? 0) + 1;
  }
}
assert.deepEqual(counts, {"4-112":144,"4-1111":36,"22-22":144,
  "112-112":576,"112-4":144,"1111-4":36});
assert.deepEqual(triangleSigns, {"1":288,"3":288});
console.log(JSON.stringify({counts, triangleSigns}));
