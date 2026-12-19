// Necessary word-level constraints only: no global sphere existence is claimed.
import assert from 'node:assert/strict';
const maxDegree = 4;
const asymmetric = process.argv.includes('--asymmetric-reverse');
const reverseGirth = asymmetric ? 3 : 4;
const match = new Map();
const witnesses = new Map();
let opposedSix = 0;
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
      movers.push(j); chronologicalMotion.push([x,y]);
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
      if (asymmetric) {
        if (anchored || !mask) continue;
        const anchorIncidence = [0,0], moveCounts = [0,0];
        let compatible = true;
        for (let j=0;j<length;++j) {
          ++moveCounts[centers[j]];
          if ((mask>>j)&1) {
            const i=(j+length-1)%length;
            if (centers[i]!==centers[j] || chronologicalMotion[i].some(x=>chronologicalMotion[j].includes(x))) {
              compatible=false; break;
            }
            ++anchorIncidence[1-centers[j]];
          } else if (edges.some(e=>key(...e)===key(...pairs[j]))) {
            compatible=false; break;
          }
        }
        if (!compatible) continue;
        if (length===6 && anchorIncidence.every(c=>c===1)) {
          ++opposedSix;
          for (let j=0;j<length;++j) if ((mask>>j)&1) {
            assert(!chronologicalMotion.some(e=>key(...e)===key(...pairs[j])));
          }
        }
        if (length===5) {
          const heavy=moveCounts.indexOf(3),light=1-heavy;
          assert.equal(anchorIncidence[light],anchorIncidence[heavy]+1);
          if (anchorIncidence.reduce((a,b)=>a+b,0)===1) {
            const q=pairs[Math.log2(mask)];
            assert(!chronologicalMotion.some(e=>key(...e)===key(...q)));
            const common=Array.from({length:nextLabel},(_,x)=>x).filter(x=>
              chronologicalMotion.some(e=>key(...e)===key(x,q[0])) &&
              chronologicalMotion.some(e=>key(...e)===key(x,q[1])));
            assert.equal(common.length,1);
            const i=Math.log2(mask);
            const at=j=>pairs[(i+j)%length];
            const u=q.find(x=>at(1).includes(x)), v=q.find(x=>x!==u);
            const b=at(1).find(x=>x!==u), a=at(4).find(x=>x!==v);
            const [r]=common;
            assert.equal(key(...at(4)),key(v,a));
            assert.equal(key(...at(2)),key(b,r));
            assert.equal(key(...at(3)),key(r,a));
            for (const j of [1,2,3,4]) {
              const first=(i+j)%length;
              assert.equal(centers[first]===centers[i],j%2===0);
            }
          }
        }
      } else if (length===6 && motion.size===4) {
        const motionKeys=chronologicalMotion.map(e=>key(...e));
        const repeated=motionKeys.find((v,i)=>motionKeys.indexOf(v)!==i);
        assert(repeated);
        assert.equal(new Set(motionKeys.flatMap((v,i)=>v===repeated?[centers[i]]:[])).size,2);
      }
      const shape = [length, motion.size, nextLabel, Number(anchored)].join(',');
      match.set(shape, (match.get(shape) ?? 0) + 1);
      if (!witnesses.has(shape)) witnesses.set(shape, {pairs, mask, edges});
    }
  }
  enumerate([[0, 1]], 2, new Set());
}
if (asymmetric) {
  assert.deepEqual(Object.fromEntries(match), {'5,5,5,0':20, '6,4,6,0':24, '6,6,6,0':30});
  assert.equal(opposedSix,36);
}
else assert.deepEqual(Object.fromEntries(match), {'4,4,5,1': 4, '6,6,7,1': 6, '6,4,6,0': 42});
console.log(JSON.stringify({match: Object.fromEntries(match), witnesses: Object.fromEntries(witnesses)}));
