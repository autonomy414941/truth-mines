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

// Shared z column may have singleton rows, but every such row must be
// one of 3 auxiliary source rows. The exclusive w column has no singleton.
const mixed = {};
for (const C of [2,3]) for (let mask = 1; mask < 1 << (4*C); ++mask) {
  const v = Array.from({length:4*C},(_,i)=>[Math.floor(i/C),i%C])
    .filter((_,i)=>mask & (1<<i));
  if (v.length > 6) continue;
  const e = [];
  for (let a=0;a<v.length;++a) for (let b=a+1;b<v.length;++b)
    if (v[a][0]!==v[b][0] && v[a][1]!==v[b][1]) e.push([a,b]);
  if (e.length!==3 || new Set(e.flat()).size!==v.length) continue;
  const d=[0,1].map(j=>{
    const deg={};
    for (const [a,b] of e) for (const i of [v[a][j],v[b][j]])
      deg[i]=(deg[i]??0)+1;
    return Object.values(deg).sort();
  });
  if (d[0].length<3 ||
      d[1].length!==C || d[1][0]<2) continue;
  const k=d.map(a=>a.join("")).join("-");
  const expectedVertices={"222-33":4,"1113-33":4,"222-222":3};
  assert.equal(v.length,expectedVertices[k]);
  mixed[k]=(mixed[k]??0)+1;
}
assert.deepEqual(mixed,{"222-33":24,"1113-33":8,"222-222":24});
console.log(JSON.stringify({mixed}));

// Five ordinary edges: each projected graph needs at most five vertices.
const fiveOrdinary = {};
function gridFive(v, first) {
  const e=[];
  for (let a=0;a<v.length;++a) for (let b=a+1;b<v.length;++b)
    if (v[a][0]!==v[b][0] && v[a][1]!==v[b][1]) e.push([a,b]);
  if (e.length===5 && new Set(e.flat()).size===v.length) {
    const deg=[0,1].map(j=>{
      const sides={}, degrees={};
      for (const [a,b] of e) {
        const x=v[a][j], y=v[b][j], side=[x,y].sort().join(",");
        sides[side]=(sides[side]??0)+1;
        for (const p of [x,y]) degrees[p]=(degrees[p]??0)+1;
      }
      return {sides:Object.values(sides).sort().join(""),
        min:Math.min(...Object.values(degrees))};
    });
    if (deg.every(d=>d.min>=2)) {
      const key=deg.map(d=>d.sides).join("-");
      fiveOrdinary[key]=(fiveOrdinary[key]??0)+1;
      for (const other of ["11111","113"]) {
        if (key !== ("122-"+other) && key !== (other+"-122")) continue;
        const z=key.startsWith("122-")?0:1, w=1-z, rows={}, cols={};
        for (const x of v) {
          (rows[x[z]]??=[]).push(x[w]);
          cols[x[w]]=(cols[x[w]]??0)+1;
        }
        const rr=Object.values(rows).sort((a,b)=>b.length-a.length);
        assert.equal(rr.length,3);
        assert.equal(rr[1].length,1);
        assert.equal(rr[2].length,1);
        if (other==="11111") {
          assert.equal(v.length,4);
          assert.ok(Object.values(cols).every(n=>n===1));
        } else {
          assert.equal(v.length,5);
          assert.equal(rr[0].length,3);
          assert.notEqual(rr[1][0],rr[2][0]);
          assert.ok(rr[0].includes(rr[1][0])&&rr[0].includes(rr[2][0]));
        }
      }
      if (key === "5-11111" || key === "11111-5") {
        const theta=key==="5-11111"?1:0, parallel=1-theta;
        const g={}, cells={};
        for (const [a,b] of e) for (const i of [a,b])
          g[v[i][theta]]=(g[v[i][theta]]??0)+1;
        for (const x of v) (cells[x[theta]]??=[]).push(x[parallel]);
        const P=Object.keys(cells).find(k=>cells[k].length===2);
        assert.equal(g[P],3);
        assert.equal(Object.keys(cells).length,4);
        assert.ok(Object.keys(cells).every(k=>k===P||cells[k].length===1));
        const Q=Object.keys(cells).find(k=>k!==P && g[k]===3);
        assert.ok(Q!==undefined);
        const mids=Object.keys(cells).filter(k=>k!==P&&k!==Q);
        assert.ok(mids.every(k=>g[k]===2 && cells[k][0]!==cells[Q][0]));
      }
    }
  }
  if (v.length<6) for(let i=first;i<25;++i)
    gridFive([...v,[Math.floor(i/5),i%5]],i+1);
}
gridFive([],0);
assert.deepEqual(fiveOrdinary,{"5-11111":1200,"122-113":1800,
  "113-122":1800,"11111-5":1200,"122-11111":1800,"11111-122":1800});
console.log(JSON.stringify({fiveOrdinary}));
