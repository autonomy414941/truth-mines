// Exact finite necessary test, not a topological existence check.
import assert from 'node:assert/strict';
const edge = (a,b) => a < b ? [a,b] : [b,a];
const key = (a,b) => edge(a,b).join(',');
const sorted = xs => [...xs].sort((a,b)=>a-b).join(',');
const templates = new Map();
for (const length of [5,6]) {
  function generate(pairs,next,faces) {
    const last = pairs.at(-1);
    if (pairs.length < length) {
      for (let a=0;a<=next;++a) for (let b=a+1;b<=next;++b) {
        const face = sorted(new Set([...last,a,b]));
        if (face.split(',').length!==3 || faces.has(face)) continue;
        faces.add(face);
        generate([...pairs,[a,b]],Math.max(next,b+1),faces);
        faces.delete(face);
      }
      return;
    }
    const closing = sorted(new Set([...last,...pairs[0]]));
    if (closing.split(',').length!==3 || faces.has(closing)) return;
    const order = [...pairs[0]], all = new Map(), motion = new Set();
    const movers = [], moves = [];
    for (let i=0;i<length;++i) {
      const p=pairs[i],q=pairs[(i+1)%length];
      const x=p.find(a=>!q.includes(a)),y=q.find(a=>!p.includes(a));
      const j=order.indexOf(x), id=key(x,y);
      order[j]=y; movers.push(j); moves.push(edge(x,y)); all.set(id,edge(x,y));
      if (motion.has(id)) motion.delete(id); else motion.add(id);
    }
    if (!motion.size || (order[0]!==0)!==Boolean(length%2)) return;
    if (moves[0].some(x=>moves.at(-1).includes(x))) return;
    for (let mask=1;mask<(1<<length);mask+=2) {
      let count=0,parity=0;
      const present=new Map(all), centers=[];
      for (let j=0;j<length;++j) {
        if ((mask>>j)&1) { const [a,b]=pairs[j]; present.set(key(a,b),edge(a,b)); parity^=1; }
        centers.push(movers[j]^parity); count+=centers.at(-1);
      }
      if (centers[0]!==centers.at(-1) || parity!==length%2 || count>3 || length-count>3) continue;
      const edges=[...present.values()].sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
      if (Array.from({length:next},(_,x)=>edges.filter(e=>e.includes(x)).length).some(d=>d>4)) continue;
      const atLeaf=centers.filter(x=>x===centers[0]).length;
      const id=JSON.stringify([length,pairs[1],pairs.at(-1),edges,atLeaf]);
      templates.set(id,{pairs,edges,atLeaf});
    }
  }
  generate([[0,1]],2,new Set());
}
function embed(word, prior, length, gap, count) {
  const from=word.pairs[1].find(x=>x>1), to=word.pairs.at(-1).find(x=>x>1);
  const followingCenter=gap===0?0:1;
  if (word.pairs[1].includes(followingCenter) || word.pairs.at(-1).includes(1-followingCenter)) return [];
  const map=new Map([[0,0],[1,1],[from,2+gap],[to,2+(gap+length-1)%length]]);
  const used=new Set(map.values());
  const remaining=[...new Set(word.pairs.flat())].filter(x=>!map.has(x));
  const output=[];
  function visit(j) {
    if (j===remaining.length) {
      const union=new Map(prior);
      for (const [x,y] of word.edges) {
        const a=map.get(x),b=map.get(y);
        union.set(key(a,b),edge(a,b));
      }
      const degrees=new Map();
      for (const [a,b] of union.values()) for (const x of [a,b]) {
        const n=(degrees.get(x)??0)+1;
        if (n>4) return;
        degrees.set(x,n);
      }
      output.push({union,map:new Map(map)});
      return;
    }
    const max=Math.max(count-1,...map.values());
    for (let a=0;a<=max+1;++a) if (!used.has(a)) {
      map.set(remaining[j],a);used.add(a);visit(j+1);used.delete(a);map.delete(remaining[j]);
    }
  }
  visit(0);
  return output;
}
const totals=[];
for (const length of [4,6]) {
  const prior=new Map([['0,1',[0,1]]]);
  for (let i=0;i<length;++i) {
    const a=i<length/2?0:1;
    prior.set(key(a,2+i),[a,2+i]);
  }
  let singles=0,pairs=0;
  const kinds={};
  for (const a of templates.values()) {
    const first=embed(a,prior,length,0,2+length);
    singles+=first.length;
    for (const firstPlacement of first) for (const b of templates.values()) {
      // Two six-event contaminated edges cannot meet at the anchor.
      if (a.pairs.length===6 && b.pairs.length===6) continue;
      const count=Math.max(1+Math.max(...firstPlacement.map.values()),2+length);
      const second=embed(b,firstPlacement.union,length,length/2,count);
      if (!second.length) continue;
      pairs+=second.length;
      const id=[a.pairs.length,b.pairs.length].join(',');
      kinds[id]=(kinds[id]??0)+second.length;
    }
  }
  totals.push({length,singles,pairs,kinds});
}
assert.equal(templates.size,88);
assert.deepEqual(totals,[
  {length:4,singles:145,pairs:1363,kinds:{'5,5':107,'5,6':628,'6,5':628}},
  {length:6,singles:60,pairs:0,kinds:{}},
]);
console.log(JSON.stringify({templates:templates.size,totals}));
