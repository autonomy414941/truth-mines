import fs from 'node:fs';
import assert from 'node:assert/strict';

const source=process.argv[2],raw=fs.readFileSync(source,'utf8');
const T=source.endsWith('.json')?JSON.parse(raw):raw.trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const key=a=>[...a].sort((a,b)=>a-b).join(',');
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(b=>[x,...b]));
const R=new Map(),E=new Map(),V=new Map();
const add=(m,k,v)=>(m.get(k)??m.set(k,[]).get(k)).push(v);
assert(T.length>0);
assert.equal(new Set(T.map(key)).size,T.length);
for(const [i,t]of T.entries()){
  assert(t.length===4&&new Set(t).size===4&&t.every(v=>Number.isSafeInteger(v)));
  for(const f of sets(t,3))add(R,key(f),i);
  for(const [u,v] of sets(t,2))add(E,key([u,v]),t.filter(x=>x!==u&&x!==v));
  for(const v of t)add(V,v,t.filter(x=>x!==v));
}
function component(adj,x){
  const q=[x],seen=new Set(q);
  for(const a of q)for(const b of adj.get(a)??[])if(!seen.has(b)){seen.add(b);q.push(b);}
  return seen.size;
}
const dual=new Map();
for(const on of R.values()){
  assert.equal(on.length,2);
  const [a,b]=on;add(dual,a,b);add(dual,b,a);
}
assert.equal(component(dual,0),T.length,'dual connectedness');
// One circular link at each old edge. In turn this verifies all vertex links
// are closed 2-manifolds, once triangle degrees are verified above.
for(const L of E.values()){
  const a=new Map();
  for(const [u,v]of L){add(a,u,v);add(a,v,u);}
  assert([...a.values()].every(row=>row.length===2));
  assert.equal(component(a,a.keys().next().value),a.size);
}
for(const L of V.values()){
  const lv=new Set(L.flat()),le=new Set(),a=new Map();
  for(const t of L)for(const [u,v] of sets(t,2)){le.add(key([u,v]));add(a,u,v);add(a,v,u);}
  assert.equal(component(a,lv.values().next().value),lv.size);
  assert.equal(lv.size-le.size+L.length,2,'vertex-link Euler characteristic');
}
// Sparse columns of the F_2 boundary of each triangle, exact BigInt elimination.
const pos=new Map([...E.keys()].map((e,i)=>[e,i])), basis=new Map();
const start=new Map([...R.keys()].map((f,i)=>[f,i]));
for(const f of start.keys()){
  const g=f.split(',').map(Number);
  let b=0n;
  for(const e of sets(g,2))b^=1n<<BigInt(pos.get(key(e)));
  for(;;){
    if(b===0n)break;
    const m=b&(-b);
    if(basis.has(m))b^=basis.get(m);
    else{basis.set(m,b);break;}
  }
}
const d2=basis.size,d3=T.length-1,betti2=R.size-d2-d3;
assert.equal(betti2,0,'second homology');
console.log(JSON.stringify({vertices:V.size,edges:E.size,ridges:R.size,facets:T.length,verifiedSphericalVertexLinks:true,d2,d3,betti2}));
