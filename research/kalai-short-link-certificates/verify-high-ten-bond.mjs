import fs from 'node:fs';
import assert from 'node:assert/strict';
const T=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const key=a=>[...a].sort((a,b)=>a-b).join(',');
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(b=>[x,...b]));
const V=[...new Set(T.flat())],F=new Map(),T0=new Set(T.map(key));
for(const [i,t]of T.entries())for(const f of sets(t,3)){
  const k=key(f);(F.get(k)??F.set(k,[]).get(k)).push(i);
}
assert([...F.values()].every(c=>c.length===2));
const C=["0,1,2","0,1,3","0,1,4","0,1,5","0,2,3","0,4,5","1,2,5","1,3,4","2,3,5","3,4,5"];
assert(C.every(f=>F.has(f)));
const cut=new Set(C),G=T.map(()=>[]);
for(const [f,[u,v]]of F)if(!cut.has(f)){G[u].push(v);G[v].push(u);}
const a=[0],A=new Set(a);
for(const u of a)for(const v of G[u])if(!A.has(v)){A.add(v);a.push(v);}
const b=[T.findIndex((_,i)=>!A.has(i))],B=new Set(b);
for(const u of b)for(const v of G[u])if(!B.has(v)){B.add(v);b.push(v);}
assert.equal(A.size+B.size,T.length);
assert(C.every(f=>F.get(f).filter(i=>A.has(i)).length===1));
const missing=sets(V,4).filter(a=>!T0.has(key(a))&&sets(a,3).every(f=>F.has(key(f))));
const d=T.filter(t=>t.includes(0)&&t.includes(1)).length;
const shortening=T.flatMap((t,i)=>sets(t,3).filter(f=>cut.has(key(f))).length>=3?[i]:[]);
console.log(JSON.stringify({facets:T.length,prime:missing.length===0,cut:C,sides:[a.length,b.length],centralDegree:d,shortening,missing}));
