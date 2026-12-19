import assert from 'node:assert/strict';
const k=t=>t.slice().sort((a,b)=>a-b).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),n-1).map(t=>[x,...t]));
const U=[0,1,2,3,4,5], Q=C(U,4), outer=new Set([0,1].flatMap(a=>[2,3].flatMap(b=>[4,5].map(c=>k([a,b,c])))));
let count=0;
for(const T of C(Q,5)){
  const F=new Map();
  for(const [i,t] of T.entries())for(const f of C(t,3))
    (F.get(k(f))??F.set(k(f),[]).get(k(f))).push(i);
  if([...F].some(([f,a])=>a.length!==(outer.has(f)?1:2))||[...outer].some(f=>!F.has(f)))continue;
  const G=T.map(()=>[]);
  for(const ids of F.values())if(ids.length===2){const [i,j]=ids;G[i].push(j);G[j].push(i);}
  assert.deepEqual(G.map(x=>x.length).sort(),[2,2,2,2,4]);
  const c=G.findIndex(x=>x.length===4);
  assert(G.every((x,i)=>i===c||x.includes(c)));
  count++;
}
assert.equal(count,6);
const perm = a=>a.length===0?[[]]:a.flatMap((x,i)=>perm(a.filter((_,j)=>j!==i)).map(t=>[x,...t]));
const capPairings=perm([0,1,2,3]).filter(p=>Math.floor(p[0]/2)!==Math.floor(p[1]/2)&&Math.floor(p[2]/2)!==Math.floor(p[3]/2));
assert.equal(capPairings.length,16);
console.log({fiveTetOctahedralFillings:count, capPairings:capPairings.length});
