import assert from 'node:assert/strict';
import {normal as T,ports} from './verify-octahedral-edge-fans.mjs';
const K=t=>[...t].sort((a,b)=>a-b).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((v,i)=>C(a.slice(i+1),n-1).map(t=>[v,...t]));
const E=[...ports],F=new Map();
for(const [i,t] of T.entries())for(const f of C(t,3)){
  const x=K(f);(F.get(x)??F.set(x,[]).get(x)).push(i);
}
const flags=T.map((t,i)=>i<8?4095:E.reduce((m,e,j)=>e.split(',').every(v=>t.includes(+v))?m|(1<<j):m,0));
const G=T.map(()=>[]);for(const [i,j]of F.values()){G[i].push(j);G[j].push(i);}
const fixed=T.filter((_,i)=>flags[i]), allEdges=new Set(fixed.flatMap(t=>C(t,2).map(K)));
const allCandidates=C([...new Set(fixed.flat())].filter(v=>v!==7),4)
  .filter(t=>C(t,2).every(e=>allEdges.has(K(e)))).map(t=>[t,K(t),C(t,2).map(K)]);
function connected(G){
  if(!G.size)return false;
  const q=[G.keys().next().value],S=new Set(q);
  for(const x of q)for(const y of G.get(x))if(!S.has(y)){q.push(y);S.add(y);}
  return S.size===G.size;
}
function patch(m){
  const P=T.flatMap((_,i)=>i<8||(flags[i]&m)?[i]:[]),I=new Set(P);
  const B=[...F].filter(([,on])=>I.has(on[0])!==I.has(on[1])).map(([f])=>f.split(',').map(Number));
  const V=[...new Set(B.flat())], Y=new Set(V),surf=new Map,ed=new Set,Sk=new Map();
  const add=(G,a,b)=>(G.get(a)??G.set(a,new Set()).get(a)).add(b);
  for(const f of B)for(const u of f){
    const [v,w]=f.filter(x=>x!==u),L=surf.get(u)??surf.set(u,new Map()).get(u);
    add(L,v,w);add(L,w,v);ed.add(K([v,w]));add(Sk,v,w);add(Sk,w,v);
  }
  assert.equal(V.length-ed.size+B.length,2);assert(connected(Sk));
  assert([...surf.values()].every(G=>connected(G)&&[...G.values()].every(x=>x.size===2)));
  const PE=new Set(P.flatMap(i=>C(T[i],2).map(K))), PT=new Map(P.map(i=>[K(T[i]),i]));
  const X=allCandidates.filter(([t,k,e])=>t.every(v=>Y.has(v))&&e.every(f=>PE.has(f)));
  assert(X.every(([,k])=>PT.has(k)));
  const J=X.map(([,k])=>PT.get(k));
  return {P,I,B,J};
}
function lowerBound({P,I,B,J}){
  const idx=new Map(J.map((x,i)=>[x,i])), n=J.length,s=n,t=n+1,net=Array.from({length:n+2},()=>new Map());
  const step=(a,b,c)=>net[a].set(b,(net[a].get(b)??0)+c);
  let shift=0;
  for(const [i,x]of J.entries()){
    const b=G[x].filter(y=>!I.has(y)).length,j=G[x].filter(y=>I.has(y)&&!idx.has(y)).length,w=1-b+j;
    if(w<0){step(s,i,-w);shift+=w;}else if(w>0)step(i,t,w);
    for(const y of G[x])if(idx.has(y))step(i,idx.get(y),1);
  }
  let flow=0;
  for(;;){
    const pred=new Map([[s,s]]),q=[s];
    for(const a of q)for(const [b,c]of net[a])if(c>0&&!pred.has(b)){pred.set(b,a);q.push(b);}
    if(!pred.has(t))break;
    let min=Infinity;
    for(let a=t;a!==s;a=pred.get(a))min=Math.min(min,net[pred.get(a)].get(a));
    for(let a=t;a!==s;a=pred.get(a)){const b=pred.get(a);step(b,a,-min);step(a,b,min);}
    flow+=min;
  }
  return B.length+shift+flow;
}
const stats=Array.from({length:13},()=>[0,0]), first=[];
for(let m=0;m<4096;m++){
  const obj=patch(m), n=m.toString(2).replace(/0/g,'').length;
  const open=lowerBound(obj)<obj.P.length;
  stats[n][Number(open)]++;if(n===3&&open)first.push(m);
}
assert.equal(stats.reduce((s,a)=>s+a[0],0),2440);
function analyze(mask){
const ex=patch(mask);
assert.deepEqual([ex.P.length,ex.B.length,lowerBound(ex)],[21,20,20]);
assert(ex.J.length<20);
let minima=[];
for(let m=0;m<2**ex.J.length;m++){
  const J=new Set(ex.J.filter((_,i)=>(m>>i)&1));
  let L=ex.B.length+J.size;
  for(const i of J)for(const j of G[i]){if(!ex.I.has(j))L--;else if(!J.has(j))L++;}
  if(L===20)minima.push(m);
}
const [p,q]=[...F].filter(([,on])=>ex.I.has(on[0])!==ex.I.has(on[1]))
  .map(([f,on])=>[f,on.find(i=>ex.I.has(i))])
  .flatMap((v,i,all)=>all.slice(i+1).filter(w=>w[1]===v[1]).map(w=>[v[0],w[0]]))[0];
assert.equal(minima.length,4);

const minCaps=[];
for(const m of minima){
  const selected=ex.J.filter((_,i)=>(m>>i)&1),J=new Set(selected);
  const residual=[...F].filter(([,on])=>{
    const a=on.filter(i=>ex.I.has(i)).length,b=on.filter(i=>J.has(i)).length;
    return a===1?b===0:a===2&&b===1;
  }).map(([f])=>f.split(',').map(Number));
  const rs=new Map(),ra=residual.map(()=>[]);
  for(const [i,f]of residual.entries())for(const e of C(f,2)){
    const x=K(e);(rs.get(x)??rs.set(x,[]).get(x)).push(i);
  }
  for(const on of rs.values()){
    assert.equal(on.length,2);
    const [i,j]=on;ra[i].push(j);ra[j].push(i);
  }
  const seen=new Set(),cones=[];
  for(let i=0;i<residual.length;i++)if(!seen.has(i)){
    const q=[i], v=1000+i;seen.add(i);
    for(const j of q)for(const h of ra[j])if(!seen.has(h)){q.push(h);seen.add(h);}
    const faces=q.map(j=>residual[j]),edges=new Set(faces.flatMap(f=>C(f,2).map(K)));
    assert.equal(new Set(faces.flat()).size-edges.size+faces.length,2);
    cones.push(...faces.map(f=>[...f,v]));
  }
  minCaps.push(selected.map(i=>T[i]).concat(cones));
}
function perms(a){return a.length?a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(t=>[v,...t])):[[]];}
function signature(T,swap=[]){
  const F=new Map();for(const [i,t]of T.entries())for(const f of C(t,3)){
    const id=K(f);(F.get(id)??F.set(id,[]).get(id)).push(i);
  }
  const ports=T.map(()=>[]),labels=ex.B.map(K).map(f=>f===swap[0]?swap[1]:f===swap[1]?swap[0]:f);
  for(const [i,f]of labels.entries())ports[F.get(f)[0]].push(i);
  const groups=ports.flatMap((a,i)=>a.length?[[K(a),i]]:[]).sort(),U=ports.flatMap((a,i)=>a.length?[]:[i]);
  return perms(U).map(p=>{
    const z=groups.map(x=>x[1]).concat(p),e=[...F.values()].filter(on=>on.length===2).map(on=>K(on.map(i=>z.indexOf(i)))).sort();
    return JSON.stringify([groups.map(x=>x[0]),e]);
  }).sort()[0];
}
const baseline=new Set(minCaps.map(t=>signature(t)));
const obstruct=[];
for(const i of ex.P){
  const faces=C(T[i],3).map(K).filter(f=>ex.B.some(b=>K(b)===f));
  for(const swap of C(faces,2))if(!minCaps.some(t=>baseline.has(signature(t,swap))))obstruct.push(swap);
}
assert.equal(baseline.size,4);
assert(obstruct.length>=1);
return {mask,selectedEdges:E.filter((_,i)=>(mask>>i)&1),candidates:ex.J.length,minima,
  obstructingLocalPortSwaps:obstruct};
}
assert.equal(first.length,3);
console.log(JSON.stringify({stats,first:first.map(analyze)}));
