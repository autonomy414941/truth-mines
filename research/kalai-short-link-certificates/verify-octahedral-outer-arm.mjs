import assert from 'node:assert/strict';
import {normal as T, ports, fixed, endpoints} from './verify-octahedral-edge-fans.mjs';
const K=t=>[...t].sort((a,b)=>a-b).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((v,i)=>C(a.slice(i+1),n-1).map(t=>[v,...t]));
function incidence(T){
  const F=new Map();
  for(const [i,t]of T.entries())for(const f of C(t,3)){
    const id=K(f);(F.get(id)??F.set(id,[]).get(id)).push(i);
  }
  return F;
}
const F=incidence(T),E=[...ports],aids=[[59,60],[41,42],[47,48]],fixed2=new Set([...fixed,...aids.flat()]);
const G=T.map(()=>[]);
for(const [i,j]of F.values())if(!fixed2.has(i)&&!fixed2.has(j)){G[i].push(j);G[j].push(i);}
const q=T.flatMap((_,i)=>fixed2.has(i)?[]:[i]).slice(0,1),seen=new Set(q);
for(const i of q)for(const j of G[i])if(!seen.has(j)){seen.add(j);q.push(j);}
assert.equal(q.length,27);
const accessible=new Set(q.flatMap(i=>T[i]));
assert([...endpoints,6].every(v=>accessible.has(v)));
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(r=>[x,...r])):[[]];
function signature(T,ports){
  const F=incidence(T), groups=T.map(()=>[]);
  for(const [i,f]of ports.entries()){
    assert.equal(F.get(f)?.length,1);
    groups[F.get(f)[0]].push(i);
  }
  const fixed=groups.flatMap((a,i)=>a.length?[[K(a),i]]:[]).sort();
  const flexible=groups.flatMap((a,i)=>a.length?[]:[i]);
  return perm(flexible).map(p=>{
    const z=fixed.map(x=>x[1]).concat(p);
    const e=[...F.values()].filter(on=>on.length===2).map(on=>K(on.map(i=>z.indexOf(i)))).sort();
    return JSON.stringify([fixed.map(x=>x[0]),e]);
  }).sort()[0];
}
for(const [b,mask]of [208,289,1538].entries()){
  const A=E.filter((_,i)=>(mask>>i)&1).map(e=>e.split(',').map(Number)), leaves=aids[b];
  const patch=T.flatMap((t,i)=>i<8||leaves.includes(i)||A.some(e=>e.every(x=>t.includes(x)))?[i]:[]);
  const I=new Set(patch), B=[...F].filter(([,on])=>I.has(on[0])!==I.has(on[1])).map(x=>x[0]);
  assert.equal(B.length,22);assert.equal(patch.length,23);
  const boundary=new Set(B),V=[...new Set(B.flatMap(f=>f.split(',').map(Number)))];
  const Epatch=new Set(patch.flatMap(i=>C(T[i],2).map(K)));
  const candidates=C(V,4).filter(t=>C(t,2).every(e=>Epatch.has(K(e))));
  assert.equal(candidates.length,17);
  const cf=candidates.map(t=>C(t,3).map(K)),caps=[];
  let nEqual=0,relaxedResidual=0,low=Infinity;
  for(let m=0;m<2**cf.length;m++){
    const M=new Map(),J=[];let valid=true;
    for(let i=0;i<cf.length&&valid;i++)if((m>>i)&1){
      J.push(candidates[i]);
      for(const f of cf[i]){
        const n=(M.get(f)??0)+1;
        if(n>(boundary.has(f)?1:2)){valid=false;break;}
        M.set(f,n);
      }
    }
    if(!valid)continue;
    let L=B.length+J.length;
    for(const [f,n]of M)if(n===1)L+=boundary.has(f)?-1:1;
    low=Math.min(low,L);
    if(L!==22)continue;nEqual++;
    const residual=B.filter(f=>!M.has(f)).concat([...M].filter(([f,n])=>n===1&&!boundary.has(f)).map(x=>x[0]));
    const W=residual.map(f=>f.split(',').map(Number)), es=new Map(),G=W.map(()=>[]);
    for(const [i,t]of W.entries())for(const e of C(t,2)){
      const k=K(e);(es.get(k)??es.set(k,[]).get(k)).push(i);
    }
    if(es.values().some(a=>a.length!==2)){relaxedResidual++;continue;}
    for(const [i,j]of es.values()){G[i].push(j);G[j].push(i);}
    const seen=new Set(),cap=J.slice();
    for(let i=0;i<W.length;i++)if(!seen.has(i)){
      const q=[i];seen.add(i);for(const j of q)for(const h of G[j])if(!seen.has(h)){seen.add(h);q.push(h);}
      const U=q.map(j=>W[j]);assert.equal(new Set(U.flat()).size-new Set(U.flatMap(t=>C(t,2).map(K))).size+q.length,2);
      cap.push(...U.map(f=>[...f,1000+i]));
    }
    caps.push(cap);
  }
  const P=leaves.map(i=>B.flatMap((f,j)=>F.get(f).includes(i)?[j]:[]));
  assert(P.every(a=>a.length===2));
  const baseline=new Set(caps.map(t=>signature(t,B)));
  const eq=[[3,5,6],[0,2,6],[1,4,6]][b];
  const absentCaps=caps.filter(t=>!incidence(t).has(K(eq)));
  const noCollision=new Set(absentCaps.map(t=>signature(t,B)));
  let allowed=[],whenEquatorPresent=[];
  for(let a=0;a<2;a++)for(let c=0;c<2;c++){
    const Q=B.slice();
    for(let i=0;i<2;i++){Q[P[0][i]]=B[P[1][i^a]];Q[P[1][i]]=B[P[0][i^c]];}
    if(caps.some(t=>baseline.has(signature(t,Q))))allowed.push([a,c]);
    if(absentCaps.some(t=>noCollision.has(signature(t,Q))))whenEquatorPresent.push([a,c]);
  }
  assert.equal(low,22);assert.equal(nEqual,24);assert.equal(relaxedResidual,0);
  assert.deepEqual(allowed,[[1,1]]);assert.deepEqual(whenEquatorPresent,[]);
  console.log({mask,low,nEqual,relaxedResidual,distinctCaps:baseline.size,allowed,whenEquatorPresent});
}
