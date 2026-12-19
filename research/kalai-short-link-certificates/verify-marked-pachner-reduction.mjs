import fs from 'node:fs';
import assert from 'node:assert/strict';
import {check} from './verify-dirty-cycle-modes.mjs';
import {boundedPortCut} from './port-cut.mjs';

const T0=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const key=a=>[...a].sort((a,b)=>a-b).join(',');
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(b=>[x,...b]));
const build=T=>{
  const F=new Map(),E=new Map(),V=new Map(),G=T.map(()=>[]), edgeFaces=new Map();
  const append=(M,e,i)=>(M.get(e)??M.set(e,[]).get(e)).push(i);
  for(const [i,t]of T.entries()){
    for(const f of sets(t,3))append(F,key(f),i);
    for(const e of sets(t,2))append(E,key(e),i);
    for(const u of t)append(V,u,i);
  }
  for(const [f,l] of F){
    for(const e of sets(f.split(',').map(Number),2))append(edgeFaces,key(e),f);
    assert.equal(l.length,2);
    const [i,j]=l;G[i].push([j,f]);G[j].push([i,f]);
  }
  return {F,E,V,G,edgeFaces};
};
const replace=(T,drop,add)=>{
  const removed=new Set(drop), U=T.filter((_,i)=>!removed.has(i)).concat(add);
  assert.equal(new Set(U.map(key)).size,U.length);return U;
};
// Rebuild the intended dual graph by vertex replacement, separately from
// the replacement facet lists. Check every port and preserve every outside edge.
function replay(T, old, dropped, newTetrahedra, groups) {
  const drop=new Set(dropped);
  const carry=Array(T.length).fill(-1), kept=T.length-drop.size;
  let next=0;
  for(let i=0;i<T.length;i++)if(!drop.has(i))carry[i]=next++;
  const expected=new Set();
  for(const [f,on]of old.F) {
    const [a,b]=on, A=carry[a],B=carry[b];
    if(A>=0&&B>=0)expected.add(key([A,B]));
    if((A>=0)!==(B>=0)){
      const g=groups.findIndex(S=>S.has(f));
      assert(g>=0,'external port is missing in expected grouping');
      expected.add(key([Math.max(A,B),kept+g]));
    }
  }
  if(groups.length===2)expected.add(key([kept,kept+1]));
  const U=replace(T,dropped,newTetrahedra);
  assert.deepEqual(new Set([...build(U).F.values()].map(key)),expected);
  return U;
}
function smallMembrane(old,base,u,v){
  if(process.env.MARKED_GRAPH_MEMBRANE){
    const r=x=>sets(base,2).map(f=>key([...f,x]));
    const U=r(u),V=r(v);
    const insideIndices=sets(base,2).map(e=>old.F.get(key([...e,u])).find(i=>old.F.get(key([...e,v])).includes(i)));
    assert(insideIndices.every(x=>x!==undefined));
    const O=new Set(insideIndices),w=f=>old.F.get(f).find(i=>!O.has(i));
    const cut=boundedPortCut(old.G,insideIndices,V.map(w),U.map(w),process.env.MARKED_FIVE_MEMBRANE?8:6);
    if(!cut)return 0;
    assert(U.every(f=>cut.includes(f))&&V.every(f=>!cut.includes(f)));
    return cut.length-3;
  }
  const boundary=sets(base,2).map(key), forbidden=new Set([u,v].flatMap(x=>sets(base,2).map(e=>key([...e,x]))));
  for(const x of base)forbidden.add(key([u,v,x]));
  // The 3-face cone test is linear in the degree of the smallest boundary edge.
  const [a,b,c]=base;
  const census=old.edgeFaces.get(key([a,b]));
  for(const f of census){
    const w=f.split(',').map(Number).find(x=>x!==a&&x!==b);
    if(w!==u&&w!==v&&w!==c&&old.F.has(key([w,a,c]))&&old.F.has(key([w,b,c])))return 3;
  }
  if(!process.env.MARKED_FIVE_MEMBRANE)return 0;
  const around=new Map();
  const rows=e=>around.get(e)??around.set(e,(old.edgeFaces.get(e)??[]).filter(f=>!forbidden.has(f))).get(e);
  const visit=(odd,chosen)=>{
    if(!odd.size)return chosen.size;
    if(odd.size>3*(5-chosen.size)||chosen.size===5)return 0;
    const e=[...odd].reduce((a,b)=>rows(a).length<=rows(b).length?a:b);
    for(const f of rows(e))if(!chosen.has(f)){
      const B=new Set(odd);
      for(const h of sets(f.split(',').map(Number),2).map(key))if(!B.delete(h))B.add(h);
      const n=visit(B,new Set([...chosen,f]));if(n)return n;
    }
    return 0;
  };
  return visit(new Set(boundary),new Set());
}
function splitFour(T,old){
  const known=new Set(T.map(key)),seen=new Set();
  for(const h of old.F.keys()){
    const tri=h.split(',').map(Number);
    for(const v of old.V.keys())if(!tri.includes(v)){
      const f=key([...tri,v]);
      if(seen.has(f))continue;seen.add(f);
      if(known.has(f))continue;
      const cap=f.split(',').map(Number),cut=new Set(sets(cap,3).map(key));
      if(![...cut].every(g=>old.F.has(g)))continue;
      const q=[0],at=new Set(q);
      for(const a of q)for(const [b,g]of old.G[a])if(!cut.has(g)&&!at.has(b)){q.push(b);at.add(b);}
      assert(at.size>0&&at.size<T.length);
      assert([...cut].every(g=>old.F.get(g).filter(i=>at.has(i)).length===1));
      const parts=[T.filter((_,i)=>at.has(i)).concat([cap]),T.filter((_,i)=>!at.has(i)).concat([cap])];
      assert(parts.every(U=>U.length>=5&&U.length<T.length));
      for(const U of parts)build(U);
      return {cap,parts};
    }
  }
  return null;
}
const targetH2Zero=process.argv[3]!=='--arbitrary-target';
const trace=[],leaves=[],pending=[T0];
let one4=0,two3=0,splits=0;
while(pending.length){
  let T=pending.pop(),stuck=0;
  while(T.length>5){
    const old=build(T),{F,E,V}=old;
    const stellar=[...V].find(([,on])=>on.length===4);
    if(stellar){
      const [v,on]=stellar,U=[...new Set(on.flatMap(i=>T[i]))].filter(w=>w!==v);
      assert.equal(U.length,4);
      T=replay(T,old,on,[U],[new Set(sets(U,3).map(key))]);one4++;trace.push({one4:v});continue;
    }
    const result=check(T,targetH2Zero);
    if(result.provesUniqueIfH2Zero)break;
    const split=splitFour(T,old);
    if(split){
      splits++;trace.push({fourCut:split.cap,parts:split.parts.map(a=>a.length)});
      pending.push(...split.parts);T=null;break;
    }
    if(!targetH2Zero){stuck=result.rounds.at(-1).rank;break;}
    const counts=new Map();
    for(const {tag}of result.shortTags)counts.set(tag,(counts.get(tag)??0)+1);
    const candidates=[...E].filter(([,on])=>on.length===3);
    let found=false;
    for(const [e,on]of candidates){
      const [u,v]=e.split(',').map(Number);
      const base=[...new Set(on.flatMap(i=>T[i]))].filter(w=>w!==u&&w!==v);
      assert.equal(base.length,3);
      if(F.has(key(base)))continue;
      const membrane=(counts.get(e)??0)>=2 ? smallMembrane(old,base,u,v) : 0;
      if((counts.get(e)??0)>=2 && !membrane)continue;
      const groups=[u,v].map(x=>new Set(sets(base,2).map(f=>key([...f,x]))));
      T=replay(T,old,on,[[u,...base],[v,...base]],groups);
      two3++;trace.push({two3:e,membrane});found=true;break;
    }
    if(!found){stuck=result.rounds.at(-1).rank;break;}
  }
  if(T)leaves.push({T,stuck});
}
const rank=Math.max(0,...leaves.map(l=>l.stuck));
if(process.env.MARKED_OUT)for(const [i,{T}]of leaves.entries())
  fs.writeFileSync(process.env.MARKED_OUT+(i?'.'+i:''),T.map(t=>t.join(' ')).join('\n')+'\n');
console.log(JSON.stringify({initial:T0.length,facets:leaves.reduce((s,l)=>s+l.T.length,0),
  one4,two3,splits,targetH2Zero,rank,leaves:leaves.map(l=>({facets:l.T.length,rank:l.stuck})),trace}));
if(rank)process.exitCode=2;
