import fs from 'node:fs';
import assert from 'node:assert/strict';
import {check} from './verify-dirty-cycle-modes.mjs';

const T0=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const key=a=>[...a].sort((a,b)=>a-b).join(',');
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(b=>[x,...b]));
const build=T=>{
  const F=new Map(),E=new Map(),V=new Map(),G=T.map(()=>[]);
  const append=(M,e,i)=>(M.get(e)??M.set(e,[]).get(e)).push(i);
  for(const [i,t]of T.entries()){
    for(const f of sets(t,3))append(F,key(f),i);
    for(const e of sets(t,2))append(E,key(e),i);
    for(const u of t)append(V,u,i);
  }
  for(const [f,l] of F){
    assert.equal(l.length,2);
    const [i,j]=l;G[i].push([j,f]);G[j].push([i,f]);
  }
  return {F,E,V,G};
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
let T=T0,one4=0,two3=0,stuck;
const trace=[];
while(T.length>5){
  const old=build(T),{F,E,V}=old;
  const stellar=[...V].find(([,on])=>on.length===4);
  if(stellar){
    const [v,on]=stellar,U=[...new Set(on.flatMap(i=>T[i]))].filter(w=>w!==v);
    assert.equal(U.length,4);
    T=replay(T,old,on,[U],[new Set(sets(U,3).map(key))]);one4++;trace.push({one4:v});continue;
  }
  const result=check(T);
  if(result.provesUniqueIfH2Zero){stuck=0;break;}
  const counts=new Map();
  for(const {tag}of result.shortTags)counts.set(tag,(counts.get(tag)??0)+1);
  const candidates=[...E].filter(([e,on])=>on.length===3 && (counts.get(e)??0)<2);
  let found=false;
  for(const [e,on]of candidates){
    const [u,v]=e.split(',').map(Number);
    const base=[...new Set(on.flatMap(i=>T[i]))].filter(w=>w!==u&&w!==v);
    assert.equal(base.length,3);
    if(F.has(key(base)))continue;
    // If the opposite triangle existed in the target, its boundary with
    // either port group would be a graph cut. The same cut is closed in the
    // source and its fourth triangle must be the missing source opposite.
    const groups=[u,v].map(x=>new Set(sets(base,2).map(f=>key([...f,x]))));
    T=replay(T,old,on,[[u,...base],[v,...base]],groups);
    two3++;trace.push({two3:e});found=true;break;
  }
  if(!found){stuck=result.rounds.at(-1).rank;break;}
}
console.log(JSON.stringify({initial:T0.length,facets:T.length,one4,two3,rank:stuck??0,trace}));
if(stuck)process.exitCode=2;
