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
function noCutCompletion(G,three){
  // With the indicated three dual edges removed, ask whether deleting any
  // further *one* edge disconnects. A surviving bridge would complete a cut.
  const banned=new Set(three),d=new Map();let time=0,bridge=false;
  function dfs(x,p){
    const stamp=++time;d.set(x,stamp);let low=stamp;
    for(const [y,f]of G[x])if(y!==p&&!banned.has(f)){
      if(d.has(y))low=Math.min(low,d.get(y));
      else{const c=dfs(y,x);if(c>stamp)bridge=true;low=Math.min(low,c);}
    }
    return low;
  }
  dfs(0,-1);
  return d.size===G.length&&!bridge;
}
let T=T0,one4=0,two3=0,stuck;
const trace=[];
while(T.length>5){
  const {F,E,V,G}=build(T);
  const stellar=[...V].find(([,on])=>on.length===4);
  if(stellar){
    const [v,on]=stellar,U=[...new Set(on.flatMap(i=>T[i]))].filter(w=>w!==v);
    assert.equal(U.length,4);
    T=replace(T,on,[U]);one4++;trace.push({one4:v});continue;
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
    const port=[u,v].map(x=>sets(base,2).map(f=>key([...f,x])));
    if(!port.some(p=>noCutCompletion(G,p)))continue;
    T=replace(T,on,[[u,...base],[v,...base]]);
    two3++;trace.push({two3:e});found=true;break;
  }
  if(!found){stuck=result.rounds.at(-1).rank;break;}
}
console.log(JSON.stringify({initial:T0.length,facets:T.length,one4,two3,rank:stuck??0,trace}));
if(stuck)process.exitCode=2;
