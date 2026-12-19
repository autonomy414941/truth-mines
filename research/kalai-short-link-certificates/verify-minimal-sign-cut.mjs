import fs from 'node:fs';
import assert from 'node:assert/strict';
import {check} from './verify-dirty-cycle-modes.mjs';

const T=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const key=a=>[...a].sort((a,b)=>a-b).join(',');
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(b=>[x,...b]));
const F=new Map(),E=new Map();
const add=(m,k,i)=>(m.get(k)??m.set(k,[]).get(k)).push(i);
for(const [i,t]of T.entries()){
  for(const f of sets(t,3))add(F,key(f),i);
  for(const e of sets(t,2))add(E,key(e),i);
}
const obj=check(T,true),odd=new Set(obj.oddRidges);
const P=T.map((_,i)=>i),r=x=>P[x]===x?x:(P[x]=r(P[x]));
for(const [f,on]of F){
  assert.equal(on.length,2);
  if(!odd.has(f))P[r(on[0])]=r(on[1]);
}
const clauses=[],used=new Set();
for(const [e,on]of E)if(on.length===3){
  const edge=e.split(',').map(Number);
  const base=[...new Set(on.flatMap(i=>T[i]))].filter(x=>!edge.includes(x));
  assert.equal(base.length,3);
  if(F.has(key(base)))continue;
  const p=[...new Set(on.map(r))].sort((a,b)=>a-b), k=key(p);
  if(process.env.SIGN_IGNORE_SINGLETONS&&p.length===1)continue;
  if(!used.has(k)){used.add(k);clauses.push(p);}
}
const ids=[...new Set(clauses.flat())];
const weight=new Map(ids.map(x=>[x,clauses.filter(c=>c.includes(x)).length]));
let nodes=0;
const cap=Number(process.env.SIGN_SEARCH_CAP??100000);
function solve(A){
  if(++nodes>cap)return null;
  for(let changed=true;changed;){
    changed=false;
    for(const c of clauses){
      const V=new Set(c.filter(x=>A.has(x)).map(x=>A.get(x)));
      if(V.size===2)continue;
      const unset=c.filter(x=>!A.has(x));
      if(!unset.length||c.length<2)return false;
      if(unset.length===1){
        A.set(unset[0],1-V.values().next().value);changed=true;
      }
    }
  }
  const unsatisfied=clauses.filter(c=>new Set(c.filter(x=>A.has(x)).map(x=>A.get(x))).size<2);
  if(!unsatisfied.length)return A;
  const x=[...new Set(unsatisfied.flat())].filter(x=>!A.has(x))
    .reduce((a,b)=>weight.get(a)>=weight.get(b)?a:b);
  let uncertain=false;
  for(const c of [0,1]){
    const B=new Map(A);B.set(x,c);const result=solve(B);
    if(result===null)uncertain=true;else if(result!==false)return result;
  }
  return uncertain?null:false;
}
const answer=solve(ids.length?new Map([[ids[0],0]]):new Map());
if(answer&&answer!==null)assert(clauses.every(c=>new Set(c.filter(x=>answer.has(x)).map(x=>answer.get(x))).size===2));
console.log(JSON.stringify({facets:T.length,dirtyRank:obj.rounds.at(-1).rank,
  clauseSizes:[1,2,3].map(k=>clauses.filter(c=>c.length===k).length),
  variables:ids.length,nodes,status:answer===null?'inconclusive':answer===false?'not-minimal':'sign-pattern-survives'}));
