import assert from 'node:assert/strict';
import {possibleAnnularStar} from './six-port-obstruction.mjs';
const C=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),n-1).map(t=>[x,...t]));
const k=t=>t.slice().sort((a,b)=>a-b).join(',');
let F=[[0,1,2],[0,1,3],[0,2,3],[1,2,3]],v=4;
function stellar(f){
 const j=F.findIndex(t=>k(t)===k(f));assert(j>=0);
 const s=v++;
 F=F.filter((_,i)=>i!==j).concat(C(f,2).map(e=>[s,...e]));
 return s;
}
for(const [a,b,c] of [[0,1,2],[1,0,3]]){
 const x=stellar([a,b,c]),y=stellar([a,c,x]),z=stellar([c,x,y]);
 const w=stellar([x,y,z]),q=stellar([x,y,w]);
 stellar([x,y,q]);
}
const u=v++,w=v++;
const inside=F.map(t=>[u,...t]),outside=F.flatMap(t=>{let z=v++;return C([w,...t],3).map(e=>[z,...e]);}),T=inside.concat(outside);
const G=T.map(()=>[]),R=new Map,E=new Map;
for(const [i,t] of T.entries())for(const [M,n]of [[R,3],[E,2]])for(let f of C(t,n)){
 f=k(f);(M.get(f)??M.set(f,[]).get(f)).push(i);
}
for(const [i,j]of R.values()){G[i].push(j);G[j].push(i);}
const statuses=[];
for(let x=0;x<4;x++){
 const S=new Set(E.get(k([u,x]))),seq=[...S].slice(0,1);
 assert.equal(S.size,6);
 while(seq.length<S.size)seq.push(G[seq.at(-1)].find(j=>S.has(j)&&!seq.includes(j)));
 statuses.push(possibleAnnularStar(G,seq,3000));
}
const known=e=>E.get(k(e)).length<=5||e.includes(u)&&e.some(x=>x<4);
const P=Array.from({length:4*T.length},(_,i)=>i),root=x=>P[x]===x?x:P[x]=root(P[x]);
const idx=(i,v)=>4*i+T[i].indexOf(v);
for(const [f,[i,j]]of R){
 const a=f.split(',').map(Number), Q=C(a,2).filter(known);
 for(const v of a)if(Q.length>=2||Q.length===1&&!Q[0].includes(v))P[root(idx(i,v))]=root(idx(j,v));
}
const i=inside.findIndex(t=>t.includes(0)&&t.includes(1)),j=inside.findIndex(t=>t.includes(2)&&t.includes(3));
assert.notEqual(root(idx(i,u)),root(idx(j,u))); // under the four-oracle assumptions
console.log({tetrahedra:T.length,sixPortStatuses:statuses,oracleCliqueGivesNewEquality:true});
