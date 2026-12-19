// A targeted negative control from Doolittle, arXiv:1809.00662v2, Section 3.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import { mutuallySupported } from './star-support.mjs';
const V=[[27,-95,120,0],[-50,-45,101,-94],[-9,-67,126,-35],[195,-145,11,125],[-40,-10,8,-65],[232,-102,-21,198],[-63,-25,94,-139],[-80,45,-49,-65],[-72,4,24,-90],[-30,167,-154,92],[-43,190,-199,100],[-67,80,-61,-26]];
const names=["GHKL","DGHK","FGJK","EGHI","GJKL","DFGK","GHIL","DEGH","CDFG","ACDF","ACFJ","AFJK","ACJK","BCJK","BJKL","BDEG","ABDE","ABEI","AEHI","ABHI","BCHI","CHIL","BCKL","ACDG","BCIL","ABDG"];
function det(rows){
  const A=rows.map(r=>r.map(BigInt));
  let s=1n, p=1n;
  for(let i=0;i<A.length-1;++i){
    let j=i;while(j<A.length&&!A[j][i])++j;
    if(j===A.length)return 0n;
    if(j!==i){[A[j],A[i]]=[A[i],A[j]];s=-s;}
    for(let j=i+1;j<A.length;++j)for(let k=i+1;k<A.length;++k)
      A[j][k]=(A[j][k]*A[i][i]-A[j][i]*A[i][k])/p;
    p=A[i][i];for(let j=i+1;j<A.length;++j)A[j][i]=0n;
  }
  return s*A.at(-1).at(-1);
}
const T=[];
for(let a=0;a<V.length;++a)for(let b=a+1;b<V.length;++b)for(let c=b+1;c<V.length;++c)for(let d=c+1;d<V.length;++d){
  const q=[a,b,c,d],rows=q.map(i=>[1,...V[i]]);
  const s=V.flatMap((v,i)=>q.includes(i)?[]:[det([...rows,[1,...v]])]);
  if(s.every(x=>x>0n)||s.every(x=>x<0n))T.push(q);
}
assert.equal(T.length,38);
const G=T.map(t=>t.map(x=>T.findIndex(u=>u!==t&&t.every(z=>z===x||u.includes(z)))));
assert(G.every(g=>!g.includes(-1)&&new Set(g).size===4));
const name=T.map(t=>t.map(i=>String.fromCharCode(65+i)).join(''));
const S=new Set(names.map(n=>name.indexOf(n)));
assert(!S.has(-1));assert.equal(S.size,26);
const C=new Set(G.flatMap((_,i)=>S.has(i)?[]:[i]));
assert([...S].every(i=>G[i].filter(j=>S.has(j)).length===3));
function count(V,excluded){
  const s=[...V].find(v=>!excluded.has(v)),q=[s],u=new Set(q);
  for(const x of q)for(const y of G[x])if(V.has(y)&&!excluded.has(y)&&!u.has(y)){u.add(y);q.push(y);}
  return q.length;
}
assert.equal(count(S,new Set()),S.size);
assert.equal(count(C,new Set()),C.size);
for(const a of S)for(const b of S)if(a<b)assert.equal(count(S,new Set([a,b])),S.size-2);
const slots=[...S].sort((a,b)=>a-b).map(i=>4*i+G[i].findIndex(j=>!S.has(j)));
const cycle=['ABDE','ADEH','DEGH','BDEG'].map(n=>name.indexOf(n));
for(let i=0;i<4;++i)assert(G[cycle[i]].includes(cycle[(i+1)%4])&&!G[cycle[i]].includes(cycle[(i+2)%4]));
const selectedAt=cycle[3],outside=G[selectedAt].find(i=>!S.has(i));
assert.equal(name[outside],'BEGI');
assert(outside!==cycle[0]&&outside!==cycle[2]&&!S.has(cycle[1]));
const info=mutuallySupported([slots],G,T);
assert.deepEqual(info,{rounds:[1],surviving:0,baseline:12,input:1});
console.log(JSON.stringify({facets:T.length,falseStar:S.size,globalShortCycle:cycle.map(i=>name[i]),mutual:info}));

if(process.argv[2])fs.writeFileSync(process.argv[2],T.map(q=>q.join(' ')).join('\n')+'\n');
