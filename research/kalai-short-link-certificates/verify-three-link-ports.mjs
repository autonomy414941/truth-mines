import fs from 'node:fs';
import assert from 'node:assert/strict';
const T=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const key=a=>[...a].sort((a,b)=>a-b).join(',');
const sets=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>sets(a.slice(i+1),n-1).map(b=>[x,...b]));
const F=new Map(),E=new Map(), vertexSet=new Set(T.flat()), tets=new Set(T.map(key));
for(const [i,t]of T.entries()){
  for(const f of sets(t,3)){const k=key(f);(F.get(k)??F.set(k,[]).get(k)).push(i);}
  for(const e of sets(t,2)){const k=key(e);(E.get(k)??E.set(k,[]).get(k)).push(i);}
}
assert([...F.values()].every(a=>a.length===2));
const G=T.map(()=>new Set());
for(const [a,b]of F.values()){G[a].add(b);G[b].add(a);}
const degreeFourVertices=[...vertexSet].filter(v=>T.filter(t=>t.includes(v)).length===4);
const missing=new Set();
for(const f of F.keys())for(const v of vertexSet){
  const a=f.split(',').map(Number);if(a.includes(v))continue;a.push(v);
  const k=key(a);
  if(!tets.has(k)&&sets(a,3).every(b=>F.has(key(b))))missing.add(k);
}
let triples=0,unresolved=0;const witness=[];
for(const [e,three]of E)if(three.length===3){
  triples++;
  const S=new Set(three), portG=three.map(()=>new Set());
  const test=path=>path.every((x,i)=>path.every((y,j)=>
    j<=i+1||(i===0&&j===path.length-1)||!G[x].has(y)));
  for(const [i,u]of three.entries())for(const [j,v]of three.entries())if(i<j){
    for(const a of G[u])if(!S.has(a)) {
      if(G[a].has(v)&&test([u,a,v])){portG[i].add(j);portG[j].add(i);}
      for(const b of G[a])if(b!==u&&!S.has(b)){
        if(G[b].has(v)&&test([u,a,b,v])){portG[i].add(j);portG[j].add(i);}
        for(const c of G[b])if(c!==a&&c!==u&&!S.has(c)&&G[c].has(v)&&test([u,a,b,c,v])){
          portG[i].add(j);portG[j].add(i);
        }
      }
    }
  }
  if(portG.some(a=>a.size===0)){
    unresolved++;
    if(witness.length<3)witness.push({e,facets:three.map(i=>T[i]),connected:portG.map(a=>[...a])});
  }
}
console.log(JSON.stringify({facets:T.length,degreeFourVertices,missingTetrahedra:[...missing],triples,unresolved,witness}));
