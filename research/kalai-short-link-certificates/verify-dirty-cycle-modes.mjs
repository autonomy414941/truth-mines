// Whole-graph sufficient test for reconstruction of a known mod-two homology 3-sphere.
// Uses dirty partner cycles and exclusive long-face tag constraints.
import fs from 'node:fs';
const check = function dirtyCycleModes(facets){
  const key=t=>t.slice().sort((a,b)=>a-b).join(',');
  const edge=(a,b)=>a<b?[a,b]:[b,a];
  const edgePairs=t=>t.flatMap((v,i)=>t.slice(i+1).map(w=>key([v,w])));
  const edges=new Map(), ridges=new Map();
  for(const t of facets){
    if(t.length!==4||new Set(t).size!==4)throw Error('not a simplicial facet');
    for(const e of edgePairs(t))edges.set(e,(edges.get(e)??0)+1);
    for(let i=0;i<4;++i){const f=key(t.filter((_,j)=>j!==i));ridges.set(f,(ridges.get(f)??0)+1);}
  }
  if([...ridges.values()].some(n=>n!==2))throw Error('not a closed pseudomanifold');
  const L=[...ridges.keys()].map(t=>edgePairs(t.split(',').map(Number))).filter(e=>e.every(x=>edges.get(x)>=6));
  let allowed=L.map(()=>[0,1,2,3,4]); // identity, swaps on the three sides, either 3-cycle
  // A nonidentity short-face transport can only use its unique short tag.
  // Count the short faces that could therefore change any particular long pair.
  const base=new Map();
  for(const f of ridges.keys()) {
    const pairs=edgePairs(f.split(',').map(Number));
    if(pairs.filter(x=>edges.get(x)<=5).length!==1)continue;
    for(const e of pairs)if(edges.get(e)>=6)base.set(e,(base.get(e)??0)+1);
  }
  const rounds=[];
  function graph(){
    const owners=new Map();
    for(const [i,es]of L.entries())for(const [j,e]of es.entries())if(allowed[i].includes(j+1)||allowed[i].includes(4))
      (owners.get(e)??owners.set(e,[]).get(e)).push(i);
    const taint=new Map(base);
    for(const [i,es]of L.entries())for(const [j,e]of es.entries())
      if(allowed[i].some(m=>m!==0&&m!==j+1))taint.set(e,(taint.get(e)??0)+1);
    const dirty=[...owners.keys()].filter(e=>(taint.get(e)??0)>=4);
    const adj=new Map();
    for(const e of dirty){const [u,v]=e.split(',').map(Number);for(const [a,b]of [[u,v],[v,u]])(adj.get(a)??adj.set(a,[]).get(a)).push(b);}
    const parent=new Map(),dep=new Map(),tree=new Set();
    for(const s of adj.keys())if(!dep.has(s)){
      dep.set(s,0);const todo=[s];
      for(const v of todo)for(const u of adj.get(v))if(!dep.has(u)){dep.set(u,dep.get(v)+1);parent.set(u,v);todo.push(u);tree.add(key([u,v]));}
    }
    const sig=new Map([...owners.keys()].map(e=>[e,0n]));
    let n=0;
    for(const e of dirty)if(!tree.has(e)){
      const m=1n<<BigInt(n++);sig.set(e,m);
      let [u,v]=e.split(',').map(Number);
      while(u!==v){
        if(dep.get(u)<dep.get(v))[u,v]=[v,u];
        const p=parent.get(u),h=key([p,u]);sig.set(h,sig.get(h)|m);u=p;
      }
    }
    return {owners,sig,rank:n,dirty:dirty.length};
  }
  for(;;){
    const g=graph();
    let gone=0;
    const next=allowed.map((A,i)=>A.filter(m=>{
      if(m===0)return true;
      const ids=L[i].flatMap((e,j)=>g.owners.get(e)?.length===1?[j]:[]);
      const code=j=>m===4?1+j:m===j+1?4:0;
      let reject=false;
      for(const a of ids){
        if(code(a)!==0&&g.sig.get(L[i][a])===0n)reject=true;
        for(const b of ids)if(a<b&&code(a)!==code(b)&&g.sig.get(L[i][a])===g.sig.get(L[i][b]))reject=true;
      }
      if(reject)++gone;
      return !reject;
    }));
    rounds.push({edges:g.owners.size,dirty:g.dirty,rank:g.rank,removed:gone});
    if(!gone)return {allLong:L.length,rounds,provesUniqueIfH2Zero:g.rank===0};
    allowed=next;
  }
};
const [source]=process.argv.slice(2);
if(!source)throw Error('Usage: node verify-dirty-cycle-modes.mjs facets.dat');
const T=fs.readFileSync(source,'utf8').split('\n').filter(x=>/^\s*\d+\s+\d+\s+\d+\s+\d+\s*$/.test(x)).map(x=>x.trim().split(/\s+/).map(Number));
if(!T.length||new Set(T.map(t=>t.slice().sort((a,b)=>a-b).join(','))).size!==T.length)throw Error('invalid facet list');
const result=check(T);
console.log(JSON.stringify({facets:T.length,...result}));
if(!result.provesUniqueIfH2Zero)process.exitCode=2;
