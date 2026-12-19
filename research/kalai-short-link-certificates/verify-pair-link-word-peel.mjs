import fs from 'node:fs';
import assert from 'node:assert/strict';
import {prepare,edgeWords} from './verify-edge-link-word-peel.mjs';
const K=a=>a.slice().sort((x,y)=>x-y).join(',');
const {A,T}=JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
const q=A.length;
assert(T.length%q===0);
const keys=T.map(K);
for(const [g,a]of A.entries()){
  assert.equal(new Set(a).size,q);
  for(const [i,t]of T.entries())assert.equal(K(t.map(v=>a[v])),keys[q*Math.floor(i/q)+a[i%q]]);
}

function pairOrbit(T,D,A,o){
 const q=A.length,tables=o.tables,tab=new Map(tables.map(a=>[a.e,a])),fmap=new Map(D.map((d,i)=>[K(d.pa.map(v=>T[d.a][v])),i]));
 const reps=new Map(),L=new Map(),allowed=new Map();let stats={pairs:0,checks:0,rowsRemoved:0,rounds:[]};
 const key=x=>x.join(',');
 for(const t of tables){const e=t.e.split(',').map(Number),rep=A.map(a=>K(e.map(v=>a[v]))).sort()[0];L.set(t.e,{rep});
  if(rep===t.e){reps.set(rep,t);allowed.set(rep,new Set(t.tube.map((_,i)=>i)));}
 }
 for(const t of tables){
  const Q=L.get(t.e),r=reps.get(Q.rep),e0=r.e.split(',').map(Number),g=A.findIndex(a=>K(e0.map(v=>a[v]))===t.e),X=A[g];
  const ord=[], maps=[];
  for(const [i,j] of r.order.entries()){
    const d=D[j],f=d.pa.map(v=>X[T[d.a][v]]),i1=fmap.get(K(f)),z=D[i1],base=z.pa.map(v=>T[z.a][v]);
    const rev=z.a!==q*Math.floor(d.a/q)+A[g][d.a%q];
    ord.push(t.order.indexOf(i1));
    maps.push(d.perms.map(p=>{
      if(rev)p=p.map((_,i)=>p.indexOf(i));
      const w=base.map(v=>base.indexOf(f[p[f.indexOf(v)]]));
      const j=z.perms.findIndex(s=>key(s)===key(w));assert(j>=0);return j;
    }));
  }
  const inv=new Map(t.tube.map((p,i)=>[key(p),i]));
  Q.into=r.tube.map(p=>{const a=[];p.forEach((v,i)=>a[ord[i]]=maps[i][v]);const i=inv.get(key(a));assert(i!==undefined);return i;});
  Q.back=[];Q.into.forEach((v,i)=>Q.back[v]=i);
  assert(Q.into.length===t.tube.length&&new Set(Q.into).size===t.tube.length);
 }
 const work=[],seen=new Set();
 for(const U of reps.values()){
  const u=U.e.split(',').map(Number);
  for(const V of tables){
   const v=V.e.split(',').map(Number);
   if(U===V||!u.some(x=>v.includes(x)))continue;
   const reps=A.map(a=>[K(u.map(x=>a[x])),K(v.map(x=>a[x]))].sort().join('|')).sort()[0];
   if(seen.has(reps))continue;seen.add(reps);
   const ids=[...new Set(U.order.concat(V.order).flatMap(i=>[D[i].a,D[i].b]))],I=new Map(ids.map((x,i)=>[x,i])),uniq=ids.length;
   const G=new Set;for(const d of D)if(I.has(d.a)&&I.has(d.b))G.add(K([d.a,d.b]));
   const common=U.order.filter(i=>V.order.includes(i)),S=common.map(i=>[U.order.indexOf(i),V.order.indexOf(i)]);
   function apply(P,i,j){
    const d=D[i],a=4*I.get(d.a),b=4*I.get(d.b),p=d.perms[j];
    for(let k=0;k<3;k++)P[root(P,a+d.pa[k])]=root(P,b+d.pb[p[k]]);
   }
   const root=(P,i)=>P[i]===i?i:root(P,P[i]),seed=Array.from({length:4*uniq},(_,i)=>i);
   for(const [i,d]of D.entries())if(d.perms.length===1&&I.has(d.a)&&I.has(d.b))apply(seed,i,0);
   const pu=new Map(),pv=new Map();
   for(const [i,p]of U.tube.entries()){const k=S.map(([a,b])=>p[a]).join(',');if(!pu.has(k))pu.set(k,[]);pu.get(k).push(i);}
   for(const [i,p]of V.tube.entries()){const k=S.map(([a,b])=>p[b]).join(',');if(!pv.has(k))pv.set(k,[]);pv.get(k).push(i);}
   const cache=new Map(),Q=L.get(V.e);
   work.push(()=>{
     const AU=allowed.get(U.e),AV=allowed.get(Q.rep),okU=new Set,okV=new Set;
     for(const [k,Js]of pu){for(const i of Js){if(!AU.has(i))continue;const p=U.tube[i];let P;
       for(const j of pv.get(k)??[]){
        if(!AV.has(Q.back[j])||okU.has(i)&&okV.has(Q.back[j]))continue;
        const k=i*V.tube.length+j;
        let go=cache.get(k);if(go===undefined){
         stats.checks++;
         if(!P){P=seed.slice();p.forEach((x,s)=>apply(P,U.order[s],x));}
         const D0=P.slice();V.tube[j].forEach((x,s)=>apply(D0,V.order[s],x));
         const W=ids.map((_,i)=>[0,1,2,3].map(k=>root(D0,4*i+k)));
         go=!W.some(t=>new Set(t).size!==4);
         if(go)for(let a=0;a<uniq&&go;a++)for(let b=0;b<a;b++){
          const d=W[a].filter(x=>W[b].includes(x)).length;
          if(G.has(K([ids[a],ids[b]]))?d>3:d>2){go=false;break;}
         }
         cache.set(k,go);
        }
        if(go){okU.add(i);okV.add(Q.back[j]);}
       }
     }}
     assert(okU.has(0)&&okV.has(0));
     const Unew=new Set([...AU].filter(i=>okU.has(i))),Vnew=new Set([...AV].filter(i=>okV.has(i)));
     if(U.e===Q.rep)allowed.set(U.e,new Set([...Unew].filter(i=>Vnew.has(i))));
     else{allowed.set(U.e,Unew);allowed.set(Q.rep,Vnew);}
   });
  }
 }
 stats.pairs=work.length;
 const size=()=>[...allowed.values()].reduce((s,x)=>s+x.size,0);
 while(true){const n=size();for(const f of work)f();const m=size();stats.rounds.push([n,m]);stats.rowsRemoved+=n-m;if(m===n)break;}
 let active=0;for(const [_,set]of allowed)if(set.size>1)active++;
 return {stats,active,allowed:[...allowed].map(([e,s])=>[e,[...s]])};
}

const D=prepare(T),o=edgeWords(T,D),r=pairOrbit(T,D,A,o);
const covered=new Set(o.tables.flatMap(t=>t.order));
assert(D.every((d,i)=>d.perms.length===1||covered.has(i)));
const proved=r.allowed.every(([e,rows])=>rows.length===1&&rows[0]===0);
console.log(JSON.stringify({facets:T.length,tables:o.stats.tables,provesUnique:proved,...r.stats}));
if(!proved)process.exit(2);
