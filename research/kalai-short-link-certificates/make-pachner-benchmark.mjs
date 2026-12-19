// Deterministic benchmark. All moves are legal local bistellar moves of a sphere.
import fs from 'node:fs';
const generate = function meshPachner(seed,nVertex,steps,record){
  let r = seed>>>0; const rnd=()=>{r^=r<<13;r^=r>>>17;r^=r<<5;return(r>>>0)/4294967296;};
  const k=a=>a.slice().sort((x,y)=>x-y).join(',');
  const sub=(a,j)=>a.filter((_,i)=>i!==j);
  const E=new Map(),F=new Map(),T=new Map(),alist=[],aix=new Map();
  const pair=t=>t.flatMap((x,i)=>t.slice(i+1).map(y=>[x,y]));
  function inc(M,q,t){(M.get(q)??M.set(q,new Set()).get(q)).add(t);}
  function dec(M,q,t){const s=M.get(q);s.delete(t);if(!s.size)M.delete(q);}
  function insert(t){t=t.slice().sort((a,b)=>a-b);const x=k(t);if(T.has(x))throw Error('duplicate');T.set(x,t);aix.set(x,alist.length);alist.push(x);
    for(let j=0;j<4;j++)inc(F,k(sub(t,j)),x);for(const p of pair(t))inc(E,k(p),x);}
  function remove(x){const t=T.get(x);for(let j=0;j<4;j++)dec(F,k(sub(t,j)),x);for(const p of pair(t))dec(E,k(p),x);
    T.delete(x);const i=aix.get(x),last=alist.pop();aix.delete(x);if(i<alist.length){alist[i]=last;aix.set(last,i);}}
  function sample(x){return x[Math.floor(rnd()*x.length)];}
  function short(d){return d===0?0:d<6?1:0;}
  for(let i=0;i<5;i++)insert(sub([0,1,2,3,4],i));
  for(let v=5;v<nVertex;v++){const x=sample(alist),t=T.get(x);remove(x);for(let i=0;i<4;i++)insert([...sub(t,i),v]);}
  let totalShort=[...E.values()].filter(a=>a.size<6).length, accepted=0, packed;
  const state=()=>({seed,vertices:nVertex,facets:T.size,short:totalShort,accepted,data:[...T.values()].map(t=>t.join(' ')).join('\n')});
  let best=state();
  for(let it=0;it<steps;it++){
    const x=sample(alist),t=T.get(x);let before,after;
    if(rnd()<0.86){
      const j=Math.floor(rnd()*4),f=sub(t,j),q=[...F.get(k(f))];if(q.length!==2)throw Error('ridge');
      const y=q[0]===x?q[1]:q[0],u=T.get(y).find(v=>!f.includes(v)),v=t[j];
      if(E.has(k([u,v])))continue;
      before=[x,y];after=[0,1,2].map(i=>[...sub(f,i),u,v]);
    }else{
      const edge=sample(pair(t)),q=E.get(k(edge));if(q.size!==3)continue;
      const old=[...q], f=[...new Set(old.flatMap(z=>T.get(z)).filter(v=>!edge.includes(v)))];
      if(f.length!==3||F.has(k(f)))continue;
      before=old;after=edge.map(v=>[...f,v]);
    }
    const D=new Map(), delta=(q,d)=>D.set(q,(D.get(q)??0)+d);
    for(const z of before)for(const p of pair(T.get(z)))delta(k(p),-1);
    for(const t of after)for(const p of pair(t))delta(k(p),1);
    let ds=0;for(const [p,d]of D){const old=E.get(p)?.size??0;ds+=short(old+d)-short(old);}
    const dt=after.length-before.length;
    const w=it<steps/3?0.95:0.56, temp=it<steps/3?0.5:0.2;
    const cost=w*ds-dt;
    if(cost>0&&rnd()>=Math.exp(-cost/temp))continue;
    for(const z of before)remove(z);for(const z of after)insert(z);
    accepted++;totalShort+=ds;
    if(T.size > best.facets || (T.size===best.facets&&totalShort<best.short))best=state();
    if(record&&it%100===0)record({it,facets:T.size,short:totalShort,accepted});
  }
  return {last:state(),peak:best};
};
const [seed,n,steps,out]=process.argv.slice(2);
if(!out||![seed,n,steps].every(x=>/^\d+$/.test(x)))throw Error('Usage: node make-pachner-benchmark.mjs seed vertices steps facets.dat');
if(Number(n)<5)throw Error('Need at least five vertices');
const chosen=generate(Number(seed),Number(n),Number(steps)).peak;
fs.writeFileSync(out,chosen.data+'\n');
const {data,...meta}=chosen;
console.log(JSON.stringify(meta));
