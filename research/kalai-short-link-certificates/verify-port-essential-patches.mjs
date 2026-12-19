import assert from 'node:assert/strict';

const T=[];for(let i=0;i<7;i++)for(const j of [1,2])T.push([i,(i+j)%7,(i+3)%7].sort((a,b)=>a-b));
const K=q=>[...q].sort((a,b)=>a-b).join(','), M=new Map();
for(const [i,t]of T.entries())for(let j=0;j<3;j++){const k=K(t.filter((_,h)=>h!==j));if(!M.has(k))M.set(k,[]);M.get(k).push(i);}
const a=T.map(()=>[]);for(const [k,[i,j]]of M){a[i].push([j,k]);a[j].push([i,k]);}
function comps(V,next){const S=new Set(V),A=[];while(S.size){
 const Q=[S.values().next().value];S.delete(Q[0]);for(let i=0;i<Q.length;i++)for(const j of next(Q[i]))if(S.delete(j))Q.push(j);
 A.push(Q);
}return A;}

function delta(u,v){const q=((v-u+10)%7)-3,z=[[0,0],[1,0],[0,1],[1,1]][Math.abs(q)];return z.map(w=>Math.sign(q)*w);}
function essential(U){
 const A=Array.from({length:7},()=>new Set());for(const i of U){const t=T[i];for(const u of t)for(const v of t)if(u!==v)A[u].add(v);}
 const c=U.length?T[U[0]][0]:0,Q=[c],P=new Map([[c,[0,0]]]);
 for(let i=0;i<Q.length;i++)for(const j of A[Q[i]]){
  const u=Q[i],z=delta(u,j).map((x,k)=>x+P.get(u)[k]);
  if(P.has(j)){if(K2(z)!==K2(P.get(j)))return true;}
  else{P.set(j,z);Q.push(j);}
 }
 return false;
}
const K2=x=>x.join(',');
const bad=[],cap=new Map(); let disks=0;
for(let mask=1;mask<(1<<14);mask++){
 const U=T.flatMap((_,i)=>mask>>i&1?[i]:[]);
 if(comps(U,i=>a[i].map(u=>u[0])).length!==1)continue;
 if(essential(U))bad.push(mask);
 else{
  const S=new Set(U),V=new Set(U.flatMap(i=>T[i])).size,E=[...M.values()].filter(q=>q.some(i=>S.has(i))).length;
  const normal=Array.from({length:7},(_,v)=>comps(U.filter(i=>T[i].includes(v)),i=>a[i].filter(([,k])=>k.split(',').map(Number).includes(v)).map(w=>w[0]))).reduce((a,b)=>a+b.length,0);
  assert.equal(normal,V); assert.equal(V-E+U.length,1); disks++;
 }
 const d=cap.get(U.length)??[0,0];d[essential(U)?1:0]++;cap.set(U.length,d);
}
const minima=bad.filter(m=>!bad.some(x=>x!==m&&(x&m)===x));
function rep(m){
 const H=new Map(T.map((t,i)=>[K(t),i])),all=[];
 for(let u=0;u<7;u++)for(let d=1;d<=6;d++){
  let r=0;for(let i=0;i<14;i++)if(m>>i&1)r|=1<<H.get(K(T[i].map(v=>(d*v+u)%7)));all.push(r);
 }return Math.min(...all);
}
const orbit_min=new Map();
for(const m of minima){const c=T.filter((_,i)=>m>>i&1).length,q=orbit_min.get(c)??[0,new Set()];q[0]++;q[1].add(rep(m));orbit_min.set(c,q);}
assert.equal(disks,245);
assert.deepEqual([...orbit_min].map(([k,[n,r]])=>[k,n,r.size,[...r]]),[[4,21,1,[15]],[5,42,1,[55]]]);
console.log(JSON.stringify({disks,cap:[...cap].sort((a,b)=>a[0]-b[0]),minimal:[...orbit_min].map(([k,[n,r]])=>[k,n,r.size,[...r]])}));
const edges=[...M.values()].map(K),m=new Map(T.map((t,i)=>[K(t),i])),rot=T.map(t=>m.get(K(t.map(v=>2*v%7))));
const edgeRep=e=>{let q=e.split(',').map(Number),O=[];for(let i=0;i<3;i++){O.push(K(q));q=q.map(v=>rot[v]);}return O.sort()[0];};
const orbit=[...new Set(edges.map(edgeRep))],count=new Map(), examples=new Map(),badSet=new Set(bad),goodH=[];
for(let q=0;q<(1<<orbit.length);q++){
 const E=edges.filter(e=>q>>orbit.indexOf(edgeRep(e))&1),R=T.map(()=>[]);
 for(const e of E){const [a,b]=e.split(',').map(Number);R[a].push(b);R[b].push(a);}
 const part=comps(T.map((_,i)=>i),i=>R[i]);
 if(part.some(Q=>badSet.has(Q.reduce((m,i)=>m|(1<<i),0))))continue;
 if(part.some(Q=>Q.some(i=>a[i].some(([j])=>Q.includes(j)&&!R[i].includes(j)))))continue;
 const k=part.length;if(!count.has(k))count.set(k,0);
 count.set(k,1+count.get(k));examples.set(k,[...part.map(t=>t.length)].sort((a,b)=>b-a));
 goodH.push([q,k,E.length,part.map(p=>p.length)]);
}
assert.equal(goodH.length,41);
assert.equal(goodH.filter(g=>g[3].includes(6)).length,5);assert.equal(Math.max(...goodH.map(g=>g[2])),12);
console.log(JSON.stringify({orbits:orbit.length,allowed:goodH.length,counts:[...count].sort((a,b)=>a[0]-b[0]),examples:[...examples],maxEdges:Math.max(...goodH.map(g=>g[2]))}));
