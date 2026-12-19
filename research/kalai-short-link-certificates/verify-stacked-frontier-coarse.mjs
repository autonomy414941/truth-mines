// A deliberately relaxed transition system retaining only active vertices,
// the three ordered ports, and the active edge graph. Test if the
// frontier-cycle fillability invariant survives this relaxation.
import assert from 'node:assert/strict';
const sort=a=>a.slice().sort((x,y)=>x-y),k=a=>sort(a).join(',');
const C=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),n-1).map(t=>[x,...t]));
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(t=>[x,...t])):[[]];
const S3=perm([0,1,2]), bit=i=>1n<<BigInt(i), hi=x=>x.toString(2).length-1;
function basis(C){
  const M=new Map();
  for(let x of C)while(x){
    const m=hi(x);if(!M.has(m)){M.set(m,x);break;}x^=M.get(m);
  }
  return M;
}
function inSpan(x,M){while(x&&M.has(hi(x)))x^=M.get(hi(x));return x===0n;}
function graphCycles(es){
  // Kernel of the vertex-edge incidence map, carrying edge-coordinate provenance.
  const piv=new Map(),cols=[];
  for(const [i,[a,b]] of es.entries()){
    let v=bit(a)|bit(b),e=bit(i);
    while(v&&piv.has(hi(v))){const [w,f]=piv.get(hi(v));v^=w;e^=f;}
    if(v)piv.set(hi(v),[v,e]);else cols.push(e);
  }
  return cols;
}
function normalize(ports,E){
 let optimum=null;
 function visit(i,A,Q){
  if(i===3){
   const es=E.map(e=>sort(e.map(x=>A.get(x)))).sort((x,y)=>k(x).localeCompare(k(y)));
   const code=JSON.stringify([Q,es]);
   if(!optimum||code<optimum.code)optimum={code,ports:Q,es,n:A.size};
   return;
  }
  for(const order of perm(ports[i].filter(x=>!A.has(x)))){
   const B=new Map(A);for(const x of order)B.set(x,B.size);
   visit(i+1,B,Q.concat([sort(ports[i].map(x=>B.get(x)))]));
  }
 }
 visit(0,new Map(),[]);
 optimum.Z=graphCycles(optimum.es);
 return optimum;
}
const base=normalize([[0,1,2],[0,1,3],[0,2,3]],C([0,1,2,3],2));
const warnings={failure:0,zeroFromNonzero:0},samples={};
function merge(Q,[a,b,c],relax=false){
 const off=Q.map((_,i)=>Q.slice(0,i).reduce((s,q)=>s+q.n,0));
 const P=Array.from({length:Q.reduce((s,q)=>s+q.n,0)},(_,i)=>i),r=x=>P[x]===x?x:P[x]=r(P[x]);
 const sessions=[[0,1,1,0,a],[0,2,2,0,b],[1,2,2,1,c]];
 const faceId=(i,j)=>i+':'+j;
 const allowed=new Set();
 for(const [i,p,j,q,m]of sessions){
  for(let h=0;h<3;h++)P[r(Q[i].ports[p][h]+off[i])]=r(Q[j].ports[q][m[h]]+off[j]);
  allowed.add([faceId(i,p),faceId(j,q)].join('|'));
 }
 const push=(i,t)=>sort(t.map(x=>r(x+off[i]))), edges=new Map(),faces=new Map();
 for(const [i,X]of Q.entries()){
  for(const e of X.es){const [a,b]=push(i,e);if(a===b)return null;edges.set(k([a,b]),[a,b]);}
  for(const [j,t]of X.ports.entries()){
   const f=k(push(i,t)),id=faceId(i,j);
   if(faces.has(f)){
    const old=faces.get(f);if(old===null||!allowed.has(old+'|'+id))return null;
    faces.set(f,null);
   }else faces.set(f,id);
  }
 }
 const all=[...edges.values()], ind=new Map(all.map((e,i)=>[k(e),bit(i)])), cols=[];
 for(const [i,X]of Q.entries()){
  const M=X.es.map(e=>ind.get(k(push(i,e))));
  for(const z of X.Z)cols.push(M.reduce((w,e,j)=>z&bit(j)?w^e:w,0n));
 }
 const L=basis(cols);
 if(L.size!==cols.length-3)return null; // three duplicated port faces, no other dependence
 const ports=Q.map((x,i)=>push(i,x.ports[i])),vis=new Set(ports.flat());
 const es=all.filter(e=>e.every(v=>vis.has(v))), Z=graphCycles(es);
 const map=es.map(e=>ind.get(k(e)));
 if(Z.some(z=>!inSpan(map.reduce((x,e,j)=>z&bit(j)?x^e:x,0n),L))){
   warnings.failure++;samples.failure??={input:Q.map(x=>x.code),glue:[a,b,c],output:{ports,es}};
   if(!relax)return null; // do not use saturation on an uncovered actual state
 }
 const out=normalize(ports,es);
 if(out.Z.length===3&&Q.every(x=>x.code===base.code)){
   const childApex=Q.map((x,i)=>r(x.ports[0].find(v=>x.ports.every(t=>t.includes(v)))+off[i]));
   assert(childApex.every(v=>v===childApex[0]));
   assert(ports.every(t=>t.includes(childApex[0])));
   assert.equal(out.code,base.code);
 }
 if(out.Z.length===3&&Q.some(x=>x.Z.length>3)){
   warnings.zeroFromNonzero++;samples.zeroFromNonzero??={input:Q.map(x=>x.code),glue:[a,b,c],output:out.code};
 }
 return out;
}
const certificate=process.env.STACK_COARSE_CERTIFICATE==='1';
function portSignature(X){
 const slots=Array.from({length:X.n},(_,i)=>X.ports.reduce((m,t,j)=>t.includes(i)?m|(1<<j):m,0));
 return {slots,key:slots.slice().sort().join(',')};
}
function subset(A,B){
 if(A.n!==B.n||A.es.length>B.es.length)return false;
 const a=portSignature(A),b=portSignature(B);if(a.key!==b.key)return false;
 const E=new Set(B.es.map(k)), M=Array(A.n), seen=new Set();
 function check(i){
  if(i===A.n)return true;
  for(let j=0;j<B.n;j++)if(a.slots[i]===b.slots[j]&&!seen.has(j)){
   M[i]=j;
   if(A.es.every(([u,v])=>u>i||v>i||E.has(k([M[u],M[v]])))){
    seen.add(j);if(check(i+1))return true;seen.delete(j);
   }
  }
  return false;
 }
 return check(0);
}
async function necessaryAtlas(){
 let states=[base],known=new Set(),round=0;
 function admit(X){
  if(states.some(Q=>subset(Q,X)))return false;
  states=states.filter(Q=>!subset(X,Q));states.push(X);return true;
 }
 while(round<+(process.env.STACK_COARSE_ATLAS_CAP??3)){
  round++;const prev=states.slice();let changes=0;
  for(const A of prev)for(const B of prev)for(const C of prev){
   const key=[A.code,B.code,C.code].join('|');if(known.has(key))continue;
   known.add(key);
   for(const a of S3)for(const b of S3)for(const c of S3){
    const Q=merge([A,B,C],[a,b,c],true);
    if(Q&&admit(Q))changes++;
   }
  }
  console.log({atlasRound:round,states:states.length,changes,transitions:known.size});
  if(!changes)break;
 }
 const P=new Set(states.map(Q=>portSignature(Q).key));
 console.log({atlasSize:states.length,portTypes:P.size});
 if(process.env.STACK_COARSE_ATLAS_PRINT)console.log(JSON.stringify(states.map(x=>x.code)));
}
if(process.env.STACK_COARSE_ATLAS){await necessaryAtlas();process.exit(0);}

const orbitMode=certificate||process.env.STACK_COARSE_ORBIT==='1';
const memo=new Map();
function orbit(X){
  if(!orbitMode)return {code:X.code,variants:[X]};
  if(memo.has(X.code))return memo.get(X.code);
  const variants=[...new Map(S3.map(p=>normalize(p.map(i=>X.ports[i]),X.es)).map(Q=>[Q.code,Q])).values()]
    .sort((a,b)=>a.code.localeCompare(b.code));
  const rep={code:variants[0].code,variants};
  for(const Q of variants)memo.set(Q.code,rep);
  return rep;
}
const seed=orbit(base), cap=+(process.env.STACK_COARSE_BUDGET??(certificate?8:5));
const layer=[new Map([[seed.code,seed]])],all=new Map(layer[0]);
assert.equal(base.Z.length,3);
for(let m=1;m<=cap;m++){
 const here=new Map();
 for(let a=0;a<m;a++)for(let b=(orbitMode?a:0);b<m-a;b++){
  const c=m-a-b-1;
  if(orbitMode&&c<b)continue;
  for(const A of layer[a].values())for(const B of layer[b].values())for(const C of layer[c].values()){
   if(orbitMode&&(a===b&&A.code>B.code||b===c&&B.code>C.code))continue;
   for(const X of A.variants)for(const Y of B.variants)for(const Z of C.variants)
    for(const i of S3)for(const j of S3)for(const l of S3){
      const off=merge([X,Y,Z],[i,j,l]);if(!off)continue;
      const D=orbit(off);
      if(!all.has(D.code))here.set(D.code,D);
    }
  }
 }
 layer.push(here);for(const[code,Q]of here)all.set(code,Q);
 const expanded=[...all.values()].reduce((n,x)=>n+x.variants.length,0);
 console.log({m,newStates:here.size,total:all.size,expanded,warnings:{...warnings}});
 if(certificate&&m<=8){
   assert.equal(expanded,[1,4,10,22,39,195,880,2805,8510][m]);
   assert.equal(warnings.failure,0);assert.equal(warnings.zeroFromNonzero,0);
 }
 if(!here.size)break;
}
console.log(JSON.stringify(samples));
