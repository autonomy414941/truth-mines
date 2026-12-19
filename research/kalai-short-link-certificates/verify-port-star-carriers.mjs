
import assert from 'node:assert/strict';
import { T, props } from './verify-solid-torus-rotation-calibration.mjs';
const K=q=>[...q].sort((a,b)=>a-b).join(',');

function adjOf(F,N){
 const A=Array.from({length:N},()=>[]);
 for(const [k,q]of F)if(q.length===2){const [a,b]=q.map(x=>Array.isArray(x)?x[0]:x);A[a].push(b);A[b].push(a);}
 return A;
}
function conn(A,skip=[]){const k=A.findIndex((_,i)=>!skip.includes(i));if(k<0)return true;const Q=[k],S=new Set(Q);for(let i=0;i<Q.length;i++)for(const j of A[Q[i]])if(!S.has(j)&&!skip.includes(j)){S.add(j);Q.push(j);}return Q.length===A.length-skip.length;}
function planarCubic(A,cap=150000){
 if(A.length<4||A.some(q=>q.length!==3))return false;
 for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)if(!conn(A,[i,j]))return false;
 const n=A.length,F=3*n/2-n+2,V=Array(3*n).fill(0),opp=A.flatMap((q,i)=>q.map(j=>3*j+A[j].indexOf(i))),R=opp.map(k=>3*Math.floor(k/3)+(k+1)%3);
 let num=0;
 function get(){if(++num>cap)return null;V.fill(0);let faces=0;for(let i=0;i<3*n;i++)if(!V[i]){faces++;let x=i;while(!V[x]){V[x]=1;x=R[x];}}return faces===F;}
 function go(i){if(i===n)return get();let z=go(i+1);if(z!==false)return z;
  for(let j=0;j<3;j++)R[opp[3*i+j]]=3*i+(j+2)%3;z=go(i+1);
  for(let j=0;j<3;j++)R[opp[3*i+j]]=3*i+(j+1)%3;return z;
 }
 return go(1);
}
function starCarriers(A,C,cap=80000){
 const N=A.length;let trials=0,abort=false,out=[],cubic=0,nonplanar=0,unknown=0;
 function go(S){
  if(++trials>cap){abort=true;return;}
  let changed=true;
  while(changed){
   changed=false;
   for(let i=0;i<N;i++)if(S[i]===1){
    const unseen=A[i].filter(j=>!S[j]),deg=A[i].filter(j=>S[j]===1).length;
    if(deg>3||deg+unseen.length<3)return;
    if(deg===3||deg+unseen.length===3)for(const j of unseen){S[j]=deg===3?-1:1;changed=true;}
   }
   for(let i=0;i<N;i++)if(S[i]!==1){
    const U=A[i].filter(j=>S[j]===1);
    const violation=U.length>=4||U.some(j=>U.some(k=>j!==k&&!A[j].includes(k)));
    if(violation){if(S[i]===-1)return;S[i]=1;changed=true;}
   }
  }
  let j=-1;
  for(let i=0;i<N&&j<0;i++)if(S[i]===1)for(const k of A[i])if(!S[k]){j=k;break;}
  if(j<0){
   const Q=S.flatMap((x,i)=>x===1?[i]:[]),M=new Map(Q.map((i,k)=>[i,k])),B=Q.map(i=>A[i].filter(j=>M.has(j)).map(j=>M.get(j)));
   cubic++;
   const p=peripheral(B);
   if(p.U)out.push({Q,p});else if(p.unknown)unknown++;else nonplanar++;
   return;
  }
  for(const k of [-1,1]){const Q=S.slice();Q[j]=k;go(Q);if(abort)return;}
 }
 const S=Array(N).fill(0);for(const i of C)S[i]=1;go(S);
 return {trials,abort,cubic,nonplanar,unknown,out};
}

function peripheral(A,cap=300000){
 const n=A.length;if(n<4||A.some(q=>q.length!==3))return {fail:true};
 for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!conn(A,[i,j]))return {fail:true};
 let count=0,abort=false;const cycles=[];
 for(let s=0;s<n;s++){
  function dfs(p,S){
   if(++count>cap){abort=true;return;}
   const v=p.at(-1);
   for(const w of A[v])if(w>s&&!S.has(w)){
    const q=A[w].filter(u=>S.has(u));
    if(q.some(u=>u!==s&&u!==v))continue;
    if(p.length>=2&&q.includes(s)){
     if(p[1]<w&&conn(A,[...p,w]))cycles.push([...p,w]);
    }else if(q.length===1){S.add(w);dfs([...p,w],S);S.delete(w);}
    if(abort)return;
   }
  }
  dfs([s],new Set([s]));if(abort)return {unknown:true,count};
 }
 const E=new Map();
 for(let i=0;i<n;i++)for(const j of A[i])if(i<j)E.set(K([i,j]),0);
 for(const c of cycles)for(const [i,a]of c.entries()){const k=K([a,c[(i+1)%c.length]]);E.set(k,E.get(k)+1);}
 if([...E.values()].some(v=>v!==2)||n-E.size+cycles.length!==2)return {fail:true,count,cycles:cycles.length};
 const U=A.map(()=>[]);for(const [i,c]of cycles.entries())for(const j of c)U[j].push(i);
 if(U.some(x=>x.length!==3)||new Set(U.map(K)).size!==n)return {fail:true,count,cycles:cycles.length};
 return {count,cycles,U};
}
function recoverBoundaryMarks(U,Q,P){
 const labs=new Map(),links=new Map();for(const i of Q)if(P.has(i)){
  const s=P.get(i),j=Q.indexOf(i);
  for(const u of s)if(!labs.has(u))labs.set(u,[]);for(const u of s)labs.get(u).push(i);
  for(const v of U[j])if(!links.has(v))links.set(v,[]);for(const v of U[j])links.get(v).push(i);
 }
 const group=M=>{const G=new Map();for(const [v,L]of M){const k=K(L);if(!G.has(k))G.set(k,[]);G.get(k).push(v);}return G;};
 const B=group(labs),A=group(links);
 if(B.size!==A.size||[...B].some(([k,q])=>q.length!==A.get(k)?.length))return null;
 const fixed=new Map();let ways=1;for(const [k,u]of A){const b=B.get(k);if(u.length===1)fixed.set(u[0],b[0]);else for(let i=2;i<=u.length;i++)ways*=i;}
 return {fixed,ways};
}

function allPortCarrierChoices(F,N,{cap=20000}={}){
 const A=adjOf(F,N),P0=new Map;
 for(const [k,q]of F)if(q.length===1){const i=q[0][0];if(!P0.has(i))P0.set(i,[]);P0.get(i).push(k.split(',').map(Number));}
 const P=new Map([...P0].filter(([,L])=>L.length===1).map(([i,[k]])=>[i,k])),Z=new Set(P.keys()),components=[];
 while(Z.size){const C=[Z.values().next().value];Z.delete(C[0]);
  for(let j=0;j<C.length;j++)for(const k of A[C[j]])if(Z.delete(k))C.push(k);
  components.push(C);
 }
 const opts=[],report=[];
 let total=0, unknown=false;
 for(const C of components){
  const r=starCarriers(A,C,cap);total+=r.trials;
  const Q=r.out.flatMap(({Q,p})=>{const marks=recoverBoundaryMarks(p.U,Q,P);return marks?[{Q,p,marks,mask:new Set(Q),key:K(Q)}]:[];});
  report.push([C.length,r.cubic,Q.length,r.abort||r.unknown>0]);
  if(!Q.length&&!r.abort&&!r.unknown)return {possible:false,report,total};
  if(r.abort||r.unknown)unknown=true;
  opts.push({C,Q});
 }
 if(unknown)return {possible:null,report,total};
 opts.sort((a,b)=>a.Q.length-b.Q.length);
 function pair(i,j,u,v){
  if(u.key===v.key)return true;
  if(opts[i].C.some(a=>v.mask.has(a))||opts[j].C.some(a=>u.mask.has(a)))return false;
  const J=u.Q.filter(a=>v.mask.has(a));
  if(!J.length)return true;
  const S=new Set(J);
  if(J.length<3||J.some(a=>A[a].filter(b=>S.has(b)).length!==2))return false;
  const Q=[J[0]],P=new Set(Q);for(let i=0;i<Q.length;i++)for(const b of A[Q[i]])if(S.has(b)&&!P.has(b)){P.add(b);Q.push(b);}
  return P.size===J.length;
 }
 let branches=0;const out=[];
 function go(v,S){
  if(++branches>50000){unknown=true;return;}
  if(v===opts.length){out.push(S);return;}
  for(const u of opts[v].Q){
   if(!S.every((x,j)=>pair(v,j,x,u)))continue;
   const next=[...S,u],unique=[...new Map(next.map(q=>[q.key,q])).values()];
   let ok=true;
   for(let i=0;i<unique.length&&ok;i++)for(let j=0;j<i&&ok;j++)for(let l=0;l<j&&ok;l++){
    const Q=unique[i].Q.filter(a=>unique[j].mask.has(a)&&unique[l].mask.has(a));
    if(Q.length&& (Q.length!==2||!A[Q[0]].includes(Q[1])))ok=false;
    for(let w=0;w<l&&ok;w++)if(Q.filter(a=>unique[w].mask.has(a)).length>1)ok=false;
   }
   if(ok)go(v+1,next);
   if(unknown||out.length>=16)return;
  }
 }
 go(0,[]);
 return {possible:out.length?true:unknown?null:false,report,total,branches,out};
}

const F=props(T).F,A=adjOf(F,T.length),P0=new Map;
for(const [k,q]of F)if(q.length===1){const i=q[0];if(!P0.has(i))P0.set(i,[]);P0.get(i).push(k.split(',').map(Number));}
const P=new Map([...P0].filter(([,r])=>r.length===1).map(([i,[q]])=>[i,q])),U=new Set(P.keys());
const data=[];
while(U.size){
 const C=[U.values().next().value];U.delete(C[0]);
 for(let i=0;i<C.length;i++)for(const j of A[C[i]])if(U.delete(j))C.push(j);
 const tip=T[C[0]].find(v=>!P.get(C[0]).includes(v)),truth=T.flatMap((q,i)=>q.includes(tip)?[i]:[]);
 const r=starCarriers(A,C);
 assert(!r.abort&&!r.unknown);
 const supported=r.out.filter(({Q,p})=>recoverBoundaryMarks(p.U,Q,P));
 assert.equal(supported.length,1);
 assert.equal(K(supported[0].Q),K(truth));
 data.push({ports:C.length,carrier:truth.length,planarCandidates:r.out.length,supported:supported.length});
}
assert.equal(data.length,6);
console.log(JSON.stringify(data));
