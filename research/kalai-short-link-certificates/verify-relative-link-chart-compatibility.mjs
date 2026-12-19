import assert from 'node:assert/strict';
import fs from 'node:fs';
import {solve} from './verify-relative-short-homology.mjs';
import {T,props} from './verify-solid-torus-rotation-calibration.mjs';
const P=JSON.parse(fs.readFileSync(new URL('./uncapped-40-link-chart-survivor.json',import.meta.url),'utf8'));
const families=[];
const weak=solve(P,{onRoutes:F=>families.push(F)});
assert.equal(weak.verdict,'survivor');assert.equal(weak.rank,7);assert.equal(weak.classes.length,3);assert.equal(families.length,1);
const paths=families[0];
const n=P.L.length, F=new Map();for(let t=0;t<n;t++){for(const k of P.B[t])F.set(k,[[t]]);for(const v of P.L[t])if(t<v)F.set(t+','+v,[[t],[v]]);}
const known=P.B.map(x=>new Set(x.flatMap(y=>y.split(',').map(Number))));
for(const [e,L]of paths)for(const u of L)for(const x of e)known[u].add(Number(x));
function candidates(v){
 const T=P.B.flatMap((b,i)=>b.filter(f=>f.split(',').map(Number).includes(v)).map(f=>[i,f.split(',').map(Number)]));
 const initial=Array(n).fill(-1),deg=P.B.map(L=>3-L.filter(f=>f.split(',').map(Number).includes(v)).length);
 for(let u=0;u<n;u++){if(known[u].has(v))initial[u]=1;else if(P.B[u].length||known[u].size===3)initial[u]=0;}
 const fixed=initial.flatMap((x,i)=>x===1?[i]:[]);
 let seen=0,capped=false,completions=[],trivial=0,threeConn=0;
 function visit(S){
  if(++seen>25000){capped=true;return;}
  for(let change=true;change;){
   change=false;
   for(let i=0;i<n;i++)if(S[i]!==0){
    const D=P.L[i],a=D.filter(u=>S[u]===1).length,U=D.filter(u=>S[u]===-1);
    if(a>deg[i]||a+U.length<deg[i]){if(S[i]===1)return;S[i]=0;change=true;continue;}
    if(S[i]===1&&U.length&&(a===deg[i]||a+U.length===deg[i])){
     U.forEach(u=>S[u]=a===deg[i]?0:1);change=true;
    }
   }
   const reached=new Set([T[0][0]]);for(const u of reached)for(const w of P.L[u])if(S[w]!==0)reached.add(w);
   for(let i=0;i<n;i++)if(!reached.has(i)){if(S[i]===1)return;if(S[i]===-1){S[i]=0;change=true;}}
  }
  const x=S.findIndex((a,i)=>a===-1&&P.L[i].some(j=>S[j]===1));
  if(x<0){
   trivial++;
   const U=S.flatMap((c,i)=>c===1?[i]:[]),G=U.map(i=>P.L[i].filter(j=>S[j]===1).map(j=>U.indexOf(j)));
   for(const [i,[u,f]]of T.entries()){
    G[U.indexOf(u)].push(U.length+i);
    G.push([U.indexOf(u),...T.flatMap(([,h],j)=>i!==j&&f.filter(a=>h.includes(a)).length===2?[U.length+j]:[])]);
   }
   if(G.some(r=>r.length!==3))throw Error('non cubic');
   for(let a=0;a<G.length;a++)for(let b=0;b<a;b++){
    const r=G.findIndex((_,i)=>i!==a&&i!==b), C=new Set([r]);
    for(const u of C)for(const w of G[u])if(w!==a&&w!==b)C.add(w);
    if(C.size!==G.length-2)return;
   }
   threeConn++;completions.push(U);return;
  }
  for(const k of [0,1]){const D=S.slice();D[x]=k;visit(D);}
 }
 visit(initial);
 return {v,fixed,seen,capped,trivial,threeConn,completions};
}

function chart(P,v,U){
 const index=new Map(U.map((t,i)=>[t,i])),n=U.length, ports=P.B.flatMap((L,t)=>L.filter(f=>f.split(',').map(Number).includes(v)).map(f=>({t,F:f.split(',').map(Number),f})));
 const I=[ports[0]];for(let k=1;k<6;k++){const a=I.at(-1),b=ports.find(x=>!I.includes(x)&&x.F.filter(z=>a.F.includes(z)).length===2);if(!b)throw Error('ring');I.push(b);}
 const T=U.map(t=>P.L[t].filter(u=>index.has(u)).map(u=>index.get(u)));
 for(const [i,b]of I.entries()){
  T[index.get(b.t)].push(n+i);T.push([n+(i+5)%6,n+(i+1)%6,index.get(b.t)]);
 }
 if(T.some(A=>A.length!==3))throw Error('cubic');
 const Z=T.flatMap((A,i)=>A.map(j=>3*j+T[j].indexOf(i))),step=Z.map(a=>3*Math.floor(a/3)+(a+1)%3),d=Array(Z.length).fill(-1);
 let tested=0;
 function get(){
  if(++tested>700000)return undefined;
  d.fill(-1);const R=[];
  for(let i=0;i<d.length;i++)if(d[i]===-1){let a=i,Q=[];
   while(d[a]===-1){d[a]=R.length;Q.push(a);a=step[a];}
   R.push(Q);
  }
  return R.length===T.length/2+2?R:null;
 }
 function emb(k){
  if(k===n)return get();
  let a=emb(k+1);if(a!==null)return a;
  for(let i=0;i<3;i++)step[Z[3*k+i]]=3*k+(i+2)%3;
  a=emb(k+1);
  for(let i=0;i<3;i++)step[Z[3*k+i]]=3*k+(i+1)%3;
  return a;
 }
 const faces=emb(0);if(!faces)return {failed:faces===null?'nonplanar':'cap'};
 // Independently verify that the 3-connected planar map has exactly
 // the peripheral face boundaries (Tutte). This tests the rotation chart
 // without relying on its family of depth-first choices.
 const peripheral=[];
 for(let r=0;r<T.length;r++)(function go(D){
  const u=D.at(-1);
  if(D.length>=3&&T[u].includes(r)){
   if(D[1]<u){
    const first=T.findIndex((_,v)=>!D.includes(v));
    if(first>=0){
     const V=new Set([first]);for(const v of V)for(const w of T[v])if(!D.includes(w))V.add(w);
     if(V.size===T.length-D.length)peripheral.push(D.slice().sort((a,b)=>a-b).join(','));
    }
   }
   return;
  }
  for(const v of T[u])if(v>r&&!D.includes(v)&&!D.slice(1,-1).some(w=>T[w].includes(v)))go([...D,v]);
 })([r]);
 const embedded=faces.map(L=>L.map(i=>Math.floor(i/3)).sort((a,b)=>a-b).join(','));
 assert.deepEqual(peripheral.sort(),embedded.sort());
 const apex=faces.findIndex(L=>L.length===6&&L.every(w=>Math.floor(w/3)>=n));
 if(apex<0)throw Error('missing cap face');
 const names=faces.map((_,i)=>'v'+v+'f'+i);
 for(let i=0;i<6;i++){
  const a=n+i,b=n+(i+1)%6;
  const x=3*a+T[a].indexOf(b),y=Z[x], F=faces.findIndex((L,j)=>j!==apex&&(L.includes(x)||L.includes(y)));
  if(F<0)throw Error('gap missing');
  const w=I[i].F.find(w=>w!==v&&I[(i+1)%6].F.includes(w));
  names[F]='b'+w;
 }
 const out=[];
 for(let i=0;i<n;i++){
  const t=U[i], all=P.L[t].map(u=>'t'+u).concat(P.B[t].map(f=>'p'+f));
  const internal=T[i].map(u=>u<n?'t'+U[u]:'p'+I[u-n].f);
  const outside=all.filter(a=>!internal.includes(a));
  if(outside.length!==1)throw Error('center');
  out.push([t,outside[0],'b'+v]);
  for(const [j,L]of faces.entries()){
   const p=L.findIndex(z=>Math.floor(z/3)===i);if(p<0)continue;
   const prev=L[(L.length+p-1)%L.length],s0=L[p]%3,s1=Z[prev]%3;
   const k=3-s0-s1;if(k<0||k>2||s0===s1)throw Error('facet corners');
   out.push([t,internal[k],names[j]]);
  }
 }
 return {out,tested,raw:faces.length,faceData:{faces,names,T,U,n,ports:I}};
}
function reconstruct(P,L,keepApart=[]){
 const n=P.L.length, parent=new Map(), find=x=>{if(!parent.has(x))parent.set(x,x);while(parent.get(x)!==x)x=parent.get(x);return x;};
 const union=(a,b)=>{const A=find(a),B=find(b);if(A!==B)parent.set(B,A);};
 const tagged=[],adj=new Map();
 const connect=(u,v)=>{if(!adj.has(u))adj.set(u,[]);adj.get(u).push(v);};
 for(const v of L){
  if(v.failed)return v;
  for(const [t,face,label]of v.out){const k='s'+t+'-'+face;union(k,label);connect(k,label);connect(label,k);tagged.push([v,t,face,label]);}
 }
 for(let i=0;i<7;i++)for(let j=0;j<i;j++)if(find('b'+i)===find('b'+j))return {reason:'boundary distinctness',labels:[i,j]};
 for(const [v]of tagged){
  const M=new Map();
  for(const [t,k,a]of v.out){const r=find(a);if(M.has(r)&&M.get(r)!==a){const b=M.get(r),Q=new Set([b]),prev=new Map();for(const u of Q)for(const w of adj.get(u)??[])if(!Q.has(w)){Q.add(w);prev.set(w,u);}const path=[a];while(path.at(-1)!==b)path.push(prev.get(path.at(-1)));return {reason:'distinct vertices in a fixed boundary link',tokens:[b,a],path};}M.set(r,a);}
 }
 const T=P.L.map((row,i)=>[...row.map(t=>'t'+t),...P.B[i].map(f=>'p'+f)].map(f=>find('s'+i+'-'+f)));
 for(let u=0;u<n;u++){
  if(new Set(T[u]).size!==4)return {reason:'repeated corner',u};
  for(let v=0;v<u;v++){
   const I=T[u].filter(a=>T[v].includes(a));
   if(I.length>3||!P.L[u].includes(v)&&I.length===3)return {reason:'extra adjacency',u,v,I};
  }
 }
 return {reason:null,T};
}
const count=Array.from({length:7},(_,i)=>candidates(i));
assert(count.every(z=>!z.capped&&z.trivial===z.threeConn));
assert.deepEqual(count.map(z=>z.completions.length),[2,1,1,1,1,1,1]);
function tip(A,t,mark){
 const r=A.out.find(([u,k])=>u===t&&k==='p'+mark);
 assert(r);return r[2];
}
for(const U of count[0].completions){
 const choices=count.map(z=>z.completions[0]);choices[0]=U;
 const C=choices.map((Q,v)=>chart(P,v,Q));
 assert(C.every(z=>z.out));
 const witness=reconstruct(P,C);
 assert.equal(witness.reason,'distinct vertices in a fixed boundary link');
 assert.equal(tip(C[6],0,'3,4,6'),tip(C[6],5,'0,2,6'));
 assert.equal(tip(C[3],0,'3,4,6'),tip(C[3],4,'0,1,3'));
 assert.notEqual(tip(C[0],4,'0,1,3'),tip(C[0],5,'0,2,6'));
 console.log({sizeOfVertexZeroDisk:U.length,proof:witness.path});
}
// Each inferred token in the positive calibration must name exactly the
// vertex opposite the indicated actual face of its real tetrahedron.
const H=props(T);
for(let v=0;v<7;v++){
 const U=T.flatMap((S,i)=>S.includes(v)?[i]:[]);
 const A=chart(H,v,U);
 assert(A.out);
 const labels=new Map();
 for(const [t,slot,w]of A.out){
  const S=slot[0]==='p'?slot.slice(1).split(',').map(Number):T[Number(slot.slice(1))];
  const q=T[t].filter(u=>!S.includes(u));assert.equal(q.length,1);
  if(w[0]==='b')assert.equal(Number(w.slice(1)),q[0]);
  if(labels.has(w))assert.equal(labels.get(w),q[0]);else labels.set(w,q[0]);
 }
 assert.equal(labels.size,new Set(labels.values()).size);
}
console.log('all reconstructed port corners checked on the genuine 40-tetrahedron calibration');
function faceGuard(A,t,mark){
 const token=A.out.find(([u,w])=>u===t&&w==='p'+mark)[2],{faces,names,T,U,n}=A.faceData;
 const idx=names.indexOf(token);if(idx<0)throw Error('tip');
 const C=faces[idx].map(h=>Math.floor(h/3)), D=new Set(C), E=new Map(), spokes=new Set();
 const key=(a,b)=>a<b?a+','+b:b+','+a;
 function edge(a,b){E.set(key(a,b),[a,b]);}
 for(let i=0;i<C.length;i++){const a=C[i],b=C[(i+1)%C.length];edge(a,b);
  const W=T[a].filter(v=>!D.has(v));if(W.length!==1)throw Error('core not peripheral');
  edge(a,W[0]);spokes.add(W[0]);
 }
 const root=[...spokes][0],Q=new Set([root]),parent=new Map();
 for(const u of Q)for(const w of T[u])if(!D.has(w)&&!Q.has(w)){Q.add(w);parent.set(w,u);}
 for(const t of spokes){if(!Q.has(t))throw Error('nonseparating');for(let u=t;u!==root;u=parent.get(u))edge(u,parent.get(u));}
 const edges=[],occup=new Set();
 for(const [a,b]of E.values()){
  if(a<n)occup.add(U[a]);if(b<n)occup.add(U[b]);
  if(a<n&&b<n)edges.push(key(U[a],U[b]));
 }
 return {token,cycleLength:C.length,edges,vertices:[...occup].sort((a,b)=>a-b)};
}

// Conditional support for the three link statements. The guards list
// positive carrier membership as well as internal graph edges.
for(const [i,U]of count[0].completions.entries()){
 const choices=count.map(z=>z.completions[0]);choices[0]=U;
 const A=choices.map((Q,v)=>chart(P,v,Q));
 const W=[faceGuard(A[0],5,'0,2,6'),faceGuard(A[6],5,'0,2,6'),faceGuard(A[3],0,'3,4,6')];
 const edges=new Set(W.flatMap(x=>x.edges));
 assert.equal(edges.size,[35,38][i]);
 console.log('conditional peripheral proof edge support',edges.size);
}
