import assert from 'node:assert/strict';
const s=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[0],-a[1]], mul=(a,b)=>[a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1]];
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>j!==i)).map(t=>[x,...t])):[[]];
const ps=perm([0,1,2,3]).filter(q=>q.reduce((n,x,i)=>n+q.slice(i+1).filter(y=>x>y).length,0)%2===0),V=[];
for(let i=0;i<4;i++)for(const z of [2,-2])V.push(Array.from({length:4},(_,j)=>[i===j?z:0,0]));
for(let i=0;i<16;i++)V.push(Array.from({length:4},(_,j)=>[i>>j&1?1:-1,0]));
const b=[[0,0],[1,0],[0,1],[-1,1]];
for(const p of ps)for(let l=0;l<8;l++)V.push(p.map(i=>i&&((l>>(i-1))&1)?neg(b[i]):b[i]));
const key=x=>x.flat().join(','),idx=new Map(V.map((x,i)=>[key(x),i]));
const qp=(a,b)=>{const M=Array.from({length:4},()=>[0,0]);for(let i=0;i<4;i++)for(let j=0;j<4;j++){
let k=i^j,z=mul(a[i],b[j]);if(i&&j&&(i===j||(i%3)+1!==j))z=neg(z);M[k]=s(M[k],z);
}return M.map(x=>x.map(y=>y/2));};
const A=V.map(x=>V.map(y=>idx.get(key(qp(x,y)))));assert(A.every(q=>new Set(q).size===120&&!q.includes(undefined)));

const K=x=>x.slice().sort((a,b)=>a-b).join(",");
const C=(a,n)=>n===0?[[]]:a.flatMap((x,i)=>C(a.slice(i+1),n-1).map(t=>[x,...t]));
function spread(R,A){
 const T=[],X=new Map(), id=[],index=[];
 for(let o=0;o<R.length;o++)for(let h=0;h<A.length;h++){
  const t=R[o].map(v=>A[h][v]).sort((a,b)=>a-b),k=K(t);
  if(X.has(k))throw Error('not free/distinct tetrahedra');
  X.set(k,T.length);id.push([o,h]);T.push(t);
 }
 const F=new Map,E=new Map;
 for(let i=0;i<T.length;i++){
  for(const f of C(T[i],3)){const k=K(f);if(!F.has(k))F.set(k,[]);F.get(k).push(i);}
  for(const f of C(T[i],2)){const k=K(f);if(!E.has(k))E.set(k,[]);E.get(k).push(i);}
 }
 if([...F.values()].some(q=>q.length!==2))throw Error('not closed');
 return {T,X,id,F,E};
}
function orbitMoves(R,A){
 const {T,id,F,E}=spread(R,A),seen=new Set(),moves=[];
 for(const [k,q] of F){
  if(!q.some(i=>id[i][1]===0))continue;
  const f=k.split(',').map(Number),ab=q.flatMap(i=>T[i].filter(v=>!f.includes(v))), or=q.map(i=>id[i][0]);
  if(or[0]===or[1]||E.has(K(ab)))continue;
  const p=A.map(a=>K(ab.map(v=>a[v])));if(new Set(p).size!==A.length)continue;
  const sig='+'+p.slice().sort()[0];if(seen.has(sig))continue;seen.add(sig);
  const add=C(f,2).map(e=>[...e,...ab]),next=R.filter((_,i)=>!or.includes(i)).concat(add);
  moves.push({sign:1,k,next});
 }
 for(const [k,q] of E)if(q.length===3&&q.some(i=>id[i][1]===0)){
  const e=k.split(',').map(Number),abc=[...new Set(q.flatMap(i=>T[i]))].filter(v=>!e.includes(v)),or=q.map(i=>id[i][0]);
  if(abc.length!==3||F.has(K(abc))||new Set(or).size!==3)continue;
  const p=A.map(a=>K(abc.map(v=>a[v])));if(new Set(p).size!==A.length)continue;
  const sig='-'+p.slice().sort()[0];if(seen.has(sig))continue;seen.add(sig);
  const add=e.map(v=>[v,...abc]),next=R.filter((_,i)=>!or.includes(i)).concat(add);
  moves.push({sign:-1,k,next});
 }
 return moves;
}


function qdata(R,A){
 const {T,X,id,F,E}=spread(R,A);
 const out=[];
 for(const [a,t] of R.entries())for(let i=0;i<4;i++){
  const f=t.filter((_,k)=>k!==i),q=F.get(K(f)), n=q.find(w=>w!==a*A.length);
  const [b,h]=id[n],u=R[b].map(x=>A[h][x]);
  const j=u.findIndex(x=>!f.includes(x));
  if(a>b||(a===b&&i>j))continue;
  const pa=[0,1,2,3].filter(x=>x!==i),pb=pa.map(i=>u.indexOf(t[i]));
  const short=C(pa,2).filter(e=>E.get(K(e.map(x=>t[x]))).length<=5).map(e=>e.map(x=>pa.indexOf(x)));
  const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]].filter(p=>short.every(e=>K(e)===K(e.map(x=>p[x]))));
  out.push({a,b,h,i,j,pa,pb,short,perms});
 }
 return out;
}


function solveEquiv(x,R,cap=1000000){
 const {A}=x, d=qdata(R,A), {T,F}=spread(R,A),q=A.length,n=T.length;
 const wanted=new Set([...F.values()].map(K));
 const g=d.map((u,k)=>({u,k})).sort((a,b)=>a.u.perms.length-b.u.perms.length);
 const c={branches:0,pruned:0,complete:0,good:0,nonid:0}, hits=[];
 const P=Array.from({length:4*n},(_,i)=>i),L=P.map(i=>new Set([i>>2])),trail=[];const root=v=>P[v]===v?v:root(P[v]);
 function join(a,b){a=root(a);b=root(b);if(a===b)return true;
  if(L[a].size<L[b].size)[a,b]=[b,a];
  for(const x of L[b])if(L[a].has(x))return false;
  for(const x of L[b])L[a].add(x);P[b]=a;trail.push([a,b]);return true;
 }
 function undo(n){while(trail.length>n){const[a,b]=trail.pop();P[b]=b;for(const i of L[b])L[a].delete(i);}}
 const I=[];
 function visit(j){
  if(c.branches>=cap)return;
  if(j===g.length){
   c.complete++;const H=Array.from({length:T.length},(_,i)=>[0,1,2,3].map(k=>root(4*i+k)));
   if(new Set(H.map(K)).size!==H.length)return;
   const E=new Map;for(let i=0;i<H.length;i++)for(const f of C(H[i],3)){const k=K(f);if(!E.has(k))E.set(k,[]);E.get(k).push(i);}
   if(E.size!==wanted.size||[...E.values()].some(e=>e.length!==2||!wanted.has(K(e))))return;
   c.good++;if(I.some(v=>v)){c.nonid++;hits.push({I:I.slice(),V:new Set(H.flat()).size,H});}
   return;
  }
  const {u,k}=g[j];
  for(let i=0;i<u.perms.length;i++){
   if(++c.branches>cap)return;const P=u.perms[i],pos=trail.length;
   let good=true;
   for(let h=0;h<q&&good;h++){
    const a=4*(q*u.a+h),b=4*(q*u.b+A[h][u.h]);
    for(let s=0;s<3;s++)if(!join(a+u.pa[s],b+u.pb[P[s]])){good=false;break;}
   }
   if(good){I[k]=i;visit(j+1);}else c.pruned++;
   undo(pos);
  }
 }
 visit(0);
 return {c,hits,cap:c.branches>cap,prod:d.reduce((s,x)=>s*x.perms.length,1)};
}

const N=V.map(a=>V.flatMap((b,i)=>{const d=a.reduce((d,x,j)=>s(d,mul(x,b[j])),[0,0]);return d[0]===0&&d[1]===2?[i]:[]}));
const T=[];for(let i=0;i<120;i++)for(const j of N[i])if(j>i)for(const k of N[i])if(k>j&&N[j].includes(k))for(const l of N[i])if(l>k&&N[j].includes(l)&&N[k].includes(l))T.push([i,j,k,l]);
assert.equal(T.length,600);
function det(M){
 if(M.length===0)return [1,0];
 return M[0].reduce((a,b,k)=>s(a,mul(k%2?neg(b):b,det(M.slice(1).map(r=>r.filter((_,j)=>j!==k))))),[0,0]);
}
function sign([u,v]){
 const a=2*u+v,b=v;
 if(!a)return Math.sign(b);if(!b||Math.sign(a)===Math.sign(b))return Math.sign(a);
 return a*a>5*b*b?Math.sign(a):Math.sign(b);
}
const U=V.map(x=>x.concat([[1,0]]));
for(const t of T){
 const M=t.map(i=>U[i]);
 const n=Array.from({length:5},(_,j)=>{const b=det(M.map(r=>r.filter((_,k)=>j!==k)));return j%2?neg(b):b;});
 const signs=U.map(p=>sign(p.reduce((r,x,j)=>s(r,mul(x,n[j])),[0,0])));
 const inside=signs.filter((_,i)=>!t.includes(i));
 assert(inside[0]!==0&&inside.every(v=>v===inside[0]));
}
const L=new Map(T.map((t,i)=>[K(t),i])), seen=new Set();let R=[];
for(const [i,t]of T.entries())if(!seen.has(i)){
 R.push(t);
 for(const a of A){const j=L.get(K(t.map(v=>a[v])));assert(j!==undefined&&!seen.has(j));seen.add(j);}
}
assert.equal(R.length,5);assert.equal(spread(R,A).X.size,600);
for(const f of ['0,72,76','0,72,88','72,76,80']){
 const q=orbitMoves(R,A).find(m=>m.sign===1&&m.k===f);assert(q);R=q.next;
}
const hard=process.argv.includes('--hard');
if(hard){
 const q=orbitMoves(R,A).find(m=>m.sign===-1&&m.k==='15,81');assert(q);R=q.next;
}
const Z=spread(R,A);assert.equal(Z.T.length,hard?840:960);
if(process.argv.includes('--chart'))console.log(JSON.stringify({A,T:Z.T}));
else if(process.argv.includes('--emit'))for(const t of Z.T)console.log(t.join(' '));
else {
 const y=solveEquiv({A},R);
 assert.equal(y.prod,hard?147456:49152);
 assert(!y.cap&&y.c.complete===1&&y.c.good===1&&y.c.nonid===0);
 console.log({facets:Z.T.length, quotientFacets:R.length, ...y.c});
}
