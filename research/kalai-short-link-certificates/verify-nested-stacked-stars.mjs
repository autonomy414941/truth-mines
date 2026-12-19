// Normalized 4-set comparison for stacked two-sphere dual candidates.
// Reject only certified obstructions, not all non-realizable candidates.
import assert from 'node:assert/strict';
const d=(a,b)=>a.filter(x=>b.includes(x)).length,k=t=>t.slice().sort((a,b)=>a-b).join(','),C=(a,n)=>n===0?[[]]:a.flatMap((v,i)=>C(a.slice(i+1),n-1).map(t=>[v,...t]));
const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>j!==i)).map(t=>[x,...t])):[[]];
function dual(F){const G=F.map(()=>[]);for(const [i,t]of F.entries())for(const[j,q]of F.entries())if(i<j&&d(t,q)===2){G[i].push(j);G[j].push(i)}return G;}
function canon(F){
 let best;const G=dual(F);
 for(const [i,f]of F.entries())for(const s of perm(f)){
  const M=new Map(s.map((x,i)=>[x,i])),Q=[i],S=new Set(Q),Z=[];
  for(const a of Q){
   Z.push(k(F[a].map(x=>M.get(x))));
   const N=G[a].map(b=>[b,F[b].filter(x=>F[a].includes(x)).map(x=>M.get(x)).sort((a,b)=>a-b)])
    .sort((a,b)=>a[1][0]-b[1][0]||a[1][1]-b[1][1]);
   for(const [b]of N)if(!S.has(b)){S.add(b);Q.push(b);for(const x of F[b])if(!M.has(x))M.set(x,M.size);}
  }
  const code=Z.sort().join('|');if(!best||code<best)best=code;
 }
 return best;
}
function rank(columns){
 const pivots=new Map();
 for(let c of columns)while(c){
  const h=c.toString(2).length;
  if(!pivots.has(h)){pivots.set(h,c);break;}
  c^=pivots.get(h);
 }
 return pivots.size;
}
function beta2(T){
 const F=[...new Set(T.flatMap(t=>C(t,3).map(k)))],E=[...new Set(T.flatMap(t=>C(t,2).map(k)))];
 const loc=new Map(E.map((e,i)=>[e,1n<<BigInt(i)]));
 const columns=F.map(f=>C(f.split(',').map(Number),2).reduce((a,e)=>a|loc.get(k(e)),0n));
 return F.length-T.length-rank(columns); // each tet has a unique free face
}
function reconstruct(F,cap=100000){
 const G=dual(F),tri=[],seen=new Set();
 for(let i=0;i<G.length;i++)for(const [j,l]of C(G[i],2))if(i<j&&i<l&&G[j].includes(l)){
  assert([i,j,l].every(x=>!seen.has(x)));tri.push([i,j,l]);[i,j,l].forEach(x=>seen.add(x));
 }
 const groups=tri.concat(G.flatMap((_,i)=>seen.has(i)?[]:[[i]]));
 const assigned=new Map(groups[0].map((x,i)=>[x,[[0,1,2,3],[0,1,3,4],[0,1,4,2]][i]]));
 let nodes=0,found=0,bad=null,discarded=0,early=0;
 const groupOrder=[0],known=new Set(groups[0]);
 while(groupOrder.length<groups.length){
  const candidates=groups.flatMap((Q,i)=>groupOrder.includes(i)?[]:[[i,Q.flatMap(a=>G[a].filter(b=>known.has(b))).length]]);
  candidates.sort((a,b)=>b[1]-a[1]||groups[b[0]].length-groups[a[0]].length);
  const [i,n]=candidates[0];assert(n>0);groupOrder.push(i);groups[i].forEach(x=>known.add(x));
 }
 function visit(j,n){
  if(++nodes>cap||bad)return;
  if(process.env.MARKED_PARTIAL_H2&&j>=3&&j<groups.length&&j%2===1&&beta2([...assigned.values()])>0){early++;return;}
  if(j===groups.length){
   const S=[...assigned.values()];
   if(!S[0].some(x=>S.every(t=>t.includes(x)))){
    if(beta2(S)===0)bad=S;else discarded++;
   }
   found++;return;
  }
  const Q=groups[groupOrder[j]],a=Q.findIndex(i=>G[i].some(j=>assigned.has(j)));
  const ord=[Q[a],...Q.filter((_,i)=>i!==a)], i=ord[0], t=assigned.get(G[i].find(j=>assigned.has(j)));
  const good=(x,t)=>[...assigned].every(([y,w])=>G[x].includes(y)?d(t,w)===3:d(t,w)<=2);
  for(const v of t)for(let x=0;x<=n;x++)if(!t.includes(x)){
   const B=t.filter(y=>y!==v).concat(x), N=n+Number(x===n);
   if(!good(i,B))continue;
   if(Q.length===1){assigned.set(i,B);visit(j+1,N);assigned.delete(i);continue;}
   for(const e of C(B,2)){
    const a=B.filter(y=>!e.includes(y));
    for(let z=0;z<=N;z++)if(!B.includes(z))for(let s=0;s<2;s++){
     const D=[B,[...e,a[s],z],[...e,a[1-s],z]];
     if(good(ord[1],D[1])&&good(ord[2],D[2])){
      ord.forEach((p,h)=>assigned.set(p,D[h]));visit(j+1,N+Number(z===N));ord.forEach(p=>assigned.delete(p));
     }
    }
   }
  }
 }
 visit(1,5);
 return {nodes,found,bad,discarded,early,timeout:nodes>cap};
}
let R=[[[0,1,2],[0,1,3],[0,2,3],[1,2,3]]];
for(let m=1;m<=Number(process.env.MARKED_STACK_MAX??6);m++){
 const M=new Map;
 for(const F of R)for(const [i,t] of F.entries()){
  const Z=F.filter((_,j)=>i!==j).concat(C(t,2).map(e=>[...e,3+m]));
  M.set(canon(Z),Z);
 }
 R=[...M.values()];
 if(process.env.MARKED_STACK_ONLY&&m!==Number(process.env.MARKED_STACK_ONLY))continue;
 const start=Number(process.env.MARKED_STACK_START??0), stop=Number(process.env.MARKED_STACK_STOP??R.length);
 const sample=R.slice(start,stop);
 let mx=0,bad=0,to=0,dropped=0,early=0,example=null;
 for(const F of sample){
  const r=reconstruct(F);mx=Math.max(mx,r.nodes);bad+=Number(!!r.bad);to+=Number(r.timeout);dropped+=r.discarded;early+=r.early;
  if(r.bad&&!example)example={F,patch:r.bad};
 }
 if(m<=6&&sample.length===R.length){
  assert.equal(R.length,[0,1,1,3,7,24,93][m]);
  assert.equal(bad,0);assert.equal(to,0);
 }
 console.log(JSON.stringify({m,shapes:R.length,checked:sample.length,mx,bad,to,dropped,early,example}));
}
