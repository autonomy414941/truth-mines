// Independent finite kernel, no external dependencies.
const rotations=(A,v)=>{let E=A.flatMap((t,i)=>t.includes(v)?[{x:t.filter(y=>y!==v)[0],y:t.filter(y=>y!==v)[1],i,flip:t.indexOf(v)%2}]:[]),V=[...new Set(E.flatMap(e=>[e.x,e.y]))].sort((a,b)=>a-b),L=new Map(V.map(x=>[x,E.filter(e=>e.x===x||e.y===x).map(e=>e.x===x?e.y:e.x)])),q=[V[0]];for(let x of q)for(let y of L.get(x))if(!q.includes(y))q.push(y);let all=[];if(q.length<V.length)return null;
function visit(k,R){if(k===V.length){let D=new Map,n=0;for(let {x,y}of E)for(let[a,b]of [[x,y],[y,x]]){if(D.has(a+"/"+b))continue;let z=[a,b];while(!D.has(z.join("/"))){let[u,v]=z,t=R.get(v);D.set(z.join("/"),n);z=[v,t[(t.indexOf(u)+1)%t.length]];}n++;}if(V.length-E.length+n!==2)return;let C=E.map(({x,y,i,flip})=>[i,...(flip?[D.get(y+"/"+x),D.get(x+"/"+y)]:[D.get(x+"/"+y),D.get(y+"/"+x)])]);let M=new Map;let Q=C.map(([i,a,b])=>[i,...[a,b].map(z=>M.get(z)??(M.set(z,M.size),M.get(z)))]);if(!all.some(y=>JSON.stringify(Q)===JSON.stringify(y)))all.push(Q);return;}let x=V[k],g=L.get(x),a=g[0];function perm(P){if(P.length===g.length){R.set(x,P);visit(k+1,R);return;}for(let b of g)if(!P.includes(b))perm([...P,b]);}perm([a]);}visit(0,new Map);return all;};
const refine=(A,v,f)=>{let E=A.flatMap((t,i)=>t.includes(v)?[{e:t.filter(x=>x!==v),i}]:[]),V=[...new Set(E.flatMap(x=>x.e))],group=[];for(let x of V)if(!group.some(q=>q.includes(x))){let q=[x];for(let y of q)for(let {e}of E)if(e.includes(y))for(let z of e)if(!q.includes(z))q.push(z);group.push(q);}if(group.length===1)return f(A,v);if(group.length!==2)return null;let D=group.map(G=>E.filter(({e})=>G.includes(e[0])).map(({i})=>i)),O=D.map(C=>f(C.map(i=>A[i]),v).map(R=>R.map(([j,a,b])=>[C[j],a,b]))),ans=[];for(let X of O[0])for(let Y of O[1]){let a=Math.max(...X.flatMap(([i,j,k])=>[j,k]))+1,b=Math.max(...Y.flatMap(([i,j,k])=>[j,k]))+1;ans.push([...X,...Y.map(([k,x,y])=>[k,a+x,a+y])]);}return ans;};
const tryAssignments=(A,f)=>{let O=[...new Set(A.flat())].map(v=>[v,f(A,v)]);if(O.some(x=>!x[1]))return null;let n=0,good=0,weak=0,max=0,eg;function collect(k,S){if(k<O.length){let [v,R]=O[k];for(let q of R)collect(k+1,[...S,[v,q]]);return;}n++;let H=new Map,idx=0;for(let[v,Z]of S){let R=new Map;for(let[i,a,b]of Z)for(let [s,k]of [a,b].entries()){if(!R.has(k))R.set(k,idx++);H.set(i+"/"+v+"/"+s,R.get(k));}}let B=A.map((t,i)=>[0,1].map(s=>t.map(v=>H.get(i+"/"+v+"/"+s)))),D=B.flatMap(J=>J.flatMap(([a,b,c])=>[[a,b],[a,c],[b,c]])),U=Array.from({length:idx},(_,i)=>i),state=0;let root=x=>{while(U[x]!==x)x=U[x];return x;};function go(i,P){state++;if(i===A.length){weak++;if(new Set(B.map(([t])=>t.map(root).sort((a,b)=>a-b).join())).size===A.length){good++;eg??={S,P};}return;}let [a,b]=B[i];for(let p of [[1,0,2],[2,1,0],[0,2,1],[1,2,0],[2,0,1]]){let r=[];for(let j=0;j<3;j++){let x=root(a[j]),y=root(b[p[j]]);if(x!==y){U[x]=y;r.push(x);}}if(D.every(([x,y])=>root(x)!==root(y))&&new Set(B.map(([t])=>t.map(root).sort((a,b)=>a-b).join())).size===A.length)go(i+1,[...P,p]);for(let x of r.reverse())U[x]=x;}}go(0,[]);max=Math.max(max,state);}collect(0,[]);return {n,good,weak,max,eg};};
const max=12,O=new Map();
let visited=0;
const key=A=>A.map(t=>t.join(",")).sort().join("/");
function grow(A,n){
  visited++;
  const E=new Map,K=new Set(A.map(t=>t.join()));
  for(const t of A)for(let j=0;j<3;j++){const e=t.filter((_,i)=>i!==j),k=e.join();E.set(k,{e,count:(E.get(k)?.count??0)+1});}
  const free=[...E.values()].filter(q=>q.count===1).sort((a,b)=>a.e.join().localeCompare(b.e.join()));
  if(!free.length){const k=A.length+"/"+n;if(!O.has(k))O.set(k,new Map);O.get(k).set(key(A),A);}
  if(A.length===max||free.length>3*(max-A.length)||n>max)return;
  const todo=new Map;
  for(const {e} of (free.length?[free[0]]:E.values()))for(let v=0;v<=n;v++)if(!e.includes(v)){
    const t=[...e,v].sort((a,b)=>a-b),k=t.join();
    if(!K.has(k))todo.set(k,{t,v});
  }
  for(const {t,v} of todo.values())grow([...A,t],Math.max(n,v+1));
}
grow([[0,1,2]],3);
let nOrbits=0,cases=0;
for(const [size,L] of O){
  const n=+size.split("/")[1], representatives=[];
  while(L.size){
    const A=L.values().next().value;
    function orbit(p,m){if(p.length===n){L.delete(key(A.map(t=>t.map(i=>p[i]).sort((a,b)=>a-b))));return;}for(let i=0;i<n;i++)if(!(m>>i&1))orbit([...p,i],m|1<<i);}
    orbit([],0);representatives.push(A);
  }
  let tested=0;
  for(const A of representatives){const z=tryAssignments(A,(Q,v)=>refine(Q,v,rotations));if(!z||z.good)throw Error(JSON.stringify({A,z}));tested+=z.n;}
  nOrbits+=representatives.length;cases+=tested;
  console.log(JSON.stringify({size,orbits:representatives.length,tested}));
}
console.log(JSON.stringify({visited,nOrbits,cases,maximumExcluded:max}));
