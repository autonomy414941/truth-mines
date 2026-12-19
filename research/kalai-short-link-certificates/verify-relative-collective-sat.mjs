import { K, del, graph, moves, init, P, synth } from './verify-relative-cone-sat.mjs';
function collective(S,W,{limit=1,free=false}={}){
 const {T}=S,N=T.length,Z=4*N+7,B=graph(T).F,cs=[];
 const edge=q=>q.map(([a,i])=>4*a+i).sort((a,b)=>a-b).join(',');
 const V=new Map();
 const addProfile=(F,i)=>{
 const keys=new Set();
 for(const [k,q]of F)if(q.length===2){const e=edge(q);keys.add(e);if(!V.has(e))V.set(e,{q,e});}
 return keys;
 };
 const E0=addProfile(B,-1),cases=W.map((w,i)=>addProfile(w.Y,i));
 let vars=0;const fresh=()=>++vars,sw=cases.map(fresh);
 if(!free)cs.push(sw);
 const ub=(W,cap,add=[])=>{
  let old=[];
  for(const w of W){const next=Array.from({length:cap},fresh);
   cs.push([...add,-w,next[0]]);
   for(let k=0;k<old.length;k++){cs.push([...add,-old[k],next[k]]);if(k+1<cap)cs.push([...add,-w,-old[k],next[k+1]]);else cs.push([...add,-w,-old[k]]);}
   old=next;
  }
 };
 if(free){
  const act=S.A,T=S.T,I=new Map(T.map((t,i)=>[K(t),i])),A=T.flatMap(t=>{const u=t.map(v=>act[v]),i=I.get(K(u));return u.map(v=>4*i+T[i].indexOf(v));});
  const lists=Array.from({length:4*N},()=>[]);
  for(const e of V.values())e.active=fresh();
  for(const [k,e]of V){
   const [a,b]=k.split(',').map(Number);lists[a].push(e.active);lists[b].push(e.active);
   const r=V.get(K([A[a],A[b]]));
   if(!r)throw Error("orbit of possible edge missing");
   if(r.active!==e.active)cs.push([-r.active,e.active],[-e.active,r.active]);
  }
  for(const L of lists)if(L.length){cs.push(L);if(L.length>1)ub(L,1);}
  const remove=[...E0].map(k=>-V.get(k).active);
  cs.push(remove);if(limit>0)ub(remove,limit);
 }else{
  if(limit>0)ub(sw,limit);
  for(const [k,e]of V){
   e.active=fresh();
   const on=E0.has(k),affected=cases.flatMap((w,i)=>w.has(k)!==on?[sw[i]]:[]);
   if(on){
    for(const x of affected)cs.push([-x,-e.active]);
    cs.push([e.active,...affected]);
    if(limit!==1)ub(affected,1);
   }else{
    for(const x of affected)cs.push([-x,e.active]);
    cs.push([-e.active,...affected]);
   }
  }
 }
 const byPair=new Map();
 for(const {q,active}of V.values()){
 const k=K(q.map(([i])=>i));
 if(!byPair.has(k))byPair.set(k,[]);
 byPair.get(k).push(active);
 }
 for(const W of byPair.values())if(W.length>1)ub(W,1);
 const eq=Array.from({length:Z},()=>Array(Z).fill(0)),co=Array.from({length:Z},()=>Array(Z).fill(0)),E=T.map((_,i)=>[0,1,2,3].map(j=>4*i+j));
 for(let a=0;a<Z;a++)for(let b=0;b<a;b++){eq[a][b]=eq[b][a]=fresh();}
 for(const q of [...E,Array.from({length:7},(_,i)=>4*N+i)])for(const a of q)for(const b of q)if(b<a){co[a][b]=co[b][a]=fresh();cs.push([-eq[a][b]]);}
 const width=Math.ceil(Math.log2(Z)), ids=Array.from({length:Z},()=>Array.from({length:width},fresh));
 for(let a=4*N;a<Z;a++)for(let j=0;j<width;j++)cs.push([((a-4*N)>>j)&1?ids[a][j]:-ids[a][j]]);
 for(let a=0;a<Z;a++)for(let b=0;b<a;b++){
  const w=eq[a][b], diff=[];
  for(let j=0;j<width;j++){
   const x=ids[a][j],y=ids[b][j],d=fresh();
   cs.push([x,y,-d],[-x,-y,-d],[x,-y,d],[-x,y,d],[-w,-d]);
   diff.push(d);
  }
  cs.push([w,...diff]);
 }
 const o=T.map(fresh);
 for(let i=0;i<N;i++)for(let j=0;j<i;j++){
 const lits=E[i].flatMap(a=>E[j].map(b=>eq[a][b])), flags=byPair.get(K([i,j]))??[];
 if(flags.length){ub(lits,3);ub(lits,2,flags);}else ub(lits,2);
 }
 for(const q of E)for(let i=0;i<4;i++){const [a,b,c]=del(q,i),x=co[a][b],y=co[b][c],z=co[c][a];cs.push([x,y,-z],[x,-y,z],[-x,y,z],[-x,-y,-z]);}
 for(let a=4*N;a<Z;a++)for(let b=4*N;b<a;b++){let x=a-4*N,y=b-4*N,w=((y-x+10)%7)-3;cs.push([((w-(y-x))/7)&1?co[a][b]:-co[a][b]]);}
 const ori=new Map();for(let x=0;x<7;x++)for(const h of [1,2]){const f=h===1?[x,(x+1)%7,(x+3)%7]:[x,(x+3)%7,(x+2)%7];ori.set(K(f),parity3(f));}
 const modes=[];
 function place(q,labels,active){
 const [[a,i],[b,j]=[]]=q,U=del(E[a],i),W=labels?labels.map(x=>4*N+x):del(E[b],j),us=P.map(fresh);
 cs.push(active?[-active,...us]:us);
 for(let k=0;k<6;k++){
  const u=us[k],p=P[k],Q=U.map((x,i)=>[x,W[p[i]]]);modes.push([u,Q,active, a,i,b,j,p]);
  if(active)cs.push([-u,active]);for(let j=0;j<k;j++)cs.push([-u,-us[j]]);
  for(const [x,y]of Q)cs.push([-u,eq[x][y]]);
  for(let u0=0;u0<3;u0++)for(let v=0;v<u0;v++){const x=co[Q[u0][0]][Q[v][0]],y=co[Q[u0][1]][Q[v][1]];cs.push([-u,-x,y],[-u,x,-y]);}
  const sign=parity3(p)^(labels?(i^ori.get(K(labels))):(i+j+1))&1;
  if(labels)cs.push([-u,sign?o[a]:-o[a]]);
  else if(sign)cs.push([-u,o[a],o[b]],[-u,-o[a],-o[b]]);
  else cs.push([-u,o[a],-o[b]],[-u,-o[a],o[b]]);
 }
 }
 for(const [k,q]of B)if(q.length===1)place(q,k.split(',').map(Number),0);
 for(const {q,active}of V.values())place(q,null,active);

 const fixedPool=new Set([...E0].map(k=>V.get(k).active));
 const inv=new Map();
 for(const [u,Q,e,a,i,b,j,p] of modes)if(e){if(!inv.has(e))inv.set(e,[]);inv.get(e).push([u,Q,a,i,b,j]);}
 const adj=Array.from({length:N},()=>new Map());
 for(const {q,active}of V.values()){const [[a,i],[b,j]]=q;if(!adj[a].has(b))adj[a].set(b,[]);if(!adj[b].has(a))adj[b].set(a,[]);adj[a].get(b).push([active,i]);adj[b].get(a).push([active,j]);}
 for(const [u,Q,e,a,i,b,j] of modes)if(e&&fixedPool.has(e))for(const [t,xa]of adj[a])if(adj[b].has(t)){
  const map=new Map(Q);
  for(const [f,r]of xa)for(const [g,s]of adj[b].get(t)){
   if(fixedPool.has(f)&&fixedPool.has(g)&&map.get(4*a+r)!==4*b+s)cs.push([-u,-f,-g]);
  }
 }
 return {vars,cs,sw,modes,n:N,possibleEdges:V.size,edgeMap:[...V].map(([k,v])=>[k,v.active]),portMap:[...B].filter(([,q])=>q.length===1)};
}
function parity3(p){return (Number(p[0]>p[1])+Number(p[0]>p[2])+Number(p[1]>p[2]))&1;}
const args=process.argv.slice(2),cap=Number(args[0]??1),size=Number(args[1]??628);
const U=moves(init,1).flatMap(s=>moves(s,2)).flatMap(s=>moves(s,2)),T0=Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7].sort((a,b)=>a-b));
const S=args.includes("--positive")?{T:T0}:U[0],W=args.includes("--positive")?[{Y:graph(T0).F}]:synth(S).slice(0,size),C=collective(S,W,{limit:cap,free:args.includes("--free-pool")});
if(args.includes("--schema")){
 console.log(JSON.stringify({vars:C.vars,clauses:C.cs.length,sw:C.sw,modes:C.modes,n:C.n,possibleEdges:C.possibleEdges,edgeMap:C.edgeMap,portMap:C.portMap}));process.exit(0);
}
console.log("p cnf "+C.vars+" "+C.cs.length);
for(const q of C.cs)console.log(q.join(' ')+' 0');
