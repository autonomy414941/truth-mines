// Exact relative corner-chart enumeration for a prescribed port graph.

const K=t=>[...t].sort((a,b)=>a-b).join(',');
const del=(t,i)=>t.filter((_,j)=>i!==j);
function graph(T){const F=new Map(),E=new Set();T.forEach((t,i)=>{t.forEach((_,j)=>{const k=K(del(t,j));if(!F.has(k))F.set(k,[]);F.get(k).push([i,j]);});for(let a=0;a<4;a++)for(let b=0;b<a;b++)E.add(K([t[a],t[b]]));});return {F,E};}
const base=[];for(let i=0;i<7;i++)for(const j of [1,2])base.push([i,(i+j)%7,(i+3)%7,7].sort((a,b)=>a-b));
const omega=[0,2,4,6,1,3,5,7];
function orbit(k,A){let O=[k],l=K(k.split(',').map(v=>A[v]));while(l!==k){O.push(l);l=K(l.split(',').map(v=>A[v]));if(O.length>3)throw Error('rotation');}return O;}
function moves(S,kind){
 const {T,A,seq}=S,{F,E}=graph(T),M=new Map(T.map((t,i)=>[K(t),i])),out=[];
 const candidates=kind===1?[...M.keys()]:[...F].filter(([,q])=>q.length===2).map(([k])=>k);
 for(const k of candidates){const O=orbit(k,A);if(O.slice().sort()[0]!==k)continue;
 let remove=[],add=[],C=A.slice(),good=true,prev=new Set();
 for(const [i,key] of O.entries()){
  if(kind===1){const j=M.get(key),t=T[j],v=A.length+i;remove.push(j);for(let h=0;h<4;h++)add.push([...del(t,h),v]);C.push(A.length+(i+1)%O.length);}
  else{const p=key.split(',').map(Number),r=F.get(key),uv=r.map(([j,c])=>T[j][c]),e=K(uv);if(E.has(e)||prev.has(e)){good=false;break;}prev.add(e);remove.push(...r.map(([j])=>j));for(let h=0;h<3;h++)add.push([...del(p,h),...uv]);}
 }
 if(!good||new Set(remove).size!==remove.length)continue;
 const U=T.filter((_,i)=>!remove.includes(i)).concat(add.map(t=>t.slice().sort((a,b)=>a-b)));
 if(new Set(U.map(K)).size!==U.length)throw Error('duplicate');
 let Z=graph(U);if([...Z.F].some(([,r])=>r.length>2))throw Error('ridge');
 out.push({T:U,A:C,seq:[...seq,[kind,k]],boundary:[...Z.F].filter(([,q])=>q.length===1).map(([k])=>k).sort().join(';')});}
 return out;
}
const init={T:base,A:omega,seq:[]};


const P=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function preparePortGraph(F,N){
 let L=Array.from({length:N},()=>new Set()),B=[],V=[];
 for(const [k,q] of F){if(q.length===2){const [[a,i],[b,j]]=q;L[a].add(b);L[b].add(a);V.push({a,i,b,j,labels:null});}else{const [[a,i]]=q;B.push({a,i,labels:k.split(',').map(Number)});}}
 const face=new Map(); for(const v of V){face.set(v.a+','+v.b,v.i);face.set(v.b+','+v.a,v.j);}
 const forced=Array.from({length:N},()=>new Map()), infeasible=[],tips=[];
 for(const p of B)for(const q of B)if(p.a<q.a&&L[p.a].has(q.a)){
  const I=p.labels.filter(x=>q.labels.includes(x));
  if(!I.length)infeasible.push([p,q]);
  if(I.length!==2)continue;
  tips.push([4*p.a+p.i,4*q.a+q.i]);
  for(const [r,s] of [[p,q],[q,p]]) {
    const c=face.get(r.a+','+s.a),label=r.labels.find(x=>!I.includes(x));
    if(c===r.i||forced[r.a].has(c)&&forced[r.a].get(c)!==label)infeasible.push([r,s]);
    forced[r.a].set(c,label);
  }
 }
 if(infeasible.length)throw Error("infeasible graph");
 let D=[],opts=[];for(const c of [...B,...V]){
  const {a,i,b,j,labels}=c,U=del([0,1,2,3],i),W=labels??del([0,1,2,3],j);
  D.push(c);
  opts.push(P.filter(p=>labels?U.every((u,h)=>!forced[a].has(u)||W[p[h]]===forced[a].get(u)):[...L[a]].filter(t=>L[b].has(t)).every(t=>{const x=face.get(a+','+t),y=face.get(b+','+t);return W[p[U.indexOf(x)]]===y;})).map(p=>U.map((u,h)=>[4*a+u,labels?4*N+W[p[h]]:4*b+W[p[h]]])));
 }
 const root=(R,x)=>{while(R[x]!==x)x=R[x];return x;};
 const parity=p=>(Number(p[0]>p[1])+Number(p[0]>p[2])+Number(p[1]>p[2]))&1;
 const E=Array.from({length:N},(_,i)=>Array.from({length:4},(_,j)=>4*i+j));
 const ori=new Map();for(let x=0;x<7;x++)for(const h of [1,2]){const f=h===1?[x,(x+1)%7,(x+3)%7]:[x,(x+3)%7,(x+2)%7];ori.set(K(f),parity(f));}
 const flips=D.map(({i,j,labels})=>labels?((i&1)^ori.get(K(labels))):((i+j+1)&1));
 return {D,opts,E,flips,parity,L};
}

function cnf(F,N){
 const {D,opts,E,flips,parity,L}=preparePortGraph(F,N),Z=4*N+7,cs=[];
 let vars=0;
 const fresh=()=>++vars, eq=Array.from({length:Z},()=>Array(Z).fill(0)),co=Array.from({length:Z},()=>Array(Z).fill(0));
 for(let a=0;a<Z;a++)for(let b=0;b<a;b++){eq[a][b]=eq[b][a]=fresh();}
 for(let i=0;i<N;i++)for(const a of E[i])for(const b of E[i])if(b<a)co[a][b]=co[b][a]=fresh();
 for(let a=4*N;a<Z;a++)for(let b=4*N;b<a;b++)co[a][b]=co[b][a]=fresh();
 const orientation=Array.from({length:N},fresh);
 for(const q of [...E,Array.from({length:7},(_,i)=>4*N+i)])for(const a of q)for(const b of q)if(b<a)cs.push([-eq[a][b]]);
 for(let i=0;i<N;i++)for(let j=0;j<i;j++){
  const W=E[i].flatMap(a=>E[j].map(b=>eq[a][b])), cap=L[i].has(j)?3:2;
  let old=[];
  for(const w of W){let next=Array.from({length:cap},fresh);
   cs.push([-w,next[0]]);
   for(let k=0;k<old.length;k++){cs.push([-old[k],next[k]]);if(k+1<cap)cs.push([-w,-old[k],next[k+1]]);else cs.push([-w,-old[k]]);}
   old=next;
  }
 }
 for(const q of E)for(let i=0;i<4;i++){const [a,b,c]=del(q,i),x=co[a][b],y=co[b][c],z=co[c][a];cs.push([x,y,-z],[x,-y,z],[-x,y,z],[-x,-y,-z]);}
 for(let a=4*N;a<Z;a++)for(let b=4*N;b<a;b++){let x=a-4*N,y=b-4*N,w=((y-x+10)%7)-3;cs.push([((w-(y-x))/7)&1?co[a][b]:-co[a][b]]);}
 const indicators=[];
 for(const [v,O]of opts.entries()){
  const d=D[v],us=O.map(fresh);indicators.push(us);cs.push(us);
  for(let i=0;i<us.length;i++)for(let j=0;j<i;j++)cs.push([-us[i],-us[j]]);
  for(const [k,Q]of O.entries()){const u=us[k];
   for(const [a,b]of Q){
    cs.push([-u,eq[a][b]]);
    for(let c=0;c<Z;c++)if(c!==a&&c!==b)cs.push([-u,-eq[a][c],eq[b][c]],[-u,eq[a][c],-eq[b][c]]);
   }
   for(let i=0;i<3;i++)for(let j=0;j<i;j++){
    const x=co[Q[i][0]][Q[j][0]],y=co[Q[i][1]][Q[j][1]];cs.push([-u,-x,y],[-u,x,-y]);
   }
   const W=d.labels??del([0,1,2,3],d.j),p=parity(Q.map(([,y])=>W.indexOf(y-4*(d.labels?N:d.b))))^flips[v],a=orientation[d.a],b=d.labels?0:orientation[d.b];
   if(!b)cs.push([-u,p?a:-a]);else if(p)cs.push([-u,a,b],[-u,-a,-b]);else cs.push([-u,a,-b],[-u,-a,b]);
  }
 }
 return {vars,cs,indicators};
}


function synth(S){
 const {T,A}=S,{F}=graph(T),I=new Map(T.map((t,i)=>[K(t),i])),act=T.map(t=>I.get(K(t.map(x=>A[x])))),M=new Map();
 for(const [k,q]of F)if(q.length===2)M.set(K(q.map(z=>z[0])),[k,q]);
 const n=T.length, all=[...M];
 const uniq=new Set(),out=[];
 for(let i=0;i<all.length;i++)for(let j=0;j<i;j++)for(const flip of [0,1]){
  const a=all[i][1][1],b=all[j][1][1],used=new Set(),newr=new Map(),good=true;
  let x=a[0][0],y=a[1][0],z=b[flip][0],w=b[1-flip][0],failed=false;
  for(let k=0;k<3;k++){
   const A=K([x,y]),B=K([z,w]);
   if(used.has(A)||used.has(B)||A===B||new Set([x,y,z,w]).size!==4){failed=true;break;}
   used.add(A);used.add(B);const p=M.get(A)[1].find(v=>v[0]===x),q=M.get(A)[1].find(v=>v[0]===y),r=M.get(B)[1].find(v=>v[0]===z),s=M.get(B)[1].find(v=>v[0]===w);
   const P=K([x,w]),Q=K([z,y]);if(newr.has(P)||newr.has(Q)||P===Q){failed=true;break;}newr.set(P,[p,s]);newr.set(Q,[r,q]);
   [x,y,z,w]=[act[x],act[y],act[z],act[w]];
  }
  if(failed||[...newr.keys()].some(k=>M.has(k)&&!used.has(k)))continue;
  const sig=[...used].sort().join(';')+'>'+[...newr.keys()].sort().join(';');if(uniq.has(sig))continue;uniq.add(sig);
  const Y=new Map(F);
  for(const k of used)Y.delete(M.get(k)[0]);
  for(const [k,v]of newr)Y.set('new '+k,v);
  const adjacency=Array.from({length:n},()=>[]);
  for(const q of Y.values())if(q.length===2){adjacency[q[0][0]].push(q[1][0]);adjacency[q[1][0]].push(q[0][0]);}
  let Q=[0],X=new Set(Q);for(let a=0;a<Q.length;a++)for(const b of adjacency[Q[a]])if(!X.has(b)){X.add(b);Q.push(b);}
  if(Q.length!==n)continue;
  out.push({Y,sig});
 }return out;
}



function realScaffold(seed,rad=3){
 const old=Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7].sort((a,b)=>a-b));
 const T=old.flatMap((t,i)=>t.map((_,j)=>[...del(t,j),7+i].sort((a,b)=>a-b))),N=T.length,F=graph(T).F,ports=[...F].filter(([,q])=>q.length===1),A=Array(4*N).fill(-1),port=Array(N).fill(-1);
 const PI=new Map(ports);
 for(const [k,[[a,i]]]of ports)port[a]=i;
 const U=T.map((_,i)=>i).filter(i=>port[i]<0),rstate={seed};
 const rand=()=>((rstate.seed=(Math.imul(rstate.seed,1664525)+1013904223)>>>0)/4294967296);
 const shuffled=z=>{let q=z.slice();for(let j=q.length-1;j>0;j--){const i=Math.floor(rand()*(j+1));[q[i],q[j]]=[q[j],q[i]];}return q;};
 const loops=[],seen=new Set();
 for(const [k,[[a]]]of ports)if(!seen.has(a)){
  const A=[],L=[];let j=k;
  do{const [[t,u]]=PI.get(j);A.push(t);L.push(u);seen.add(t);j=K(j.split(',').map(x=>(2*Number(x))%7));}while(j!==k);
  loops.push({A,L});
 }
 const X=shuffled(U);while(X.length>2)loops.push({A:X.splice(0,3),L:[]});for(const i of X)loops.push({A:[i],L:[]});
 for(const {A:C,L}of loops){
  const V=C.map((a,i)=>{let p=[0,1,2,3];if(L.length)p=[L[i],...shuffled(p.filter(x=>x!==L[i]))];else p=shuffled(p);return p.map(x=>4*a+x);});
  if(C.length===1){const p=V[0];A[p[0]]=p[0];for(let j=1;j<4;j++)A[p[j]]=p[1+j%3];}
  else for(let i=0;i<3;i++)for(let j=0;j<4;j++)A[V[i][j]]=V[(i+1)%3][j];
 }
 if(A.some((x,i)=>x<0||A[A[x]]!==i))throw Error("noncubic stub action");
 const all=[...F].filter(([,q])=>q.length===2).flatMap(([,q])=>q.map(([i,j])=>4*i+j));
 const X0=new Set([...F.values()].filter(q=>q.length===2).map(q=>K(q.map(([a,i])=>4*a+i))));
 const G=T.map(()=>[]);for(const k of X0){const [a,b]=k.split(',').map(x=>Math.floor(Number(x)/4));G[a].push(b);G[b].push(a);}
 const P=new Map();
 function push(a,b){
  let used=new Set(),pairs=new Set(),O=new Set();
  for(let j=0;j<3;j++){
   const k=K([a,b]),i=Math.floor(a/4),h=Math.floor(b/4),q=K([i,h]);
   if(O.has(k))break;
   if(used.has(a)||used.has(b)||i===h||pairs.has(q))return false;
   O.add(k);pairs.add(q);used.add(a);used.add(b);[a,b]=[A[a],A[b]];
  }
  for(const k of O)if(!P.has(k))P.set(k,k.split(',').map(x=>[Math.floor(Number(x)/4),Number(x)%4]));
  return true;
 }
 for(const k of X0)push(...k.split(',').map(Number));
 const distances=G.map((_,i)=>{let D=G.map(()=>-1),Q=[i];D[i]=0;for(let k=0;k<Q.length;k++)for(const j of G[Q[k]])if(D[j]<0){D[j]=D[Q[k]]+1;Q.push(j);}return D;});
 for(const a of all)for(const b of all)if(a<b&&distances[Math.floor(a/4)][Math.floor(b/4)]<=rad)push(a,b);
 return {T,A,possible:P,ports,F};
}

function nodeCollective(S,{limit=0,rad=2,match=false}={}){
 const T=S.T,N=T.length,B=S.F,cs=[],A=S.A.filter((_,i)=>i%4===0).map(x=>Math.floor(x/4)),A0=T.map(()=>[]),ports=T.map(()=>0);
 let vars=0;const fresh=()=>++vars;
 const ub=(W,cap,gate=[])=>{
  if(cap<0){cs.push(gate);return;}if(cap>=W.length)return;if(cap===0){for(const w of W)cs.push([...gate,-w]);return;}
  let R=[];for(const w of W){const Q=Array.from({length:cap},fresh);cs.push([...gate,-w,Q[0]]);
   R.forEach((r,i)=>{cs.push([...gate,-r,Q[i]]);cs.push(i===cap-1?[...gate,-w,-r]:[...gate,-w,-r,Q[i+1]]);});R=Q;
  }
 };
 const E0=new Set(),byPair=new Map();
 for(const q of B.values())if(q.length===2){const [[a],[b]]=q;A0[a].push(b);A0[b].push(a);E0.add(K([a,b]));}else ports[q[0][0]]++;
 const D=A0.map((_,i)=>{const q=[i],d=A0.map(()=>-1);d[i]=0;for(let k=0;k<q.length;k++)for(const j of A0[q[k]])if(d[j]<0){d[j]=d[q[k]]+1;q.push(j);}return d;});
 for(let i=0;i<N;i++)for(let j=0;j<i;j++)if(Math.min(D[i][j],D[A[i]][A[j]],D[A[A[i]]][A[A[j]]])<=rad){
   const k=K([i,j]);byPair.set(k,[fresh()]);
 }
 const pool=T.map(()=>[]);
 for(const [k,[w]]of byPair){const [a,b]=k.split(',').map(Number),u=byPair.get(K([A[a],A[b]]))[0];
  if(u!==w)cs.push([-u,w],[-w,u]);pool[a].push(w);pool[b].push(w);
 }
 for(const [i,Q]of pool.entries()){const d=4-ports[i];ub(Q,d);ub(Q.map(w=>-w),Q.length-d);}
 const remove=[...E0].map(k=>-byPair.get(k)[0]);if(limit>0)ub(remove,limit);

 const Z=4*N+7,V=new Map(),W=T.map(()=>[0,1,2,3]),stub=Array.from({length:4*N},()=>[]);
 for(const q of B.values())if(q.length===1){const [[a,i]]=q;W[a]=W[a].filter(j=>j!==i);}
 for(const [k,[p]]of byPair){
  const [a,b]=k.split(',').map(Number), flags=[];
  for(const i of W[a])for(const j of W[b]){
   const u=fresh(),e=K([4*a+i,4*b+j]);V.set(e,{q:[[a,i],[b,j]],active:u});flags.push(u);
   stub[4*a+i].push(u);stub[4*b+j].push(u);cs.push([-u,p]);
  }
  cs.push([-p,...flags]);ub(flags,1);
 }
 for(let a=0;a<N;a++)for(const i of W[a]){const f=stub[4*a+i];cs.push(f);ub(f,1);}
 const sw=[];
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

 function exact(Q,d,gate){
  if(d<0||d>Q.length){cs.push(gate);return;}
  if(d===0){for(const q of Q)cs.push([...gate,-q]);return;}
  if(d===Q.length){for(const q of Q)cs.push([...gate,q]);return;}
  let R=[];
  for(const q of Q){
   const S=Array.from({length:d+1},fresh);
   cs.push([-q,S[0]]);
   for(let k=0;k<S.length;k++){
    const a=R[k], b=R[k-1], s=S[k];
    if(a)cs.push([-a,s]);if(k>0&&b)cs.push([-q,-b,s]);
    cs.push(a?[-s,a,q]:[-s,q]);if(k>0)cs.push(a&&b?[-s,a,b]:a?[-s,a]:b?[-s,b]:[-s]);
   }
   R=S;
  }
  cs.push([...gate,R[d-1]],[...gate,-R[d]]);
 }
 function and(x,z){const a=fresh();cs.push([-a,x],[-a,z],[a,-x,-z]);return a;}
 const G=Array.from({length:N},()=>new Map()),B0=Array.from({length:N},()=>[]),boundary=new Map();
 for(const [k,W]of byPair){
  const [a,b]=k.split(',').map(Number),w=W.length===1?W[0]:fresh();
  if(W.length>1){for(const u of W)cs.push([-u,w]);cs.push([-w,...W]);}
  G[a].set(b,w);G[b].set(a,w);
 }
 const y=Array.from({length:N},()=>Array.from({length:7},fresh));
 for(const [k,q]of B)if(q.length===1){const i=q[0][0],t=k.split(',').map(Number);boundary.set(k,i);B0[i].push(t);for(const w of t)cs.push([y[i][w]]);}
 const inc=(a,b)=>((b-a+10)%7)-3,edges=[],tris=[];
 for(let i=0;i<7;i++)for(let j=0;j<i;j++){edges.push([j,i]);for(let k=0;k<j;k++)tris.push([k,j,i]);}
 for(let i=0;i<N;i++){
  ub(y[i],4);
  for(const t of tris){
   const k=K(t),bv=boundary.get(k);
   if(bv!==undefined){if(bv!==i)cs.push(t.map(v=>-y[i][v]));}
   else if(inc(t[0],t[1])+inc(t[1],t[2])+inc(t[2],t[0])!==0)cs.push(t.map(v=>-y[i][v]));
  }
 }
 for(let i=0;i<N;i++)for(let j=0;j<i;j++){
  const meet=y[i].map((x,k)=>and(x,y[j][k])),w=G[i].get(j);
  ub(meet,2,w?[w]:[]);
  if(w)ub(meet,3);
 }

 for(let i=0;i<N;i++)for(const [j,w]of G[i]){
   const leave=y[i].map((x,v)=>and(x,-y[j][v]));
   ub(leave,1,[-w]);
 }
 function star(X,d){for(let i=0;i<N;i++)exact([...G[i]].map(([j,w])=>and(w,X[j])),d[i],[-X[i]]);}
 for(let v=0;v<7;v++){
  const Y=y.map(q=>q[v]);
  let c=fresh();cs.push([-c]);
  for(const w of Y){const d=fresh();cs.push([c,w,-d],[c,-w,d],[-c,w,d],[-c,-w,-d]);c=d;}
  cs.push([-c]);ub(Y.map(w=>-w),N-4);
  star(Y,B0.map(b=>3-b.filter(t=>t.includes(v)).length));
 }
 for(const e of edges)star(y.map(q=>and(q[e[0]],q[e[1]])),B0.map(b=>2-b.filter(t=>e.every(v=>t.includes(v))).length));
 for(const t of tris)if(!boundary.has(K(t))&&inc(t[0],t[1])+inc(t[1],t[2])+inc(t[2],t[0])===0){
  const X=y.map(q=>and(q[t[0]],and(q[t[1]],q[t[2]])));star(X,B0.map(()=>1));
 }

 for(let i=0;i<N;i++)for(let v=0;v<7;v++){const w=y[i][v],atoms=E[i].map(x=>eq[x][4*N+v]);cs.push([-w,...atoms]);for(const a of atoms)cs.push([-a,w]);}
 return {vars,cs,sw,modes,n:N,possibleEdges:byPair.size,edgeMap:[...V].map(([k,e])=>[k,e.active]),ports:[...B].filter(([,q])=>q.length===1)};

}
function parity3(p){return (Number(p[0]>p[1])+Number(p[0]>p[2])+Number(p[1]>p[2]))&1;}
const args=process.argv.slice(2),s=Number(args[0]??2),cap=Number(args[1]??30),rad=Number(args[2]??2);
const S=realScaffold(s,rad),C=nodeCollective(S,{limit:cap,rad});
if(args.includes("--schema")){const {cs,...data}=C;console.log(JSON.stringify(data));process.exit(0);}
console.log("p cnf "+C.vars+" "+C.cs.length);
for(const q of C.cs)console.log(q.join(' ')+' 0');
