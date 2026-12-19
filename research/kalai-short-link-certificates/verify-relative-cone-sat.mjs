import { pathToFileURL } from 'node:url';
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

export { K, del, graph, moves, init, P, synth };

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
const args=process.argv.slice(2),p=Number(args[0]);let T,G;
if(p===-1)T=Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7].sort((a,b)=>a-b));
else if(args.includes('--synthetic')){
 const a=moves(init,1).flatMap(s=>moves(s,2)).flatMap(s=>moves(s,2))[0];
 const c=synth(a)[p];
 if(!c)throw Error("unknown synthetic chart");
 T=a.T;G=c.Y;
}
else {
 let Q=moves(init,1);
 const depth=Number(args[1]??3);
 for(let i=0;i<depth;i++)Q=Q.flatMap(a=>moves(a,2));
 if(!Q[p])throw Error("unknown chart");
 T=Q[p].T;
}
const C=cnf(G??graph(T).F,T.length);
console.log("p cnf "+C.vars+" "+C.cs.length);
for(const q of C.cs)console.log(q.join(' ')+' 0');
}
