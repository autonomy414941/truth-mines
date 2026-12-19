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
function profile(T,cap=3000,mode="fixed",strong=false){
 let {F}=graph(T),N=T.length,L=Array.from({length:N},()=>new Set()),B=[],V=[];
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
 if(infeasible.length)return {n:N,opts:[],check:0,branches:0,complete:0,patterns:{infeasible:infeasible.length},found:null,abort:false};
 let D=[],opts=[];for(const c of [...B,...V]){
  const {a,i,b,j,labels}=c,U=del([0,1,2,3],i),W=labels??del([0,1,2,3],j);
  D.push(c);
  opts.push(P.filter(p=>labels?U.every((u,h)=>!forced[a].has(u)||W[p[h]]===forced[a].get(u)):[...L[a]].filter(t=>L[b].has(t)).every(t=>{const x=face.get(a+','+t),y=face.get(b+','+t);return W[p[U.indexOf(x)]]===y;})).map(p=>U.map((u,h)=>[4*a+u,labels?4*N+W[p[h]]:4*b+W[p[h]]])));
 }
 const root=(R,x)=>{while(R[x]!==x)x=R[x];return x;};
 const parity=p=>(Number(p[0]>p[1])+Number(p[0]>p[2])+Number(p[1]>p[2]))&1;
 const E=Array.from({length:N},(_,i)=>Array.from({length:4},(_,j)=>4*i+j));
 const flips=D.map(({a,i,b,j,labels})=>{const U=del([0,1,2,3],i),W=labels??del([0,1,2,3],j).map(v=>T[b][v]);return parity(U.map(u=>W.indexOf(T[a][u])));});
 const TT=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i===j?4:L[i].has(j)?3:2));
 const port=new Map(B.map(v=>[K(v.labels),v.a]));
 const circ=[];for(let i=0;i<N;i++)for(const j of L[i])if(i<j)for(const k of L[i])if(j<k&&L[j].has(k))circ.push(...[[i,j,k],[j,i,k],[k,i,j]].map(([a,b,c])=>[a,[0,1,2,3].filter(v=>v!==face.get(a+","+b)&&v!==face.get(a+","+c))]));
 const winding=(x,y)=>((y-x+10)%7)-3;
 let check=0,branches=0,complete=0,found=null,abort=false,patterns={};
 function apply(R,S,v,orient){
  let C=R.slice(),C0=C.slice(), d=D[v],J=orient.slice();
 if(v>=0){
  const U=del([0,1,2,3],d.i), W=d.labels??del([0,1,2,3],d.j), got=S.map(([,y])=>W.indexOf(y-4*(d.labels?N:d.b))),p=parity(got)^flips[v];
  let a=root(J,2*d.a),b=root(J,2*(d.labels?N:d.b)+p);
  if(a===(b^1))return null;
  if(a!==b){J[a]=b;J[a^1]=b^1;}}for(let [u,v] of S){u=root(C,u);v=root(C,v);if(u===v)continue; if(u>=4*N&&v>=4*N)return null; C[Math.min(u,v)]=Math.max(u,v);}
  const M=E.map(q=>q.map(x=>root(C,x)));
  for(const [a,[p,q]] of circ)if(M[a][p]>=4*N&&M[a][q]>=4*N)return null;
  const changed=M.map((m,i)=>m.some((x,j)=>x!==root(C0,E[i][j])));
  for(let i=0;i<N;i++){
   if(!changed[i])continue;
   if(new Set(M[i]).size!==4)return null;
   for(let k=0;k<4;k++){
    const m=del(M[i],k).map(x=>x-4*N);if(m.some(x=>x<0))continue;
    const j=port.get(K(m));if(j!==undefined){if(i!==j)return null;}
    else {
     const charge=winding(m[0],m[1])+winding(m[1],m[2])+winding(m[2],m[0]);
     if(mode==="other"||(mode==="cohomology"?charge%14:charge)!==0)return null;
    }
   }
   for(let j=0;j<N;j++)if(i!==j){let c=0;for(const x of M[i])if(M[j].includes(x))c++;if(c>TT[i][j])return null;}
  }
  return [C,J];
 }
 function topo(U){
  const e=new Map(),F=graph(U).F,vs=[...new Set(U.flat())],bc=[...F].filter(([,q])=>q.length===1).map(([k])=>K(k.split(',').map(x=>Number(x)-4*N))).sort();
  if(bc.join(';')!==B.map(b=>K(b.labels)).sort().join(';'))return 'extra boundary';
  let bet=[];
  for(const v of vs){
   const tris=U.filter(t=>t.includes(v)).map(t=>t.filter(x=>x!==v)), FF=new Map(); tris.forEach((f,i)=>f.forEach((_,j)=>{let k=K(del(f,j));if(!FF.has(k))FF.set(k,[]);FF.get(k).push(i);}));
   const nv=new Set(tris.flat()).size,D=tris.map(()=>[]), x=[];
   for(const [k,t]of FF){if(t.length===2){D[t[0]].push(t[1]);D[t[1]].push(t[0]);}else if(t.length===1)x.push(k);else return 'not manifold';}
   const Q=[0],S=new Set(Q);for(let i=0;i<Q.length;i++)for(const j of D[Q[i]])if(!S.has(j)){S.add(j);Q.push(j);}
   const p=nv-FF.size+tris.length;if(S.size!==D.length||p!==(x.length?1:2))return 'not manifold';
   bet.push(p);
  }return 'manifold candidate';
 }
 const edgeClamps=[];
 const boundaryBit=(a,b)=>{const x=a-4*N,y=b-4*N,d=((y-x+10)%7)-3;return BigInt(Math.abs((d-(y-x))/7)%2);};
 // A constant edge identification across all face options is usable
 // without choosing either of the endpoint correspondences.
 for(const [v,O] of opts.entries())if(O.length)for(let i=0;i<3;i++)for(let j=0;j<i;j++){
  const p=[O[0][i][0],O[0][j][0]],images=O.map(q=>[q[i][1],q[j][1]]),image=images[0];
  if(D[v].labels){
   const bit=boundaryBit(...image);if(images.every(e=>boundaryBit(...e)===bit))edgeClamps.push([p,null,bit]);
  }else if(images.every(e=>K(e)===K(image)))edgeClamps.push([p,image,0n]);
 }
 function relativeWinding(R){
 const M=E.map(q=>q.map(x=>root(R,x))), basis=new Map(),id=new Map();
 const pair=(a,b)=>{if(a>=4*N&&b>=4*N){const x=a-4*N,y=b-4*N,d=((y-x+10)%7)-3;return BigInt(Math.abs((d-(y-x))/7)%2);}const h=a<b?a*(4*N+7)+b:b*(4*N+7)+a;if(!id.has(h))id.set(h,id.size+1);return 1n<<BigInt(id.get(h));};

 function add(row){
  while(row>1n){const lead=row&(-row);const k=lead===1n?(row^1n)&(-(row^1n)):lead;
   if(!basis.has(k)){basis.set(k,row);return true;}row^=basis.get(k);}
  return row!==1n;
 }
 const emit=p=>pair(root(R,p[0]),root(R,p[1]));
 if(strong)for(const [u,v,bit] of edgeClamps)if(!add(emit(u)^(v?emit(v):bit)))return false;
 for(const m of M)for(let j=0;j<4;j++){
   const [a,b,c]=del(m,j);if(!add(pair(a,b)^pair(b,c)^pair(c,a)))return false;
 }

return true;
 }
 function go(R,X,J){
  if(++branches>cap){abort=true;return;} if(mode==="cohomology"&&(strong||X.length%4===0||!X.length)&&!relativeWinding(R))return;
  if(!X.length){complete++;const U=E.map(q=>q.map(x=>root(R,x))),d=topo(U);patterns[d]=(patterns[d]??0)+1;if(d==='manifold candidate'){found=U;}return;}
  let pos=-1,O=null,best=-1;const degree=Array(N).fill(0);if(strong)for(const t of X){degree[D[t].a]++;if(!D[t].labels)degree[D[t].b]++;}for(let i=0;i<X.length;i++){
   let v=X[i],M=[];
   for(const z of opts[v]){check++;const C=apply(R,z,v,J);if(C)M.push(C);}
   if(!M.length)return;
   const q=D[v],score=strong?(degree[q.a]+(q.labels?0:degree[q.b]))+3*(opts[v][0]??[]).flatMap(x=>x).filter(x=>root(R,x)>=4*N).length:0;
   if(O===null||M.length<O.length||M.length===O.length&&score>best){pos=i;O=M;best=score;if(M.length===1)break;}
  }
  let Y=del(X,pos);
  for(const [C,J] of O){go(C,Y,J);if(found||abort)return;}
 }
 const pre=forced.flatMap((r,i)=>[...r].map(([corner,label])=>[4*i+corner,4*N+label])).concat(tips);
 const seed=apply(Array.from({length:4*N+7},(_,i)=>i),pre,-1,Array.from({length:2*(N+1)},(_,i)=>i));
 if(seed)go(seed[0],D.map((_,i)=>i),seed[1]);
 return {n:N,opts:opts.map(x=>x.length),check,branches,complete,patterns,found,abort};
}


function classes(U){
 function perm(q){return q.length?q.flatMap((x,i)=>perm(del(q,i)).map(v=>[x,...v])):[[]];}
 const I=new Map();
 for(const [j,o] of U.entries()){
  const inner=[...new Set(o.T.flat())].filter(x=>x>=7),keys=[];
  // Boundary translations and negation preserve the specified meridian.
  for(const r of perm(inner))for(let d of [1,6])for(let s=0;s<7;s++)
    keys.push(o.T.map(t=>K(t.map(x=>x<7?(d*x+s)%7:7+r.indexOf(x)))).sort().join(';'));
  const k=keys.sort()[0];if(!I.has(k))I.set(k,[]);I.get(k).push(j);
 }
 return [...I.values()];
}
const coll=moves(init,1).flatMap(a=>moves(a,2)),third=process.argv.includes('--third'),deeper=third||process.argv.includes('--deeper'),strong=process.argv.includes('--strong');
let U=deeper?coll.flatMap(a=>moves(a,2)):coll.sort((a,b)=>a.T.length-b.T.length);
if(third)U=U.flatMap(a=>moves(a,2));
const groups=classes(U);
if(!deeper&&JSON.stringify(groups)!=='[[0,1],[2,4,7,8],[3,5,9,10],[6,11]]')throw Error('unexpected classes');
const mode=process.argv.includes('--cohomology')?'cohomology':process.argv.includes('--other-slopes')?'other':'fixed';
const supplied=process.argv.slice(2).filter(x=>!x.startsWith('--'));
const ids=supplied.length?supplied.map(Number):deeper&&mode==='fixed'?[0]:groups.map(g=>g[0]);
for(const i of ids){
 if(!Number.isInteger(i)||!U[i])throw Error('unknown preset');
 const b=U[i], z=profile(b.T,third?15000:deeper?(mode==='cohomology'?22000:7000):10000,mode,strong);
 console.log(JSON.stringify({i,group:groups.find(g=>g.includes(i)),moveOrbit:b.seq,...z}));
 if(z.found)break;
 if(!deeper&&!supplied.length&&mode!=='cohomology'&&(z.abort||z.complete!==1||z.patterns['not manifold']!==1))throw Error('unexpected result');
}
