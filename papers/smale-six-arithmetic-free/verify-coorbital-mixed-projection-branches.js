
const buf=new ArrayBuffer(8), F=new Float64Array(buf), U=new Uint32Array(buf);
F[0]=1;if(U[0]!==0||U[1]!==0x3ff00000)throw Error('little-endian IEEE binary64 required');
function next(x,plus){
 if(!Number.isFinite(x))throw Error('nonfinite next');
 if(x===0)return plus?Number.MIN_VALUE:-Number.MIN_VALUE;
 F[0]=x; if((x>0)===plus){if(U[0]===4294967295){U[0]=0;U[1]++}else U[0]++;}
 else {if(U[0]===0){U[0]=4294967295;U[1]--}else U[0]--;}
 return F[0];
}
const dn=x=>next(x,false), up=x=>next(x,true), one=[1,1], zero=[0,0];
const A=(a,b)=>[dn(a[0]+b[0]),up(a[1]+b[1])], N=a=>[-a[1],-a[0]], S=(a,b)=>A(a,N(b));
function M(a,b){const p=a[0]*b[0],q=a[0]*b[1],r=a[1]*b[0],s=a[1]*b[1];return [dn(Math.min(p,q,r,s)),up(Math.max(p,q,r,s))]}
const has=a=>a[0]<=0&&a[1]>=0;
const D=(a,b)=>{if(has(b))throw Error('zero denominator');return M(a,[dn(1/b[1]),up(1/b[0])]);};
function Q(a){if(has(a))return [0,up(Math.max(a[0]*a[0],a[1]*a[1]))];const p=a[0]*a[0],q=a[1]*a[1];return [dn(Math.min(p,q)),up(Math.max(p,q))];}
function rt(a){
 if(a[0]<0)throw Error('sqrt negative');
 let t=Math.sqrt(a[0]),u=Math.sqrt(a[1]);
 while(t>0&&Q([t,t])[1]>a[0])t=dn(t);
 while(u>0&&Q([u,u])[0]<a[1])u=up(u);
 return [t,u];
}
function cb(a){
 let t=Math.cbrt(a[0]),u=Math.cbrt(a[1]);
 while(M(Q([t,t]),[t,t])[1]>a[0])t=dn(t);
 while(M(Q([u,u]),[u,u])[0]<a[1])u=up(u);
 return [t,u];
}
const ca=(a,b)=>[A(a[0],b[0]),A(a[1],b[1])], cn=a=>[N(a[0]),N(a[1])];
const cs=(a,b)=>ca(a,cn(b)), cm=(a,b)=>[S(M(a[0],b[0]),M(a[1],b[1])),A(M(a[0],b[1]),M(a[1],b[0]))];
const cq=a=>[S(Q(a[0]),Q(a[1])),M([2,2],M(a[0],a[1]))];
function cd(a,b){const e=A(Q(b[0]),Q(b[1]));if(e[0]<=0)return null;const c=cm(a,[b[0],N(b[1])]);return [D(c[0],e),D(c[1],e)];}
const pairs=[[0,1],[0,2],[1,2]], sigs=[[1,1],[1,-1],[-1,1],[-1,-1]];
const unit=[one,zero];
const cconj=a=>[a[0],N(a[1])];
const cscale=(a,b)=>[M(a[0],b),M(a[1],b)];
const abs2=a=>A(Q(a[0]),Q(a[1]));
function rad(a){return rt([Math.max(a[0],0),a[1]])}
const na=(a,b)=>[a[0]+b[0],a[1]+b[1]], ns=(a,b)=>[a[0]-b[0],a[1]-b[1]], nm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const nd=(a,b)=>{const w=b[0]*b[0]+b[1]*b[1];return [(a[0]*b[0]+a[1]*b[1])/w,(a[1]*b[0]-a[0]*b[1])/w]};
const nabs=a=>Math.hypot(...a), mid=a=>a.map(x=>(x[0]+x[1])/2), normhi=a=>up(Math.max(Math.abs(a[0][0]),Math.abs(a[0][1]))+Math.max(Math.abs(a[1][0]),Math.abs(a[1][1])));
const abslo=a=>!has(a)?Math.min(Math.abs(a[0]),Math.abs(a[1])):0;
const normlo=a=>Math.max(abslo(a[0]),abslo(a[1]));
const point=a=>[[a[0],a[0]],[a[1],a[1]]];
const cc=a=>[[a,a],zero];
function coef(T,a,b){
 const T2=cq(T),T3=cm(T2,T),T4=cq(T2);
 const A0=cm(ca(unit,T2),T3), B0=cscale(cq(cs(unit,T2)),[a,a]), C0=cscale(cm(cq(cs(unit,T2)),T3),[b,b]);
 const D0=cscale(T2,[2,2]);
 let P=Array.from({length:10},()=>[zero,zero]);
 const L=[T4,cn(ca(cscale(T4,[2,2]),D0)),ca(ca(T4,cscale(T2,[4,4])),unit),cn(ca(cc(2),D0)),unit];
 for(let i=0;i<5;i++)P[2*i]=cm(A0,L[i]);
 const B=[T4,cs(T4,D0),cs(unit,D0),unit];
 const C=[T2,cs(unit,D0),cs(T2,cc(2)),unit];
 for(let i=0;i<4;i++)P[2*i+3]=ca(cm(B0,B[i]),cm(C0,C[i]));
 return P;
}
const bin=Array.from({length:10},(_,i)=>Array.from({length:10},(_,j)=>j>i?0:(()=>{let n=1;for(let k=1;k<=j;k++)n=n*(i+1-k)/k;return n;})()));
function shifted(P,c){
 let L=[P[P.length-1]],C=point(c);
 for(let i=P.length-2;i>=0;i--){
  let M=[ca(cm(L[0],C),P[i])];
  for(let k=1;k<L.length;k++)M.push(ca(cm(L[k],C),L[k-1]));
  M.push(L[L.length-1]);L=M;
 }
 return L;
}
function certify(L,R,m=1){
 let power=[1,1],left=0,right=0;
 for(let j=0;j<L.length;j++){
  if(j===m)left=dn(normlo(L[j])*power[0]);else right=up(right+up(normhi(L[j])*power[1]));
  power=M(power,[R,R]);
 }
 return left>right;
}
const rect=(c,r)=>c.map(a=>[dn(a-r),up(a+r)]);
const n2=a=>A(Q(a[0]),Q(a[1]));
const Cconj=a=>[a[0],N(a[1])];
const csca=(a,b)=>[M(a[0],b),M(a[1],b)];
function test(T,U,P){
 if(n2(U)[0]>1)return 1;
 let v=[zero,zero];for(let i=P.length-1;i>=0;i--)v=ca(cm(v,U),P[i]);
 if(!has(v[0])||!has(v[1]))return 2;
 const vv=cd(unit,cq(T)),ww=cd(unit,cq(U)); if(vv===null||ww===null)return 0;
 if(vv[0][0]>=0&&ww[0][0]>=0)return 3;
 const D=cm(vv,Cconj(ww))[1],B=[D,ww[1],N(vv[1])];
 if(B.some(a=>a[0]>0)&&B.some(a=>a[1]<0))return 3;
 const t=[unit,T,U],q=t.map((a,i)=>csca(a,B[i]));
 let all=true;
 for(let j=0;j<3;j++){
  const a=q[(j+1)%3],b=q[(j+2)%3];
  for(const c of [b,cn(b)])if(has(S(n2(ca(a,c)),n2(q[j]))))all=false;
 }
 if(all)return 4;
 let E=[zero,zero];
 for(let j=0;j<3;j++){
  const [a,b]=pairs[j],g=cd(cm(t[a],t[b]),cs(cq(t[b]),cq(t[a])));
  if(g===null)return 0;
  E=ca(E,csca(g,M(M(B[a],B[b]),[j===1?-1:1,j===1?-1:1])));
 }
 if(!has(E[0]))return 5;
 return 0;
}
const [pol,raw,pseed,special]=JSON.parse(require('fs').readFileSync(0,'utf8'));
const DD=pol.slice().reverse().map(cc), tc=raw.map(a=>a.map(Number));
const tr=1e-8;
if(tc.length!==38||new Set(tc.map(String)).size!==38)throw Error('T roots completeness');
for(let i=0;i<tc.length;i++){
 if(!certify(shifted(DD,tc[i]),tr))throw Error('T root not proved '+i+' '+tc[i]);
 for(let j=0;j<i;j++)if(normlo(cs(point(tc[i]),point(tc[j])))<=2*tr)throw Error('T disk overlap');
}
let total=0,types=Array(6).fill(0);
for(const [idx,c] of tc.entries()){
 const T=rect(c,tr);if(n2(T)[0]>1)continue;
 const P=coef(T,1,1),g=[];
 for(const a of pseed[idx]){
  const nearest=g.find(b=>Math.hypot(a[0]-b[0][0],a[1]-b[0][1])<.0001);
  if(nearest)nearest.push(a);else g.push([a]);
 }
 if(g.reduce((a,b)=>a+b.length,0)!==9)throw Error('P count');
 const allR=[];
 for(const r of g){
  let c=r.reduce(na,[0,0]).map(a=>a/r.length);
  const reciprocal=Math.hypot(...c)>2;
  if(reciprocal){const den=c[0]*c[0]+c[1]*c[1];c=[c[0]/den,-c[1]/den];}
  const S=shifted(reciprocal?P.slice().reverse():P,c);let R=r.length===1?1e-10:1e-5;
  while(R<.1&&!certify(S,R,r.length))R*=2;
  if(R>=.1)throw Error('P disk failure '+[idx,c]);
  for(const [a,ar,arecip] of allR){
   if(arecip===reciprocal){if(normlo(cs(point(c),point(a)))<=up(R+ar))throw Error('P overlap');}
   else {const V=cs(unit,cm(rect(c,R),rect(a,ar)));if(has(V[0])&&has(V[1]))throw Error('P reciprocal overlap');}
  }
  allR.push([c,R,reciprocal]);
  const vv=reciprocal?(n2(rect(c,R))[1]<1?1:0):test(T,rect(c,R),P);
  if(!vv)throw Error('unresolved entire T box '+[idx,c,R]);
  types[vv]++;total++;
 }
}
console.log('full T neighbourhood checks',total,types);
let specialCount=0;
for(let ii=0;ii<2;ii++){
 const s3=rt([3,3]), y=M([.5,.5],ii===0?s3:N(s3)),T=[A([.5,.5],[-tr,tr]),A(y,[-tr,tr])];
 const P=coef(T,1,1),V=shifted(P.slice().reverse(),[0,0]);
 const ir=1e-5;
 if(!certify(V,ir))throw Error('special infinity disc');
 const rr=special[ii], allR=[];
 if(rr.length!==8)throw Error('special finite root count');
 for(const c of rr){
  const L=shifted(P,c);let r=1e-10;
  while(r<.01&&!certify(L,r))r*=2;
  if(r>=.01)throw Error('special finite cover');
  const U=rect(c,r), relate=cs(unit,cm(U,rect([0,0],ir)));
  if(has(relate[0])&&has(relate[1]))throw Error('special overlap infinity');
  for(const [a,ar] of allR)if(normlo(cs(point(c),point(a)))<=up(r+ar))throw Error('special overlap finite');
  allR.push([c,r]);
  if(!test(T,U,P))throw Error('special unresolved candidate');
  specialCount++;
 }
}
console.log('leading drop neighbourhood checks',specialCount);
for(const a of [-1,1]){
 const T=rect([a,0],1e-6),P=coef(T,1,1);
 for(const b of [-1,1]){
  if(!certify(shifted(P,[b,0]),.2,4))throw Error('collision disc');
  const U=rect([b,0],.2), v=cd(unit,cq(T)), w=cd(unit,cq(U));
  if(v===null||w===null||v[0][0]<=0||w[0][0]<=0)throw Error('collision positive half-plane');
 }
 if(!certify(shifted(P.slice().reverse(),[0,0]),1e-3))throw Error('collision infinity disc');
}
console.log('collision neighbourhood checks 2');
