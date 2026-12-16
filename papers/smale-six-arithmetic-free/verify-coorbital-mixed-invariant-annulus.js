
const buf=new ArrayBuffer(8), F=new Float64Array(buf), U=new Uint32Array(buf);
F[0]=1;if(U[0]!==0||U[1]!==0x3ff00000)throw Error('little-endian IEEE binary64 required');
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
const Sreal=S;
function included(P,centres,r){
 for(const c of centres)if(!certify(shifted(P,c),r))throw Error('scaled root disk '+c);
 for(let i=0;i<centres.length;i++)for(let j=0;j<i;j++)
  if(normlo(cs(point(centres[i]),point(centres[j])))<=up(2*r))throw Error('scaled overlap');
}
const pzero=[
 [[0,-1.1826274907236078],[.2212596582330631,.5913137453618045],[-.2212596582330631,.5913137453618045]],
 [[0,-1.1523824354812435],[0,.6395239999],[0,.512858431636375]]
];
{
 const E=[-1e-5,1e-5], e=[E,E],E2=cq(e),E3=cm(E2,e),E4=cq(E2),E5=cm(E4,e);
 const c1=ca(ca(cscale(E4,[-2,-2]),cscale(E3,[-35,-35])),ca(ca(cscale(E2,[-13,-13]),cscale(e,[14,14])),cc(-2)));
 const Q=[ca(ca(cscale(E4,[12,12]),cscale(E3,[-7,-7])),E2),c1,
  ca(ca(cscale(E2,[42,42]),cscale(e,[71,71])),cc(-23)),ca(cscale(e,[-27,-27]),cc(-63))];
 included(Q,[[0,0],[-2/9,0],[-1/7,0]],.0003);
 const R=[ca(ca(cscale(E2,[12,12]),cscale(e,[-7,-7])),unit),c1,
  ca(ca(cscale(E4,[42,42]),cscale(E3,[71,71])),cscale(E2,[-23,-23])),
  ca(cscale(E5,[-27,-27]),cscale(E4,[-63,-63]))];
 included(R,[[.5,0]],.01);
 for(let i=0;i<2;i++){
  const r=i===0?Math.sqrt(2)/3:1/Math.sqrt(7), B=[-.001,.001], U=[-.0001,.0001];
  const P=[cn(ca([[0,0],[dn(r),up(r)]],[B,B])),unit,[U,U],unit];
  included(P,pzero[i],.02);
  for(const z of pzero[i])if(cd(unit,cq(rect(z,.02)))[0][1]>=0)throw Error('large d positive moment');
 }
}
{
 const E=[-.001,.001], e=[E,E],E2=cq(e),E3=cm(E2,e),E4=cq(E2),E5=cm(E4,e),E6=cq(E3),E7=cm(E6,e),E8=cq(E4);
 const Q=[ca(ca(E7,cscale(E5,[-7,-7])),cscale(E3,[12,12])),
 ca(ca(ca(cscale(E8,[-2,-2]),cscale(E6,[14,14])),ca(cscale(E4,[-13,-13]),cscale(E2,[-35,-35]))),cc(-2)),
 ca(ca(cscale(E5,[-23,-23]),cscale(E3,[71,71])),cscale(e,[42,42])),
 ca(cscale(E2,[-63,-63]),cc(-27))];
 included(Q,[[0,0],[0,Math.sqrt(2/27)],[0,-Math.sqrt(2/27)]],.004);
 // a=k/d near 6, with d=e^2; coefficients are polynomials, so reset d to its full disk enclosure.
 const d=[[-1e-6,1e-6],[-1e-6,1e-6]], d2=cq(d),d3=cm(d2,d),d4=cq(d2);
 const R=[ca(cs(d2,cscale(d,[7,7])),cc(12)),
 ca(ca(ca(cscale(d4,[-2,-2]),cscale(d3,[14,14])),ca(cscale(d2,[-13,-13]),cscale(d,[-35,-35]))),cc(-2)),
 ca(ca(cscale(d4,[-23,-23]),cscale(d3,[71,71])),cscale(d2,[42,42])),
 ca(cscale(d4,[-63,-63]),cscale(d3,[-27,-27]))];
 included(R,[[6,0]],.01);
 const eps=[-.0023,.0023], z=[-.0003,.0003], r0=A(D([2,2],[27,27]),eps);
 const P=[[r0,eps],[z,z],cc(-1),unit],t0=[1/3,1/3+1/Math.sqrt(3),1/3-1/Math.sqrt(3)];
 included(P,t0.map(a=>[a,0]),.03);
 for(const z of t0)if(cd(unit,cq(rect([z,0],.03)))[0][0]<=0)throw Error('small d positive moment');
}
console.log('large and small invariant ends excluded');
