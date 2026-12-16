const LL1=.004, LL2=.003, Rtau=.022;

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
const ca=(a,b)=>[A(a[0],b[0]),A(a[1],b[1])], cn=a=>[N(a[0]),N(a[1])];
const cs=(a,b)=>ca(a,cn(b)), cm=(a,b)=>[S(M(a[0],b[0]),M(a[1],b[1])),A(M(a[0],b[1]),M(a[1],b[0]))];
const cq=a=>[S(Q(a[0]),Q(a[1])),M([2,2],M(a[0],a[1]))];
function cd(a,b){const e=A(Q(b[0]),Q(b[1]));if(e[0]<=0)return null;const c=cm(a,[b[0],N(b[1])]);return [D(c[0],e),D(c[1],e)];}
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
 const Er=up(1/4000), E=[-Er,Er], e=[E,E],E2=cq(e),E3=cm(E2,e),E4=cq(E2),E5=cm(E4,e);
 const c1=ca(ca(cscale(E4,[-2,-2]),cscale(E3,[-35,-35])),ca(ca(cscale(E2,[-13,-13]),cscale(e,[14,14])),cc(-2)));
 const P0=[ca(ca(cscale(E4,[12,12]),cscale(E3,[-7,-7])),E2),c1,
  ca(ca(cscale(E2,[42,42]),cscale(e,[71,71])),cc(-23)),ca(cscale(e,[-27,-27]),cc(-63))];
 included(P0,[[0,0]],.001);included(P0,[[-2/9,0]],LL1);included(P0,[[-1/7,0]],LL2); if(up(.001+Math.max(LL1,LL2))>=.14||up(LL1+LL2)>=.079)throw Error('overlap');
 const R=[ca(ca(cscale(E2,[12,12]),cscale(e,[-7,-7])),unit),c1,
  ca(ca(cscale(E4,[42,42]),cscale(E3,[71,71])),cscale(E2,[-23,-23])),
  ca(cscale(E5,[-27,-27]),cscale(E4,[-63,-63]))];
 included(R,[[.5,0]],.01);
 const amax=up(.51), amin=dn(.49), r0=.001;
 if(up(up(Er*Er)*amax)>=.001)throw Error('small branch identification');
 const smallUpper=up(up(up(r0*r0)*up(1+r0))+up(Er*up(amax*amax)));
 if(!(dn(r0*amin)>smallUpper && up(9*up(r0*r0))<dn(.00001)))throw Error('small triplet root');
 for(let i=0;i<2;i++){
 const Lr=up((i===0?LL1:LL2)+2**-52);
 const l0=i===0?-2/9:-1/7,L0=i===0?D([-2,-2],[9,9]):D([-1,-1],[7,7]);
 const r=Rtau, ct=pzero[i].map(z=>[-Math.sqrt(-l0)*z[1],Math.sqrt(-l0)*z[0]]);
 for(const z of ct){
  const t=point(z), t2=cq(t), t3=cm(t,t2), LL=[L0,zero];
  const R0=cs(ca(t3,cm(LL,t)),cq(LL)), J0=ca(cscale(t2,[3,3]),LL);
  const res=A([0,normhi(R0)],A(M([0,normhi(cs(t,cscale(LL,[2,2])))],[0,Lr]),A(Q([0,Lr]),M([0,Er],[0,normhi(t2)]))));
  const J=A([0,Lr],M([0,Er],[0,up(2*normhi(t))]));
  const R2=A(M([0,3],[0,normhi(t)]),[0,Er]);
  const lhs=M([dn(normlo(J0)-J[1]),normhi(J0)],[r,r]);
  const rhs=A(res,A(M(R2,Q([r,r])),M(Q([r,r]),[r,r])));
  if(!(lhs[0]>rhs[1]))throw Error('scaled tau disk '+i+' '+z);
  if(cq(rect(z,r))[0][0]<=0)throw Error('tau positive real-square');
 }
 for(let m=0;m<3;m++)for(let n=0;n<m;n++)
  if(normlo(cs(point(ct[m]),point(ct[n])))<=up(2*r))throw Error('tau disks overlap');
 }
}
console.log('outer quotient region |d| >= 4000 excluded');
