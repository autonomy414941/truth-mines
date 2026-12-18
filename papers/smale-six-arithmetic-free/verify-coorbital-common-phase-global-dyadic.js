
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
const has=a=>a[0]<=0&&a[1]>=0, N=a=>[-a[1],-a[0]];
const dv=new DataView(new ArrayBuffer(8));
function bits(x){dv.setFloat64(0,x);let f=dv.getBigUint64(0),e=Number((f>>52n)&2047n);return [(f>>63n?-1n:1n)*((f&((1n<<52n)-1n))+(e?1n<<52n:0n)),e?e-1075:-1074];}
function add(a,b){const e=Math.min(a[1],b[1]);return [(a[0]<<BigInt(a[1]-e))+(b[0]<<BigInt(b[1]-e)),e];}
function mul(a,b){return [a[0]*b[0],a[1]+b[1]];}
function cmp(a,b){return add(a,[-b[0],b[1]])[0];}
function verify(x,q,u){const h=cmp(bits(x),q);if(u?h<0n:h>0n)throw Error('nonenclosure');return x;}
const sum=(a,b,u)=>verify((u?up:dn)(a+b),add(bits(a),bits(b)),u);
const prod=(a,b,u)=>verify((u?up:dn)(a*b),mul(bits(a),bits(b)),u);
const A=(a,b)=>[sum(a[0],b[0],false),sum(a[1],b[1],true)],S=(a,b)=>A(a,N(b));
function M(a,b){const x=a.flatMap(v=>b.map(w=>[v,w]));return [Math.min(...x.map(([v,w])=>prod(v,w,false))),Math.max(...x.map(([v,w])=>prod(v,w,true)))];}
function Q(a){if(has(a))return [0,Math.max(...a.map(x=>prod(x,x,true)))];return [Math.min(...a.map(x=>prod(x,x,false))),Math.max(...a.map(x=>prod(x,x,true)))];}
function recip(x,u){const r=(u?up:dn)(1/x),h=cmp(mul(bits(r),bits(x)),bits(1))*(x<0?-1n:1n);if(u?h<0n:h>0n)throw Error('reciprocal nonenclosure');return r;}
function D(a,b){if(has(b))throw Error('zero denominator');return M(a,[recip(b[1],false),recip(b[0],true)]);}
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
const poly=JSON.parse(require('fs').readFileSync(0,'utf8'));
const sqrt3=rt([3,3]), om=[[-.5,-.5],M([.5,.5],sqrt3)], om2=[om[0],N(om[1])];
const cscale=(a,r)=>[M(a[0],r),M(a[1],r)];
const center=D(one,[3,3]);
function shift(h,B,t){
 const T=cd(t[1],t[0]),U=cd(t[2],t[0]), X=cs(T,om),Y=cs(U,om2);
 const delta=h.map(a=>S(a,center));
 function massDiff(j){
  const x=delta[0], y=delta[j];
  const pp=A(N(A(x,y)),A(A(Q(x),M(x,y)),Q(y)));
  return D(M(S(h[0],h[j]),pp),A(A(Q(B[0]),M(B[0],B[j])),Q(B[j])));
 }
 let Z=cscale(ca(cscale(T,massDiff(1)),cscale(U,massDiff(2))),D([-27,-27],B[0]));
 let px=[[one,zero]],py=[[one,zero]];
 for(let i=1;i<=4;i++){px.push(cm(px[i-1],X));py.push(cm(py[i-1],Y));}
 const size=a=>sum(Math.max(...a[0].map(Math.abs)),Math.max(...a[1].map(Math.abs)),true);
 const rad=Math.max(size(X),size(Y));if(rad>1)return true;
 const pow=[1];for(let i=1;i<=16;i++)pow.push(prod(pow[i-1],rad,true));
 let rem=0;
 for(const [i,j,a,b] of poly){
  if(i+j<2)continue;
  if(i+j>4){rem=sum(rem,prod((Math.abs(a)+2*Math.abs(b))/65536,pow[i+j],true),true);continue;}
  Z=ca(Z,cm(cm(px[i],py[j]),[[a/65536,a/65536],M([b/65536,b/65536],sqrt3)]));
 }
 return has(A(Z[0],[-rem,rem]))&&has(A(Z[1],[-rem,rem]));
}
function terms(a,b,c,d){
 const h=[[a,b],[c,d],S(one,A([a,b],[c,d]))];
 if(h[2][1]<h[1][0]||h[1][1]<h[0][0]) return 0;
 if(h[2][0]<=0||h[2][1]>=1)return 15;
 const f=h.map(x=>S(one,x));
 const z=h.map((x,i)=>cb(D(x,f[i]))), B=z.map((x,i)=>M(x,f[i]));
 const t=[[rt(z[0]),zero]];
 for(let i=1;i<3;i++){
  const den=M(f[0],f[i]);
  const re=N(rt(D(M(M(z[i],h[0]),h[i]),den)));
  const im=rt(D(M(z[i],h[3-i]),den));
  t.push([re,i===1?im:N(im)]);
 }
 const t2=t.map(cq), P=[],E=[];
 for(const [i,j] of pairs){
  const diff=cs(t2[j],t2[i]), prod=cm(t[i],t[j]);
  const g=cd(prod,diff);
  if(g===null)return 15;
  const y=cd(cm(ca(t2[i],t2[j]),cm(cq(prod),prod)),cq(diff));
  if(y===null)return 15;
  P.push(y);E.push(M(M(B[i],B[j]),g[0]));
 }
 let mask=0;
 for(let n=0;n<4;n++){
  const [a,b]=sigs[n];
  const p=ca(ca(P[0],a===1?P[1]:cn(P[1])),b===1?P[2]:cn(P[2]));
  const e=A(A(E[0],a===1?N(E[1]):E[1]),b===1?E[2]:N(E[2]));
  if(has(p[0])&&has(p[1])&&has(e))mask|=1<<n;
 }
 if((mask&1)&&a>.32&&b<.345&&c>.32&&d<.345&&!shift(h,B,t))mask &=~1;
 return mask;
}
const inner=(a,b,c,d,x,y,r)=>(sum(x,-r,true)<a&&b<sum(x,r,false)&&sum(y,-r,true)<c&&d<sum(y,r,false));
const unitc=[one,zero],zeroc=[zero,zero];
const ci=i=>[[i,i],zero];
const JJ=(v,g=[zeroc,zeroc],h=[zeroc,zeroc,zeroc])=>({v,g,h});
const ja=(a,b)=>JJ(ca(a.v,b.v),a.g.map((x,i)=>ca(x,b.g[i])),a.h.map((x,i)=>ca(x,b.h[i])));
const jn=a=>JJ(cn(a.v),a.g.map(cn),a.h.map(cn));
const jsub=(a,b)=>ja(a,jn(b));
const jj=[[0,0],[0,1],[1,1]];
const jm=(a,b)=>JJ(cm(a.v,b.v),a.g.map((x,i)=>ca(cm(x,b.v),cm(a.v,b.g[i]))),
 a.h.map((x,i)=>{const [p,q]=jj[i];return ca(ca(cm(x,b.v),cm(a.v,b.h[i])),ca(cm(a.g[p],b.g[q]),cm(a.g[q],b.g[p])));}));
function jf(a,v,d,e){return JJ(v,a.g.map(x=>cm(d,x)),a.h.map((x,i)=>{const [p,q]=jj[i];return ca(cm(d,x),cm(e,cm(a.g[p],a.g[q])));}));}
function jp(a,n){let t=JJ(unitc);for(let i=0;i<n;i++)t=jm(t,a);return t;}
function ji(a){const v=cd(unitc,a.v);if(v===null)throw Error('jet reciprocal');return jf(a,v,cn(cq(v)),cm(ci(2),cm(cq(v),v)));}
const jd=(a,b)=>jm(a,ji(b));
function jr(a,n){
 const v=n===2?rt(a.v[0]):cb(a.v[0]);
 if(v[0]<=0)throw Error('jet radical');
 let d,e;
 if(n===2){d=D(one,M([2,2],v));e=N(D(one,M([4,4],M(Q(v),v))));}
 else {d=D(one,M([3,3],Q(v)));e=N(D([2,2],M([9,9],M(Q(Q(v)),v))));}
 return jf(a,[v,zero],[d,zero],[e,zero]);
}
function statJet(x,y,signs,clear){
 const J1=JJ(unitc),h0=JJ([x,zero],[unitc,zeroc]),h1=JJ([y,zero],[zeroc,unitc]),h=[h0,h1,jsub(J1,ja(h0,h1))];
 const f=h.map(b=>jsub(J1,b)),z=h.map((b,i)=>jr(jd(b,f[i]),3));
 let t=[jr(z[0],2)];
 for(let i=1;i<=2;i++){
  const den=jm(f[0],f[i]);
  const re=jn(jr(jd(jm(jm(z[i],h[0]),h[i]),den),2));
  const im=jr(jd(jm(z[i],h[3-i]),den),2);
  t.push(ja(re,jm(im,JJ([zero,i===1?one:N(one)]))));
 }
 if(clear)t=t.map(a=>jd(a,t[0]));
 const sq=t.map(a=>jp(a,2));
 const den=pairs.map(([i,j])=>jp(jsub(sq[i],sq[j]),2));
 const num=pairs.map(([i,j])=>jm(ja(sq[i],sq[j]),jp(jm(t[i],t[j]),3)));
 return num.reduce((sum,n,i)=>{
  let v=clear?jm(jm(n,den[(i+1)%3]),den[(i+2)%3]):jd(n,den[i]);
  if(signs[i]===-1)v=jn(v);
  return ja(sum,v);
 },JJ(zeroc));
}
const normR=x=>Math.max(Math.abs(x[0]),Math.abs(x[1]));
const normC=x=>sum(normR(x[0]),normR(x[1]),true);
function local(){
 const CR=A(center,[-.00001000000001,.00001000000001]);
 const CE=A([.251494679,.251494679],[-.00020000000001,.00020000000001]);
 if(terms(...CR,...CR)!==1||terms(...CE,...CE)!==8)throw Error('other local signs');
 const V=statJet(CR,CR,[1,1,1],true);
 const ex=[[[-486,-486],M([486,486],sqrt3)],[[486,486],M([486,486],sqrt3)],[[972,972],zero]];
 const v=Math.max(...V.h.map((w,i)=>normC(cs(w,ex[i]))));
 if(v>=100)throw Error('regular Hessian error '+v);
 const W=statJet(CE,CE,[1,-1,-1],false);
 const mid=[.251494679,.251494679], L=statJet(mid,mid,[1,-1,-1],false);
 const g=W.g, A1=g[0][0], B1=g[1][0], C1=g[0][1], D1=g[1][1];
 const mid1=a=>(a[0]+a[1])/2;
 const a=mid1(L.g[0][0]),b=mid1(L.g[1][0]),c=mid1(L.g[0][1]),d=mid1(L.g[1][1]),det=a*d-b*c;
 const ap=d/det,bp=-b/det,cp=-c/det,dp=a/det;
 const lin=(a,b,U,V)=>A(M([a,a],U),M([b,b],V));
 const n1=sum(normR(S(one,lin(ap,bp,A1,C1))),normR(lin(ap,bp,B1,D1)),true);
 const n2=sum(normR(lin(cp,dp,A1,C1)),normR(S(one,lin(cp,dp,B1,D1))),true);
 if(Math.max(n1,n2)>=.95)throw Error('local injectivity norm');
 console.log('local regular Hessian error',v,'symmetric map injectivity norm',n1,n2);
}
local();
const cuts=[1e-5,1/32,1/4,17/64,5/16,21/64,0.333333333333334];
const stack=cuts.slice(1).map((b,i)=>[cuts[i],b,.01,.5]), Ncheck=[0,0], unresolved=[];
while(stack.length){
 const [a,b,c,d]=stack.pop();
 if(inner(a,b,c,d,1/3,1/3,0.000009)||inner(a,b,c,d,.251494679,.251494679 ,.00019)){Ncheck[1]++;continue;}
 const k=terms(a,b,c,d);
 Ncheck[0]++;
 if(k===0)continue;
 if(Math.max(b-a,d-c)<1e-8){unresolved.push([a,b,c,d,k]);continue;}
 if(b-a>=d-c){const m=(a+b)/2;stack.push([a,m,c,d],[m,b,c,d]);}
 else {const m=(c+d)/2;stack.push([a,b,c,m],[a,b,m,d]);}
}
console.log(Ncheck,unresolved.length,unresolved.slice(0,10));
if(unresolved.length)throw Error('unresolved global boxes');
