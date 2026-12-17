// Exact outward interval check for the small-root mixed vertex chart.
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
const fp=(x)=>{const a=x[0],b=x[1],n=rt(A(Q(a),Q(b))),r=rt(M([.5,.5],A(n,a)));return [r,D(b,M([2,2],r))];};
const C0=x=>[x,zero], II=[zero,one];
const inv=a=>cd(unit,a);
const cp=(a,n)=>{let p=unit;for(let j=0;j<n;j++)p=cm(p,a);return p;};
const Rm=(a,...bs)=>bs.reduce(M,a);
function phase(s,quadrant){
 let d=A(one,Q(s)), x=D(S(one,Q(s)),d),y=D(M([2,2],s),d);
 if(quadrant===0)return [x,y];if(quadrant===1)return [N(y),x];if(quadrant===2)return [N(x),N(y)];return [y,N(x)];
}
const ad=(v,d=[zero,zero])=>[v,d];
const aa=(a,b)=>[ca(a[0],b[0]),ca(a[1],b[1])], an=a=>[cn(a[0]),cn(a[1])], as=(a,b)=>aa(a,an(b));
const am=(a,b)=>[cm(a[0],b[0]),ca(cm(a[0],b[1]),cm(a[1],b[0]))];
const ai=a=>{const v=inv(a[0]);if(v===null)throw Error('zero jet');return [v,cn(cm(cq(v),a[1]))];};
const av=(a,b)=>am(a,ai(b));
const ap=(a,n)=>{let p=ad(unit);for(let j=0;j<n;j++)p=am(p,a);return p;};
function test(par,sg){
 const [R,P,F0,quad]=par, [tau,s,r,w]=sg;
 const t=phase(F0,quad), T=cscale(t,R), z=cq(cconj(t)); // z=t^-2 on the unit circle
 const ratio=M(P,M(Q(R),R)), Z=ca(unit,cscale(z,ratio)), MZ=rad(abs2(Z));
 const rho3=M(Q(R),R);
 const AA=A(M([2,2],M(rho3,t[0])),M(ratio,Q(rho3)));
 const C=cb(M(A(one,M(ratio,AA)),MZ));
 const C1=D(A(M(AA,MZ),D(A(M([2,2],z[0]),ratio),A(MZ,one))),A(A(Q(C),C),one));
 const U=cs(z,C0(C1)), sqrtZ=fp(Z);
 const W=cm([zero,[tau,tau]],cd(C0(rt(C)),sqrtZ));
 const WT=cd(W,cm(cp(t,3),Z)); // W derivative in t, divided by L
 const T2=cq(T),W2=cq(W);
 const D1=cs(unit,T2),D2=cs(W2,T2),D3=cs(W2,unit);
 const A1=cm([zero,[s,s]],cd(ca(unit,T2),cq(D1)));
 const A2=cm([zero,M([r,r],C)],cd(cm(W,ca(W2,T2)),cm(Z,cq(D2))));
 const A3=cm([zero,M([-w,-w],M(C,P))],cd(cm(U,W),cm(cp(t,3),cm(cq(Z),cq(D3)))));
 const SS=ca(ca(A1,A2),A3);
 if(!has(SS[0])||!has(SS[1]))return true;
 const W1=cn(cd(U,cm(Z,ca(cd(C0(rt(C)),sqrtZ),unit))));
 const E1=cm([zero,invR(P)],ca(cscale(cd(t,D1),[s,s]),cscale(cd(cm(t,W),D2),M([r,r],C))));
 const E2=cscale(cd(cq(W1),D3),M([tau*w/2,tau*w/2],C));
 if(!has(A(E1[1],E2[1])))return true;
 const Tj=ad(T,C0(R)), Wj=ad(W,cscale(WT,ratio)), zj=ad(z,cscale(cp(cconj(t),3),[-2,-2]));
 const Zj=aa(ad(unit),am(ad(C0(ratio)),zj)), Uj=as(zj,ad(C0(C1))), tj=ad(t,unit);
 const t2=ap(Tj,2),w2=ap(Wj,2),d1=as(ad(unit),t2),d2=as(w2,t2),d3=as(w2,ad(unit));
 const G1=am(ad([zero,[s,s]]),av(aa(ad(unit),t2),ap(d1,2)));
 const G2=am(ad([zero,M([r,r],C)]),av(am(Wj,aa(w2,t2)),am(Zj,ap(d2,2))));
 const G3=am(ad([zero,M([-w,-w],M(C,P))]),av(am(Uj,Wj),am(ap(tj,3),am(ap(Zj,2),ap(d3,2)))));
 const H=aa(aa(G1,G2),G3)[1];
 const Wm=cd(W,cscale(Z,[2,2]));
 const lam13=cm([zero,M([r,r],M(C,Q(R)))],cd(cn(cm(cm(T,ca(W2,T2)),Wm)),cq(D2)));
 const lam23=cm([zero,M([-w,-w],C)],cd(cm(cm(U,Wm),inv(Z)),cq(D3)));
 const lam=ca(lam13,lam23);
 const Bp=ca(cscale(T2,Q(R)),cd(cs(z,C0(A(M([2,2],C1),M(ratio,Q(C1))))),Z));
 const den=M(C,rt(C));
 const qreL=M([-tau,-tau],D(ca(cscale(cm(t,sqrtZ),rho3),cd(z,ca(sqrtZ,unit)))[1],den));
 const kr=M(ratio,qreL);
 const x2=cb(D(S(one,kr),A(one,kr)));
 const x3=M(x2,rt(x2));
 const z2=D(M([2,2],qreL),M(A(one,kr),A(A(one,x2),Q(x2))));
 const eta=[M([tau,tau],x3),one], etp=[M([-tau,-tau],x3),one];
 const Dd=ca(cscale(eta,rho3),cscale(cm(etp,WT),C));
 for(const pair of [-1,1]){
  const N2=cscale(cs(cscale(cs(cscale(lam,[2,2]),Bp),D(M([pair,pair],x3),M([2,2],Q(A(one,x2))))),cscale(lam,A(one,x2))),z2);
  const Pnum=cm(cm(N2,H),cconj(cq(Dd)));
  // the omitted real factor 2/mu and the squared inverse norm are positive
  if(has(Pnum[1])&&Pnum[0][1]>0)return false;
 }
 return true;
}
const invR=a=>D(one,a);
function run(){
 let n=0,un=[];
 for(let tau of [-1,1])for(let s of [-1,1])for(let r of [-1,1])for(let w of [-1,1])for(let quad=0;quad<4;quad++){
  const stack=process.argv.includes('--outer-slab') ? [[dn(.15),up(.16),1.4,22,0,1,0],[dn(.16),up(.17),1.4,22,0,1,0],[dn(.17),up(.18),1.4,22,0,1,0]] : [[0,up(process.argv.includes('--wider') ? .15 : (process.argv.includes('--wide') ? .1 : .01)),1,30,0,1,0]];
  while(stack.length){
   const q=stack.pop(), par=[[q[0],q[1]],[q[2],q[3]],[q[4],q[5]],quad];n++;
   let ok=false;try{ok=test(par,[tau,s,r,w]);}catch(err){if(!(err instanceof TypeError)&&!String(err).includes('zero'))throw err;}
   if(ok)continue;
   if(q[6]>32){un.push([q,tau,s,r,w,quad]);continue;}
   const sizes=[q[6]>22?(q[1]-q[0])*100:0,(q[3]-q[2])/29,q[5]-q[4]],j=sizes.indexOf(Math.max(...sizes));
   const mid=(q[j*2]+q[j*2+1])/2;
   const a=q.slice(),b=q.slice();a[j*2+1]=mid;b[j*2]=mid;a[6]++;b[6]++;stack.push(a,b);
  }
 }
 if(un.length)throw Error('unresolved boxes: '+un.length);
 console.log(n,'boxes; no unresolved box');
}
run()
