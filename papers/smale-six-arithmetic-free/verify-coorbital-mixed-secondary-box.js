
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
function ratios(H0,H1,S0,ss){
 const H2=S(one,A(H0,H1));if(H2[1]<0)return false;
 if(H2[0]<=0||H2[1]>=1)return null;
 const H=[H0,H1,H2],m=H.map(a=>S(one,a));
 const c1=N(rad(D(M(H0,H1),M(m[0],m[1]))));
 const s1=rad(D(H2,M(m[0],m[1])));
 const c2=N(rad(D(M(H0,H2),M(m[0],m[2]))));
 const s2=rad(D(H1,M(m[0],m[2])));
 const ee=[unit,[ss>0?c1:N(c1),s1],[c2,ss>0?N(s2):s2]];
 const S1=S(one,S0),P=ca([S0,zero],cscale(ee[1],S1));
 const S2=rad(abs2(P));if(S2[0]<=0)return null;
 const amp=[S0,S1,S2].map((a,i)=>cb(D(a,m[i])));
 if(amp.some(a=>a[0]<=0))return null;
 const t=ee.map((a,i)=>cscale(a,amp[i]));
 const B=amp.map((a,i)=>M(Q(a),m[i]));
 const k=cd(cn(P),cscale(ee[2],S2));if(k===null)return null;
 return [t,B,k];
}
function filt(t,B,k,ss){
 const t2=t.map(cq), P=[], E=[];
 for(const [i,j] of pairs){
  const d=cs(t2[j],t2[i]),prod=cm(t[i],t[j]);
  const v=cd(prod,d);if(v===null)return false;
  const Y=cd(cm(ca(t2[i],t2[j]),cm(cq(prod),prod)),cq(d));if(Y===null)return false;
  P.push(Y);E.push(cscale(v,M(B[i],B[j])));
 }
 const active=[];
 sigs.forEach(([a,b])=>{
  const v=ca(ca(P[0],a>0?P[1]:cn(P[1])),b>0?P[2]:cn(P[2]));
  const e=ca(ca(E[0],a>0?cn(E[1]):E[1]),b>0?E[2]:cn(E[2]));
  if(has(v[0])&&has(v[1])&&has(e[0]))active.push([a,b]);
 });
 if(active.length===0)return true;
 const t0=t[0];t=t.map(a=>cd(a,t0));B=B.map(b=>D(b,B[0]));
 const w=t.map(a=>cd(unit,cq(a)));if(w.some(a=>a===null))return false;
 const mv=[zero,zero,D(one,B[2])], vv=[zero,one,N(D(B[1],B[2]))];
 const normd=[],normm=[],normh=[];
 for(const [i,j] of pairs){
  const W=cs(w[i],w[j]), dv=S(vv[i],vv[j]), dm=S(mv[i],mv[j]);
  const Wv=cd([dv,zero],W), Wm=cd([dm,zero],W), iv=cd([vv[i],zero],w[i]), jv=cd([vv[j],zero],w[j]);
  const im=cd([mv[i],zero],w[i]), jm=cd([mv[j],zero],w[j]);
  if([Wv,Wm,iv,jv,im,jm].some(a=>a===null))return false;
  const d=cs(cscale(ca(iv,jv),[.5,.5]),Wv);
  const m=cs(cscale(ca(im,jm),[.5,.5]),Wm);
  const h=ca(cq(d),cs(cq(Wv),cscale(ca(cq(iv),cq(jv)),[.5,.5])));
  const e=cd(cm(t[i],t[j]),cs(cq(t[j]),cq(t[i])));if(e===null)return false;
  const ee=cscale(cm([zero,one],e),M(B[i],B[j]));
  normm.push(cm(ee,m));normh.push(cm(ee,h));
 }
 let Bp=[zero,zero];for(let i=0;i<3;i++)Bp=ca(Bp,cscale(cq(t[i]),B[i]));
 const dif=cs(cm(cq(t[1]),t[1]),cm(k,cm(cq(t[2]),t[2])));
 const expr=cm(k,cconj(cq(dif)));
 const a=abs2(cs(unit,k)),b=abs2(ca(unit,k));
 const gg=A(cb([Math.max(a[0],0),a[1]]),cb([Math.max(b[0],0),b[1]]));
 if(gg[0]<=0)return false;
 const g=D(rad(M(a,b)),M(Q(gg),gg));
 for(const [a,b] of active){
  const lam=ca(ca(normm[0],a>0?cn(normm[1]):normm[1]),b>0?normm[2]:cn(normm[2]));
  const H=ca(ca(normh[0],a>0?cn(normh[1]):normh[1]),b>0?normh[2]:cn(normh[2]));
  const C=cm(expr,H);
  for(const o of [-1,1])for(const sA of [-1,1]){
   const lam0=cscale(lam,[o,o]);
   const L=cs(cscale(cs(cscale(lam0,[2,2]),Bp),M([sA/2,sA/2],g)),lam0);
   const W=cm(L,cscale(C,[o,o]));
   if(has(W[1]) && M(W[0],k[0])[0]<0)return false;
  }
 }
 return true;
}
const h=A([.29434825,.29434825],[-.00010000000001,.00010000000001]);
const r=A([.5,.5],[-.00010000000001,.00010000000001]);
const C=ratios(h,h,r,-1);
if (C===false || C===null || !filt(...C,-1)) throw Error('secondary mixed chart did not close');
console.log('secondary mixed chart: both signed pair choices excluded on the radius 1e-4 box');
