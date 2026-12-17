// Outward two-cubic continuation on the small complex quotient square.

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
const na=(a,b)=>[a[0]+b[0],a[1]+b[1]], ns=(a,b)=>[a[0]-b[0],a[1]-b[1]], nm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
const nd=(a,b)=>{const w=b[0]*b[0]+b[1]*b[1];return [(a[0]*b[0]+a[1]*b[1])/w,(a[1]*b[0]-a[0]*b[1])/w]};
const nabs=a=>Math.hypot(...a), mid=a=>a.map(x=>(x[0]+x[1])/2), normhi=a=>up(Math.max(Math.abs(a[0][0]),Math.abs(a[0][1]))+Math.max(Math.abs(a[1][0]),Math.abs(a[1][1])));
const abslo=a=>!has(a)?Math.min(Math.abs(a[0]),Math.abs(a[1])):0;
const normlo=a=>Math.max(abslo(a[0]),abslo(a[1]));
const point=a=>[[a[0],a[0]],[a[1],a[1]]];
const cc=a=>[[a,a],zero];
const csca=(a,b)=>[M(a[0],b),M(a[1],b)];
function seeds(P){
 const arr=P.map(mid), n=3, ln=arr.map(a=>Math.log(nabs(a))), h=[],r=[];
 for(let j=0;j<=n;j++)if(Number.isFinite(ln[j])){
  while(h.length>1){
    const a=h[h.length-2],b=h[h.length-1];
    if((ln[b]-ln[a])*(j-b)>(ln[j]-ln[b])*(b-a))break;h.pop();
  }h.push(j);
 }
 for(let q=1;q<h.length;q++){
  const i=h[q-1],j=h[q],m=j-i,R=Math.exp((ln[i]-ln[j])/m);
  if(!(R>1e-40&&R<1e40))return null;
  for(let k=0;k<m;k++){const v=2*Math.PI*(k+.173*q)/m;r.push([R*Math.cos(v),R*Math.sin(v)]);}
 }
 if(r.length!==n)return null;
 for(let it=0;it<28;it++){
  let eps=0;
  for(let j=0;j<n;j++){
   let f=arr[n],g=[0,0],v=r[j];
   for(let i=n-1;i>=0;i--){g=na(nm(g,v),f);f=na(nm(f,v),arr[i]);}
   let d=nd(f,g),s=[0,0];
   for(let k=0;k<n;k++)if(k!==j)s=na(s,nd([1,0],ns(v,r[k])));
   d=nd(d,ns([1,0],nm(d,s)));if(!Number.isFinite(d[0]+d[1]))return null;
   r[j]=ns(v,d);eps=Math.max(eps,nabs(d)/(1+nabs(v)));
  }
  if(eps<1e-13)break;
 }
 return r;
}
const pc=(a,n)=>{let w=unit;for(let j=0;j<n;j++)w=cm(w,a);return w;};
const aff=(a,b)=>[a,b];
const pa=(a,b)=>{let w=[];for(let i=0;i<Math.max(a.length,b.length);i++)w.push(ca(a[i]||[zero,zero],b[i]||[zero,zero]));return w;};
const pm=(a,b)=>{const w=Array.from({length:a.length+b.length-1},()=>[zero,zero]);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)w[i+j]=ca(w[i+j],cm(a[i],b[j]));return w;};
const pn=(a,n)=>{let v=[unit];for(let j=0;j<n;j++)v=pm(v,a);return v;};
function fp(tab,args,der){
 let h=[zero,zero];
 for(const row of tab){
  let c=row[row.length-1],i=0,p=unit;
  for(;i<der.length;i++){
   let j=row[i];
   for(let k=0;k<der[i];k++)c*=j--;
   if(!c)break;
   p=cm(p,pc(args[i],j));
  }
  if(c)h=ca(h,csca(p,[c,c]));
 }
 return h;
}
function fl(tab,args){
 let h=[[zero,zero]];
 for(const row of tab){
  let c=row[row.length-1],p=[cc(c)];
  for(let i=0;i<row.length-1;i++)p=pm(p,pn(args[i],row[i]));
  h=pa(h,p);
 }
 return h;
}
function sumAbsPoly(p,r){
 let a=0,w=1;
 for(const z of p){a=up(a+up(normhi(z)*w));w=up(w*r);}
 return a;
}
// Rouché around an affine predictor in d, not a numerical root assertion.
function reconstruct(d,k){
 const {k0,L,r,box,x0,dx,xmax}=k, p=[cn(cq(k0)),k0,cn(x0),unit],tr=seeds(p);
 if(!tr)return null;
 const ans=[];
 for(const c of tr){
  const t0=point(c),args=[x0,k0,t0],Ft=fp(taL,args,[0,0,1]);
  const z=cd(cn(ca(fp(taL,args,[1,0,0]),cm(L,fp(taL,args,[0,1,0])))),Ft);
  if(z===null)return null;
  const T=point(mid(z)), T0=ca(t0,cm(T,dx)),lin=fl(taL,[aff(x0,unit),aff(k0,L),aff(t0,T)]);
  const DD=fp(taL,[d,box,T0],[0,1,0]);
  const residual=up(sumAbsPoly(lin,xmax)+up(normhi(DD)*r)),g=normlo(Ft);
  let s=Math.max(1e-14*(1+nabs(c)),2*residual/g),ok=false,B;
  for(let j=0;j<5;j++,s*=2){
   B=ca(T0,[[-s,s],[-s,s]]);
   const dv=fp(taL,[d,box,B],[1,0,1]),kv=fp(taL,[d,box,B],[0,1,1]),tv=fp(taL,[d,box,B],[0,0,2]);
   const change=up(up(normhi(ca(ca(dv,cm(L,kv)),cm(T,tv)))*xmax)+up(up(normhi(kv)*r)+up(normhi(tv)*s)));
   if(dn(g*s)>up(residual+up(change*s))){ok=true;break;}
  }
  if(!ok)return null;
  for(const a of ans)if(normlo(ca(cs(t0,a.t0),cm(cs(T,a.T),dx)))<=up(s+a.s))return null;
  ans.push({t0,T,s,B});
 }
 return ans;
}
const pp=[[2,0,1],[3,0,-7],[4,0,12],[0,1,-2],[1,1,14],[2,1,-13],[3,1,-35],[4,1,-2],[0,2,-23],[1,2,71],[2,2,42],[0,3,-63],[1,3,-27]];
const taL=[[0,0,3,1],[1,0,2,-1],[0,1,1,1],[0,2,0,-1]];
function coeff(P,x){return [0,1,2,3].map(i=>fp(P.filter(v=>v[1]===i).map(([a,b,c])=>[a,c]),[x],[0]));}
function newtonSeed(P,seed=[.5,0]){
 const C=P.map(mid);let a=seed;
 for(let j=0;j<16;j++){
  let p=C[3],q=[0,0];
  for(let i=2;i>=0;i--){q=na(nm(q,a),p);p=na(nm(p,a),C[i]);}
  const del=nd(p,q);a=ns(a,del);
  if(!Number.isFinite(a[0]+a[1]))return null;
  if(nabs(del)<1e-14)return a;
 }
 return a;
}
function rootJet(d,P,c){
 const x0=point(mid(d)),dx=cs(d,x0),xmax=normhi(dx);
 const k0=point(c), Fk=fp(P,[x0,k0],[0,1]),z=cd(cn(fp(P,[x0,k0],[1,0])),Fk);
 if(!z)return null;
 const L=point(mid(z)),K0=ca(k0,cm(L,dx)), lin=fl(P,[aff(x0,unit),aff(k0,L)]);
 const residual=sumAbsPoly(lin,xmax),g=normlo(Fk);
 let r=Math.max(1e-14*(1+nabs(c)),2*residual/g);
 for(let j=0;j<5;j++,r*=2){
  const box=ca(K0,[[-r,r],[-r,r]]), D=fp(P,[d,box],[1,1]),E=fp(P,[d,box],[0,2]);
  const change=up(up(normhi(ca(D,cm(L,E)))*xmax)+up(normhi(E)*r));
  if(dn(g*r)>up(residual+up(change*r)))return {k0,L,r,box,x0,dx,xmax};
 }
 return null;
}
const ER=up(1/10), AR=.004, TR=.059;
function proveSmall(){
 const pow=(a,n)=>{let v=[1,1];for(let j=0;j<n;j++)v=M(v,a);return v;};
 const r=[0,ER], c=x=>[x,x];
 // Factor the large part of A_a(e,1/2) as -2(1-2e)^2(1-3e).
 const base=M(c(2),M(Q(S(one,M(c(2),c(ER)))),S(one,M(c(3),c(ER)))));
 const bound=arr=>arr.reduce((tot,[k,p])=>A(tot,M(c(k),pow(r,p))),zero)[1];
 const lin=dn(base[0]-bound([[4,2],[12,3],[29/4,4],[81/4,5]]));
 const residual=bound([[1/4,2],[1/4,3],[13/8,4],[27/8,5]]);
 const cubic=bound([[63,4],[27,5]]);
 const quad=bound([[23,2],[71,3],[42+1.5*63,4],[1.5*27,5]]);
 const rhs=up(residual+up(up(AR*AR)*up(quad+up(AR*cubic))));
 if(!(dn(lin*AR)>rhs))throw Error('a root disk');
 const lo=dn(.5-AR),hi=up(.5+AR), h=up(up(ER*up(hi*hi))+up(up(TR*TR)*up(1+TR)));
 if(!(dn(lo*TR)>h))throw Error('tiny reconstruction root');
 const maxlo=dn(lo-up(TR*up(1+TR)));
 if(!(maxlo>0&&up(up(TR*TR)/maxlo)<dn(.03)))throw Error('tiny root ratio');
}
function affineTest(tt,k){
 const dx=k.dx,rho=k.xmax;
 const C=(a,r=0)=>[a,[zero,zero],[zero,zero],r];
 const minusI=C([zero,[-.5,-.5]]);
 const F=tt.map(z=>[z.t0,z.T,[zero,zero],z.s]);
 const add=(a,b)=>[ca(a[0],b[0]),ca(a[1],b[1]),ca(a[2],b[2]),up(a[3]+b[3])];
 const neg=a=>[cn(a[0]),cn(a[1]),cn(a[2]),a[3]];
 const sub=(a,b)=>add(a,neg(b));
 const conj=a=>[cconj(a[0]),cconj(a[2]),cconj(a[1]),a[3]];
 const width=a=>up(up(rho*up(normhi(a[1])+normhi(a[2])))+a[3]);
 function mul(a,b){
  const rem=up(up(up(normhi(a[0])*b[3])+up(normhi(b[0])*a[3]))+up(width(a)*width(b)));
  return [cm(a[0],b[0]),ca(cm(a[0],b[1]),cm(a[1],b[0])),ca(cm(a[0],b[2]),cm(a[2],b[0])),rem];
 }
 function inv(a){
  const u=width(a),lo=normlo(a[0]);if(lo<=u)return null;
  const v=cd(unit,a[0]);if(v===null)return null;
  const q=cn(cq(v)),lo2=dn(lo*lo),diff=dn(lo-u), den=dn(lo2*diff);
  if(lo2<=0||den<=0)return null;
  const rem=up(up(a[3]/lo2)+up(up(u*u)/den));
  return [v,cm(q,a[1]),cm(q,a[2]),rem];
 }
 const im=a=>mul(minusI,sub(a,conj(a)));
 function box(a){
  const x=ca(ca(a[0],csca(ca(a[1],a[2]),dx[0])),csca(cm([zero,one],cs(a[1],a[2])),dx[1]));
  return [A(x[0],[-a[3],a[3]]),A(x[1],[-a[3],a[3]])];
 }
 const abs2=a=>mul(a,conj(a));
 const Q=F.map(a=>box(abs2(a))[0]); const maxlow=Math.max(...Q.map(q=>q[0]));
 if(Math.min(...Q.map(q=>q[1]))<dn(dn(.03)*maxlow))return 1;
 // Clear the common positive denominator in the real reciprocal normal.
 const T=F.map(a=>mul(a,a)), Q2=T.map(abs2);
 if(T.every(a=>box(a)[0][0]>0)||T.every(a=>box(a)[0][1]<0))return 2;
 const B=T.map((_,i)=>mul(Q2[i],im(mul(conj(T[(i+1)%3]),T[(i+2)%3]))));
 const B0=B.map(a=>box(a)[0]);if(B0.some(a=>a[0]>0)&&B0.some(a=>a[1]<0))return 2;
 const S0=F.map((a,i)=>mul(a,B[i]));
 let count=0;
 for(let i=0;i<3;i++)for(const e of [1,-1]){
  const a=S0[(i+1)%3],b=S0[(i+2)%3];
  const z=sub(abs2(add(a,e>0?b:neg(b))),abs2(S0[i]));
  if(has(box(z)[0]))count++;
 }
 if(!count)return 3;
 let E=C([zero,zero]);
 for(const [a,b,sg] of [[0,1,1],[0,2,-1],[1,2,1]]){
  const u=inv(sub(T[b],T[a]));if(u===null)return 0;
  const t=mul(mul(S0[a],S0[b]),u);
  E=add(E,sg>0?t:neg(t));
 }
 return has(box(E)[0])?0:4;
}



function projectionLarge(D){
 const x0=point(mid(D)), P=coeff(pp,x0);
 const f=seeds(P)||[], approx=f.concat([[-2/9,0],[-1/7,0]].map(seed=>newtonSeed(P,seed)).filter(Boolean));
 const lTiny=cm(cq(D),[[dn(.5-AR),up(.5+AR)],[-AR,AR]]), l=[];
 for(const c of approx){
  const k=rootJet(D,pp,c);
  if(k&&normlo(cs(k.box,lTiny))>0&&l.every(z=>normlo(cs(k.box,z.box))>0))l.push(k);
  if(l.length===2)break;
 }
 if(l.length!==2)return false;
 for(const k of l){
  const t=reconstruct(D,k);
  if(!t)return false;
  const S=t.map(q=>cq(q.B)[0]);
  if(!(S.every(x=>x[0]>0)||affineTest(t,k)))return false;
 }
 return true;
}

function factoredSmall(T){
 // Determine the unique small root first; order the other two so that v is near i.
 const t=T.map(z=>z.B).sort((a,b)=>normhi(a)-normhi(b));
 const u0=cd(t[0],t[1]), v0=cd(t[2],t[1]);
 if(!u0||!v0)return 0;
 const sw=v0[1][1]<0;
 const v=sw?cd(t[1],t[2]):v0,u=sw?cd(t[0],t[2]):u0;
 if(!u||!v||v[1][0]<.2)return 0;
 const I=[zero,one], U=cq(u), V=cq(v), v3=cm(v,V), x=cd(U,V);
 if(!x)return 0;
 const h=a=>cd(ca(unit,a),cq(cs(unit,a)));
 const h1=h(U),h2=h(x);
 if(!h1||!h2)return 0;
 const d=cd(cn(cm(cm(U,u),cm(ca(h1,cm(v,h2)),cq(cs(unit,V))))),cm(ca(v,I),v3));
 if(!d)return 0;
 const W=cd(cm(d,ca(v,I)),V);if(!W)return 0;
 const b=cconj(U)[1], delta=cm(W,U)[1], A0=N(M(Q(A(Q(u[0]),Q(u[1]))),W[1]));
 const b2=A(b,delta);
 if([A0,b,b2].some(a=>a[0]>0)&&[A0,b,b2].some(a=>a[1]<0))return 2;
 const m=A(M([2,2],d[1]),A(Q(d[0]),Q(d[1])));
 const G=S(S(M(m,Q(b)),M([2,2],M(b,delta))),Q(delta));
 const A2=M(Q(A0),A(Q(u[0]),Q(u[1])));
 const g2=M([2,2],M(M(A0,b),cm(u,cconj(v))[0])), g3=M([2,2],M(M(A0,b2),u[0]));
 const U0=csca(u,A0), U1=[b2,zero], U2=csca(v,b);
 if([1,-1].some(e=>has(S(A(Q(ca(U1,e===1?U2:cn(U2))[0]),Q(ca(U1,e===1?U2:cn(U2))[1])),A(Q(U0[0]),Q(U0[1]))))))return 0;
 if([A(A(G,A2),g2),S(A(G,A2),g2),A(S(A2,G),g3),S(S(A2,G),g3)].every(a=>!has(a)))return 3;
 const c1=cd(cm(cs(v,unit),ca(v,U)),cm(cs(unit,U),cs(V,U))), c2=cd([delta,zero],cs(unit,U));
 const e2=cd(cm(I,cq(d)),cscale(cs(V,unit),[2,2]));
 if(!c1||!c2||!e2)return 0;
 const E=A(cm(csca(u,A0),ca(csca(c1,b),c2))[0],M(M(b2,b),e2[0]));
 return has(E)?0:4;
}

function top(D,side){
 const z=seeds(coeff(pp,point(mid(D))));if(!z)return false;
 const L=z.map(c=>rootJet(D,pp,c));if(L.some(a=>!a)||L.some((a,i)=>L.slice(0,i).some(b=>normlo(cs(a.box,b.box))<=0)))return false;
 for(const k of L){const t=reconstruct(D,k);if(!t||!(factoredSmall(t)||affineTest(t,k)))return false;}return true;
}
function runSide(S,sign){
 const r=up(1/S),todo=[(sign===1?[0,r]:[-r,0]).concat([0,up(1/(2*S)),0])];let n=0,skip=0,max=0;
 while(todo.length){
   const [a,b,c,d,h]=todo.pop(),D=[[a,b],[c,d]],M2=A(Q(D[0]),Q(D[1]));
   if(M2[1]<dn(.01)||S0(M([S,S],M2),M([sign,sign],D[0]))[0]>0||S0(D[1],M([6,6],M2))[0]>0){skip++;continue;}
   n++;max=Math.max(max,h);
   if(top(D,sign))continue;
   if(h>=45)throw Error('unresolved '+[a,b,c,d]);
   if(b-a>=d-c){let m=(a+b)/2;todo.push([a,m,c,d,h+1],[m,b,c,d,h+1]);}
   else{let m=(c+d)/2;todo.push([a,b,c,m,h+1],[a,b,m,d,h+1]);}
 }
 console.log(S,sign,n,skip,max);
}
const S0=S;
if(process.argv.includes("--left-core"))runSide(2,-1); else runSide(3,-1);
if(!process.argv.includes("--left-core"))runSide(4.015625,1);
