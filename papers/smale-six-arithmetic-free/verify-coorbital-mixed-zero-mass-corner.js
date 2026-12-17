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
function qp(d){
 const u=cq(d),v=cm(u,d),w=cq(u);
 return [ca(cs(v,cscale(u,[7,7])),cscale(d,[12,12])),
   cs(ca(ca(cscale(w,[-2,-2]),cscale(v,[14,14])),ca(cscale(u,[-13,-13]),cscale(d,[-35,-35]))),cc(2)),
   ca(cscale(v,[-23,-23]),ca(cscale(u,[71,71]),cscale(d,[42,42]))),
   ca(cscale(u,[-63,-63]),cscale(d,[-27,-27]))];
}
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
const ta=[[0,0,3,1],[0,0,2,-1],[1,1,1,1],[1,2,0,-1]];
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
function rootJetsK(d,anch=false){
 const x0=point(anch?[mid(d)[0],0]:mid(d)),dx=cs(d,x0),xmax=normhi(dx), p=qp(x0), kr=seeds(p);
 if(!kr)return null;
 const ans=[];
 for(let c of kr){
  const realAxis=anch||(d[1][0]===0&&d[1][1]===0);
  if(realAxis&&Math.abs(c[1])<1e-10)c=[c[0],0];
  const k0=point(c),Fk=fp(qa,[x0,k0],[0,1]);
  const z=cd(cn(fp(qa,[x0,k0],[1,0])),Fk);
  if(z===null)return null;
  const L=point(realAxis&&c[1]===0? [mid(z)[0],0] : mid(z)),K0=ca(k0,cm(L,dx)), lin=fl(qa,[aff(x0,unit),aff(k0,L)]), residual=sumAbsPoly(lin,xmax);
  const g=normlo(Fk);
  let r=Math.max(1e-14*(1+nabs(c)),2*residual/g), ok=false;
  let box;
  for(let h=0;h<5;h++,r*=2){
   box=ca(K0,[[-r,r],[-r,r]]);
   const D=fp(qa,[d,box],[1,1]),E=fp(qa,[d,box],[0,2]);
   const change=up(up(normhi(ca(D,cm(L,E)))*xmax)+up(normhi(E)*r));
   if (dn(g*r)>up(residual+up(change*r))){ok=true;break;}
  }
  if(!ok)return null;
  for(const a of ans){
   const z=ca(cs(k0,a.k0),cm(cs(L,a.L),dx));
   if(normlo(z)<=up(r+a.r))return null;
  }
  ans.push({k0,L,r,box,x0,dx,xmax});
 }
 return ans;
}
// The k-tube error also contributes to the t residual and derivative.
function rootJetsT(d,k){
 const {k0,L,r,box,x0,dx,xmax}=k, q=cm(x0,k0),p=[cn(cm(q,k0)),q,cc(-1),unit],tr=seeds(p);
 if(!tr)return null;
 const ans=[];
 for(const c of tr){
  const t0=point(c),args=[x0,k0,t0],Ft=fp(ta,args,[0,0,1]);
  const z=cd(cn(ca(fp(ta,args,[1,0,0]),cm(L,fp(ta,args,[0,1,0])))),Ft);
  if(z===null)return null;
  const T=point(mid(z)), T0=ca(t0,cm(T,dx)),lin=fl(ta,[aff(x0,unit),aff(k0,L),aff(t0,T)]);
  const DD=fp(ta,[d,box,T0],[0,1,0]);
  const residual=up(sumAbsPoly(lin,xmax)+up(normhi(DD)*r)),g=normlo(Ft);
  let s=Math.max(1e-14*(1+nabs(c)),2*residual/g),ok=false,B;
  for(let j=0;j<5;j++,s*=2){
   B=ca(T0,[[-s,s],[-s,s]]);
   const dv=fp(ta,[d,box,B],[1,0,1]),kv=fp(ta,[d,box,B],[0,1,1]),tv=fp(ta,[d,box,B],[0,0,2]);
   const change=up(up(normhi(ca(ca(dv,cm(L,kv)),cm(T,tv)))*xmax)+up(up(normhi(kv)*r)+up(normhi(tv)*s)));
   if(dn(g*s)>up(residual+up(change*s))){ok=true;break;}
  }
  if(!ok)return null;
  for(const a of ans)if(normlo(ca(cs(t0,a.t0),cm(cs(T,a.T),dx)))<=up(s+a.s))return null;
  ans.push({t0,T,s,B});
 }
 return ans;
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
 if(Math.min(...Q.map(q=>q[1]))<dn(dn(1e-5)*maxlow))return 1;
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
function checkThird(H,K,k1,k2,raw,T,Fa){
 const half=[.5,.5], Z=[zero,zero], acc=()=>{
 const ks=[K,k1,cscale(k2,half),Z], ds=[H,unit,Z,Z];
 const k3=cd(cn(fl(qa,[ds,ks])[3]),Fa(0,1)); if(!k3)return null;
 ks[3]=k3;
 return raw.map((a,i)=>{
   const ts=[T[i][0],T[i][1],cscale(cn(T[i][4]),half),Z];
   const t3=cd(cn(fl(ta,[ds,ks,ts])[3]),fp(ta,[H,K,a.B],[0,0,1]));
   return t3?[...ts.slice(0,3),t3]:null;
 });
 };
 const all=acc();if(!all||all.some(a=>!a))return false;
 function M(a,b){return pm(a,b).slice(0,4);}
 function I(a){
  const x=cd(unit,a[0]);if(!x)return null;const b=[x];
  for(let i=1;i<=3;i++){let p=Z;for(let j=1;j<=i;j++)p=ca(p,cm(a[j],b[i-j]));b.push(cn(cm(x,p)));}
  return b;
 }
 function power(z,n){let a=unit;for(let j=0;j<n;j++)a=cm(a,z);return a;}
 const conj=a=>a.map(cconj);
 for(const v of [[1,0],[0,1],[1,1],[1,-1]]){
  const a=all.map(q=>q.map((p,j)=>cm(p,power(point(v),j)))), q=a.map(t=>M(t,t)), w=q.map(I);
  if(w.some(x=>!x))return false;
  const B=w.map((_,i)=>M(w[(i+1)%3],conj(w[(i+2)%3])).map(z=>[z[1],zero]));
  const P=a.map((t,i)=>M(t,B[i]));
  let E=[Z,Z,Z,Z];
  for(const [i,j,sg] of [[0,1,1],[0,2,-1],[1,2,1]]){
   const x=I(q[j].map((z,k)=>cs(z,q[i][k])));if(!x)return false;
   const e=M(M(P[i],P[j]),x);
   E=E.map((z,k)=>sg===1?ca(z,e[k]):cs(z,e[k]));
  }
  if(Math.max(...E[3][0].map(Math.abs))>=(v[0]&&v[1]?550000:150000))return false;
 }
 return true;
}
function cornerBox(H, ref, subdiv=false){
 const D=rootJetsK(H,!subdiv);
 if(!D)return false;
 let num=0;
 for(const k of D){
  const t=rootJetsT(H,k);if(!t)return false;
  const distinguished=(ref?k.box[0][0]>.15&&k.box[0][1]<.19:k.box[0][0]>5&&k.box[0][1]<7)&&k.box[1][0]>-.02&&k.box[1][1]<.02;
  if((!subdiv||!distinguished)&&affineTest(t,k)){
   if(subdiv&&!(ref?(k.box[1][0]>.02||k.box[1][1]<-.02):k.box[0][1]<5))return false;
   continue;
  }
  if(subdiv){
   if(!distinguished)return false;
   num++;
  }else if((ref?k.k0[0][0]>.4:k.k0[0][0]<5)||k.k0[1][0]!==0||k.L[1][0]!==0)return false;
  const c0=t.find(a=>ref?a.B[0][0]>.4:a.B[0][1]<-2),
    cp=t.find(a=>a.B[1][0]>(ref?.2:1)), cn0=t.find(a=>a.B[1][1]<(ref?-.2:-1));
  if(!c0||!cp||!cn0||new Set([c0,cp,cn0]).size!==3)return false;
  if(subdiv && !(c0.B[1][0]>-.2 && c0.B[1][1]<.2 &&
     (ref?(cp.B[0][1]<.4 && cn0.B[0][1]<.4):(cp.B[0][0]>0 && cn0.B[0][0]>0))))return false;
  if(ref&&!subdiv){
   const R=[1.4142135623730947,1.4142135623730954];
   if(Q([R[0],R[0]])[1]>=2||Q([R[1],R[1]])[0]<=2)return false;
   const dx=cs([A(one,R),zero],k.x0), exactK=[S([3,3],M([2,2],R)),zero];
   if(normhi(cs(exactK,ca(k.k0,cm(k.L,dx))))>=k.r)return false;
   const h=S(one,M([.5,.5],R)), vals=[[S(R,one),zero],[h,h],[h,N(h)]];
   for(const [i,z] of [c0,cp,cn0].entries())
    if(normhi(cs(vals[i],ca(z.t0,cm(z.T,dx))))>=z.s)return false;
  }
  const K=k.box, Fa=(i,j)=>fp(qa,[H,K],[i,j]), k1=cd(cn(Fa(1,0)),Fa(0,1));
  if(k1===null)return false;
  const k2=cd(cn(ca(ca(Fa(2,0),cscale(cm(Fa(1,1),k1),[2,2])),cm(Fa(0,2),cq(k1)))),Fa(0,1));
  if(k2===null)return false;
  const two=[2,2], iz=[zero,one];
  const T=[c0,cp,cn0].map(a=>{
   const B=a.B,Fb=(i,j,h)=>fp(ta,[H,K,B],[i,j,h]);
   const t1=cd(cn(ca(Fb(1,0,0),cm(Fb(0,1,0),k1))),Fb(0,0,1));
   if(t1===null)return null;
   const V=[Fb(2,0,0),cscale(cm(Fb(1,1,0),k1),two),cscale(cm(Fb(1,0,1),t1),two),cm(Fb(0,2,0),cq(k1)),cm(Fb(0,1,0),k2),cscale(cm(Fb(0,1,1),cm(k1,t1)),two),cm(Fb(0,0,2),cq(t1))].reduce(ca);
   const t2=cd(cn(V),Fb(0,0,1));
   return t2===null?null:[B,t1,cm(iz,t1),cm(iz,t2),cn(t2)];
  });
  if(T.some(a=>a===null))return false;
  const ad=(a,b)=>a.map((x,i)=>ca(x,b[i])), neg=a=>a.map(cn), sub=(a,b)=>ad(a,neg(b));
  const mul=(a,b)=>[
   cm(a[0],b[0]),ca(cm(a[1],b[0]),cm(a[0],b[1])),ca(cm(a[2],b[0]),cm(a[0],b[2])),
   ca(ca(cm(a[3],b[0]),cm(a[0],b[3])),ca(cm(a[1],b[2]),cm(a[2],b[1]))),
   ca(ca(cm(a[4],b[0]),cm(a[0],b[4])),cscale(cm(a[2],b[2]),two))];
  const cj=a=>a.map(cconj), im=a=>a.map(z=>[z[1],zero]), n2=a=>mul(a,cj(a));
  function inv(a){
   const q=cd(unit,a[0]);if(q===null)return null;
   const v=cq(q),w=cm(v,q), L1=cn(cm(v,a[1])),L2=cn(cm(v,a[2]));
   return [q,L1,L2,cs(cscale(cm(w,cm(a[1],a[2])),two),cm(v,a[3])),
     cs(cscale(cm(w,cq(a[2])),two),cm(v,a[4]))];
  }
  const q=T.map(a=>mul(a,a)),w=q.map(inv);if(w.some(a=>a===null))return false;
  const B=w.map((_,i)=>im(mul(w[(i+1)%3],cj(w[(i+2)%3]))));
  const P=T.map((a,i)=>mul(a,B[i]));
  if([1,-1].some(s=>has(sub(n2(ad(P[1],s>0?P[2]:neg(P[2]))),n2(P[0]))[0][0])))return false;
  for(const i of [1,2])for(const sg of [1,-1]){
   const other=P[3-i], G=sub(n2(ad(P[0],sg>0?other:neg(other))),n2(P[i]));
   if(ref ? (Math.max(...G[1][0].map(Math.abs))>=600 || abslo(G[2][0])<=1200)
          : (normhi(G[1])>=.6||normlo(G[2])<=.9))return false;
  }
  let E=Array.from({length:5},()=>[zero,zero]);
  for(const [a,b,sg] of [[0,1,1],[0,2,-1],[1,2,1]]){
   const v=inv(sub(q[b],q[a]));if(!v)return false;
   const l=mul(mul(P[a],P[b]),v);E=ad(E,sg>0?l:neg(l));
  }
  if(subdiv&&!ref){if(!checkThird(H,K,k1,k2,[c0,cp,cn0],T,Fa))return false;continue;}
  if(ref ? (E[3][0][1]>=-890 || Math.max(...E[4][0].map(Math.abs))>=1400)
         : (E[3][0][0]<=.9||Math.max(...E[4][0].map(Math.abs))>=.5))return false;
 }
 return !subdiv||num===1;
}
const [qa, H, ref, wide]=JSON.parse(require('fs').readFileSync(0,'utf8'));
if(!cornerBox(H,ref))throw Error('corner enclosure failed');
console.log('zero-mass corner at d=1'+(ref?'+':'-')+'sqrt(2) excluded off the real axis');
if(wide){
 const [[L,R],[Y,Z]]=wide, N=ref?16:128;
 if(Y!==0)throw Error('widened chart requires upper reflected box');
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){
  const x=i===0?L:L+(R-L)*i/N, xx=i===N-1?R:L+(R-L)*(i+1)/N;
  if(!cornerBox([[x,xx],[Z*j/N,Z*(j+1)/N]],ref,true))
   throw Error('unresolved wide corner tile '+[i,j]);
 }
 console.log('wide corner: '+N*N+' derivative tiles');
}
