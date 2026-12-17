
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
 while(t>0&&M(Q([t,t]),[t,t])[1]>a[0])t=dn(t);
 while(u>0&&M(Q([u,u]),[u,u])[0]<a[1])u=up(u);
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
const normsign=a=>a[0]>0?1:a[1]<0?-1:0;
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
function rootBoxes(P){
 const points=seeds(P); if(points===null)return null;
 const groups=points.map(a=>({points:[a]}));
 for(let depth=0;depth<3;depth++){
  for(const g of groups){
   const n=g.points.length,c=g.points.reduce(na,[0,0]).map(x=>x/n);
   const L=shifted(P,c),A=normlo(L[n]);
   if(A<=0)return null;
   let r=Math.max(...g.points.map(x=>nabs(ns(x,c))))*1.05 + 1e-15*(1+nabs(c));
   for(let j=0;j<n;j++)r=Math.max(r,Math.pow(2.5*normhi(L[j])/A,1/(n-j)));
   if(!(r<1e35))return null;
   g.ok=false;
   for(let i=0;i<5;i++,r*=1.3)if(certify(L,r,n)){g.ok=true;break;}
   g.c=c;g.r=r;
  }
  let changed=false;
  for(let i=0;i<groups.length&&!changed;i++)for(let j=0;j<i;j++){
   const a=groups[i],b=groups[j];
   if(normlo(cs(point(a.c),point(b.c)))<=up(a.r+b.r)){
    b.points.push(...a.points); groups.splice(i,1);changed=true;break;
   }
  }
  if(!changed)return groups.every(g=>g.ok)?groups:null;
 }
 return null;
}
const poles=[[0,1],[0,2],[1,2]];
function positiveFilters(t){
 const Qt=t.map(n2),maxlow=Math.max(...Qt.map(q=>q[0])), minhigh=Math.min(...Qt.map(q=>q[1]));
 if(minhigh<dn(dn(1e-5)*maxlow))return 1;
 const ww=t.map(z=>cd(unit,cq(z)));if(ww.some(x=>x===null))return 0;
 if(ww.every(x=>x[0][0]>0)||ww.every(x=>x[0][1]<0))return 2;
 let B=ww.map((_,i)=>cm(ww[(i+1)%3],Cconj(ww[(i+2)%3]))[1]);
 if(B.some(a=>a[0]>0)&&B.some(a=>a[1]<0))return 2;
 if(B.every(a=>a[1]<0))B=B.map(N);
 let active=[];
 const ss=t.map((z,i)=>csca(z,B[i]));
 for(let i=0;i<3;i++){
  const a=ss[(i+1)%3],b=ss[(i+2)%3];
  // The signs can be absorbed into t but the potential then changes edge signs.
  for(const sg of [1,-1]){
   const S=ca(a,sg>0?b:cn(b));
   if(has(Sreal(n2(S),n2(ss[i]))))active.push([i,sg,S]);
  }
 }
 if(!active.length)return 3;
 let L=[zero,zero];
 for(let i=0;i<3;i++){
  const [a,b]=poles[i],f=cd(cm(t[a],t[b]),cs(cq(t[b]),cq(t[a])));
  if(f===null)return 0;
  L=ca(L,csca(f,M(M(B[a],B[b]),[i===1?-1:1,i===1?-1:1])));
 }
 if(!has(L[0]))return 4;
 // Coprime stationary curve checks near the two certified mixed local cases.
 // Normalize by the same-phase member with sufficient lower modulus and weight.
 if(B.some(a=>a[0]<=0))return 0;
 let Bn=B.map(x=>D(x,B[0]));
 let tn=t.map(x=>cd(x,t[0])); if(tn.some(x=>x===null))return 0;
 let wn=tn.map(x=>cd(unit,cq(x)));if(wn.some(x=>x===null))return 0;
 const vv=[zero,one,N(D(Bn[1],Bn[2]))],mm=[zero,zero,D(one,Bn[2])];
 let l=[zero,zero],H=[zero,zero],Bp=[zero,zero];
 for(let j=0;j<3;j++){
  Bp=ca(Bp,csca(cq(tn[j]),Bn[j]));
  const [a,b]=poles[j],w=cs(wn[a],wn[b]), wv=cd([Sreal(vv[a],vv[b]),zero],w), wm=cd([Sreal(mm[a],mm[b]),zero],w);
  const iv=cd([vv[a],zero],wn[a]),jv=cd([vv[b],zero],wn[b]),im=cd([mm[a],zero],wn[a]),jm=cd([mm[b],zero],wn[b]);
  if([wv,wm,iv,jv,im,jm].some(z=>z===null))return 0;
  const d=cs(csca(ca(iv,jv),[.5,.5]),wv),m=cs(csca(ca(im,jm),[.5,.5]),wm);
  const h=ca(cq(d),cs(cq(wv),csca(ca(cq(iv),cq(jv)),[.5,.5])));
  const ee=cd(cm(tn[a],tn[b]),cs(cq(tn[b]),cq(tn[a])));
  if(ee===null)return 0;
  const e=csca(cm([zero,one],ee),M(M(Bn[a],Bn[b]),[j===1?-1:1,j===1?-1:1]));
  l=ca(l,cm(e,m));H=ca(H,cm(e,h));
 }
 for(const [i,sg,S0] of active){
  const k=cd(cn(S0),ss[i]);if(k===null)return 0;
  const E=[unit,unit,unit];E[i]=k;E[(i+2)%3]=sg>0?unit:cn(unit);
  const del=cs(cm(E[1],cp3(tn[1])),cm(E[2],cp3(tn[2])));
  const fac=cm(cm(k,H),Cconj(cq(del)));
  const a=n2(cs(unit,k)),b=n2(ca(unit,k)),root=A(cb([Math.max(0,a[0]),a[1]]),cb([Math.max(0,b[0]),b[1]]));
  if(root[0]<=0)return 0;
  const G=D(rad(M(a,b)),M(Q(root),root));
  for(const o of [-1,1])for(const s of [-1,1]){
   const lam=csca(l,[o,o]), orientedFac=csca(fac,[o,o]);
   const N0=cs(csca(cs(csca(lam,[2,2]),Bp),M([s/2,s/2],G)),lam);
   const R=cm(N0,orientedFac);
   if(has(R[1]) && M(k[0],R[0])[0]<0)return 0;
  }
 }
 return 5;
}
const cp3=a=>cm(a,cq(a)),Sreal=S;
function trProof(d){
 const g=rootBoxes(qp(d));
 if(g===null)return 0;
 let score=0;
 for(const z of g){
  const K=rect(z.c,z.r), q=cm(d,K),r=cm(q,K);
  const t=rootBoxes([cn(r),q,cc(-1),unit]);
  if(t===null||t.length!==3)return 0;
  score=positiveFilters(t.map(z=>rect(z.c,z.r)));
  if(score===0)return 0;
 }
 return score;
}
const absL=a=>up(Math.max(Math.abs(a[0][0]),Math.abs(a[0][1]))+Math.max(Math.abs(a[1][0]),Math.abs(a[1][1])));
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
function rootJetsK(d){
 const x0=point(mid(d)),dx=cs(d,x0),xmax=normhi(dx), p=qp(x0), kr=seeds(p);
 if(!kr)return null;
 const ans=[];
 for(let c of kr){
  const realAxis=d[1][0]===0&&d[1][1]===0;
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
 const half=C(cc(.5)), minusI=C([zero,[-.5,-.5]]);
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
  const u=width(a),lo=normlo(a[0]);
  if(lo<=u)return null;
  const v=cd(unit,a[0]);if(v===null)return null;
  const q=cn(cq(v)),lo2=dn(lo*lo),diff=dn(lo-u);
  const rem=up(up(a[3]/lo2)+up(up(u*u)/dn(lo2*diff)));
  return [v,cm(q,a[1]),cm(q,a[2]),rem];
 }
 const re=a=>mul(half,add(a,conj(a))), im=a=>mul(minusI,sub(a,conj(a)));
 function box(a){
  const x=ca(ca(a[0],csca(ca(a[1],a[2]),dx[0])),csca(cm([zero,one],cs(a[1],a[2])),dx[1]));
  return [A(x[0],[-a[3],a[3]]),A(x[1],[-a[3],a[3]])];
 }
 const abs2=a=>mul(a,conj(a));
 const Q=F.map(a=>box(abs2(a))[0]); const maxlow=Math.max(...Q.map(q=>q[0]));
 if(Math.min(...Q.map(q=>q[1]))<dn(dn(1e-5)*maxlow))return 1;
 const w=F.map(a=>inv(mul(a,a)));if(w.some(a=>a===null))return 0;
 if(w.every(a=>box(a)[0][0]>0)||w.every(a=>box(a)[0][1]<0))return 2;
 const B=w.map((_,i)=>im(mul(w[(i+1)%3],conj(w[(i+2)%3]))));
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
 for(let i=0;i<3;i++){
  const [a,b]=poles[i],u=inv(sub(mul(F[b],F[b]),mul(F[a],F[a])));
  if(u===null)return 0;
  let y=mul(mul(mul(B[a],B[b]),mul(F[a],F[b])),u);
  if(i===1)y=neg(y);
  E=add(E,y);
 }
 if(!has(box(E)[0]))return 4;
 return 0;
}
function trJet(d){
 const g=rootJetsK(d); if(g===null)return 0;
 let score=0;
 for(const k of g){if(d[1][0]===0&&d[1][1]===0&&k.k0[1][0]===0&&k.L[1][0]===0){score=6;continue;}const t=rootJetsT(d,k);if(t===null)return 0;score=affineTest(t,k)||positiveFilters(t.map(a=>a.B));if(!score)return 0;}
 return score;
}
const [qa,exc]=JSON.parse(require('fs').readFileSync(0,'utf8'));
const intervals=[];
for(const [a,b] of [[-.411575221,-.023525433],[dn(.000001),2.882219505]])
 for(let i=0;i<128;i++)intervals.push([i===0?a:a+(b-a)*i/128,i===127?b:a+(b-a)*(i+1)/128]);
let old=intervals;
const totals=Array(7).fill(0);
let skipped=0,n=0;
for(let depth=0;depth<45&&old.length;depth++){
 const next=[];
 for(const [a,b] of old){
  if(exc.some(c=>a>up(c-.0000000008)&&b<dn(c+.0000000008))){skipped++;continue;}
  const sc=trJet([[a,b],[0,0]]);totals[sc]++;n++;
  if(!sc){const c=(a+b)/2;if(!(a<c&&c<b))throw Error('interval split');next.push([a,c],[c,b]);}
 }
 old=next;
}
if(old.length)throw Error('unresolved real-axis intervals: '+old.length);
console.log('real quotient axis excluded:',n,'tube tests;',skipped,'previous branch boxes;',totals);
