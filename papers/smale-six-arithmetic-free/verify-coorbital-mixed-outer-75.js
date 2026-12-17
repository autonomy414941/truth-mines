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
const ER=up(1/75), AR=.0002, TR=.0069;
function proveSmall(){
 const E=[[-ER,ER],[-ER,ER]], E2=cq(E), E3=cm(E2,E), E4=cq(E2), E5=cm(E4,E);
 const c1=ca(ca(cscale(E4,[-2,-2]),cscale(E3,[-35,-35])),ca(ca(cscale(E2,[-13,-13]),cscale(E,[14,14])),cc(-2)));
 const c2=cm(E2,ca(ca(cscale(E2,[42,42]),cscale(E,[71,71])),cc(-23)));
 const c3=ca(cscale(E5,[-27,-27]),cscale(E4,[-63,-63]));
 const r0=cm(E2,ca(ca(cc(-.25),cscale(E,[.25,.25])),ca(cscale(E2,[13/8,13/8]),cscale(E3,[-27/8,-27/8]))));
 const d1=ca(ca(c1,c2),cscale(c3,[.75,.75])), d2=ca(c2,cscale(c3,[1.5,1.5]));
 const r2=up(AR*AR), rhs=up(normhi(r0)+up(r2*up(normhi(d2)+up(AR*normhi(c3)))));
 if(!(dn(normlo(d1)*AR)>rhs))throw Error('a root disk');
 const lo=dn(.5-AR),hi=up(.5+AR), h=up(up(ER*up(hi*hi))+up(up(TR*TR)*up(1+TR)));
 if(!(dn(lo*TR)>h))throw Error('tiny reconstruction root');
 const maxlo=dn(lo-up(TR*up(1+TR)));
 if(!(maxlo>0&&up(up(TR*TR)/maxlo)<dn(.000099)))throw Error('tiny root ratio');
}
function projectionLarge(D){
 const x0=point(mid(D)), P=coeff(pp,x0);
 const approx=[[-2/9,0],[-1/7,0]].map(seed=>newtonSeed(P,seed));
 if(approx.some(a=>!a))return false;
 const l=approx.map(c=>rootJet(D,pp,c));
 if(l.some(x=>!x)||normlo(cs(l[0].box,l[1].box))<=0)return false;
 const lTiny=cm(cq(D),[[dn(.5-AR),up(.5+AR)],[-AR,AR]]);
 if(l.some(k=>normlo(cs(k.box,lTiny))<=0))return false;
 for(const k of l){
  const t=reconstruct(D,k);
  if(!t)return false;
  const S=t.map(q=>cq(q.B)[0]);
  if(!S.every(x=>x[0]>0))return false;
 }
 return true;
}

proveSmall();
const pending=[[-ER,ER,0,ER,0]];let tests=0,max=0;
while(pending.length){
 const [a,b,c,d,n]=pending.pop(),E=[[a,b],[c,d]];
 tests++;max=Math.max(max,n);
 if(projectionLarge(E))continue;
 if(n>=32)throw Error('unresolved '+[a,b,c,d]);
 if(b-a>=d-c){const m=(a+b)/2;pending.push([a,m,c,d,n+1],[m,b,c,d,n+1]);}
 else{const m=(c+d)/2;pending.push([a,b,c,m,n+1],[a,b,m,d,n+1]);}
}
console.log('|d|>=75 excluded:',tests,'outer half-square tests; maximum depth',max);
