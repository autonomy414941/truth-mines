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
function rootJetsK(d,anch=false,regular=false){
 const x0=point(anch?[mid(d)[0],0]:mid(d)),dx=cs(d,x0),xmax=normhi(dx), p=qp(x0), kr=regular?minusOneSeed(x0):seeds(p);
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
function rootJetsT(d,k,table=ta){
 const {k0,L,r,box,x0,dx,xmax}=k, q=cm(x0,k0),p=table===ta?[cn(cm(q,k0)),q,cc(-1),unit]:[cn(x0),q,cn(cq(k0)),unit],tr=seeds(p);
 if(!tr)return null;
 const ans=[];
 for(const c of tr){
  const t0=point(c),args=[x0,k0,t0],Ft=fp(table,args,[0,0,1]);
  const z=cd(cn(ca(fp(table,args,[1,0,0]),cm(L,fp(table,args,[0,1,0])))),Ft);
  if(z===null)return null;
  const T=point(mid(z)), T0=ca(t0,cm(T,dx)),lin=fl(table,[aff(x0,unit),aff(k0,L),aff(t0,T)]);
  const DD=fp(table,[d,box,T0],[0,1,0]);
  const residual=up(sumAbsPoly(lin,xmax)+up(normhi(DD)*r)),g=normlo(Ft);
  let s=Math.max(1e-14*(1+nabs(c)),2*residual/g),ok=false,B;
  for(let j=0;j<5;j++,s*=2){
   B=ca(T0,[[-s,s],[-s,s]]);
   const dv=fp(table,[d,box,B],[1,0,1]),kv=fp(table,[d,box,B],[0,1,1]),tv=fp(table,[d,box,B],[0,0,2]);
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
 if(Math.min(...Q.map(q=>q[1]))<dn(dn(modulusRatio)*maxlow))return 1;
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


const qa=[[4,1,-2],[3,0,1],[3,1,14],[3,2,-23],[2,2,71],[2,3,-63],[1,0,12],[1,1,-35],[1,2,42],[1,3,-27],[2,0,-7],[2,1,-13],[0,1,-2]];
// Rouché on |t|=1/20: when |d|<5 and |k|<1/500, two roots
// have |t|<1/20 while their sum with the third is 1.
function smallK(D,k){return normhi(D)<5&&normhi(k.box)<dn(.002);}
function deflatedEnergy(D,k,ts){
 if(D[1][0]!==0||k.k0[1][0]!==0||k.L[1][0]!==0)return false;
 const ip=ts.findIndex(t=>t.B[1][0]>0),im=ts.findIndex(t=>t.B[1][1]<0);
 if(ip<0||im<0)return false;
 const dk=cd(cn(fp(qa,[D,k.box],[1,0])),fp(qa,[D,k.box],[0,1]));
 if(!dk)return false;
 const iz=[zero,one], zz=[zero,zero];
 const U=ts.map(t=>{
  const p=[D,k.box,t.B],dt=cd(cn(ca(fp(ta,p,[1,0,0]),cm(dk,fp(ta,p,[0,1,0])))),fp(ta,p,[0,0,1]));
  return dt?[t.B,cm(iz,dt)]:null;
 });
 if(U.some(t=>!t))return false;
 const ad=(a,b)=>[ca(a[0],b[0]),ca(a[1],b[1])], ng=a=>a.map(cn), sb=(a,b)=>ad(a,ng(b)),
   m=(a,b)=>[cm(a[0],b[0]),ca(cm(a[1],b[0]),cm(a[0],b[1]))],
   conj=a=>a.map(cconj), imj=a=>a.map(z=>[z[1],zero]), inv=a=>{
    const q=cd(unit,a[0]);return q?[q,cn(cm(cq(q),a[1]))]:null;
   };
 const T=U.map(t=>m(t,t)), W=T.map(t=>m(t,conj(t)));
 const B=T.map((_,i)=>m(W[i],imj(m(conj(T[(i+1)%3]),T[(i+2)%3]))));
 const V=U.map((t,i)=>m(t,B[i]));
 let E=[zz,zz];
 for(const [a,b,sg] of [[0,1,1],[0,2,-1],[1,2,1]]){
  const r=inv(sb(T[b],T[a]));if(!r)return false;
  const v=m(m(V[a],V[b]),r);E=ad(E,sg===1?v:ng(v));
 }
 return !has(E[1][0]);
}
function lowTest(D){
 const H=[D[0],[0,D[1][1]]], K=rootJetsK(H,true);if(!K)return false;
 return K.every(k=>{
  if(smallK(H,k))return true;
  const t=rootJetsT(H,k);
  return t&&(affineTest(t,k)||deflatedEnergy(H,k,t));
 });
}
function test(D){const k=rootJetsK(D);if(!k)return false;return k.every(q=>{if(lowPositive&&smallK(D,q))return true;const t=rootJetsT(D,q);return t&&affineTest(t,q);});}
function run(region,emit){
 const todo=[region.concat(0)];let n=0,max=0;
 while(todo.length){
  const [a,b,c,d,h]=todo.pop(),D=[[a,b],[c,d]];n++;max=Math.max(max,h);
  if(A(Q(D[0]),Q(D[1]))[0]>100||test(D))continue;
  if(h>=30)throw Error('unresolved '+[a,b,c,d]);
  if(b-a>=d-c){const m=(a+b)/2;todo.push([a,m,c,d,h+1],[m,b,c,d,h+1]);}
  else{const m=(c+d)/2;todo.push([a,b,c,m,h+1],[a,b,m,d,h+1]);}
 }
 emit(n,max);
}

function minusOneSeed(x){
 let a=[-5/9,0];
 for(let i=0;i<6;i++){
  const z=cd(fp(qa,[x,point(a)],[0,0]),fp(qa,[x,point(a)],[0,1]));
  if(!z)return null;
  const [u,v]=mid(z);a[0]-=u;a[1]-=v;
 }
 return [a];
}
function minusOneRegular(D,anchor){
 const K=rootJetsK(D,anchor,true);
 if(!K||K.length!==1)return false;
 const k=K[0], Z=cs(k.box,[[-.5555555555555557,-.5555555555555554],zero]);
 if(A(Q(Z[0]),Q(Z[1]))[1]>=dn(.00499**2))return false;
 const t=rootJetsT(D,k);
 return !!t&&(affineTest(t,k)||(anchor&&deflatedEnergy(D,k,t)));
}
const minusChart=process.argv.includes('--minus-one-local');
const leftCore=process.argv.includes('--central-left');
const negativeJoin=process.argv.includes('--negative-join');
const central=process.argv.includes('--central-join');
const lowPositive=negativeJoin||central||leftCore||minusChart||process.argv.includes('--positive-collar');
const modulusRatio=lowPositive||process.argv.includes('--positive-side') ? .03 : .0098;
function scanPositive(a,cs,mh=66){const st=[a.concat(0)],bad=[];let n=0,sk=0,max=0;while(st.length){const [a,b,c,d,h]=st.pop();if(cs.some(([x,y,r])=>a>=up(x-r)&&b<=dn(x+r)&&c>=up(y-r)&&d<=dn(y+r))){sk++;continue;}n++;max=Math.max(max,h);const D=[[a,b],[c,d]];
 if(minusChart?(minusOneRegular(D,false)||minusOneRegular([[a,b],[0,d]],true)):
    (test(D)||(lowPositive&&lowTest(D))))continue;if(h>=mh){bad.push([a,b,c,d]);if(bad.length>10)break;continue;}if(b-a>=d-c){const m=(a+b)/2;st.push([a,m,c,d,h+1],[m,b,c,d,h+1]);}else{const m=(c+d)/2;st.push([a,b,c,m,h+1],[a,b,m,d,h+1]);}}if(bad.length||st.length)throw Error("unresolved "+JSON.stringify({a,bad,left:st.length}));console.log(JSON.stringify({a,n,sk,max}));}
if(minusChart){
 scanPositive([-1.0035,-.9965,0,.0035],[]);
}else if(leftCore){
 scanPositive([-2,-.5,0,.25],[[-1,0,.00349]]);
}else if(negativeJoin){
 const branch=[[-.41157521996981505,0,1.9e-8]];
 for(const D of [[-.5,-.4375,0,.25],[-.4375,-.40625,.008,.25],
  [-.40625,-.25,0,.25],[-.4375,-.432,0,.008],
  [-.42,-.414224,0,.008],[-.414203,-.40625,0,.008],[-.414224,-.414203,.00001,.008]])
  scanPositive(D,branch);
}else if(central){
 const boxes=[[1.3431108749033638,1.4739544993991458,.8e-9],
  [1.825542369812991,.1277118490649528,3.9e-6],[1.5590730148023937,1.2046349259880293,3.9e-6]];
 scanPositive([.25,2,0,.25],boxes);
 scanPositive([0,2,.25,up(1.6)],boxes);
 scanPositive([-2,0,.25,up(1.6)],boxes);
}else if(lowPositive){
 const boxes=[[2.882219503534653,0,.8e-9],[3,0,.0007],[2.414213562373095,0,.000030]];
 for(const [l,r] of [[2,2.75],[2.75,2.9375],[2.9375,3.0625],[3.0625,3.875],[3.875,257/64]])scanPositive([l,r,0,1/64],boxes);
}else if(process.argv.includes('--positive-side')){
 const boxes=[[2.5133297003467554,1.5277432951180427,.8e-9]];
 for(const [y,z] of [[1/64,25/16],[25/16,2],[2,4],[4,6]])scanPositive([2,257/64,y,z],boxes);
}else if(process.argv.includes('--upper')){
 run([-2,2,3.1,4],(n,h)=>console.log('upper extension 3.1 to 4:',n,'tests; maximum depth',h));
 run([-2,2,4,5],(n,h)=>console.log('upper extension 4 to 5:',n,'tests; maximum depth',h));
}else if(process.argv.includes('--six')){
 run([-2,2,5,6],(n,h)=>console.log('upper extension 5 to 6:',n,'tests; maximum depth',h));
}else if(process.argv.includes('--cap')){
 for(let y=6;y<10;y++)run([-2,2,y,y+1],(n,h)=>console.log('cap extension',y,'to',y+1,n,'tests; maximum depth',h));
}else{
run([-2,2,2,3],(n,h)=>console.log('central upper band:',n,'tests; maximum depth',h));
run([-2,2,dn(1.6),2],(n,h)=>console.log('adjoining lower band:',n,'tests; maximum depth',h));
run([-2,2,3,up(3.1)],(n,h)=>console.log('adjoining upper band:',n,'tests; maximum depth',h));
}
