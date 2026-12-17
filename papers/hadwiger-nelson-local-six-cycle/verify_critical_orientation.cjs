'use strict';
// Infinitesimal list certificates in Q(sqrt(3),sqrt(11)).

const FIELD=[1n,3n,11n,33n],S=10n**45n;
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c;}return a;};
const isqrt=n=>{let lo=0n,hi=n+1n;while(hi-lo>1n){let t=(lo+hi)>>1n;if(t*t<=n)lo=t;else hi=t;}return lo;};
const roots=FIELD.map(r=>isqrt(r*S*S));
function rat(c,d=1n){
 let g=d;for(let a of c)g=gcd(g,a);
 return [c.map(a=>a/g),d/g];
}
const val=(k,d=1)=>rat([BigInt(k),0n,0n,0n],BigInt(d));
const rad=(i,f=1,d=1)=>rat(FIELD.map((_,j)=>i===j?BigInt(f):0n),BigInt(d));
const add=(a,b)=>rat(a[0].map((x,i)=>x*b[1]+b[0][i]*a[1]),a[1]*b[1]);
const neg=a=>[a[0].map(x=>-x),a[1]], sub=(a,b)=>add(a,neg(b));
const mul=(a,b)=>{let out=[0n,0n,0n,0n];for(let i=0;i<4;i++)for(let j=0;j<4;j++)out[i^j]+=a[0][i]*b[0][j]*FIELD[i&j];return rat(out,a[1]*b[1]);};
const sq=a=>mul(a,a);
const is0=a=>a[0].every(z=>!z),eq=(a,b)=>is0(sub(a,b));
function sign(a){
 if(is0(a))return 0;
 let lo=0n,hi=0n;
 for(let i=0;i<4;i++){let x=a[0][i],r=roots[i],t=i?r+1n:r;
  lo+=x*(x>=0n?r:t);hi+=x*(x>=0n?t:r);}
 if(lo>0n)return 1;if(hi<0n)return -1;throw 'uncertain algebraic sign';
}
const zero=val(0),one=val(1),two=val(2),four=val(4);
const conj=a=>[a[0],neg(a[1])];
const Vadd=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])],Vsub=(a,b)=>[sub(a[0],b[0]),sub(a[1],b[1])];
const Vmul=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const Vscale=(a,t)=>[mul(a[0],t),mul(a[1],t)];
const dot=(a,b)=>add(mul(a[0],b[0]),mul(a[1],b[1]));
const cross=(a,b)=>sub(mul(a[0],b[1]),mul(a[1],b[0]));
const nrm=a=>dot(a,a), irot=a=>[neg(a[1]),a[0]];
const ζ=[val(1,2),rad(1,1,2)], u=[add(val(5,12),rad(3,1,12)),sub(rad(1,5,12),rad(2,1,12))];
const root=[rad(1,1,2),val(1,2)];
const cv=[[one,zero]];for(let j=1;j<6;j++)cv.push(Vmul(cv.at(-1),ζ));
const sw=cv.map(z=>Vmul(z,u));
function coord([a,b,c,d]){return Vadd(Vadd([val(a),zero],Vscale(ζ,val(b))),Vmul(u,Vadd([val(c),zero],Vscale(ζ,val(d)))));}
const plus=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]??zero,b[i]??zero));
const pneg=a=>a.map(neg),minus=(a,b)=>plus(a,pneg(b)),pscale=(a,s)=>a.map(x=>mul(x,s));
const times=(a,b)=>{let out=Array.from({length:a.length+b.length-1},()=>zero);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)out[i+j]=add(out[i+j],mul(a[i],b[j]));return out;};
const psq=a=>times(a,a);
function psign(a){for(let x of a){let t=sign(x);if(t)return t;}return 0;}
let H2=[zero,zero]; const split=(x,h,vec,op)=>[op(vec,x),op(vec,h),op(vec,H2)];
const par=(x,h)=>[nrm(x),mul(two,dot(x,h)),add(nrm(h),mul(two,dot(x,H2))),mul(two,dot(h,H2)),nrm(H2)];
function contactSign(x,h,B,ray,side){
 const a=split(x,h,ray,cross),b=pscale(split(x,h,ray,dot),val(side));
 const sa=psign(a),sb=psign(b);
 if(!sa||!sb||sa===sb)return sa||sb;
 const c=minus(times(B,psq(a)),times(minus([four],B),psq(b)));
 const r=psign(c);
 return r===0?0:r>0?sa:sb;
}
const mask=k=>1<<((k+12)%6);
function components(x,h,bit,h2=[zero,zero],bounds=null){ H2=h2;
 let m=63;const B=par(x,h),detail=[];
 function ban(kind,j,p){m&=~p;detail.push([kind,j,p]);}
 if(psign(B)>0&&psign(minus(B,[four]))<0){
 for(let side of [-1,1]){
  let j=cv.findIndex((v,i)=>contactSign(x,h,B,v,side)>0&&contactSign(x,h,B,cv[(i+1)%6],side)<0);
  if(j<0)continue;
  ban('traceInner',j,mask(j+1));
  if(!bounds){const c=contactSign(x,h,B,sw[j],side);if(c)ban('traceOuter',j,mask(j+(c<0?5:4)));}else{const ray=m=>Vmul(cv[j],[val(1000000000000-m*m,1000000000000+m*m),val(2000000*m,1000000000000+m*m)]); if(contactSign(x,h,B,ray(bounds[0]),side)<0)ban('traceOuter',j,mask(j+5));else if(contactSign(x,h,B,ray(bounds[1]),side)>0)ban('traceOuter',j,mask(j+4));}
 }}
 for(let j=0;j<6;j++){
  const w=Vmul(Vsub(x,cv[j]),conj(cv[j])),d=Vmul(h,conj(cv[j])),B=par(w,d);
  const s0=psign(plus(B,pscale(split(w,d,[one,zero],dot),two)));
  const s1=psign(plus(B,pscale(split(w,d,ζ,dot),two)));
  let signs=[s0,s1];
  if(psign(B)>0){
   if(psign(split(w,d,[one,zero],cross))>0&&psign(split(w,d,ζ,cross))<0)signs.push(1);
   if(psign(split(w,d,[one,zero],cross))<0&&psign(split(w,d,ζ,cross))>0)signs.push(psign(minus(B,[four])));
  }
  if(signs.includes(-1)&&signs.includes(1))ban('arc',j,mask(j)|mask(j+5));
 }
 for(let j=0;j<6;j++)for(let k=0;k<2;k++){
  const p=k?sw[j]:cv[j], Δ=Vsub(x,p);
  if(!eq(nrm(Δ),one))continue;
  const sg=psign(minus(par(Δ,h),[one]));
  const o=k?(bit(j)?root:conj(root)):(bit(j-1)?conj(root):root);
  const t=Vmul(p,o);

  function circular(c,τ){
    if(sign(dot(Δ,τ))===sg&&sg!==0)return true;
    if(!c)return false;
    const n=Vsub(c,p),eqv=(a,b)=>a.every((q,i)=>eq(q,b[i]));
    if(eqv(Δ,n)&&is0(dot(Δ,h))&&sign(dot(h,τ))===sg&&sg!==0)return true;
    return eqv(Δ,Vscale(n,val(-1)))&&sg<0;
  }
  const c=k?null:Vadd(p,cv[(j+(bit(j-1)?1:5))%6]);
  if(!bounds&&circular(c,t))ban(k?'switchSeam':'endSeam',j,mask(j+(k?4:3))|mask(j+5)); if(bounds&&!k&&j===5&&sg>0&&eq(Δ[0],one)&&eq(Δ[1],zero))ban('rightS5Interior',j,mask(j+3)|mask(j+5));
  if(!k&&circular(cv[(j+1)%6],Vscale(irot(cv[(j+5)%6]),val(-1))))ban('innerSeam',j,mask(j)|mask(j+1));

 }
 return {mask:m,detail};
}
function verify(pts,h,pat){
 const x=pts.map(coord),b=x.map(p=>components(p,h,j=>(pat>>((j+6)%6))&1)),E=[];
 for(let i=0;i<x.length;i++)for(let j=0;j<i;j++)if(eq(nrm(Vsub(x[i],x[j])),one))E.push([i,j]);
 let nodes=0;
 function solve(a){nodes++;for(let z of a)if(!z)return false;
  let odd=false;for(let [i,j]of E){let p=a[i]&a[j];if(!p)continue;
   if(!(a[i]&(a[i]-1))){a[j]&=~p;odd=true;}
   if(!a[j])return false;
   if(!(a[j]&(a[j]-1))&&a[i]&a[j]){a[i]&=~a[j];odd=true;}
   if(!a[i])return false;
  }
  if(odd)return solve(a);let i=a.findIndex(x=>x&(x-1));if(i<0)return true;
  for(let t=a[i];t;t&=t-1){let c=a.slice();c[i]=t&-t;if(solve(c))return true;}return false;
 }
 let m=b.map(t=>t.mask);return {sat:solve(m.slice()),m,E,nodes,b};
}
const mixed=[[0,0,2,-1],[0,-1,2,-1],[1,1,0,0]];
const right=[[1,1,-1,1],[1,1,0,0],[2,-1,0,2],[0,0,2,-1],[1,-2,2,1],[2,-1,-1,3]];
for(let p=1;p<32;p+=2) {
  const r=verify(mixed,[val(1),val(1,40)],p);
  if(r.sat || r.E.length!==2 || r.m.join()!=='20,16,4')throw new Error(JSON.stringify(r));
}
const r=verify(right,[val(1),val(3,10)],63);
if(r.sat || r.E.length!==5 || r.m.join()!=='9,12,13,4,4,8')throw new Error(JSON.stringify(r));
const t=[rad(2,1,6),val(5,6)],q=[val(5,6),rad(2,-1,6)],z=[zero,zero];
const states=[
 [[2,-2,0,0],[val(1),val(3,5)],z],
 [[2,-1,0,0],t,q],
 [[2,-1,0,0],[val(1),val(3,8)],z],
 [[3,0,-2,1],t,q]
].map(([p,h,k])=>({p:coord(p),h,k}));
// Index 1 is instantiated twice by the tree recursion; no four-cycle claim.
for(const [i,j] of [[0,1],[0,2],[2,3],[3,1]]){
  const d=Vsub(states[i].p,states[j].p);
  const a=sign(dot(d,states[i].h)), b=sign(dot(d,states[j].h));
  if(!eq(nrm(d),one)||!a||a!==b)throw new Error('unrealizable tree edge');
}
for(const bounds of [null,[1,520000],[128000,577350]]){
  const m=states.map(({p,h,k})=>components(p,h,()=>0,k,bounds).mask);
  if(m.join()!=='10,8,34,40')throw new Error('unexpected tree lists: '+m.join());
}
console.log('PASS: all critical-angle orientations, and right-circle forcing on two outer threshold intervals.');
