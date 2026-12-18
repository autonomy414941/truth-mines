// Recheck the root witnesses using exact dyadic polynomial translation.
// Optional exact physical tests for ordinary panels; not a global cover proof.
const fs=require('fs'),path=require('path');
let src=fs.readFileSync(path.join(__dirname,'verify-coorbital-mixed-outer-10.js'),'utf8');
src=src.replace(/\btests\b/g,'visited').replace(/(?<!\.)\bmax\b/g,'depthMax');
const physical=true;
for(const [a,b] of [
 [" return ans;\n}", " exactT(d,k,ans,taL);return ans;\n}"],
 [" for(const k of l){"," exactK(l,D);exactTinyDisjoint(D,l);for(const k of l){"],
 ["if(!(S.every(x=>x[0]>0)||affineTest(t,k)))","if(!capPhysical(t,k))"],
 ["if(A(Q(E[0]),Q(E[1]))[0]>up(ER*ER))","if(outerSkip(E))"],["\nproveSmall();","\nexactSmall();"]
]){if(!src.includes(a))throw Error('hook '+a);src=src.replace(a,b);}
const verifier=String.raw`
const bit=new DataView(new ArrayBuffer(8));
function dy(x){bit.setFloat64(0,x);const f=bit.getBigUint64(0),e=Number(f>>52n&2047n),v=f&((1n<<52n)-1n);if(e===2047)throw Error('nonfinite dyadic');return [(f>>63n?-1n:1n)*(e===0?v:v+(1n<<52n)),e===0?-1074:e-1075];}
const Z=[0n,0],I0=[1n,0];
function add(a,b){
 if(!a[0])return b;if(!b[0])return a;
 const e=Math.min(a[1],b[1]);return [(a[0]<<BigInt(a[1]-e))+(b[0]<<BigInt(b[1]-e)),e];
}
const neg=a=>[-a[0],a[1]], mul=(a,b)=>a[0]&&b[0]?[a[0]*b[0],a[1]+b[1]]:Z, abs=a=>a[0]<0n?neg(a):a;
const sub=(a,b)=>add(a,neg(b));const gt=(a,b)=>sub(a,b)[0]>0n;
const plus=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])];
const times=(a,b)=>[sub(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[0],b[1]),mul(a[1],b[0]))];
const cz=[Z,Z],cc1=[I0,Z],co=b=>b.map(a=>dy(a[0]));
const p1=n=>new Map([[0,[dy(n),Z]]]);
const lin=(x,L,d)=>new Map([[0,co(x)],[1,times(co(L),[dy(d),Z])]]);
const shift=(p,n,d)=>{p.set(n,[dy(d),Z]);return p;};
function prod(p,q){const r=new Map();for(const [i,a] of p)for(const [j,b] of q)r.set(i+j,plus(r.get(i+j)??cz,times(a,b)));return r;}
function cert(table,polys,lead){
 const m=new Map(), cache=polys.map(p=>[p1(1),p]);
 for(const row of table){
  if(row.slice(0,-1).reduce((a,b)=>a+b,0)>=16)throw Error('monomial radix too small');
  let v=p1(row[polys.length]);
  for(let i=0;i<polys.length;i++){
   for(let j=cache[i].length;j<=row[i];j++)cache[i].push(prod(cache[i][j-1],polys[i]));
   v=prod(v,cache[i][row[i]]);
  }
  for(const [j,a] of v)m.set(j,plus(m.get(j)??cz,a));
 }
 let other=Z, main=Z;
 for(const [j,a] of m){const u=abs(a[0]),v=abs(a[1]);
  if(j===lead)main=gt(u,v)?u:v;
  else other=add(other,add(u,v));
 }
 return gt(main,other);
}
let tests=[0,0], failures=[0,0]; const seen=new Set();
function certK(q){
 for(const k of q){
  const key=JSON.stringify([k.x0,k.xmax,k.k0,k.L,k.r]);
  if(seen.has(key))continue;seen.add(key);
  tests[0]++;
  if(!cert(pp,[lin(k.x0,point([1,0]),k.xmax),shift(lin(k.k0,k.L,k.xmax),16,k.r)],16))failures[0]++;
 }
}
function certT(k,t,tab){
 for(const a of t){
  const key=JSON.stringify([k.x0,k.xmax,k.k0,k.L,k.r,a.t0,a.T,a.s]);
  if(seen.has(key))continue;seen.add(key);
  tests[1]++;
  if(!cert(tab,[lin(k.x0,point([1,0]),k.xmax),shift(lin(k.k0,k.L,k.xmax),16,k.r),shift(lin(a.t0,a.T,k.xmax),256,a.s)],256))failures[1]++;
 }
}

function itv(a){return a.map(dy);}
const min=(a,b)=>gt(a,b)?b:a,max=(a,b)=>gt(a,b)?a:b;
const itAdd=(a,b)=>[add(a[0],b[0]),add(a[1],b[1])];
const itScale=(a,c)=>{const p=mul(a[0],c),q=mul(a[1],c);return [min(p,q),max(p,q)];};
const itAbsLo=a=>gt(a[0],Z)?a[0]:gt(Z,a[1])?neg(a[1]):Z;
function exactDelta(d,x){
 return d.map((a,i)=>itv(a).map(v=>sub(v,dy(x[i][0]))));
}
let contrary=0,disj=0,outside=0;
function exactOutside(D){const [a,b]=D.map(x=>itAbsLo(itv(x)));const pass=gt(add(mul(a,a),mul(b,b)),dy(100));if(pass)outside++;return pass;}
function disjointSeveral(q,d,x0,useT){
 const h=exactDelta(d,x0);
 for(let i=0;i<q.length;i++)for(let j=0;j<i;j++){
  const a=q[i],b=q[j],A=co(useT?a.t0:a.k0),B=co(useT?b.t0:b.k0),
   U=co(useT?a.T:a.L),V=co(useT?b.T:b.L);
  const p=sub(U[0],V[0]),r=sub(U[1],V[1]);
  const w=[itAdd(itScale(h[0],p),itScale(h[1],neg(r))),itAdd(itScale(h[0],r),itScale(h[1],p))];
  const l=w.map((v,k)=>itAbsLo(itAdd(v,[sub(A[k],B[k]),sub(A[k],B[k])])));
  disj++;
  if(!gt(max(...l),add(dy(useT?a.s:a.r),dy(useT?b.s:b.r))))contrary++;
 }
}
function exactK(ans,d){
 if(ans.length===0)throw Error("missing tubes");
 const x=ans[0],h=exactDelta(d,x.x0);
 const radius=add(...h.map(a=>max(abs(a[0]),abs(a[1]))));
 if(gt(radius,dy(x.xmax)))throw Error('parameter radius');
 for(const k of ans)k.auditD=d;
 certK(ans);disjointSeveral(ans,d,x.x0,false);
}
function exactT(d,k,ans,table){certT(k,ans,table);disjointSeveral(ans,d,k.x0,true);}
`;
const physics=String.raw`
const absC=a=>add(abs(a[0]),abs(a[1])), negC=a=>a.map(neg), conjC=a=>[a[0],neg(a[1])];
const skipZeros=b=>gt(b[0],Z)||gt(Z,b[1]);
let pcalls=0,prejects=0,result=[0,0,0,0,0],oldresult=[0,0,0,0,0];
function physCheck(tt,k){
 const h=exactDelta(k.auditD,k.x0), hx=h.map(a=>max(abs(a[0]),abs(a[1])));
 const C=a=>[a,cz,cz,Z],cj=a=>[conjC(a[0]),conjC(a[1]),conjC(a[2]),a[3]];
 const ap=(a,b)=>[plus(a[0],b[0]),plus(a[1],b[1]),plus(a[2],b[2]),add(a[3],b[3])];
 const ng=a=>[negC(a[0]),negC(a[1]),negC(a[2]),a[3]], sb=(a,b)=>ap(a,ng(b));
 const rad=a=>add(add(mul(absC(a[1]),hx[0]),mul(absC(a[2]),hx[1])),a[3]);
 function mp(a,b){
   return [times(a[0],b[0]),plus(times(a[0],b[1]),times(a[1],b[0])),plus(times(a[0],b[2]),times(a[2],b[0])),
   add(add(mul(absC(a[0]),b[3]),mul(absC(b[0]),a[3])),mul(rad(a),rad(b)))];
 }
 function box(a){
   return itAdd(itAdd([sub(a[0][0],a[3]),add(a[0][0],a[3])],itScale(h[0],a[1][0])),itScale(h[1],a[2][0]));
 }
 const ab=a=>mp(a,cj(a)), im=a=>a.map((v,i)=>i<3?[v[1],Z]:v), re=a=>a.map((v,i)=>i<3?[v[0],Z]:v);
 const F=tt.map(a=>[co(a.t0),co(a.T),times([Z,I0],co(a.T)),dy(a.s)]);
 const Q0=F.map(z=>box(ab(z))), maxlo=Q0.map(a=>a[0]).reduce(max);
 const massCut=[49,5000];
 if(Q0.some(a=>gt(mul(dy(massCut[0]),maxlo),mul(dy(massCut[1]),a[1]))))return 1;
 const T0=F.map(x=>mp(x,x)), reT=T0.map(box);
 if(reT.every(a=>gt(a[0],Z))||reT.every(a=>gt(Z,a[1])))return 2;
 const B=T0.map((x,i)=>mp(ab(x),im(mp(cj(T0[(i+1)%3]),T0[(i+2)%3])))),
 Bs=B.map(box);
 if(Bs.some(a=>gt(a[0],Z))&&Bs.some(a=>gt(Z,a[1])))return 2;
 const S0=F.map((a,i)=>mp(a,B[i]));
 let count=0;
 for(let i=0;i<3;i++)for(const e of [1,-1]){
   const a=S0[(i+1)%3],b=S0[(i+2)%3];
   if(!skipZeros(box(sb(ab(ap(a,e>0?b:ng(b))),ab(S0[i])))))count++;
 }
 if(!count)return 3;
 const pairs=[[0,1,1],[0,2,-1],[1,2,1]],dis=pairs.map(([a,b])=>sb(T0[b],T0[a])),Ns=dis.map(ab);
 let E=C(cz);
 for(const [j,[a,b,sg]] of pairs.entries()){
   const num=re(mp(mp(S0[a],S0[b]),cj(dis[j])));
   const term=mp(mp(num,Ns[(j+1)%3]),Ns[(j+2)%3]);
   E=ap(E,sg>0?term:ng(term));
 }
 return skipZeros(box(E))?4:0;
}
// An inexact proposal may be rejected; the scanner must then subdivide.
function exPw(a,n){let r=I0;for(let i=0;i<n;i++)r=mul(r,a);return r;}
function outerSkip(D){const [a,b]=D.map(x=>itAbsLo(itv(x)));return gt(mul(dy(100),add(mul(a,a),mul(b,b))),I0);}
function exactTinyDisjoint(D,L){
 const R=dy(AR),m=dy(.5),az=[[sub(m,R),add(m,R)],[neg(R),R]],E=D.map(itv),V=cmj(cmj(E,E),az);
 for(const l of L){disj++;if(!csj(tubeJ(D,l.x0,l.k0,l.L,l.r),V).some(skipZeros))contrary++;}
}
function exactSmall(){
 const r=dy(ER),A=dy(AR),T=dy(TR),m=dy(.5);
 const sum=arr=>arr.reduce((x,[a,n])=>add(x,mul(dy(a),exPw(r,n))),Z);
 const lin=sub(mul(dy(2),mul(exPw(sub(I0,mul(dy(2),r)),2),sub(I0,mul(dy(3),r)))),sum([[4,2],[12,3],[29/4,4],[81/4,5]]));
 const rest=add(sum([[.25,2],[.25,3],[13/8,4],[27/8,5]]),mul(exPw(A,2),add(sum([[23,2],[71,3],[42+1.5*63,4],[1.5*27,5]]),mul(A,sum([[63,4],[27,5]])))));
 if(!gt(mul(lin,A),rest))throw Error('small a contour');
 const lo=sub(m,A), hi=add(m,A), u=mul(exPw(T,2),add(I0,T));
 if(!gt(mul(lo,T),add(mul(r,exPw(hi,2)),u)))throw Error('small t contour');
 if(!gt(mul(dy(49),sub(lo,mul(T,add(I0,T)))),mul(dy(5000),exPw(T,2))))throw Error('small quotient ratio');
}
function capSkip(H,D){const [x,y]=D.map(itv), ll=itAbsLo(x), mm=itAbsLo(y), X=max(...x.map(abs)),Y=max(...y.map(abs)); return gt(I0,mul(dy(100),add(mul(X,X),mul(Y,Y)))) || gt(mul(dy(H),add(mul(ll,ll),mul(mm,mm))),y[1]);}
function capPhysical(t,k){pcalls++;const r=physCheck(t,k);result[r]++;if(!r)prejects++;return r;}
function crossP(t,k,r){if(!r)return r; pcalls++;oldresult[r]++;const j=physCheck(t,k);result[j]++;if(!j)prejects++;return j;}
const IA0=[Z,Z], IA1=[I0,I0], C0j=[IA0,IA0], C1j=[IA1,IA0], Ij=[IA0,IA1];
const isub=(a,b)=>itAdd(a,[neg(b[1]),neg(b[0])]);
function imul(a,b){const q=a.flatMap(x=>b.map(y=>mul(x,y)));return [q.reduce(min),q.reduce(max)];}
function recip(a,upper){
 const [v,e]=a,b=160-e;let n=1n,d=v;
 if(b>=0)n=n<<BigInt(b);else d=d<<BigInt(-b);
 if(d<0n){n=-n;d=-d;}
 let q=n/d,r=n%d;
 if(r!==0n&&(upper?n>0n:n<0n))q+=upper?1n:-1n;
 return [q,-160];
}
function idiv(a,b){if(!skipZeros(b))return null;return imul(a,[recip(b[1],false),recip(b[0],true)]);}
function iq(a){const p=mul(a[0],a[0]),q=mul(a[1],a[1]);return [skipZeros(a)?min(p,q):Z,max(p,q)];}
const cpj=(a,b)=>a.map((v,i)=>itAdd(v,b[i]));
const cnj=a=>a.map(v=>[neg(v[1]),neg(v[0])]), csj=(a,b)=>cpj(a,cnj(b)), ccj=a=>[a[0],cnj(a)[1]];
const cmj=(a,b)=>[isub(imul(a[0],b[0]),imul(a[1],b[1])),itAdd(imul(a[0],b[1]),imul(a[1],b[0]))];
function cdj(a,b){
 const q=itAdd(iq(b[0]),iq(b[1]));if(!gt(q[0],Z))return null;
 return cmj(a,ccj(b)).map(v=>idiv(v,q));
}
const pointJ=a=>a.map(x=>[x,x]);
const constJ=x=>pointJ([dy(x),Z]);
function evj(P,vs,der){
 let z=C0j;
 for(const row of P){
  let c=row.at(-1),r=C1j;
  for(let j=0;j<der.length;j++){
   let n=row[j];for(let t=0;t<der[j];t++)c*=n--;
   if(!c)break;
   for(let t=0;t<n;t++)r=cmj(r,vs[j]);
  }
  if(c)z=cpj(z,cmj(r,constJ(c)));
 }
 return z;
}
function tubeJ(D,x,p,L,r){
 const h=exactDelta(D,x), rr=dy(r), er=[neg(rr),rr];
 return cpj(cpj(pointJ(co(p)),cmj(h,pointJ(co(L)))),[er,er]);
}
let defn=0,deff=0,smalln=0,smallf=0;
function armSmall(D,k,r){
 if(!r)return r;smalln++;
 const a=D.map(itv), b=tubeJ(D,k.x0,k.k0,k.L,k.r);
 const upper=v=>v.map(a=>max(abs(a[0]),abs(a[1]))).reduce(add,Z);
 if(!gt(dy(5),upper(a))||!gt(I0,mul(dy(500),upper(b))))smallf++;
 return r;
}
function exactDef(D,k,ts){
 if(D[1][0]!==0||k.k0[1][0]!==0||k.L[1][0]!==0)return false;
 const J=D.map(itv),K=tubeJ(D,k.x0,k.k0,k.L,k.r);
 const roots=ts.map(t=>tubeJ(D,k.x0,t.t0,t.T,t.s));
 if(!roots.some(t=>gt(t[1][0],Z))||!roots.some(t=>gt(Z,t[1][1])))return false;
 const dk=cdj(cnj(evj(qa,[J,K],[1,0])),evj(qa,[J,K],[0,1]));if(!dk)return false;
 const U=roots.map(T=>{
  const a=[J,K,T],dq=cdj(cnj(cpj(evj(ta,a,[1,0,0]),cmj(dk,evj(ta,a,[0,1,0])))),evj(ta,a,[0,0,1]));
  return dq?[T,cmj(Ij,dq)]:null;
 });
 if(U.some(a=>!a))return false;
 const ap=(a,b)=>a.map((v,i)=>cpj(v,b[i])), ng=a=>a.map(cnj), sb=(a,b)=>ap(a,ng(b)),
  m=(a,b)=>[cmj(a[0],b[0]),cpj(cmj(a[1],b[0]),cmj(a[0],b[1]))],
  cj=a=>a.map(ccj), im=a=>a.map(v=>[v[1],IA0]), inv=a=>{
   const q=cdj(C1j,a[0]);return q?[q,cnj(cmj(cmj(q,q),a[1]))]:null;
  };
 const T=U.map(a=>m(a,a)),W=T.map(a=>m(a,cj(a)));
 const B=T.map((_,i)=>m(W[i],im(m(cj(T[(i+1)%3]),T[(i+2)%3]))));
 const V=U.map((a,i)=>m(a,B[i]));
 let E=[C0j,C0j];for(const [a,b,sg] of [[0,1,1],[0,2,-1],[1,2,1]]){
  const q=inv(sb(T[b],T[a]));if(!q)return false;const t=m(m(V[a],V[b]),q); E=ap(E,sg===1?t:ng(t));
 }
 return skipZeros(E[1][0]);
}
function crossD(D,k,t,r){if(!r)return r;defn++;if(!exactDef(D,k,t))deff++;return r;}
`;
new Function("process","console",verifier+(physical?physics:"")+src+
 "\nconsole.log({tests,failures,disj,contrary,outside});"+
 "\nif(!tests[0]||!tests[1]||failures.some(Boolean)||contrary)throw Error('exact root audit failed');"+(physical?
 "\nconsole.log({pcalls,prejects,result,oldresult,defn,deff,smalln,smallf});"+
 "\nif(!pcalls||deff||smallf||(process.argv.includes('--positive-collar')&&(!defn||!smalln)))throw Error('exact physical audit failed');":""))
 (process,console);
