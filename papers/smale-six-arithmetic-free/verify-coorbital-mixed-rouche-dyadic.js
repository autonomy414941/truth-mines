// Recheck the root witnesses using exact dyadic polynomial translation.
// This does not independently check the phase/energy filters or global cover.
const fs=require('fs'),path=require('path');
let src=fs.readFileSync(path.join(__dirname,'verify-coorbital-mixed-middle-height.js'),'utf8');
const hk=" return ans;\n}\n// The k-tube";
const ht=" return ans;\n}\nfunction affineTest";
if(src.split(hk).length!==2||src.split(ht).length!==2)throw Error('root hooks missing');
src=src.replace(hk," exactK(ans,d);return ans;\n}\n// The k-tube")
       .replace(ht," exactT(d,k,ans,table);return ans;\n}\nfunction affineTest");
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
  if(!cert(qa,[lin(k.x0,point([1,0]),k.xmax),shift(lin(k.k0,k.L,k.xmax),16,k.r)],16))failures[0]++;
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
let contrary=0,disj=0;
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
 certK(ans);disjointSeveral(ans,d,x.x0,false);
}
function exactT(d,k,ans,table){certT(k,ans,table);disjointSeveral(ans,d,k.x0,true);}
`;
new Function("process","console",verifier+src+
 "\nconsole.log({tests,failures,disj,contrary});"+
 "\nif(!tests[0]||!tests[1]||failures.some(Boolean)||contrary)throw Error('exact root audit failed');")
 (process,console);
