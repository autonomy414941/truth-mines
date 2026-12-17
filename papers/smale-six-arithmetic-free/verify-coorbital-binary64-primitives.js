// Author differential audit, not a substitute for the root/cover checks.
const fs=require('fs'),path=require('path');
const c=fs.readFileSync(path.join(__dirname,'verify-coorbital-mixed-middle-height.js'),'utf8');
const cut=c.indexOf('function qp');if(cut<0)throw Error('missing primitive section');
const ia=new Function(c.slice(0,cut)+'return {A,M,Q,D,has,cm,cd,dn,up};')();
const buf=new DataView(new ArrayBuffer(8));
const pow=n=>1n<<BigInt(n);
function exact(x){
 buf.setFloat64(0,x);const v=buf.getBigUint64(0),e=Number((v>>52n)&2047n),f=v&(pow(52)-1n);
 if(e===2047)throw Error('nonfinite endpoint');
 const k=e===0?-1074:e-1075,n=(v>>63n?-1n:1n)*(e===0?f:f+pow(52));
 return k<0?[n,pow(-k)]:[n<<BigInt(k),1n];
}
const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]];
const mul=(a,b)=>[a[0]*b[0],a[1]*b[1]],neg=a=>[-a[0],a[1]];
const div=(a,b)=>b[0]<0n?[-a[0]*b[1],-a[1]*b[0]]:[a[0]*b[1],a[1]*b[0]];
const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
let n=0,r=15721;
const rnd=()=>((r=(Math.imul(r,1664525)+1013904223)>>>0)/4294967296);
const val=()=> (2*rnd()-1)*2**(Math.floor(rnd()*500)-250);
const interval=()=>[val(),val()].sort((a,b)=>a-b);
function check(box,x){
 if(!le(exact(box[0]),x)||!le(x,exact(box[1])))throw Error(JSON.stringify(box));
 n++;
}
for(let j=0;j<15000;j++){
 const a=interval(),b=interval(),u=interval(),v=interval(),ac=[a,u],bc=[b,v];
 const ap=ia.A(a,b),mp=ia.M(a,b),qu=ia.Q(a),di=ia.has(b)?null:ia.D(a,b);
 const cm=ia.cm(ac,bc),cd=ia.cd(ac,bc);
 for(const x of a)for(const y of b){
  check(ap,add(exact(x),exact(y)));check(mp,mul(exact(x),exact(y)));
  if(di)check(di,div(exact(x),exact(y)));
 }
 for(const x of ia.has(a)?[...a,0]:a)check(qu,mul(exact(x),exact(x)));
 for(const x of a)for(const y of u)for(const z of b)for(const w of v){
  const [p,q,f,g]=[x,y,z,w].map(exact);
  const re=add(mul(p,f),mul(q,g)),im=add(mul(q,f),neg(mul(p,g)));
  check(cm[0],add(mul(p,f),neg(mul(q,g))));
  check(cm[1],add(mul(p,g),mul(q,f)));
  if(cd){const d=add(mul(f,f),mul(g,g));check(cd[0],div(re,d));check(cd[1],div(im,d));}
 }
}
for(const x of [-Number.MIN_VALUE,-0,Number.MIN_VALUE,2**-1022,1,-1])
 if(!le(exact(ia.dn(x)),exact(x))||!le(exact(x),exact(ia.up(x))))throw Error('endpoint');
console.log(n,'exact comparison checks passed');
