
const add=(A,B,k=1n)=>{let C={...A};for(let [i,v] of Object.entries(B)){C[i]=(C[i]||0n)+k*v;if(!C[i])delete C[i]}return C}
const mul=(A,B)=>{let C={};for(let [i,a] of Object.entries(A))for(let [j,b] of Object.entries(B))C=add(C,{[+i+ +j]:a*b});return C}
const mon=(i,c=1n)=>({[i]:c});
const Am=(A,B,k=1n)=>A.map((v,i)=>add(v,B[i],k));
const rad=[{0:2n},{0:3n},{0:3n,4:1n},{0:1n,4:3n},{0:1n,4:1n},{0:1n,4:4n,8:1n}];
const M=(A,B)=>{let C=Array.from({length:64},()=>({}));for(let i=0;i<64;i++)if(Object.keys(A[i]).length)for(let j=0;j<64;j++)if(Object.keys(B[j]).length){let z=mul(A[i],B[j]);for(let k=0;k<6;k++)if((i&j)>>k&1)z=mul(z,rad[k]);C[i^j]=add(C[i^j],z)}return C};

const f=(i,p)=>Array.from({length:64},(_,j)=>i===j?p:{});

let Q=Array.from({length:25},()=>({})), lam=Array.from({length:25},()=>({})),z=[0,1,5,6],w=[0,1,2,5,6,7,10,11,12],p=[0,2,2,0];
for(let a=0;a<4;a++)for(let b=0;b<4;b++){lam[z[a]+z[b]]=add(lam[z[a]+z[b]],mon(p[a]+p[b]));for(let c=0;c<4;c++)for(let d=0;d<4;d++) Q[z[a]+z[b]+z[c]+z[d]]=add(Q[z[a]+z[b]+z[c]+z[d]],mon(p[a]+p[b]+p[c]+p[d]))}
function ww(s,i){if(s%5<i%5||s%5-i%5>2||Math.floor(s/5)-Math.floor(i/5)>2)return {};return mul(lam[i],lam[s-i]||{})}
let A=Array.from({length:9},(_,i)=>Array.from({length:9},(_,j)=>{let x=f(0,{});for(let s=0;s<25;s++){let q=Q[s],n=mul(ww(s,w[i]),ww(s,w[j]));if(s===w[i]+w[j])n=add(n,mul(q,mul(lam[w[i]],lam[w[j]])));if(!Object.keys(n).length)continue;
let ks=Object.keys(q).map(Number),e=Math.min(...ks), vals=ks.map(k=>String(q[k])).join(","), pair={"1":[0,2n],"4":[0,1n],"6":[3,2n],"4,12":[8,1n],"12,4":[4,1n],"12,12":[18,1n],"6,24,6":[35,2n]}[vals];if(!pair)throw Error("unexpected "+vals); // degree check below
if(ks.length>1 && ks[1]-e!==4)throw Error("valuation check");
let v={};for(let [i,c] of Object.entries(n))v[+i-e/2]=c*pair[1];x=Am(x,f(63^pair[0],v));}return x;}));
let blocks=[
[[[0,1],[8,1]],[[2,1],[6,1]],[[1,1],[3,1],[5,1],[7,1]],[[4,1]]],
[[[0,1],[8,-1]],[[1,1],[3,1],[5,-1],[7,-1]]],
[[[1,1],[3,-1],[5,-1],[7,1]]],
[[[2,1],[6,-1]],[[1,1],[3,-1],[5,1],[7,-1]]]];
function det(A){if(!A.length)return f(0,{0:1n});let x=f(0,{});for(let i=0;i<A.length;i++)x=Am(x,M(A[0][i],det(A.slice(1).map(r=>r.filter((_,j)=>i!==j)))),i%2?-1n:1n);return x}
const R=1n<<48n;

const loM=(a,b)=>a*b/R, hiM=(a,b)=>(a*b+R-1n)/R;
function sq(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(1){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
let deg=i=>((i>>2)&1)+((i>>3)&1)+((i>>4)&1)+2*((i>>5)&1);
function certificate(v,inv){let terms=[];for(let i=0;i<64;i++)for(let [e,c] of Object.entries(v[i]))terms.push([+e,i,c]);if(!terms.length)return [0,0];
if(inv){let m=Math.max(...terms.map(([e,i])=>e+deg(i)));terms=terms.map(([e,i,c])=>[m-e-deg(i),(i&51)|((i&4)<<1)|((i&8)>>1),c])}
let a=Math.min(...terms.map(t=>t[0]));terms=terms.map(([e,i,c])=>[e-a,i,c]);if(terms.every(x=>x[2]>0n))return [0,0];
let todo=[[0n,R,0]],visited=0,depth=0,md=Math.max(...terms.map(x=>x[0]));
while(todo.length){let [l,h,j]=todo.pop();visited++;depth=Math.max(depth,j);let L=[R],H=[R],lp=[R],hp=[R];for(let k=1;k<=md;k++){lp.push(loM(lp[k-1],l));hp.push(hiM(hp[k-1],h))}
let rr=(x,k,up)=>{let v=0n;for(let [e,c] of Object.entries(rad[k])){let z=R;for(let j=0;j<+e;j++)z=(up?hiM:loM)(z,x);v+=c*z}return sq(v*R)+(up?1n:0n)};
let rl=rad.map((_,k)=>rr(l,k,false)),rh=rad.map((_,k)=>rr(h,k,true));
for(let k=1;k<64;k++){let bit=k&-k,i=31-Math.clz32(bit);L[k]=loM(L[k^bit],rl[i]);H[k]=hiM(H[k^bit],rh[i])}
let low=0n;for(let [e,i,c] of terms)low+=c*(c>0n?loM(lp[e],L[i]):hiM(hp[e],H[i]));
if(low>0n)continue;if(j>=28)return {fail:true,visited,depth,l:Number(l)/Number(R),h:Number(h)/Number(R),low:String(low)};
let m=(l+h)/2n;todo.push([l,m,j+1],[m,h,j+1]);}
return [visited,depth];}

let out=[];
for(let block of blocks){let B=block.map(x=>block.map(y=>{let z=f(0,{});for(let [i,a] of x)for(let [j,b] of y)z=Am(z,A[i][j],BigInt(a*b));return z}));let res=[];for(let i=1;i<=B.length;i++)res.push(certificate(det(B.slice(0,i).map(r=>r.slice(0,i))),false));out.push(res)}if(out.flat().some(a=>a.fail)) throw Error("failed block"); console.log(JSON.stringify(out));
