
const add=(A,B,k=1n)=>{let C={...A};for(let [i,v] of Object.entries(B)){C[i]=(C[i]||0n)+k*v;if(!C[i])delete C[i]}return C}
const mul=(A,B)=>{let C={};for(let [i,a] of Object.entries(A))for(let [j,b] of Object.entries(B))C=add(C,{[+i+ +j]:a*b});return C}
const mon=(i,c=1n)=>({[i]:c});
const Am=(A,B,k=1n)=>A.map((v,i)=>add(v,B[i],k));
const rad=[{0:2n},{0:3n},{0:3n,2:1n},{0:1n,2:3n},{0:1n,2:1n},{0:1n,2:4n,4:1n}];
const M=(A,B)=>{let C=Array.from({length:64},()=>({}));for(let i=0;i<64;i++)if(Object.keys(A[i]).length)for(let j=0;j<64;j++)if(Object.keys(B[j]).length){let z=mul(A[i],B[j]);for(let k=0;k<6;k++)if((i&j)>>k&1)z=mul(z,rad[k]);C[i^j]=add(C[i^j],z)}return C};

const f=(i,p)=>Array.from({length:64},(_,j)=>i===j?p:{});
let Q=Array.from({length:25},()=>({})),W=Array.from({length:25},()=>Array.from({length:4},()=>({}))),K=Array.from({length:25},()=>Array.from({length:16},()=>({}))),z=[0,1,5,6];
for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++){let s=z[a]+z[b]+z[c]+z[d],e=2*((a===3)+(b===3)+(c===3)+(d===3)),p=mon(e);Q[s]=add(Q[s],p);W[s][a]=add(W[s][a],p);K[s][a*4+b]=add(K[s][a*4+b],p)}
let A=Array.from({length:3},(_,a)=>Array.from({length:3},(_,b)=>Object.fromEntries(Q.map((q,s)=>{let n=add(mul(W[s][a],W[s][b]),mul(K[s][a*4+b],q),-1n), k=s%5+16*Math.floor(s/5);if(!Object.keys(n).length)return [k,f(0,{})];
let ks=Object.keys(q).map(Number),e=Math.min(...ks), vals=ks.map(k=>String(q[k])).join(","), pair={"4":[0,1n],"6":[3,2n],"12,4":[4,1n],"4,12":[8,1n],"12,12":[18,1n],"6,24,6":[35,2n]}[vals];if(!pair)throw Error("unexpected "+vals);
let v={};for(let [i,c] of Object.entries(n)) v[+i-e/2]=c*pair[1];return [k,f(63^pair[0],v)]}))));
const PM=(A,B)=>{let C={};for(let [i,a] of Object.entries(A))for(let [j,b] of Object.entries(B)){let k=+i+ +j; C[k]=Am(C[k]||f(0,{}),M(a,b))}return C};
const PA=(A,B,k=1n)=>{let C={...A};for(let [i,v] of Object.entries(B)) C[i]=Am(C[i]||f(0,{}),v,k);return C};
let D={};for(let [k,l,m,s] of [[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[1,0,2,-1],[2,1,0,-1]])D=PA(D,PM(PM(A[0][k],A[1][l]),A[2][m]),BigInt(s));
let E=PA(PM(A[0][0],A[1][1]),PM(A[0][1],A[0][1]),-1n);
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
let result=[];
for(let X of [A[0][0],E,D]){let n=0,m=0,dep=0,fail=[];for(let [k,v] of Object.entries(X)){if(!v.some(p=>Object.keys(p).length))continue;n++;for(let inv of [false,true]){let a=certificate(v,inv);if(a.fail)fail.push([k,inv,a]);else{m+=a[0];dep=Math.max(dep,a[1])}}}result.push({n,m,dep,fail})}
if(result.some(x=>x.fail.length)||result[0].n!==15||result[1].n!==42||result[2].n!==81) throw Error('certification failed'); console.log(JSON.stringify(result));
