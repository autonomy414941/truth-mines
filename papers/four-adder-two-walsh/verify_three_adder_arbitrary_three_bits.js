
const add=(A,B,k=1n)=>{let C={...A};for(let [i,v] of Object.entries(B)){C[i]=(C[i]||0n)+k*v;if(!C[i])delete C[i]}return C}
const mul=(A,B)=>{let C={};for(let [i,a] of Object.entries(A))for(let [j,b] of Object.entries(B))C=add(C,{[+i+ +j]:a*b});return C}
const mon=(i,c=1n)=>({[i]:c});
const Am=(A,B,k=1n)=>A.map((v,i)=>add(v,B[i],k));
const M=(A,B)=>{let C=[{},{},{},{}];for(let i=0;i<4;i++)for(let j=0;j<4;j++){let z=mul(A[i],B[j]);if(i&j&1)z=mul(z,{0:2n,2:1n});if(i&j&2)z=mul(z,{0:1n,2:2n});C[i^j]=add(C[i^j],z)}return C};
const f=(i,p)=>Array.from({length:4},(_,j)=>i===j?p:{});
let Q=Array.from({length:16},()=>({})),W=Array.from({length:16},()=>Array.from({length:4},()=>({}))),K=Array.from({length:16},()=>Array.from({length:16},()=>({}))),z=[0,1,4,5];
for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){let s=z[a]+z[b]+z[c],e=2*((a===3)+(b===3)+(c===3)),p=mon(e);Q[s]=add(Q[s],p);W[s][a]=add(W[s][a],p);K[s][a*4+b]=add(K[s][a*4+b],p)}
let A=Array.from({length:3},(_,a)=>Array.from({length:3},(_,b)=>Object.fromEntries(Q.map((q,s)=>{let n=add(mul(W[s][a],W[s][b]),mul(K[s][a*4+b],q),-1n);if(!Object.keys(n).length)return [s%4+16*(s>>2),f(0,{})];
let ks=Object.keys(q).map(Number), e=Math.min(...ks), j=3;if(ks.length===2){if(ks[1]!==e+2||!((q[e]===6n&&q[e+2]===3n)||(q[e]===3n&&q[e+2]===6n)))throw Error('unexpected radical');j=q[e]===6n?2:1;}else if(ks.length!==1||q[e]!==3n)throw Error('unexpected monomial');
let v={};for(let [i,c] of Object.entries(n)){let index=+i-e/2;v[index]=c}
return [s%4+16*(s>>2),f(j,v)]}))));
const PM=(A,B)=>{let C={};for(let [i,a] of Object.entries(A))for(let [j,b] of Object.entries(B)){let k=+i+ +j; C[k]=Am(C[k]||f(0,{}),M(a,b))}return C};
const PA=(A,B,k=1n)=>{let C={...A};for(let [i,v] of Object.entries(B)) C[i]=Am(C[i]||f(0,{}),v,k);return C};
let D={};for(let [k,l,m,s] of [[0,1,2,1],[1,2,0,1],[2,0,1,1],[0,2,1,-1],[1,0,2,-1],[2,1,0,-1]])D=PA(D,PM(PM(A[0][k],A[1][l]),A[2][m]),BigInt(s));
let E=PA(PM(A[0][0],A[1][1]),PM(A[0][1],A[0][1]),-1n);

const B=1n<<40n;
function sq(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(1){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
const lm=(a,b)=>a*b/B;
const hm=(a,b)=>(a*b+B-1n)/B;
function cert(V,inv){let t=[];for(let i=0;i<4;i++)for(let [e,c] of Object.entries(V[i]))t.push([+e,i,c]);if(!t.length)return [0,0];if(inv){let m=Math.max(...t.map(([e,i])=>e+(i&1)+(i>>1)));t=t.map(([e,i,c])=>[m-e-(i&1)-(i>>1),((i&1)<<1)|(i>>1),c])}
let emin=Math.min(...t.map(([e])=>e));t=t.map(([e,i,c])=>[e-emin,i,c]);if(t.every(x=>x[2]>=0n))return [0,0];
let N=0,depth=0,todo=[[0n,B,0]],maxDegree=Math.max(...t.map(x=>x[0]));
while(todo.length){let [l,u,j]=todo.pop();N++;depth=Math.max(depth,j);let lo=[B],hi=[B];for(let k=1;k<=maxDegree;k++){lo.push(lm(lo[k-1],l));hi.push(hm(hi[k-1],u))}
let f=sq(2n*B*B+l*l),F=sq(2n*B*B+u*u)+1n,g=sq(B*B+2n*l*l),G=sq(B*B+2n*u*u)+1n;
let L=[B,f,g,lm(f,g)],H=[B,F,G,hm(F,G)],v=0n;for(let [e,i,c] of t)v+= c>=0n? c*lm(lo[e],L[i]):c*hm(hi[e],H[i]);
if(v>0n)continue;if(j>=12)throw Error('uncertified interval');let m=(l+u)/2n;todo.push([l,m,j+1],[m,u,j+1])}return [N,depth]}
let result=[];for(let X of [A[0][0],E,D]){let cnt=0,bad=0,boxes=0,deep=0;for(let v of Object.values(X)){if(!v.flatMap(Object.values).length)continue;cnt++;let [n,d]=cert(v,false),[m,e]=cert(v,true);if(n||m)bad++;boxes+=n+m;deep=Math.max(deep,d,e)}if(!cnt)throw Error('zero minor');result.push({coefficients:cnt,intervalCoefficients:bad,boxesVisited:boxes,maxDepth:deep})}
if(result[1].coefficients!==20||result[1].intervalCoefficients!==0||result[2].coefficients!==36||result[2].intervalCoefficients!==16)throw Error('unexpected result');
console.log(JSON.stringify(result));
