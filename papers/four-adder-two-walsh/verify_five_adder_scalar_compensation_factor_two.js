
const R=1n<<50n,lo=(a,b)=>a*b/R,hi=(a,b)=>(a*b+R-1n)/R,ceil=(a,b)=>(a+b-1n)/b;
function root(x,k){if(!x)return 0n;const K=BigInt(k);let a=1n<<BigInt(Math.ceil(x.toString(2).length/k));for(;;){let b=((K-1n)*a+x/(a**(K-1n)))/K;if(b>=a)return a;a=b;}}
const sqmin=(a,b,c)=>{let d=a>c?a-c:b<c?c-b:0n;return lo(d,d)};
const rt=[[3n,4n],[3n,64n],[7n,512n],[99n,16384n]];
let todo=[[0n,R/2n,0n,R/2n,0]],nodes=0,deep=0;
while(todo.length){let [u,U,v,V,dep]=todo.pop();nodes++;deep=Math.max(deep,dep);if(u+v>R/2n)continue;
let w=R/2n-U-V,W=R/2n-u-v;if(w<0)w=0n;
let s=24n*u+8n*v-2n*R,S=24n*U+8n*V-2n*R,m=-s>S?-s:S;
let mm=hi(m,m),E=-(1022n*mm+999999n)/1000000n;
function ec(a,b,q){let z1=root(ceil(7n*q+2n*b,9n)*R,2)+1n,z2=root(ceil(q+2n*b,3n)*R,2)+1n;let rr=(9n*(R*R/z1)+3n*(R*R/z2))/16n;return lo(sqmin(a,b,q),rr)}
E+=ec(u,U,R/32n)+ec(v,V,5n*R/32n)+ec(w,W,10n*R/32n);
if(E<0)E=0n;
let C=rt.map(([a,b],j)=>{let k=2*j+2,K=BigInt(k);let D=([[5n,U],[3n,V],[1n,W]]).reduce((s,[f,g])=>s+root(f**(2n*K)*g**(2n*K-3n)*R,2*k-2)+1n,0n);
let scale=R;for(let i=0;i<k-1;i++)scale=hi(scale,D);return a*R*R/(b*(2n**K)*scale);});
C[0]-=ceil(41n*R,2000n);
if(C[0]>=0n)continue;
let Z=hi(R+8n*U+4n*V,R+8n*U+4n*V);if(5n*R+2n*S<Z)Z=5n*R+2n*S;
let l=0n,h=Z;
function pg(z){return C.reduce((s,c,k)=>s+BigInt(k+1)*c*z**BigInt(k)*R**BigInt(3-k),0n);}
for(let i=0;i<26;i++){let z=(l+h)/2n;if(pg(z)>0n)h=z;else l=z;}
let z=(l+h)/2n,F=E*R**4n+C.reduce((s,c,k)=>s+c*z**BigInt(k+1)*R**BigInt(3-k),0n),g=pg(z);
if(F+g*((g<0n?Z:0n)-z)>0n)continue;
if(dep>=26){throw Error("uncertified scalar interval");}
if(dep%2===0){let mid=(u+U)/2n;todo.push([u,mid,v,V,dep+1],[mid,U,v,V,dep+1]);}else{let mid=(v+V)/2n;todo.push([u,U,v,mid,dep+1],[u,U,mid,V,dep+1]);}}
console.log(JSON.stringify({nodes,deep}));;
