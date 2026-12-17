const R=1n<<45n;
const down=(a,b)=>a*b/R,up=(a,b)=>(a*b+R-1n)/R;
function sqrt(n){if(!n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
const powCache=new Map();
function pow(x,b){const key=x+":"+b;let val=powCache.get(key);if(val)return val;
if(b===R)return [x,x];let l=x,h=x,lo=R,hi=R;
for(let m=R/2n;m>0n&&b;m>>=1n){l=sqrt(l*R);h=sqrt(h*R)+1n;if(b&m){lo=down(lo,l);hi=up(hi,h);b^=m;}}
val=[lo,hi];powCache.set(key,val);return val;}

const ceil=(a,b)=>(a+b-1n)/b, sqmin=(l,u,c)=>{let d=l>c?l-c:u<c?c-u:0n;return down(d,d)};
function root(x,k){if(!x)return 0n;const K=BigInt(k);let a=1n<<BigInt(Math.ceil(x.toString(2).length/k));for(;;){let b=((K-1n)*a+x/(a**(K-1n)))/K;if(b>=a)return a;a=b;}}
const powi=(x,b,hi)=>{let z=hi?ceil(R*R,x):R*R/x,p=pow(z,b)[hi?1:0];return (hi?up:down)(z,p)};
const ints=new Map();
function integ(a,b,rate, hi){let k=[a,b,rate,hi].join(";");if(ints.has(k))return ints.get(k);let s=0n,N=64n;
for(let j=0n;j<N;j++){let x=a+(b-a)*j/N,y=a+(b-a)*(j+1n)/N;if(hi)s+=powi(x,rate,true)+powi(y,rate,true);else s+=powi((x+y)/2n,rate,false)}
let v=hi?ceil(s*(b-a),2n*N*R):s*(b-a)/(N*R);ints.set(k,v);return v;}
const f=[1n];for(let i=1;i<=12;i++)f[i]=f[i-1]*BigInt(i);
const weight=[7n,5n,3n,1n]; // 32x integral of 1-t over four equal segments
// Weighted barycenters are computed as exact rational numbers.
const bary=Array.from({length:4},(_,i)=>{let a=BigInt(i),b=a+1n;return [6n*(b*b-a*a)-(b*b*b-a*a*a),6n*weight[i]]});
function ecoef(q,x,b){let E=0n;for(let j=0;j<4;j++){let [a,d]=bary[j];let z=ceil((d-a)*q+a*x,d);E+=weight[j]*powi(z,b,false);}return E/32n;}
function ratTaylor(beta,k){let a=2n;for(let j=2;j<k;j++)a*=BigInt(j-1)*R+beta;return a*R/(f[k]*R**BigInt(k-2));}
let todo=[[0n,R/2n,0n,R/2n,0n,R,0]],nodes=0,deep=0;
while(todo.length){let [u,U,v,V,b,B,k]=todo.pop();nodes++;deep=Math.max(deep,k);if(u+v>R/2n)continue;
let x=R-2n*(U+V);if(x<0n)x=0n;let X=R-2n*(u+v),s=16n*u+4n*v-2n*R,S=16n*U+4n*V-2n*R;
let c2=ceil(3n*integ(R/16n,3n*R/8n,B,true),64n);
let c4=ceil(integ(R/16n,R/4n,B,true)-3n*integ(R/4n,3n*R/8n,b,false),72n);
let e1=2n*ecoef(R/16n,U,b),e2=2n*ecoef(R/4n,V,b),e3=ecoef(3n*R/8n,X,b);
let sd=-s>S?-s:S,E=down(e1,sqmin(u,U,R/16n))+down(e2,sqmin(v,V,R/4n))+down(e3,sqmin(x,X,3n*R/8n))-up(c4,up(sd,sd));
if(E<0n&&256n*c4*e2+16n*c4*e1<=e1*e2)E=0n;
let C=[];for(let j=2;j<=10;j+=2){let l=BigInt(j),d=0n;for(let [w,z] of [[4n,U],[2n,V]]){let a=up(z,pow(z,b)[1]);d+=root(w**l*z**(l-2n)*a,j-1)+1n;}
let e=R;for(let i=0;i<j-1;i++)e=up(e,d);
C.push(ratTaylor(b,j)*R/((2n**l)*e));}
C[0]-=c2;
if(E>=0n&&C[0]>=0n)continue;
let Z=up(8n*U+4n*V,8n*U+4n*V);if(4n*R+2n*S<Z)Z=4n*R+2n*S;
function pg(z){return C.reduce((s,c,k)=>s+BigInt(k+1)*c*z**BigInt(k)*R**BigInt(4-k),0n);}
let a=0n,h=Z;for(let j=0;j<25;j++){let z=(a+h)/2n;if(pg(z)>0n)h=z;else a=z;}
let z=(a+h)/2n,g=pg(z),L=E*R**5n+C.reduce((s,c,k)=>s+c*z**BigInt(k+1)*R**BigInt(4-k),0n)+g*((g<0n?Z:0n)-z);
if(L>=0n)continue;
if(k>=30){console.log({failed:true,nodes,deep,box:[u,U,v,V,b,B].map(t=>Number(t)/Number(R))});process.exit(1);}
if(k%3===0){let m=(u+U)/2n;todo.push([u,m,v,V,b,B,k+1],[m,U,v,V,b,B,k+1]);}
else if(k%3===1){let m=(v+V)/2n;todo.push([u,U,v,m,b,B,k+1],[u,U,m,V,b,B,k+1]);}
else{let m=(b+B)/2n;todo.push([u,U,v,V,b,m,k+1],[u,U,v,V,m,B,k+1]);}
}
console.log({nodes,deep});
