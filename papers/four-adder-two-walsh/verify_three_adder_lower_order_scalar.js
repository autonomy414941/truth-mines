const R=1n<<45n;
const down=(a,b)=>a*b/R,up=(a,b)=>(a*b+R-1n)/R;
function sqrt(n){if(!n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
const powCache=new Map();
function pow(x,b){const key=x+":"+b;let val=powCache.get(key);if(val)return val;
if(b===R)return [x,x];let l=x,h=x,lo=R,hi=R;
for(let m=R/2n;m>0n&&b;m>>=1n){l=sqrt(l*R);h=sqrt(h*R)+1n;if(b&m){lo=down(lo,l);hi=up(hi,h);b^=m;}}
val=[lo,hi];powCache.set(key,val);return val;}

const floor=(x,y)=>x/y,ceil=(x,y)=>(x+y-1n)/y,sqmin=(a,b,c)=>{let x=a>c?a-c:b<c?c-b:0n;return down(x,x)};
const Icache=new Map();
function Iu(k){let r=Icache.get(k.toString());if(r)return r;let sum=0n;for(let j=0;j<=64;j++){let x=R/8n+BigInt(j)*(R/256n), y=ceil(R*R,x),w=up(y,pow(y,k)[1]);sum+=(j===0||j===64?1n:2n)*w;}r=ceil(sum,512n);Icache.set(k.toString(),r);return r;}
let todo=[[0n,R/2n,0n,R,0]],visited=0,deep=0;
while(todo.length){let [u,U,b,B,d]=todo.pop(),v=R/2n-U,V=R/2n-u;visited++;deep=Math.max(deep,d);
let den=4n*(9n*up(U,pow(U,b)[1])+up(V,pow(V,b)[1])), odd=R*R/den, goal=ceil(7n*Iu(B),72n);
if(odd>=goal)continue;
let zu=R*R/ceil(R/4n+U,3n),zv=R*R/ceil(3n*R/4n+V,3n);
let E=down(sqmin(u,U,R/8n),down(zu,pow(zu,b)[0]))+down(sqmin(v,V,3n*R/8n),down(zv,pow(zv,b)[0]));
let x=R+4n*U,y=R+16n*U,N=up(x,x);if(N>y)N=y;
if(E>=up(goal-odd,N))continue;
if(d>=24){throw Error('uncertified scalar region')}
if(d%2===0){let m=(u+U)/2n;todo.push([u,m,b,B,d+1],[m,U,b,B,d+1]);}else{let m=(b+B)/2n;todo.push([u,U,b,m,d+1],[u,U,m,B,d+1]);}}
console.log(JSON.stringify({visited,deep}));
