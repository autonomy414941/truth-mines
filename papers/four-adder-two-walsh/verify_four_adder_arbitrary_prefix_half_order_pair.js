
const z=[0,1,5,6],w=[0,1,2,5,6,7,10,11,12],N=25;
const nil=()=>Array(12).fill(0n);
const l=Array.from({length:N},nil),q=Array.from({length:N},nil);
for(let a=0;a<4;a++)for(let b=0;b<4;b++){l[z[a]+z[b]][2*((a===3)+(b===3))]++;for(let c=0;c<4;c++)for(let d=0;d<4;d++)q[z[a]+z[b]+z[c]+z[d]][2*((a===3)+(b===3)+(c===3)+(d===3))]++;}
const lead=a=>a.findIndex(x=>x!==0n);
const leadprod=(a,b)=>{let j=lead(a),k=lead(b);return j<0||k<0?[Infinity,0n]:[j+k,a[j]*b[k]]};
const vals={1:[12n,0],4:[6n,0],6:[2n,3],12:[2n,2]};
function U(s,i){if(s%5<i%5||s%5-i%5>2||Math.floor(s/5)-Math.floor(i/5)>2)return [Infinity,0n];return leadprod(l[i],l[s-i]||nil())}

const B=1n<<140n;
function sr(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function mm(a,b){let z=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return z}
function ad(a,b){let z=Array(Math.max(a.length,b.length)).fill(0n);for(let i=0;i<z.length;i++)z[i]=(a[i]||0n)+(b[i]||0n);return z}
function UU(s,i){if(s%5<i%5||s%5-i%5>2||Math.floor(s/5)-Math.floor(i/5)>2)return nil();return mm(l[i],l[s-i]||nil())}
const A=w.map(a=>w.map(b=>q.map((r,s)=>{let e=lead(r),n=mm(UU(s,a),UU(s,b)).map(x=>4n*x);if(s===a+b)n=ad(n,mm(mm(l[a],l[b]),r).map(x=>-x));let f=lead(n);return f<0?null:[s%5+64*Math.floor(s/5),f-3*e/2,n.slice(f),r.slice(e)];}).filter(x=>x)));
const floor=(a,b)=>a>=0n?a/b:(a-b+1n)/b,ceil=(a,b)=>-floor(-a,b);
function calc(d,ell=0n){
const hi=(a,b)=>ceil(a*b,B),lo=(a,b)=>floor(a*b,B);let pp=[B],pm=[B];for(let j=1;j<=100;j++){pp[j]=hi(pp[j-1],d);pm[j]=lo(pm[j-1],ell);}
const up=p=>p.reduce((s,v,j)=>s+v*(v<0n?pm[j]:pp[j]),0n), down=p=>p.reduce((s,v,j)=>s+v*(v<0n?pp[j]:pm[j]),0n);
const P=A.map(row=>row.map(x=>x.map(([k,e,n,q])=>{let ql=down(q),qh=up(q),dl=ql*sr(ql*B),dh=qh*(sr(qh*B)+1n),l=12n*down(n)*B*B,h=12n*up(n)*B*B;return [k,e,floor(l,l<0n?dl:dh),ceil(h,h<0n?dh:dl)];})));
let D=[new Map([[0,[0,B,B]]])],n=0,bad=0,last=[];
for(let m=1;m<512;m++){let cols=w.map((_,i)=>i).filter(i=>m>>i&1),r=cols.length-1,d0=new Map();for(let j=0;j<cols.length;j++){let i=cols[j],sg=(r-j)&1;for(let [a,[e,al,ah]] of D[m^(1<<i)])for(let [b,f,bl,bh] of P[r][i]){let k=a+b,v=e+f,prev=d0.get(k),products=[al*bl,al*bh,ah*bl,ah*bh], l=floor(products.reduce((a,b)=>a<b?a:b),B),h=ceil(products.reduce((a,b)=>a>b?a:b),B);if(sg)[l,h]=[-h,-l];if(!prev){d0.set(k,[v,l,h]);continue}if(prev[0]>v){let g=pp[prev[0]-v];prev[1]=lo(prev[1],prev[1]<0n?g:pm[prev[0]-v]);prev[2]=hi(prev[2],prev[2]>0n?g:pm[prev[0]-v]);prev[0]=v;}if(prev[0]<v){let g=pp[v-prev[0]];l=lo(l,l<0n?g:pm[v-prev[0]]);h=hi(h,h>0n?g:pm[v-prev[0]]);}prev[1]+=l;prev[2]+=h;}}D[m]=d0;if(m===(1<<(r+1))-1){n+=d0.size;let t=[...d0.values()].filter(([,l])=>l<=0n).length;bad+=t;last.push(...[...d0.values()].map(x=>[x[1],x[2]]));}}
return last;}


const ML=48;
const fac=[1n];for(let i=1;i<=ML;i++)fac[i]=fac[i-1]*BigInt(i);
const bin=(n,k)=>k<0||k>n?0n:fac[n]/fac[k]/fac[n-k];
function gcd(a,b){while(b){let c=a%b;a=b;b=c;}return a;}
let common=1n;for(let i=0;i<=ML;i++){let x=bin(ML,i);common=common/gcd(common,x)*x;}
let cc=[[1n]];
for(let i=0;i<ML;i++){let a=Array(i+2).fill(0n);for(let j=0;j<=i;j++){a[j]-=BigInt(i)*cc[i][j];a[j+1]+=BigInt(ML)*cc[i][j]}cc.push(a);}
const MW=Array.from({length:ML+1},(_,i)=>{let P=cc.map((v,k)=>v.reduce((s,a,e)=>s+(e<=i?a*bin(i,e)*(common/bin(ML,e)):0n),0n)*(fac[ML]/fac[k]));return Array.from({length:ML+1},(_,j)=>P.reduce((s,v,k)=>s+(k<j?0n:v*bin(k,j)*((k-j)%2?-1n:1n)),0n));});
const MD=common*fac[ML];
if(MW.some(row=>row.reduce((a,b)=>a+b,0n)!==MD))throw Error('bad interpolation matrix');
function analyticBound(t){const up=(a,b)=>ceil(a*b,B),pp=[B];for(let j=1;j<=150;j++)pp[j]=up(pp[j-1],t);
const evalp=p=>p.reduce((s,v,j)=>s+v*pp[j],0n);
const P=A.map(row=>row.map(z=>z.map(([k,e,n,q])=>[k,e,ceil(49152n*evalp(n)*B,q[0]*sr(q[0]*B*B))])));
let D=[new Map([[0,[0,B]]])],out=[];
for(let m=1;m<512;m++){let cols=w.map((_,i)=>i).filter(i=>m>>i&1),r=cols.length-1,d0=new Map();for(let j=0;j<cols.length;j++){let i=cols[j];for(let [a,[e,x]] of D[m^(1<<i)])for(let [b,f,y] of P[r][i]){let k=a+b,v=e+f,z=up(x,y),p=d0.get(k);if(!p){d0.set(k,[v,z]);continue}if(p[0]>v){p[1]=up(p[1],pp[p[0]-v]);p[0]=v;}if(p[0]<v)z=up(z,pp[v-p[0]]);p[1]+=z;}}D[m]=d0;if(m===(1<<(r+1))-1)out.push(...[...d0.values()].map(x=>x[1]));}
return out;}
function split(row){let a=[row[0]],b=[row.at(-1)];while(row.length>1){row=row.slice(1).map((v,i)=>floor(v+row[i],2n));a.push(row[0]);b.push(row.at(-1));}return [a,b.reverse()];}
function check(j){let vals=[];for(let i=0;i<=ML;i++){let t=B*BigInt(48*j+i)/768n;vals.push(calc(t+1n,t));}let mB=analyticBound(B*BigInt(2*j+13)/32n); // center=(2j+1)/32 plus 3/8
let factorial=1n;for(let i=1n;i<=48n;i++)factorial*=i;
let errorNum=12n*(2n**49n)*factorial,errorDen=(11n**50n)*(48n**48n);
let failed=0,deep=0,total=0;for(let i=0;i<mB.length;i++){let err=ceil(mB[i]*errorNum,errorDen),row=MW.map(w=>floor(w.reduce((a,c,j)=>a+c*vals[j][i][c<0n?1:0],0n),MD)-err);let todo=[[row,0]];while(todo.length){let [p,k]=todo.pop();total++;deep=Math.max(deep,k);if(p.every(x=>x>0n))continue;if(p[0]<=0n||p.at(-1)<=0n||k>=12){failed++;break;}for(let x of split(p))todo.push([x,k+1]);}}
return {j,failed,deep,total};}

const panels=process.argv.length>2?[Number(process.argv[2])]:Array.from({length:16},(_,i)=>i);
for (const j of panels){if(!Number.isInteger(j)||j<0||j>15)throw Error('invalid panel');const r=check(j);console.log(JSON.stringify(r));if(r.failed||r.total<1329)throw Error('uncertified panel');}
