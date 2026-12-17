const low=false;
const z=[0,1,6,7],w=low?[0,1,2,6,7,8,12,13,14]:[0,1,2,3],NN=w.length,N=36;
const nil=()=>Array(24).fill(0n),zero=()=>({}),mon=(k,v=1n)=>({[k]:v});
function ad(a,b,c=1n){let d={...a};for(let [k,v] of Object.entries(b)){d[k]=(d[k]||0n)+c*v;if(d[k]===0n)delete d[k]}return d}
function mo(a,b){let d={};for(let [u,x] of Object.entries(a))for(let [v,y] of Object.entries(b)){let k=+u+ +v;d[k]=(d[k]||0n)+x*y;}return d;}
let p=Array.from({length:N},zero),l=p.map(zero),j=p.map(zero),q=p.map(zero),W=p.map(()=>z.map(zero)),K=p.map(()=>Array.from({length:16},zero));for(let a=0;a<4;a++){p[z[a]]=mon(2*(a===3));for(let b=0;b<4;b++){let s=z[a]+z[b],x=2*((a===3)+(b===3));l[s]=ad(l[s],mon(x));for(let c=0;c<4;c++){let ss=s+z[c],y=x+2*(c===3);j[ss]=ad(j[ss],mon(y));for(let d=0;d<4;d++)for(let e=0;e<4;e++){let k=ss+z[d]+z[e],f=mon(y+2*((d===3)+(e===3)));q[k]=ad(q[k],f);W[k][a]=ad(W[k][a],f);K[k][4*a+b]=ad(K[k][4*a+b],f);}}}}
const xy=(s,i,k)=>s%6>=i%6&&s%6-i%6<=k;
function U(s,i){return xy(s,i,3)?mo(l[i],j[s-i]||{}):{}}
function V(s,i,j){return xy(s,i+j,1)?mo(mo(l[i],l[j]),p[s-i-j]||{}):{}}
function order(p){return Math.min(...Object.keys(p).map(Number))}
function array(p,e){let a=Array(Math.max(...Object.keys(p).map(Number))-e+1).fill(0n);for(let [i,v] of Object.entries(p))a[+i-e]=v;return a}
const A=w.map(a=>w.map(b=>q.map((Q,s)=>{let n=low?ad(ad({},mo(U(s,a),U(s,b)),2n),mo(Q,V(s,a,b))):ad(ad({},mo(W[s][a],W[s][b]),1001n),mo(Q,K[s][4*a+b]),-1000n);let e=order(Q),f=order(n);return f===Infinity?null:[s%6+64*Math.floor(s/6),f-e/2,array(n,f),array(Q,e)];}).filter(Boolean)));
const B=1n<<140n;
function sr(n){let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
const floor=(a,b)=>a>=0n?a/b:(a-b+1n)/b,ceil=(a,b)=>-floor(-a,b);
function calc(d,ell=0n){
const hi=(a,b)=>ceil(a*b,B),lo=(a,b)=>floor(a*b,B);let pp=[B],pm=[B];for(let j=1;j<=100;j++){pp[j]=hi(pp[j-1],d);pm[j]=lo(pm[j-1],ell);}
const up=p=>p.reduce((s,v,j)=>s+v*(v<0n?pm[j]:pp[j]),0n), down=p=>p.reduce((s,v,j)=>s+v*(v<0n?pp[j]:pm[j]),0n);
const P=A.map(row=>row.map(x=>x.map(([k,e,n,q])=>[k,e,floor(12n*down(n)*B,down(n)<0n?sr(down(q)*B):sr(up(q)*B)+1n),ceil(12n*up(n)*B,up(n)<0n?sr(up(q)*B)+1n:sr(down(q)*B))])));
let D=[new Map([[0,[0,B,B]]])],n=0,bad=0,last=[];
for(let m=1;m<(1<<NN);m++){let cols=w.map((_,i)=>i).filter(i=>m>>i&1),r=cols.length-1,d0=new Map();for(let j=0;j<cols.length;j++){let i=cols[j],sg=(r-j)&1;for(let [a,[e,al,ah]] of D[m^(1<<i)])for(let [b,f,bl,bh] of P[r][i]){let k=a+b,v=e+f,prev=d0.get(k),l=lo(al,al<0n?bh:bl),h=hi(ah,ah<0n?bl:bh);if(!low){l=[lo(al,bl),lo(al,bh),lo(ah,bl),lo(ah,bh)].reduce((a,b)=>a<b?a:b);h=[hi(al,bl),hi(al,bh),hi(ah,bl),hi(ah,bh)].reduce((a,b)=>a>b?a:b);}if(sg)[l,h]=[-h,-l];if(!prev){d0.set(k,[v,l,h]);continue}if(prev[0]>v){let g=pp[prev[0]-v];prev[1]=lo(prev[1],prev[1]<0n?g:pm[prev[0]-v]);prev[2]=hi(prev[2],prev[2]>0n?g:pm[prev[0]-v]);prev[0]=v;}if(prev[0]<v){let g=pp[v-prev[0]];l=lo(l,l<0n?g:pm[v-prev[0]]);h=hi(h,h>0n?g:pm[v-prev[0]]);}prev[1]+=l;prev[2]+=h;}}D[m]=d0;if(m===(1<<(r+1))-1){n+=d0.size;let t=[...d0.values()].filter(([,l])=>l<=0n).length;bad+=t;last.push(...[...d0.values()].map(x=>[x[1],x[2]]));}}
return last;}


const ML=32;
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
const evalp=p=>p.reduce((s,v,j)=>s+(v<0n?-v:v)*pp[j],0n);
const P=A.map(row=>row.map(z=>z.map(([k,e,n,q])=>[k,e,ceil(300n*evalp(n)*B,sr(q[0]*B*B))])));
let D=[new Map([[0,[0,B]]])],out=[];
for(let m=1;m<(1<<NN);m++){let cols=w.map((_,i)=>i).filter(i=>m>>i&1),r=cols.length-1,d0=new Map();for(let j=0;j<cols.length;j++){let i=cols[j];for(let [a,[e,x]] of D[m^(1<<i)])for(let [b,f,y] of P[r][i]){let k=a+b,v=e+f,z=up(x,y),p=d0.get(k);if(!p){d0.set(k,[v,z]);continue}if(p[0]>v){p[1]=up(p[1],pp[p[0]-v]);p[0]=v;}if(p[0]<v)z=up(z,pp[v-p[0]]);p[1]+=z;}}D[m]=d0;if(m===(1<<(r+1))-1)out.push(...[...d0.values()].map(x=>x[1]));}
return out;}
function split(row){let a=[row[0]],b=[row.at(-1)];while(row.length>1){row=row.slice(1).map((v,i)=>floor(v+row[i],2n));a.push(row[0]);b.push(row.at(-1));}return [a,b.reverse()];}
function check(j){let vals=[];for(let i=0;i<=ML;i++){let t=B*BigInt(32*j+i)/512n;vals.push(calc(t,t));}let mB=analyticBound(B*BigInt(2*j+11)/32n); // center=(2j+1)/16 plus 3/8
let factorial=1n;for(let i=1n;i<=32n;i++)factorial*=i;
let errorNum=10n*(2n**33n)*factorial,errorDen=(9n**34n)*(32n**32n);
let failed=0,deep=0,total=0;for(let i=0;i<mB.length;i++){let err=ceil(mB[i]*errorNum,errorDen),row=MW.map(w=>floor(w.reduce((a,c,j)=>a+c*vals[j][i][c<0n?1:0],0n),MD)-err);let todo=[[row,0]];while(todo.length){let [p,k]=todo.pop();total++;deep=Math.max(deep,k);if(p.every(x=>x>0n))continue;if(p[0]<=0n||p.at(-1)<=0n||k>=12){failed++;break;}for(let x of split(p))todo.push([x,k+1]);}}
return {j,failed,deep,total};}


const panels=process.argv.length>2?process.argv.slice(2).map(Number):Array.from({length:16},(_,j)=>j);
if(panels.some(j=>!Number.isInteger(j)||j<0||j>=16))throw Error("panels must be integers 0..15");
for(const j of panels){const r=check(j);console.log(JSON.stringify(r));if(r.failed||r.total<564)throw Error("uncertified panel");}
