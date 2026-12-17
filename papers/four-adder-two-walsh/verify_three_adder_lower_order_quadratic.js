
const add=(A,B,k=1n)=>{let C={...A};for(let [i,v] of Object.entries(B)){C[i]=(C[i]||0n)+k*v;if(!C[i])delete C[i]}return C}
const mul=(A,B)=>{let C={};for(let [i,a] of Object.entries(A))for(let [j,b] of Object.entries(B))C=add(C,{[+i+ +j]:a*b});return C}
const mon=(i,c=1n)=>({[i]:c});
const Am=(A,B,k=1n)=>A.map((v,i)=>add(v,B[i],k));
const M=(A,B)=>{let C=[{},{},{},{}];for(let i=0;i<4;i++)for(let j=0;j<4;j++){let z=mul(A[i],B[j]);if(i&j&1)z=mul(z,{0:2n,2:1n});if(i&j&2)z=mul(z,{0:1n,2:2n});C[i^j]=add(C[i^j],z)}return C};
const f=(i,p)=>Array.from({length:4},(_,j)=>i===j?p:{});

let Q=Array.from({length:16},()=>({})),W=Array.from({length:16},()=>Array.from({length:4},()=>({}))),K=Array.from({length:16},()=>Array.from({length:16},()=>({}))),z=[0,1,4,5];
for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++){let s=z[a]+z[b]+z[c],e=(a===3)+(b===3)+(c===3),p=mon(e);Q[s]=add(Q[s],p);W[s][a]=add(W[s][a],p);K[s][a*4+b]=add(K[s][a*4+b],p)}
let A=Array.from({length:4},(_,a)=>Array.from({length:4},(_,b)=>Object.fromEntries(Q.map((q,s)=>{let n=add(add({},mul(W[s][a],W[s][b]),7n),mul(K[s][a*4+b],q),-6n), ks=Object.keys(q).map(Number), e=Math.min(...ks), z=ks.length===2?(q[e]===6n?1:2):0, v={};
for(let [i,c] of Object.entries(n))v[+i+32*e+1024*(z===1)+8192*(z===2)+65536*(ks.length===1&&q[e]===1n)]=c;
return [s%4+16*(s>>2),v]}))));
const PM=(A,B)=>{let C={};for(let [i,a] of Object.entries(A))for(let [j,b] of Object.entries(B)){let k=+i+ +j; C[k]=add(C[k]||{},mul(a,b))}return C};
const PA=(A,B,k=1n)=>{let C={...A};for(let [i,v] of Object.entries(B)) C[i]=add(C[i]||{},v,k);return C};
function det(B){if(!B.length)return {0:mon(0)};let C={};for(let j=0;j<B.length;j++)C=PA(C,PM(det(B.slice(1).map(r=>r.filter((_,i)=>i!==j))),B[0][j]),j%2?-1n:1n);return C;}
const all=[1,2,3,4].map(i=>det(A.slice(0,i).map(r=>r.slice(0,i))));
const terms=p=>Object.entries(p).map(([i,v])=>[+i%32,(+i>>5)%32,(+i>>10)%8,(+i>>13)%8,(+i>>16),v]);
let F=all.map(p=>Object.fromEntries(Object.entries(p).filter(([i,v])=>Object.keys(v).length).map(([i,v])=>[i,terms(v)])));

const R=1n<<45n;
const down=(a,b)=>a*b/R,up=(a,b)=>(a*b+R-1n)/R;
function sqrt(n){if(n===0n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){let y=(x+n/x)/2n;if(y>=x)return x;x=y}}
const powCache=new Map();
function pow(x,b){const key=x+":"+b;let val=powCache.get(key);if(val)return val;
if(b===R)return [x,x];let l=x,h=x,lo=R,hi=R;
for(let m=R/2n;m>0n&&b;m>>=1n){l=sqrt(l*R);h=sqrt(h*R)+1n;if(b&m){lo=down(lo,l);hi=up(hi,h);b^=m;}}
val=[lo,hi];powCache.set(key,val);return val;}
const polys=F.map(P=>Object.values(P).map(p=>{let m0=Math.min(...p.map(x=>x[0])),e0=Math.max(...p.filter(x=>x[0]===m0).map(x=>x[1]));return p.map(([m,e,a,b,f,c])=>[m-m0,m-m0-2*(e-e0),a,b,f,c]);}));
function intpow(x,y,m){let l=[R],h=[R];for(let j=1;j<=m;j++){l.push(down(l[j-1],x));h.push(up(h[j-1],y));}return [l,h];}
let out=[];
for(let P of polys){let visits=0,deep=0,hard=0;for(let p of P){if(p.some(x=>x[0]<0||x[1]<0))throw Error('negative normalized exponent');if(p.every(x=>x[5]>0n))continue;hard++;
let todo=[[[0n,0n,R/2n],[R,R,R],0]];while(todo.length){let [l,h,d]=todo.pop();visits++;deep=Math.max(deep,d);if(h[2]<=R/2n&&l[0]>h[1]||l[2]>=R/2n&&l[1]>h[0])continue;let g=down(l[0],l[1]),G=up(h[0],h[1]);if(h[1]<pow(g,h[2])[0]||l[1]>pow(G,l[2])[1]||h[0]<pow(g,R-l[2])[0]||l[0]>pow(G,R-h[2])[1])continue;
let [Sl,Sh]=intpow(l[0],h[0],Math.max(...p.map(x=>x[0]))),[Tl,Th]=intpow(l[1],h[1],Math.max(...p.map(x=>x[1])));
let rec=(q,Q)=>[R*R/pow(Q,h[2])[1],(R*R+pow(q,l[2])[0]-1n)/pow(q,l[2])[0]];
let [x,y]=rec(2n*R+g,2n*R+G),[a,b]=rec(R+2n*g,R+2n*G),[Al,Ah]=intpow(down(x,x),up(y,y),4),[Bl,Bh]=intpow(down(a,a),up(b,b),4);
let [Cl,Ch]=intpow(down(pow(3n*R,l[2])[0],pow(3n*R,l[2])[0]),up(pow(3n*R,h[2])[1],pow(3n*R,h[2])[1]),4);let z=0n;for(let [u,v,a,b,f,c] of p)z+=c>=0n?c*down(down(Sl[u],Tl[v]),down(down(Al[a],Bl[b]),Cl[f])):c*up(up(Sh[u],Th[v]),up(up(Ah[a],Bh[b]),Ch[f]));
if(z>0n)continue;if(d>=36)throw Error("uncertified interval");let k=d%3,m=(l[k]+h[k])/2n,x0=l.slice(),y0=h.slice();x0[k]=m;y0[k]=m;todo.push([l,y0,d+1],[x0,h,d+1]);}}
out.push({coefficients:P.length,hard,visits,deep});}if(out.length!==4||out[3].coefficients!==81)throw Error('bad coefficient count'); console.log(JSON.stringify(out));
