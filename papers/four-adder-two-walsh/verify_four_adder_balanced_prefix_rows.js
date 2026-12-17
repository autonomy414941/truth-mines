// Exact certificate for the balanced correlated individual-row comparison.
const add=(a,b,k=1n)=>Array.from({length:Math.max(a?.length||0,b?.length||0)},(_,i)=>(a?.[i]||0n)+(b?.[i]||0n)*k);
const mul=(a,b)=>(a||[]).reduce((c,x,i)=>add(c,[...Array(i).fill(0n),...(b||[]).map(y=>x*y)]),[]);
const cv=(a,b)=>{const c={};for(const i in a)for(const j in b)c[+i+ +j]=add(c[+i+ +j],mul(a[i],b[j]));return c;};
const a={0:[1n],1:[0n,1n],10:[0n,1n],11:[1n]},b=cv(a,a),U=cv(a,b),Q=cv(a,U),pad=(p,n)=>Array.from({length:n},(_,i)=>p?.[i]||0n),eq=(p,q)=>pad(p,9).every((v,i)=>v===pad(q,9)[i]);
function groups(x){let u=cv(x,U),w=cv(cv(x,x),b), g={};for(const z in Q){const q=pad(Q[z],5).join();g[q]=add(g[q],add(mul(u[z],u[z]),mul(Q[z],w[z]),-1n));}return g;}
for(const x of [{0:[1n],11:[-1n]},{1:[1n],10:[-1n]}])if(Object.values(groups(x)).some(p=>p.some(x=>x<0n)))throw Error("odd mode");
const g=groups({0:[1n],11:[1n],1:[0n,-1n],10:[0n,-1n]});
for(const [q,p] of Object.entries({"0,4,0,0,0":[0n,0n,16n],"0,0,6,0,0":[0n,0n,0n,0n,48n],"0,0,0,4,0":[0n,0n,0n,0n,0n,0n,16n],"4,0,12,0,0":[0n,0n,-64n,0n,96n],"0,12,0,12,0":[0n,0n,144n,0n,-288n,0n,144n],"0,0,12,0,4":[0n,0n,0n,0n,96n,0n,-64n],"6,0,24,0,6":[0n,0n,-96n,0n,48n,0n,-96n],"1,0,0,0,0":[],"0,0,0,0,1":[]})){if(!eq(g[q],p))throw Error("even group "+q);delete g[q];}
if(Object.keys(g).length)throw Error("unaccounted group");
const d=[4n,0n,12n],e=[6n,0n,24n,0n,6n],f=[4n,8n,4n],p0=add(mul(mul(f,d),e),mul([0n,-96n,0n,48n,0n,-96n],d)),p=add(p0,mul([0n,-64n,0n,96n],e));
const fac=n=>Array.from({length:n},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n),C=(n,k)=>fac(n)/fac(k)/fac(n-k);
function test(p,i){let n=p.length-1,M=64n;for(let j=0;j<=n;j++){let q=0n;for(let k=0;k<=j;k++)for(let l=k;l<=n;l++)q+=p[l]*C(l,k)*BigInt(i)**BigInt(l-k)*M**BigInt(n-l)*C(j,k)*fac(k)*fac(n-k);if(q<=0n)throw Error("Bernstein interval "+i);}}
for(let i=0;i<64;i++){if(i<=52)test(p,i);if(i>=52)test(p0,i);}
console.log("balanced row certificate: PASS");