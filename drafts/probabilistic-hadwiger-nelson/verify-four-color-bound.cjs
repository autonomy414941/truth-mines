'use strict';
const fs=require('node:fs'), crypto=require('node:crypto');
if(process.argv.length!==3) throw Error('Supply the pinned m1_x26.json input');
const bytes=fs.readFileSync(process.argv[2]);
const id=crypto.createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
if(id!=='59d06941798b15fed68c3eb5e1ee4780fee9dc00')throw Error('Wrong input blob');

function verify(z) {
const n=26,D=2n**40n;
if(z.points.length!==n||z.side!=='M1')throw Error('Wrong input certificate');
const fixed=(s,scale)=>{
  const [a,b=1n]=s.split('/').map(BigInt);
  if(scale%b!==0n) throw Error('Unexpected denominator');
  return a*scale/b;
};
const pos=z.points.map(p=>p.map(a=>a.map(x=>Number(fixed(x,12n)))));
const adj=pos.map(()=>0),edges=[],ids=pos.map(()=>new Int8Array(n).fill(-1));
for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const q=[0,0,0,0];
  for(let t=0;t<2;t++){
    const d=pos[i][t].map((x,k)=>x-pos[j][t][k]);
    for(let x=0;x<4;x++)for(let y=0;y<4;y++){
      const c=x&y;q[x^y]+=d[x]*d[y]*(c&1?3:1)*(c&2?11:1);
    }
  }
  if(q[0]===144&&q.slice(1).every(x=>x===0)){
    ids[i][j]=ids[j][i]=edges.length;edges.push([i,j]);adj[i]|=1<<j;adj[j]|=1<<i;
  }
}

if(edges.length!==60)throw Error('Unit edge count');
const mask=I=>I.reduce((m,i)=>m|(1<<(i-1)),0),coeff=[];
let magnitude=0n;
function add(i,v){magnitude+=v<0n?-v:v;if(magnitude>=2n**53n)throw Error('overflow');coeff.push([i,Number(v)]);}
add(0,fixed(z.psiT,D));z.lam.forEach((c,i)=>add(1<<i,fixed(c,D)));
for(const [i,j,c] of z.u)add(mask([i,j]),fixed(c,D));
for(const [I,J,c] of z.wc){add(mask(I),fixed(c,D));add(mask(J),-fixed(c,D));}
function zeta(Q,N){for(let w=1;w<N;w*=2)for(let b=0;b<N;b+=2*w)for(let k=b+w;k<b+2*w;k++)Q[k]+=Q[k-w];}
const penalties=[];let states=0;
for(const [i,j] of edges){
 const force=(1<<i)|(1<<j),ban=(adj[i]|adj[j])&~force,remain=((1<<n)-1)&~(force|ban), vs=[];
 for(let k=0;k<n;k++)if(remain&(1<<k))vs.push(k);
 const proj=m=>{let b=0;for(let i=0;i<vs.length;i++)if(m&(1<<vs[i]))b|=1<<i;return b;};
 const N=1<<vs.length,Q=new Float64Array(N);states+=N;
 for(const [m,v] of coeff)if(!(m&ban))Q[proj(m)]+=v;
 zeta(Q,N);
 const A=vs.map(k=>proj(adj[k]));let min=0;
 function dfs(s,rest){min=Math.min(min,Q[s]);while(rest){const l=rest&-rest,j=31-Math.clz32(l);rest^=l;dfs(s|l,rest&~A[j]);}}
 dfs(0,N-1);penalties.push(-min);
}
const edgeMasks=edges.map(([i,j])=>(1<<i)|(1<<j));
edgeMasks.forEach((m,i)=>add(m,BigInt(penalties[i])));
const B=1<<21,Q=new Float64Array(B), extra=[];
for(let hi=0;hi<1<<n;hi+=B){
 Q.fill(0);
 for(const [m,v] of coeff)if(((m&~(B-1))&hi)===(m&~(B-1)))Q[m&(B-1)]+=v;
 zeta(Q,B);
 for(let lo=0;lo<B;lo++)if(Q[lo]<0){
  const s=lo|hi;let deficit=-Q[lo];
  for(const [m,v] of extra)if((m&s)===m)deficit-=v;
  if(deficit<=0)continue;
  const e=edgeMasks.findIndex(m=>(m&s)===m);
  if(e<0)throw Error('independent violation');
  magnitude+=BigInt(deficit);if(magnitude>=2n**53n)throw Error('overflow');
  extra.push([edgeMasks[e],deficit]);penalties[e]+=deficit;
 }
}
const beta=penalties.reduce((a,b)=>a+BigInt(b),0n),psi0=fixed(z.psi0,D),gap=D-4n*fixed(z.psiT,D);
return {n,singleEdgeTransformStates:states,subsets:1<<n,edges:edges.length,repairs:extra.length,beta:String(beta),psi0:String(psi0),gap:String(gap),bound:Number(gap)/Number(beta+psi0),magnitude:String(magnitude)};
}
const r=verify(JSON.parse(bytes.toString('utf8')));
if(r.beta!=='23845674775273'||r.psi0!=='503458390936'||r.gap!=='21005781132')throw Error('Exact fraction mismatch');
console.log(JSON.stringify(r));
