'use strict';
const fs=require('node:fs'), crypto=require('node:crypto');
if(process.argv.length!==3) throw Error('Supply the pinned m1_x23.json input');
const bytes=fs.readFileSync(process.argv[2]);
const id=crypto.createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
if(id!=='cc65f9636bbd91ce077e66b5eeebb8df509b6e0a')throw Error('Wrong input blob');

function verify(z) {
const n=23,N=1<<n,D=2n**40n;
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
if(edges.length!==47)throw Error('Unit edge count');
const mask=I=>I.reduce((m,i)=>m|(1<<(i-1)),0),Q=new Float64Array(N);let magnitude=0n;
function add(i,v){magnitude+=v<0n?-v:v;if(magnitude>=2n**53n)throw Error('Integer arithmetic overflow');Q[i]+=Number(v);}
add(0,fixed(z.psiT,D));z.lam.forEach((c,i)=>add(1<<i,fixed(c,D)));
for(const [i,j,c] of z.u)add(mask([i,j]),fixed(c,D));
for(const [I,J,c] of z.wc){add(mask(I),fixed(c,D));add(mask(J),-fixed(c,D));}
// Subset zeta transform; magnitude bounds every partial sum, so all entries remain exact integers.
for(let w=1;w<N;w*=2)for(let b=0;b<N;b+=2*w)for(let j=b+w;j<b+2*w;j++)Q[j]+=Q[j-w];
function pop(v){v=v-((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);return (((v+(v>>>4))&0x0F0F0F0F)*0x01010101)>>>24;}
const E=new Uint8Array(N),L=new Int8Array(N).fill(-1),penalty=edges.map(()=>0);
for(let i=1;i<N;i++){
  const l=i&-i,j=31-Math.clz32(l),b=i^l,v=adj[j]&b;
  E[i]=E[b]+pop(v);
  if(E[i]===0&&Q[i]<0)throw Error('Independent-set inequality');
  if(E[i]===1){
    L[i]=v?ids[j][31-Math.clz32(v)]:L[b];
    penalty[L[i]]=Math.max(penalty[L[i]],-Q[i]);
  }
}
let repairs=0;
function edgeSum(i){
  let total=0,first=-1,b=i;
  while(b){const l=b&-b,j=31-Math.clz32(l);b^=l;let v=adj[j]&b;
    while(v){const t=v&-v,k=31-Math.clz32(t),index=ids[j][k];total+=penalty[index];first=index;v^=t;}
  }
  return [total,first];
}
for(let i=1;i<N;i++)if(Q[i]<0&&E[i]>=2){
  const [total,first]=edgeSum(i);
  if(Q[i]+total<0){penalty[first]-=Q[i]+total;repairs++;
    if(penalty.reduce((s,x)=>s+BigInt(x),0n)>=2n**52n)throw Error('Penalty sum overflow');
  }
}
// The repair pass only increases penalties, so it verifies all previously checked inequalities as well.
const beta=penalty.reduce((s,x)=>s+BigInt(x),0n), psi0=fixed(z.psi0,D),gap=D-4n*fixed(z.psiT,D);
if(gap*1000000n<729n*(beta+psi0))throw Error('Claimed four-color bound not reached');
return {states:N,repairs,beta:String(beta),psi0:String(psi0),gap:String(gap),D:String(D),bound:Number(gap)/Number(beta+psi0)};
}
const r=verify(JSON.parse(bytes.toString('utf8')));
if(r.beta!=='17734975071555'||r.psi0!=='411982377238'||r.gap!=='13239595644')throw Error('Exact fraction mismatch');
console.log(JSON.stringify(r));
