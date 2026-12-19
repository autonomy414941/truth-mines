// Deduced exactly from coordinates of the regular 600-cell.
// Every claimed facet has a strictly supporting normal; output is the antipodal quotient.
import fs from 'node:fs';
const generate=function cell600Exact(){
  const q=(a,b=0)=>[BigInt(a),BigInt(b)];
  const add=([a,b],[c,d])=>[a+c,b+d];
  const neg=([a,b])=>[-a,-b];
  const mul=([a,b],[c,d])=>[a*c+b*d,a*d+b*c+b*d];
  const sign=([a,b])=>{
    const x=2n*a+b;
    if(!b)return x===0n?0:x>0n?1:-1;
    if(!x||(x>0n)===(b>0n))return b>0n?1:-1;
    const mag=x*x-5n*b*b;
    if(!mag)throw Error('irrational cancellation');
    return (mag>0n?x:b)>0n?1:-1;
  };
  const kv=p=>p.map(x=>x.join(',')).join(';');
  const V=new Map();
  function push(p){V.set(kv(p),p);}
  for(let i=0;i<4;++i)for(const sg of [-1,1])push([0,1,2,3].map(j=>q(j===i?2*sg:0)));
  for(let m=0;m<16;++m)push([0,1,2,3].map(i=>q((m>>i)&1?1:-1)));
  function perm(p,remaining){if(!remaining.length){
    let inv=0;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)inv+=p[i]>p[j];
    if(inv%2)return;
    for(let s=0;s<8;s++){
      const v=[q(0),q(1),q(0,1),q(-1,1)];
      for(let i=1;i<4;i++)if((s>>(i-1))&1)v[i]=neg(v[i]);
      push(p.map(i=>v[i]));
    }
    return;
  }
  for(const i of remaining)perm([...p,i],remaining.filter(j=>j!==i));}
  perm([], [0,1,2,3]);
  const vs=[...V.values()], dot=(a,b)=>a.reduce((s,x,i)=>add(s,mul(x,b[i])),q(0));
  if(vs.length!==120||vs.some(v=>kv([dot(v,v)])!=='4,0'))throw Error('vertex enumeration');
  const nei=vs.map((a,i)=>new Set(vs.flatMap((b,j)=>i!==j&&kv([dot(a,b)])==='0,2'?[j]:[])));
  if(nei.some(n=>n.size!==12))throw Error('edge degree');
  const faces=[];
  for(let a=0;a<vs.length;a++)for(const b of nei[a])if(b>a)for(const c of nei[a])if(c>b&&nei[b].has(c))
    for(const d of nei[a])if(d>c&&nei[b].has(d)&&nei[c].has(d))faces.push([a,b,c,d]);
  if(faces.length!==600)throw Error('facet enumeration');
  let compared=0;
  for(const f of faces){
    const n=[0,1,2,3].map(i=>f.reduce((s,j)=>add(s,vs[j][i]),q(0)));
    for(let i=0;i<vs.length;++i){
      const s=sign(add(q(4,6),neg(dot(n,vs[i]))));
      if(s!==(f.includes(i)?0:1))throw Error('invalid supporting facet');
      ++compared;
    }
  }
  const key=t=>t.slice().sort((a,b)=>a-b).join(',');
  function checkThin(T){
    const tri=new Map();
    for(const t of T)for(let i=0;i<4;++i){
      const f=key(t.filter((_,j)=>i!==j));tri.set(f,(tri.get(f)??0)+1);
    }
    if([...tri.values()].some(n=>n!==2))throw Error('ridge incidence');
    return tri.size;
  }
  checkThin(faces);
  const index=new Map(vs.map((v,i)=>[kv(v),i]));
  const anti=vs.map(v=>index.get(kv(v.map(neg))));
  if(anti.some((j,i)=>j===i||anti[j]!==i))throw Error('antipodes');
  const rep=anti.map((j,i)=>Math.min(i,j));
  const labels=new Map([...new Set(rep)].map((v,i)=>[v,i]));
  const folded=new Map();
  for(const f of faces){
    const t=f.map(x=>labels.get(rep[x])).sort((a,b)=>a-b);
    if(new Set(t).size!==4) throw Error('non-simplicial projection');
    const id=key(t);
    (folded.get(id)??folded.set(id,{t,pre:[]}).get(id)).pre.push(f);
  }
  if(folded.size!==300||[...folded.values()].some(({pre})=>pre.length!==2||key(pre[0].map(i=>anti[i]))!==key(pre[1])))throw Error('facet orbits');
  const Q=[...folded.values()].map(z=>z.t), edges=new Map();
  for(const f of Q)for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
    const id=key([f[i],f[j]]);
    (edges.get(id)??edges.set(id,[]).get(id)).push(f.filter((_,k)=>k!==i&&k!==j));
  }
  for(const pairs of edges.values()){
    const g=new Map();
    for(const [a,b]of pairs)for(const [u,v]of [[a,b],[b,a]])(g.get(u)??g.set(u,new Set()).get(u)).add(v);
    if(g.size!==5||pairs.length!==5||[...g.values()].some(n=>n.size!==2))throw Error('not a 5-cycle link');
  }
  return {vs:vs.length,facets:faces.length,comparisons:compared,source:faces.map(f=>f.join(' ')).join('\n'),quotient:{vertices:labels.size,facets:Q.length,edges:edges.size,ridges:checkThin(Q),data:Q.map(f=>f.join(' ')).join('\n')}};
};
const [out,mode]=process.argv.slice(2);
if(!out)throw Error('Usage: node make-rp3-600-cell.mjs facets.dat');
const {source,...r}=generate(),{data,...fvec}=r.quotient;
fs.writeFileSync(out,(mode==='--sphere'?source:data)+'\n');
console.log(JSON.stringify({...r,quotient:fvec}));
