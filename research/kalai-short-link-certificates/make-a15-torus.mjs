// Strict empty-sphere and quotient certificate for the periodic A15 coordinates.
import fs from 'node:fs';
import assert from 'node:assert/strict';
const base=[[0,0,0],[2,2,2],[1,0,2],[3,0,2],[2,1,0],[2,3,0],[0,2,1],[0,2,3]];
const cells=[[[0,[0,0,0]],[2,[0,0,0]],[3,[-1,0,0]],[6,[0,0,0]]],[[0,[0,0,0]],[2,[0,0,0]],[4,[0,0,0]],[5,[0,-1,0]]],[[0,[0,0,0]],[2,[0,0,0]],[4,[0,0,0]],[6,[0,0,0]]],[[0,[0,0,0]],[4,[0,0,0]],[6,[0,0,0]],[7,[0,0,-1]]],[[0,[0,0,1]],[2,[0,0,0]],[3,[-1,0,0]],[7,[0,0,0]]],[[0,[0,0,1]],[2,[0,0,0]],[4,[0,0,1]],[5,[0,-1,1]]],[[0,[0,0,1]],[2,[0,0,0]],[4,[0,0,1]],[7,[0,0,0]]],[[0,[0,1,0]],[2,[0,1,0]],[3,[-1,1,0]],[6,[0,0,0]]],[[0,[0,1,0]],[2,[0,1,0]],[5,[0,0,0]],[6,[0,0,0]]],[[0,[0,1,0]],[5,[0,0,0]],[6,[0,0,0]],[7,[0,0,-1]]],[[0,[0,1,1]],[2,[0,1,0]],[3,[-1,1,0]],[7,[0,0,0]]],[[0,[0,1,1]],[2,[0,1,0]],[5,[0,0,1]],[7,[0,0,0]]],[[0,[1,0,0]],[3,[0,0,0]],[4,[0,0,0]],[5,[0,-1,0]]],[[0,[1,0,0]],[3,[0,0,0]],[4,[0,0,0]],[6,[1,0,0]]],[[0,[1,0,0]],[4,[0,0,0]],[6,[1,0,0]],[7,[1,0,-1]]],[[0,[1,0,1]],[3,[0,0,0]],[4,[0,0,1]],[5,[0,-1,1]]],[[0,[1,0,1]],[3,[0,0,0]],[4,[0,0,1]],[7,[1,0,0]]],[[0,[1,1,0]],[3,[0,1,0]],[5,[0,0,0]],[6,[1,0,0]]],[[0,[1,1,0]],[5,[0,0,0]],[6,[1,0,0]],[7,[1,0,-1]]],[[0,[1,1,1]],[3,[0,1,0]],[5,[0,0,1]],[7,[1,0,0]]],[[1,[0,0,0]],[2,[0,0,0]],[3,[0,0,0]],[4,[0,0,0]]],[[1,[0,0,0]],[2,[0,0,0]],[3,[0,0,0]],[4,[0,0,1]]],[[1,[0,0,0]],[2,[0,0,0]],[4,[0,0,0]],[6,[0,0,0]]],[[1,[0,0,0]],[2,[0,0,0]],[4,[0,0,1]],[7,[0,0,0]]],[[1,[0,0,0]],[2,[0,0,0]],[6,[0,0,0]],[7,[0,0,0]]],[[1,[0,0,0]],[2,[0,1,0]],[3,[0,1,0]],[5,[0,0,0]]],[[1,[0,0,0]],[2,[0,1,0]],[3,[0,1,0]],[5,[0,0,1]]],[[1,[0,0,0]],[2,[0,1,0]],[5,[0,0,0]],[6,[0,0,0]]],[[1,[0,0,0]],[2,[0,1,0]],[5,[0,0,1]],[7,[0,0,0]]],[[1,[0,0,0]],[2,[0,1,0]],[6,[0,0,0]],[7,[0,0,0]]],[[1,[0,0,0]],[3,[0,0,0]],[4,[0,0,0]],[6,[1,0,0]]],[[1,[0,0,0]],[3,[0,0,0]],[4,[0,0,1]],[7,[1,0,0]]],[[1,[0,0,0]],[3,[0,0,0]],[6,[1,0,0]],[7,[1,0,0]]],[[1,[0,0,0]],[3,[0,1,0]],[5,[0,0,0]],[6,[1,0,0]]],[[1,[0,0,0]],[3,[0,1,0]],[5,[0,0,1]],[7,[1,0,0]]],[[1,[0,0,0]],[3,[0,1,0]],[6,[1,0,0]],[7,[1,0,0]]],[[1,[0,0,0]],[4,[0,0,0]],[5,[0,0,0]],[6,[0,0,0]]],[[1,[0,0,0]],[4,[0,0,0]],[5,[0,0,0]],[6,[1,0,0]]],[[1,[0,0,0]],[4,[0,0,1]],[5,[0,0,1]],[7,[0,0,0]]],[[1,[0,0,0]],[4,[0,0,1]],[5,[0,0,1]],[7,[1,0,0]]],[[2,[0,0,0]],[3,[-1,0,0]],[6,[0,0,0]],[7,[0,0,0]]],[[2,[0,0,0]],[3,[0,0,0]],[4,[0,0,0]],[5,[0,-1,0]]],[[2,[0,0,0]],[3,[0,0,0]],[4,[0,0,1]],[5,[0,-1,1]]],[[2,[0,1,0]],[3,[-1,1,0]],[6,[0,0,0]],[7,[0,0,0]]],[[4,[0,0,0]],[5,[0,0,0]],[6,[0,0,0]],[7,[0,0,-1]]],[[4,[0,0,0]],[5,[0,0,0]],[6,[1,0,0]],[7,[1,0,-1]]]];
const key=q=>JSON.stringify(q.slice().sort((a,b)=>a[0]-b[0]||a[1][0]-b[1][0]||a[1][1]-b[1][1]||a[1][2]-b[1][2]).map(([i,t],_,a)=>[i,t.map((x,j)=>x-a[0][1][j])]));
const sub=(a,i)=>a.filter((_,j)=>i!==j);
const sqNorm=a=>a.reduce((s,x)=>s+x*x,0n);
const point=([i,t])=>base[i].map((x,j)=>BigInt(x+4*t[j]));
function det(M){
  const [[a,b,c],[d,e,f],[g,h,i]]=M;
  return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
}
assert.equal(cells.length,46);
assert.equal(new Set(cells.map(key)).size,46);
let sixVolumes=0n, checks=0;
const edges=new Map(),triangles=new Map();
function add(m,t){const k=key(t);m.set(k,(m.get(k)??0)+1);}
for(const q of cells){
  const p=q.map(point), A=p.slice(1).map(x=>x.map((v,j)=>2n*(v-p[0][j])));
  const B=p.slice(1).map(x=>sqNorm(x)-sqNorm(p[0]));
  let D=det(A);assert(D!==0n);sixVolumes+=(D>0n?D:-D)/8n;
  let N=[0,1,2].map(i=>det(A.map((row,j)=>row.map((x,k)=>k===i?B[j]:x))));
  if(D<0n){D=-D;N=N.map(x=>-x);}
  const R=sqNorm(p[0].map((x,j)=>D*x-N[j]));
  assert(N.every(x=>-4n*D<=x&&x<=8n*D)&&R<=16n*D*D);
  let zero=0;
  for(let x=-3;x<=3;++x)for(let y=-3;y<=3;++y)for(let z=-3;z<=3;++z)for(let i=0;i<8;++i){
    const u=point([i,[x,y,z]]), d=sqNorm(u.map((x,j)=>D*x-N[j]))-R;
    assert(d>=0n);
    if(d===0n){++zero;assert(p.some(v=>v.every((x,j)=>x===u[j])));}
    ++checks;
  }
  assert.equal(zero,4);
  for(let i=0;i<4;++i)add(triangles,sub(q,i));
  for(let i=0;i<4;++i)for(let j=i+1;j<4;++j)add(edges,[q[i],q[j]]);
}
assert.equal(sixVolumes,384n);
assert.equal(edges.size,54);
assert.equal(triangles.size,92);
assert([...triangles.values()].every(n=>n===2));
assert([...edges.values()].every(n=>n===5||n===6));
const faceTypes=[0,0,0,0];
for(const T of triangles.keys()){
  const [a,b,c]=JSON.parse(T);
  const n=[[a,b],[b,c],[c,a]].filter(e=>edges.get(key(e))===6).length;
  ++faceTypes[n];
}
assert.deepEqual(faceTypes,[56,36,0,0]);
// Confirm star injectivity for quotients by sublattices with no nonzero
// vector of sup norm at most one. For each center and each vertex type,
// all offsets in the lifted closed star have coordinate spreads <= 1.
const star=Array.from({length:8},()=>new Map());
for(const q of cells)for(const [i,a]of q)for(const [j,b]of q){
  (star[i].get(j)??star[i].set(j,[]).get(j)).push(b.map((x,k)=>x-a[k]));
}
for(const m of star)for(const p of m.values())for(let i=0;i<3;++i)
  assert(Math.max(...p.map(t=>t[i]))-Math.min(...p.map(t=>t[i]))<=1);
const [xs,ys,zs,out]=process.argv.slice(2);
const periods=[xs,ys,zs].map(Number);
if(!out||!periods.every(n=>Number.isInteger(n)&&n>=2))throw Error('Usage: node make-a15-torus.mjs periodX periodY periodZ facets.dat');
const [nx,ny,nz]=periods, prod=nx*ny*nz;
function label([i,t],u){
  const [x,y,z]=t.map((a,j)=>((a+u[j])%periods[j]+periods[j])%periods[j]);
  return i*prod+x+nx*(y+ny*z);
}
const F=[];
for(let x=0;x<nx;++x)for(let y=0;y<ny;++y)for(let z=0;z<nz;++z)for(const q of cells){
  const t=q.map(v=>label(v,[x,y,z])).sort((a,b)=>a-b);
  assert.equal(new Set(t).size,4);
  F.push(t);
}
assert.equal(new Set(F.map(t=>t.join(','))).size,F.length);
const T=new Map(),E=new Map();
const add2=(m,t)=>{const id=t.join(',');m.set(id,(m.get(id)??0)+1);};
for(const t of F){
  for(let i=0;i<4;++i)add2(T,sub(t,i));
  for(let i=0;i<4;++i)for(let j=i+1;j<4;++j)add2(E,[t[i],t[j]]);
}
assert(T.size===92*prod&&[...T.values()].every(n=>n===2));
assert(E.size===54*prod&&[...E.values()].every(n=>n===5||n===6));
fs.writeFileSync(out,F.map(t=>t.join(' ')).join('\n')+'\n');
console.log(JSON.stringify({checks,cell:{vertices:8,facets:46,edges:54,triangles:92,faceTypes},quotient:{periods,vertices:8*prod,facets:F.length}}));
