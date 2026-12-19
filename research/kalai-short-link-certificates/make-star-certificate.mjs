// Input generator; verify-stars.mjs independently validates its consequences.
import fs from 'node:fs';
import assert from 'node:assert/strict';
const [source,out]=process.argv.slice(2);
const shortOption=process.argv.slice(4).find(x=>x.startsWith('--short-max='));
const unitOption=process.argv.slice(4).find(x=>x.startsWith('--unit-limit='));
const shortMax=shortOption?Number(shortOption.split('=')[1]):5;
const unitLimit=unitOption?Number(unitOption.split('=')[1]):Infinity;
assert(Number.isInteger(shortMax)&&shortMax>=2&&shortMax<=5);
assert(unitLimit===Infinity||Number.isInteger(unitLimit)&&unitLimit>=0);
if(!source||!out)throw Error('Usage: node make-star-certificate.mjs facets.dat out.json');
const facets=fs.readFileSync(source,'utf8').split('\n')
  .filter(x=>/^\s*\d+\s+\d+\s+\d+\s+\d+\s*$/.test(x))
  .map(x=>x.trim().split(/\s+/).map(Number));
assert(facets.length>0 && facets.every(t=>new Set(t).size===4));
const key=xs=>xs.slice().sort((a,b)=>a-b).join(',');
assert.equal(new Set(facets.map(key)).size,facets.length);
const G=facets.map(()=>Array(4).fill(-1)), E=[], rows=new Map();
for(const [i,t] of facets.entries())for(let j=0;j<4;++j){
  const r=key(t.filter((_,k)=>j!==k));
  (rows.get(r)??rows.set(r,[]).get(r)).push([i,j]);
}
for(const p of rows.values()){
  assert.equal(p.length,2);
  const [[i,j],[u,v]]=p;
  G[i][j]=u;G[u][v]=i;
  const A=[0,1,2,3].filter(k=>k!==j).map(k=>4*i+k);
  const B=A.map(a=>4*u+facets[u].indexOf(facets[i][a%4]));
  E.push({A,B});
}
assert(G.every((g,i)=>new Set(g).size===4&&!g.includes(i)));
const N=G.length, D=[], pairs=new Map();
const perm=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const corner=(x,y)=>4*x+G[x].indexOf(y);
for(let i=0;i<N;++i)for(let j=0;j<4;++j)for(let k=j+1;k<4;++k)D.push([4*i+j,4*i+k]);
for(const {A,B} of E){
  const i=Math.floor(A[0]/4),j=Math.floor(B[0]/4);
  assert(i<j);
  pairs.set(key([i,j]),{A,B,P:perm.slice()});
  for(let k=0;k<4;++k)D.push([corner(i,j),4*j+k],[4*i+k,corner(j,i)]);
}
let cycles=0;
for(let s=0;s<N;++s)(function rec(P){
  const tip=P.at(-1), m=P.length;
  for(const v of G[tip]){
    if(v===s&&m>=3&&P[1]<tip){
      let chord=false;
      for(let i=0;i<m;++i)for(let j=i+2;j<m;++j)
        if(!(i===0&&j===m-1)&&G[P[i]].includes(P[j]))chord=true;
      if(chord)continue;
      ++cycles;
      for(let i=0;i<m;++i){
        let a=P[i],b=P[(i+1)%m],x=corner(a,P[(i+m-1)%m]),y=corner(b,P[(i+2)%m]);
        if(a>b){[a,b]=[b,a];[x,y]=[y,x];}
        const r=pairs.get(key([a,b]));
        r.P=r.P.filter(p=>r.B[p[r.A.indexOf(x)]]===y);
      }
    }else if(v>s&&m<shortMax&&!P.includes(v))rec([...P,v]);
  }
})([s]);

const base=Array.from({length:4*N},(_,i)=>i);
function rt(i){while(base[i]!==i){base[i]=base[base[i]];i=base[i];}return i;}
let stale=true;
function join(x,y){x=rt(x);y=rt(y);if(x===y)return;base[x]=y;stale=true;}
function common(r){
  assert(r.P.some(p=>p.every((j,i)=>i===j)));
  for(let i=0;i<3;++i)if(r.P.every(p=>p[i]===r.P[0][i]))join(r.A[i],r.B[r.P[0][i]]);
}
for(const r of pairs.values())common(r);
const R=[...pairs.values()].filter(r=>r.P.length>1),unit=[];
let negative;
function exclusion(r,p){
  if(stale){
    negative=new Map();
    for(const [z,[x,y]] of D.entries()){
      const a=rt(x),b=rt(y);
      assert.notEqual(a,b);negative.set(key([a,b]),z);
    }
    stale=false;
  }
  const L=new Map(),seen=new Set();
  function find(x){while(L.has(x))x=L.get(x);return x;}
  for(let i=0;i<3;++i){
    const a=rt(r.A[i]),b=rt(r.B[p[i]]);seen.add(a);seen.add(b);
    if(find(a)!==find(b))L.set(find(a),find(b));
  }
  const S=[...seen];
  for(let i=0;i<S.length;++i)for(let j=i+1;j<S.length;++j){
    const a=S[i],b=S[j];
    if(find(a)===find(b)){
      const z=negative.get(key([a,b]));if(z!==undefined)return z;
    }
  }
  return null;
}
let changed;
do{
  changed=false;
  for(const [q,r] of R.entries())for(const p of r.P.slice()){
    if(unit.length>=unitLimit)continue;
    const z=exclusion(r,p);if(z===null)continue;
    r.P.splice(r.P.indexOf(p),1);unit.push({q,p,z});common(r);changed=true;
  }
}while(changed);
const c=R.filter(r=>r.P.length>1);
const Q=[...new Set(D.map(([a,b])=>key([rt(a),rt(b)])))].map(s=>s.split(',').map(Number));
fs.writeFileSync(out,JSON.stringify({graph:{G,E,shortMax},unit,branch:{base,cert:[{Q,c}]}}));
console.log(JSON.stringify({facets:N,cycles,unit:unit.length,residual:c.length}));
