import fs from 'node:fs';
import assert from 'node:assert/strict';
let [source,out,seedArg]=process.argv.slice(2);
let seed=+(seedArg??17);
const random=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;};
const perm=a=>a.map(v=>[v,random()]).sort((a,b)=>a[1]-b[1]).map(([v])=>v);
const key=a=>[...a].sort((a,b)=>a-b).join(',');
const T=fs.readFileSync(source,'utf8').trim().split('\n').map(s=>s.trim().split(/\s+/).map(Number));
const F=new Map(), G=T.map(()=>[]);
for(const [i,t]of T.entries())for(let j=0;j<4;j++){
  const f=key(t.filter((_,k)=>j!==k));(F.get(f)??F.set(f,[]).get(f)).push(i);
}
for(const a of F.values()){assert.equal(a.length,2);const [i,j]=a;G[i].push(j);G[j].push(i);}
const M=T.map(()=>-1);
function bind(u,v){M[u]=v;M[v]=u;}
const forced=process.env.PLUG_MATCH_FACES;
if(!forced)for(const u of perm(T.map((_,i)=>i)))if(M[u]<0){
  const v=perm(G[u]).find(y=>M[y]<0);
  if(v!==undefined)bind(u,v);
}
function augment(u,depth,seen){
  if(!depth)return false;
  for(const v of perm(G[u]))if(!seen.has(v)){
    if(M[v]<0){bind(v,u);return true;}
    const a=M[v];
    if(seen.has(a))continue;
    seen.add(v);seen.add(a);
    if(augment(a,depth-1,seen)){bind(v,u);return true;}
    seen.delete(v);seen.delete(a);
  }
  return false;
}
// Standard alternating BFS with odd-blossom contraction as a complete fallback.
function blossom(root){
  const n=T.length, base=Array.from({length:n},(_,i)=>i);
  const parent=Array(n).fill(-1), used=Array(n).fill(false);
  const lca=(a,b)=>{
    const seen=new Set();
    for(;;){
      a=base[a];seen.add(a);if(M[a]<0)break;a=parent[M[a]];
    }
    for(;;){b=base[b];if(seen.has(b))return b;b=parent[M[b]];}
  };
  const q=[root];used[root]=true;
  for(const v of q)for(const u of G[v])if(base[v]!==base[u]&&M[v]!==u){
    if(u===root||(M[u]>=0&&parent[M[u]]>=0)){
      const b=lca(u,v), blossom=Array(n).fill(false);
      const mark=(a,child)=>{
        while(base[a]!==b){
          blossom[base[a]]=true;blossom[base[M[a]]]=true;
          parent[a]=child;child=M[a];a=parent[M[a]];
        }
      };
      mark(v,u);mark(u,v);
      for(let a=0;a<n;a++)if(blossom[base[a]]){
        base[a]=b;
        if(!used[a]){used[a]=true;q.push(a);}
      }
    }else if(parent[u]<0){
      parent[u]=v;
      if(M[u]<0){
        let a=u;
        while(a>=0){
          const p=parent[a], next=p<0?-1:M[p];
          if(p>=0)bind(a,p);a=next;
        }
        return true;
      }
      used[M[u]]=true;q.push(M[u]);
    }
  }
  return false;
}
if(!forced)for(let i=0;i<T.length;i++)if(M[i]<0){
  let ok=false;
  for(const depth of [2,4,8])if(augment(i,depth,new Set([i]))){ok=true;break;}
  assert(ok||blossom(i),'no augmenting path for an unmatched tetrahedron');
}
if(forced)for(const f of forced.split(';')){
  const [i,j]=F.get(f);assert(M[i]===-1&&M[j]===-1);bind(i,j);
}
assert(M.every((v,i)=>(forced&&v===-1)||(v>=0&&v!==i&&M[v]===i&&G[i].includes(v))));
let next=1+Math.max(...T.flat());
const output=T.filter((_,i)=>M[i]===-1);
for(const [i,j]of M.entries())if(i<j){
  const base=T[i].filter(v=>T[j].includes(v));
  assert.equal(base.length,3);
  const u=T[i].find(v=>!base.includes(v)),v=T[j].find(x=>!base.includes(x));
  const map=[u,v,...base.flatMap(x=>[x,next++])];
  for(let k=2;k<16;k++)output.push(Array.from({length:4},(_,a)=>map[2*a+((k>>a)&1)]));
}
assert.equal(new Set(output.map(key)).size,output.length);
fs.writeFileSync(out,output.map(t=>t.join(' ')).join('\n')+'\n');
console.log(JSON.stringify({sourceFacets:T.length,outputFacets:output.length,matches:M.filter(v=>v>=0).length/2}));
