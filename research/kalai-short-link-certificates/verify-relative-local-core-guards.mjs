function guardLearn(P, optional, atlas, settings={}) {
 const n=P.L.length,E=new Map(),key=(a,b)=>[a,b].sort((a,b)=>a-b).join(',');
 const opts=new Set(optional);
 for(let u=0;u<n;u++)for(const v of P.L[u])if(u<v)E.set(key(u,v),E.size);
 const bit=(a,b)=>1n<<BigInt(E.get(key(a,b))), basis=[];
 function put(x){while(x){const i=x.toString(2).length-1;if(basis[i])x^=basis[i];else{basis[i]=x;return true;}}return false;}
 const cs=Array.from({length:10},()=>[]);
 for(let r=0;r<n;r++)(function go(D,w,Ks){
  const u=D.at(-1);
  if(D.length>=3&&P.L[u].includes(r)){
   if(D[1]<u)cs[D.length].push({path:D,mask:w^bit(u,r),edges:[...Ks,key(u,r)]});
   return;
  }
  if(D.length===9)return;
  for(const v of P.L[u])if(v>r&&!D.includes(v)&&!D.slice(1,-1).some(x=>P.L[x].includes(v)))go([...D,v],w^bit(u,v),[...Ks,key(u,v)]);
 })([r],0n,[]);
 const clauses=[];
 for(let l=3;l<=6;l++)for(const q of cs[l])if(put(q.mask)&&settings.allLoops)clauses.push({length:l,edge:q.edges,require:[],avoid:[]});
 for(let l=7;l<=9;l++)for(const q of cs[l]){
  const D=q.path,A=atlas.find(x=>x.length===l).maximal, extra=[], avoid=[];
  // Inducedness is automatic for candidate graph characterization only
  // if every possible but absent chord remains absent.
  for(let i=0;i<l;i++)for(let j=i+1;j<l;j++)if(j!==i+1&&!(i===0&&j===l-1)){
   const d=Math.min(j-i,l-(j-i));
   if(l<=8 || l-d+1<=6)continue; // Such a chord is already incompatible with a nonzero loop.
   const k=key(D[i],D[j]);if(opts.has(k))avoid.push(k);
  }
  for(let u=0;u<n;u++)if(!D.includes(u)){
   let p=0,m=0,f=0;
   for(let i=0;i<l;i++){
    const k=key(u,D[i]); if(E.has(k))p|=1<<i;else if(opts.has(k))m|=1<<i;else f|=1<<i;
   }
   if(p&&(p&(p-1)))extra.push({u,p,m,f});
  }
  function passes(){
   return A.some(R=>extra.every(({p,m,f})=>!(p&(p-1))||R.some(x=>(x&p)===p&&!(x&(m|f)))));
  }
  if(passes()||!put(q.mask))continue;
  for(const X of extra){
   for(let i=0;i<l;i++)if(X.m>>i&1){X.m^=1<<i;if(passes())X.m^=1<<i;}
   for(let i=0;i<l;i++)if(X.p>>i&1){X.p^=1<<i;if(passes())X.p^=1<<i;}
  }
  const require=[];
  for(const {u,p,m} of extra)if(p&(p-1))for(let i=0;i<l;i++){
   if(p>>i&1)require.push(key(u,D[i]));
   if(m>>i&1)avoid.push(key(u,D[i]));
  }
  clauses.push({length:l,edge:q.edges,require,avoid});
 }

   // Evaluate the cycle vectors in the computed graph quotient; these
   // are coordinates, not evaluations of any chosen ambient cocycle.
   function rem(x){let out=0n;while(x){const i=x.toString(2).length-1;if(basis[i])x^=basis[i];else{const q=1n<<BigInt(i);out^=q;x^=q;}}return out;}
   const classes=(settings.anchors??[]).map(C=>rem(C.reduce((s,u,i)=>s^bit(u,C[(i+1)%C.length]),0n)).toString());
 return {rank:E.size-n+1-basis.filter(Boolean).length,clauses,classes};
}
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const P=JSON.parse(fs.readFileSync(new URL('./calibrated-40-port-survivor.json',import.meta.url),'utf8'));
 const {tables}=JSON.parse(execFileSync('python3',[fileURLToPath(new URL('./verify-relative-short-core-atlas.py',import.meta.url)),'--max-length','9'],{encoding:'utf8'}));
 const universe=P.L.flatMap((_,i)=>Array.from({length:i},(_,j)=>j+','+i)), G=guardLearn(P,universe,tables);
 assert.equal(G.rank,0);
 const sizes=G.clauses.map(({edge,require,avoid})=>edge.length+require.length+avoid.length);
 assert.deepEqual(sizes,[11,11,11,11,32,32]);
 console.log({rank:G.rank,sizes});
}
export {guardLearn};
