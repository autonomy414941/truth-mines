import assert from 'node:assert/strict';
import fs from 'node:fs';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const f=fileURLToPath(new URL('./verify-relative-short-core-atlas.py',import.meta.url));
const data=JSON.parse(execFileSync('python3',[f,'--max-length','8'],{encoding:'utf8'}));
const shapes=data.shapes8.map(S=>Array.from({length:8},(_,i)=>S.reduce((m,v,j)=>m|((v>>i&1)<<j),0)));
function bits(n){let a=[];for(;n;n&=n-1)a.push(n&-n);return a}
function pairGuard(G,C,D,optional){
 const common=C.filter(v=>D.includes(v)),N=G.L,all=[...new Set([...C,...D])], inside=new Set(all),F=T=>bits(T).map(b=>T^b);
 function group(T,P){
  let H=0;for(const q of T)H|=q;const M=new Map();
  for(const b of bits(H)){const k=P.reduce((m,v,i)=>m|((T[v]&b?1:0)<<i),0);const L=M.get(k)??[];L.push(b);M.set(k,L);}
  return M;
 }
 const tag=X=>[...X].filter(([k])=>k).map(([k,L])=>[k,L.length]).sort((a,b)=>a[0]-b[0]).join(';');
 const A=shapes.map(T=>({T,M:group(T,common.map(u=>C.indexOf(u)))}));
 const B=shapes.map(T=>({T,M:group(T,common.map(u=>D.indexOf(u)))}));
 const allowed=new Set(optional), edgekey=(a,b)=>a<b?a+','+b:b+','+a; let compat=0,tested=0,coh=0,contradictions=[];
 for(const X of A)for(const Y of B)if(tag(X.M)===tag(Y.M)){
  compat++;
  const vars=[...Y.M].flatMap(([k,L])=>L.map(b=>[b,k]));
  function go(i,M,U){
   if(i<vars.length){
    const [b,k]=vars[i];
    for(const x of X.M.get(k)??[])if(!(U&x))go(i+1,new Map(M).set(b,x),U|x);
    if(!k)go(i+1,new Map(M).set(b,1<<(8+i)),U);
    return;
   }
   tested++;
   const R=new Map(C.map((u,j)=>[u,X.T[j]]));
   for(const [j,u]of D.entries()){const T=bits(Y.T[j]).reduce((m,b)=>m|M.get(b),0);if(R.has(u)&&R.get(u)!==T)return;R.set(u,T);}
   const mismatch=[];
   for(const u of all)for(const v of all)if(u<v){
     const w=bits(R.get(u)&R.get(v)).length,k=edgekey(u,v),present=N[u].includes(v);
     if(w>=4)return;
     if((w===3)!==present){
      if(!allowed.has(k)){if(present)throw Error('missing graph edge');return;}
      mismatch.push((present?'+':'-')+k);
     }
   }
   const E=new Map(),FF=new Map();
   const edge=(a,b)=>{if(a===b)return 0n;const k=a<b?a+','+b:b+','+a;if(!E.has(k))E.set(k,1n<<BigInt(E.size));return E.get(k);};
   const row=t=>{const [a,b,c]=bits(t);return edge(a,b)^edge(a,c)^edge(b,c);};
   function ins(B,x,add=true){while(x){const k=x.toString(2).length-1;if(B[k])x^=B[k];else{if(add)B[k]=x;return true;}}return false;}
   let Z=[];
   for(const s of R.values())for(const q of F(s)){FF.set(q,(FF.get(q)||0)+1);if(FF.get(q)>2)return;ins(Z,row(q));}
   function target(S){const q=S.map((u,i)=>R.get(u)&R.get(S[(i+1)%S.length])).map(x=>x&-x);return q.reduce((m,a,i)=>m^edge(a,q[(i+1)%q.length]),0n);}
   const a=target(C),b=target(D);
   if(!ins(Z,a,false)||!ins(Z,b,false))return;

   coh++;
   if(!mismatch.length)throw Error('the proposed local pair guard does not exclude one model');
   contradictions.push(mismatch);

  }
  go(0,new Map(),0);
 }

 const allFacts=new Set(contradictions.flat()), choice=[];
 let remaining=contradictions;
 while(remaining.length){
  const scores=new Map();
  for(const row of remaining)for(const f of row)scores.set(f,(scores.get(f)||0)+1);
  const [b]=[...scores].sort((a,b)=>b[1]-a[1]||a[0].localeCompare(b[0]))[0];
  choice.push(b);remaining=remaining.filter(R=>!R.includes(b));
 }
 for(let i=choice.length-1;i>=0;i--){
  const V=choice.filter((_,j)=>i!==j);if(contradictions.every(R=>R.some(x=>V.includes(x))))choice.splice(i,1);
 }
 const gate=new Set(choice);
 for(const P of [C,D])for(let u=0;u<P.length;u++)for(let v=u+1;v<P.length;v++){
  const k=edgekey(P[u],P[v]), consecutive=v===u+1||(u===0&&v===P.length-1);
  if(consecutive){if(!allowed.has(k)||!N[P[u]].includes(P[v]))throw Error('not a graph cycle');gate.add('+'+k);}
  else if(N[P[u]].includes(P[v]))throw Error('not induced calibration');
 }
 return {compat,tested,coh,contradictions:contradictions.length,initialChoices:allFacts.size,choice,gate:[...gate]};
}
const {G,cycles}=JSON.parse(fs.readFileSync(new URL('./calibrated-40-pair-guard.json',import.meta.url),'utf8'));
const E=G.L.flatMap((_,i)=>Array.from({length:i},(_,j)=>j+','+i));
const result=cycles.flatMap((a,i,C)=>C.slice(0,i).map(b=>pairGuard(G,a,b,E)));
for(const x of result){assert.equal(x.compat,4225);assert.equal(x.tested,59150);assert.equal(x.coh,4580);assert.equal(x.gate.length,16);}
assert.deepEqual(result.map(x=>x.choice),[['+11,38','+30,35'],['+15,21','+28,35'],['+13,34','+28,30']]);
console.log(result.map(({compat,tested,coh,choice,gate})=>({compat,tested,coh,choice,guardSize:gate.length})));
