import assert from 'node:assert/strict';
import fs from 'node:fs';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {guardLearn} from './verify-relative-local-core-guards.mjs';
const f=fileURLToPath(new URL('./verify-relative-short-core-atlas.py',import.meta.url));
const data=JSON.parse(execFileSync('python3',[f,'--max-length','9'],{encoding:'utf8',maxBuffer:16_000_000}));
const shapelist={8:data.shapes8,9:data.shapes9};
const shapes=Object.fromEntries(Object.entries(shapelist).map(([n,L])=>[n,L.map(S=>Array.from({length:Number(n)},(_,i)=>S.reduce((m,v,j)=>m|((v>>i&1)<<j),0)))]));
function bits(n){let a=[];for(;n;n&=n-1)a.push(n&-n);return a}
function pairTest(G,C,D,marks=null){
 const common=C.filter(v=>D.includes(v)),N=G.L,all=[...new Set([...C,...D])], inside=new Set(all),F=T=>bits(T).map(b=>T^b);
 function group(T,P){
  let H=0;for(const q of T)H|=q;const M=new Map();
  for(const b of bits(H)){const k=P.reduce((m,v,i)=>m|((T[v]&b?1:0)<<i),0);const L=M.get(k)??[];L.push(b);M.set(k,L);}
  return M;
 }
 const tag=X=>[...X].filter(([k])=>k).map(([k,L])=>[k,L.length]).sort((a,b)=>a[0]-b[0]).join(';');
 function possible(T,P){
  if(!marks)return true;
  const MM=new Map(marks), L=P.flatMap((u,i)=>MM.has(u)?[[i,MM.get(u)]]:[]);
  const sig=bits(T.reduce((x,y)=>x|y,0)).map(w=>L.reduce((m,[i],j)=>m|((T[i]&w?1:0)<<j),0));
  for(let v=0;v<7;v++){
   const z=L.reduce((m,[,q],i)=>m|(q.includes(v)?1<<i:0),0);
   if(z){const k=sig.indexOf(z);if(k<0)return false;sig.splice(k,1);}
  }
  return true;
 }
 const A=shapes[C.length].filter(T=>possible(T,C)).map(T=>({T,M:group(T,common.map(u=>C.indexOf(u)))}));
 const B=shapes[D.length].filter(T=>possible(T,D)).map(T=>({T,M:group(T,common.map(u=>D.indexOf(u)))}));
 let compat=0,tested=0,coh=0,outer=0,named=0,example=null;
 for(const X of A)for(const Y of B)if(tag(X.M)===tag(Y.M)){
  compat++;
  const vars=[...Y.M].flatMap(([k,L])=>L.map(b=>[b,k]));
  function go(i,M,U){
   if(i<vars.length){
    const [b,k]=vars[i];
    for(const x of X.M.get(k)??[])if(!(U&x))go(i+1,new Map(M).set(b,x),U|x);
    if(!k)go(i+1,new Map(M).set(b,1<<(C.length+1+i)),U);
    return;
   }
   tested++;
   const R=new Map(C.map((u,j)=>[u,X.T[j]]));
   for(const [j,u]of D.entries()){const T=bits(Y.T[j]).reduce((m,b)=>m|M.get(b),0);if(R.has(u)&&R.get(u)!==T)return;R.set(u,T);}
   for(const u of all)for(const v of all)if(u<v){const w=bits(R.get(u)&R.get(v)).length;if(N[u].includes(v)?w!==3:w>=3)return;}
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
   const H=[];
   for(let u=0;u<N.length;u++)if(!inside.has(u)){
    const W=N[u].filter(v=>inside.has(v));if(W.length<2)continue;
    const Q=new Set();
    for(const x of F(R.get(W[0])))for(const y of F(R.get(W[1])))if(FF.get(x)===1&&FF.get(y)===1&&bits(x|y).length===4){
      const J=x|y;
      if(all.some(v=>R.get(v)===J||(bits(R.get(v)&J).length===3)!==N[u].includes(v))||F(J).some(f=>FF.get(f)===2))continue;
      Q.add(J);
    }
    if(!Q.size)return;
    H.push([u,[...Q]]);
   }
   H.sort((a,b)=>a[1].length-b[1].length);
   function ext(i,M,B,Q){
    if(i===H.length){outer++;
      const J=new Map([...R,...Q]);
      if(!marks||labelPort(J, B, a, b)){named++;example??=[...J];}
      return;
    }
    const [u,V]=H[i];
    for(const h of V){
     if(Q.some(([v,w])=>h===w||(bits(h&w).length===3)!==N[u].includes(v)))continue;
     const Fh=F(h);if(Fh.some(f=>M.get(f)===2))continue;
     const R=B.slice();for(const f of Fh)ins(R,row(f));
     if(!ins(R,a,false)||!ins(R,b,false))continue;
     const J=new Map(M);for(const f of Fh)J.set(f,1+(J.get(f)??0));
     ext(i+1,J,R,[...Q,[u,h]]);
    }
   }
   function labelPort(J,B,a,b){
    const ff=[...marks].filter(([i])=>J.has(i)), present=new Set(marks.flatMap(([,q])=>q.join(',')));
    function go(rem,M0,N0,neg){
     if(!rem.length){
      for(const [u,t]of J){
       const assigned=bits(t).flatMap(v=>N0.has(v)?[N0.get(v)]:[]).sort((a,b)=>a-b);
       if(assigned.length>3)return false;
       if(assigned.length===3){
        const key=assigned.join(',');
        if(marks.some(([v,q])=>q.join(',')===key&&v!==u))return false;
       }
      }
      return true;
     }
     const score=([u,q])=>q.reduce((s,x)=>s+Number(M0.has(x)),0)+bits(J.get(u)).reduce((s,x)=>s+Number(neg.has(x)),0);
     rem=rem.slice().sort((a,b)=>score(b)-score(a));
     const [[u,P],...R]=rem,S=bits(J.get(u));
     function tag(i,M,N,used){
      if(i===P.length){
       const [inside]=S.filter(x=>!used.has(x));
       if(N.has(inside))return false;return go(R,M,N,new Set([...neg,inside]));
      }
      const label=P[i], Q=M.has(label)?[M.get(label)]:S;
      for(const x of Q){
       if(!S.includes(x)||used.has(x)||neg.has(x)||(N.has(x)&&N.get(x)!==label))continue;
       if(tag(i+1,new Map(M).set(label,x),new Map(N).set(x,label),new Set([...used,x])))return true;
      }
      return false;
     }
     return tag(0,M0,N0,new Set());
    }
    return go(ff,new Map(),new Map(),new Set());
   }
   ext(0,FF,Z,[]);
  }
  go(0,new Map(),0);
 }
 return {compat,tested,coh,outer,named,example};
}
const fixtures=[{"C":[0,12,10,27,28,20,35,36],"D":[0,11,23,29,30,20,35,36],"gate":["0,11","0,12","0,36","10,12","10,27","27,28","20,28","20,30","20,35","35,36","11,23","23,29","29,30","11,12"]},{"C":[1,16,23,29,30,20,28,27],"D":[0,11,23,29,30,20,35,36],"gate":["1,16","1,27","16,23","23,29","29,30","20,28","20,30","20,35","27,28","0,11","0,36","11,23","35,36","1,15","0,12","11,12","15,16"]},{"C":[1,16,23,29,30,20,28,27],"D":[0,12,10,27,28,20,35,36],"gate":["1,16","1,27","16,23","23,29","29,30","20,28","20,30","20,35","27,28","0,12","0,36","10,12","10,27","35,36","0,11","3,12","3,16","11,12","11,23"]}];
function graph(gate){const L=Array.from({length:40},()=>[]);for(const k of gate){const [u,v]=k.split(',').map(Number);L[u].push(v);L[v].push(u);}return {L};}
for(const [i,{C,D,gate}] of fixtures.entries()){
 const q=pairTest(graph(gate),C,D);
 assert.equal(q.outer,0);
 assert.equal(gate.length,[14,17,19][i]);
 console.log({guardSize:gate.length,compatibleCorePairs:q.coh,compatibleExterior:q.outer});
}
const {G,C,D,gate}=JSON.parse(fs.readFileSync(new URL('./calibrated-40-marked-pair.json',import.meta.url),'utf8'));
const M=G.B.flatMap((q,i)=>q.map(f=>[i,f.split(',').map(Number)]));
const H=pairTest(graph(gate),C,D,M);
assert.equal(gate.length,17);assert.equal(H.named,0);assert(H.outer>0);
const E=G.L.flatMap((_,i)=>Array.from({length:i},(_,j)=>j+','+i));
const A=guardLearn(G,E,data.tables,{anchors:[C,D]});
assert.equal(A.rank,1);assert.equal(A.classes.length,2);
assert(A.classes[0]!=='0'&&A.classes[0]===A.classes[1]);
console.log({markedGuardSize:gate.length,compatibleExterior:H.outer,compatibleMarked:H.named,quotientRank:A.rank});
