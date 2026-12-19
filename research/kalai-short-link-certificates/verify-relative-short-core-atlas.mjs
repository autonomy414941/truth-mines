import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import { T,props } from './verify-solid-torus-rotation-calibration.mjs';
import {graph,moves,init,synth} from './verify-relative-cone-sat.mjs';
const data=JSON.parse(execFileSync('python3',[fileURLToPath(new URL('./verify-relative-short-core-atlas.py',import.meta.url))],{encoding:'utf8',timeout:80000,maxBuffer:16_000_000}));
const {tables}=data;
assert.deepEqual(tables.map(x=>x.essential_patterns),[0,0,0,0,1,8,79,590]);
assert.deepEqual(tables.slice(4).map(x=>x.maximal.length),[1,41,190,1878]);
assert.deepEqual([data.shapes8.length,data.shapes9.length],[65,1012]);
function short(P, anchors=[]){
const n=P.L.length,E=new Map(),key=(a,b)=>[a,b].sort((a,b)=>a-b).join(',');
for(let u=0;u<n;u++)for(const v of P.L[u])if(u<v)E.set(key(u,v),E.size);
const bit=(a,b)=>1n<<BigInt(E.get(key(a,b))), basis=[];
function red(x,put=false){let rem=0n;while(x){const i=x.toString(2).length-1;if(basis[i])x^=basis[i];else if(put){basis[i]=x;return true;}else{const b=1n<<BigInt(i);rem^=b;x^=b;}}return put?false:rem;}
const cs=Array.from({length:11},()=>[]);
for(let r=0;r<n;r++)(function go(D,E){
 const u=D.at(-1);
 if(D.length>=3&&P.L[u].includes(r)){
  if(D[1]<u)cs[D.length].push({path:D,mask:E^bit(u,r)});
  return;
 }
 if(D.length===10)return;
 for(const v of P.L[u])if(v>r&&!D.includes(v)&&!D.slice(1,-1).some(w=>P.L[w].includes(v)))go([...D,v],E^bit(u,v));
})([r],0n);
const q=()=>E.size-n+1-basis.filter(Boolean).length;
for(let l=3;l<=6;l++)for(const Q of cs[l])red(Q.mask,true);
const initial=q();
const es7=cs[7].filter(({path:D,mask})=>{
 const possible=P.L.every((V,u)=>D.includes(u)||V.filter(v=>D.includes(v)).length<2);
 if(!possible)red(mask,true);return possible;
});
const after7=q();
const A=tables;
const permitted=(length,D)=>{
 const masks=P.L.flatMap((V,u)=>{if(D.includes(u))return [];const M=D.reduce((a,v,i)=>a|(V.includes(v)?1<<i:0),0);return M&&(M&(M-1))?[M]:[];});
 return A.find(x=>x.length===length).maximal.some(T=>masks.every(m=>T.includes(m)));
};
for(const {path:D,mask}of cs[8])if(!permitted(8,D))red(mask,true);
const after8=q();
for(const {path:D,mask}of cs[9])if(!permitted(9,D))red(mask,true);
const after9=q();
for(const {path:D,mask}of cs[10])if(!permitted(10,D))red(mask,true);
const after10=q();
function clash(C,D){
 const S=C.path.filter(u=>D.path.includes(u));if(S.length<2)return false;
 const contained=A=>A.path.some((_,i)=>S.every(u=>[0,1,2].some(k=>A.path[(i+k)%7]===u)));
 return !contained(C)||!contained(D);
}
let pairs=0, triples=0, changed=true, pairRels=0,tripRels=0;
while(changed){
 changed=false;
 const all=es7.filter(Q=>red(Q.mask)).map(Q=>({...Q,r: red(Q.mask)}));
 for(let i=0;i<all.length;i++)for(let j=0;j<i;j++){
  const A=all[i],B=all[j];
  if(!clash(A,B))continue;
  pairs++;
  if(A.r===B.r){if(red(A.mask,true)){changed=true;pairRels++;}}
  for(let k=0;k<j;k++){
   const C=all[k];if((A.r^B.r^C.r)!==0n||!clash(A,C)||!clash(B,C))continue;
   triples++;for(const X of [A,B,C])if(red(X.mask,true)){changed=true;tripRels++;}
  }
 }
}
const rr=anchors.map(C=>C.reduce((b,u,i)=>b^bit(u,C[(i+1)%C.length]),0n)).map(v=>red(v)); return {anchorNonzero:rr.every(Boolean),anchorSum:rr.reduce((a,b)=>a^b,0n)===0n,anchorRank:new Set(rr).size,cycles:cs.map(a=>a.length),initial,after7,after8,after9,after10,end:q(),es7:es7.length,live:es7.filter(c=>red(c.mask)).length,pairs,triples,pairRels,tripRels};
}
const shapes=data.shapes8.map(S=>Array.from({length:8},(_,i)=>S.reduce((m,v,j)=>m|((v>>i&1)<<j),0)));
function bits(n){let a=[];for(;n;n&=n-1)a.push(n&-n);return a}
function pairTest(G,C,D,marks=null){
 const common=C.filter(v=>D.includes(v)),N=G.L,all=[...new Set([...C,...D])], inside=new Set(all),F=T=>bits(T).map(b=>T^b);
 function group(T,P){
  let H=0;for(const q of T)H|=q;const M=new Map();
  for(const b of bits(H)){const k=P.reduce((m,v,i)=>m|((T[v]&b?1:0)<<i),0);const L=M.get(k)??[];L.push(b);M.set(k,L);}
  return M;
 }
 const tag=X=>[...X].filter(([k])=>k).map(([k,L])=>[k,L.length]).sort((a,b)=>a[0]-b[0]).join(';');
 const A=shapes.map(T=>({T,M:group(T,common.map(u=>C.indexOf(u)))}));
 const B=shapes.map(T=>({T,M:group(T,common.map(u=>D.indexOf(u)))}));
 let compat=0,tested=0,coh=0,outer=0,named=0,example=null;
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
    const ff=[...marks].filter(([i])=>J.has(i));
    function go(rem,M0,N0,neg){
     if(!rem.length){
      for(const [u,t]of J){
       const assigned=bits(t).flatMap(v=>N0.has(v)?[N0.get(v)]:[]).sort((a,b)=>a-b);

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
function unroll(F,n){
 const L=Array.from({length:n},()=>[]),mark=[];
 for(const [key,Q]of F)if(Q.length===2){const [[a],[b]]=Q;L[a].push(b);L[b].push(a);}
 else{const [[u]]=Q;mark.push([u,key.split(',').map(Number)]);}
 return {L,mark};
}
function markedShapes(G,C){
 const M=new Map(G.mark), ports=C.flatMap((u,i)=>M.has(u)?[[i,M.get(u)]]:[]),K=ports.reduce((m,[i])=>m|1<<i,0);
 const need=Array.from({length:7},(_,v)=>ports.reduce((m,[i,q])=>q.includes(v)?m|1<<i:m,0)).filter(Boolean);
 return data.shapes9.filter(S=>{
  const A=S.map(v=>v&K);
  for(const k of need){const j=A.indexOf(k);if(j<0)return false;A.splice(j,1);}
  return true;
 }).length;
}
const seed=moves(init,1).flatMap(s=>moves(s,2)).flatMap(s=>moves(s,2))[0], graphs=synth(seed);
const residual={}, stage={after7:0,after8:0,after9:0,after10:0};
for(const [i,G]of graphs.entries()){
 const H=unroll(G.Y,seed.T.length),R=short(H);
 for(const k of Object.keys(stage))if(R[k]===0)stage[k]++;
 if(R.end)residual[i]=H;
}
assert.equal(graphs.length,628);
assert.deepEqual(stage,{after7:577,after8:590,after9:620,after10:625});
assert.deepEqual(Object.keys(residual),['9','93','94']);
console.log({stage,residual:Object.keys(residual)});
const loops={9:[[0,1,26,17,18,5,21,20,2],[0,1,26,27,9,15,14,23,4],[0,2,20,11,12,7,24,23,4]],93:[[0,21,5,1,3,2,7,24],[0,21,5,1,3,4,9,27],[0,24,7,2,3,4,9,27]],94:[[0,21,20,2,3,1,26,27],[0,21,20,2,3,4,23,24],[0,24,23,4,3,1,26,27]]};
for(const [id,H]of Object.entries(residual)){
 const C=loops[id], r=short(H,C);
 assert.equal(r.end,2);
 assert(r.anchorNonzero&&r.anchorSum&&r.anchorRank===3);
 for(const cyc of C){
  for(let i=0;i<cyc.length;i++)for(let j=i+1;j<cyc.length;j++)
   assert.equal(H.L[cyc[i]].includes(cyc[j]),j===i+1||(i===0&&j===cyc.length-1));
 }
 if(id==='9'){
  const n=C.map(P=>markedShapes(H,P));assert.deepEqual(n,[0,0,0]);console.log(id,n);
 }else{
  const check=C.flatMap((a,i)=>C.slice(0,i).map(b=>pairTest(H,a,b,H.mark)));
  for(const x of check){
   assert.equal(x.compat,1201); assert.equal(x.tested,1601);assert.equal(x.coh,68);
   assert.equal(x.outer,id==='93'?68:0);assert.equal(x.named,0);
  }
  console.log(id,check.map(({compat,tested,coh,outer,named})=>({compat,tested,coh,outer,named})));
 }
}
const b0=Array.from({length:7},(_,i)=>[i,(i+1)%7,(i+2)%7,(i+3)%7]);
assert.equal(short(props(b0)).end,1);
assert.equal(short(props(T)).end,1);
const pc=[12,22,17,29,30,20,28,26], Z=unroll(graph(T).F,T.length);
const positive=pairTest(Z,pc,pc,Z.mark);
assert(positive.named>0);
console.log('positive marked shape matches',positive.named);

// Independent positive pair: a legal 2-to-3 move of the genuine 40-tet
// calibration across the face 4,8,10 preserves its marked solid torus.
const face=[4,8,10], Q=props(T), members=Q.F.get(face.join(','));
assert.equal(members.length,2);
const tips=members.flatMap(i=>T[i].filter(v=>!face.includes(v)));
assert(!Q.E.has(tips.slice().sort((a,b)=>a-b).join(',')));
const capT=T.filter((_,i)=>!members.includes(i)).concat(face.map((_,i)=>tips.concat(face.filter((_,j)=>i!==j))));
assert.equal(capT.length,41);
const D=unroll(graph(capT).F,capT.length);
const pair=[[11,23,22,20,28,19,26,39],[11,23,22,27,28,19,26,39]];
// Find a primal cochain realizing both nonzero loops directly in the
// entire genuine triangulation, independently of the local shape filter.
const eIndex=new Map(), rowB=[];
const bit=(a,b)=>{if(a===b)return 0n;const k=[a,b].sort((u,v)=>u-v).join(',');if(!eIndex.has(k))eIndex.set(k,eIndex.size);return 2n<<BigInt(eIndex.get(k));};
function aff(x){
 while(x>1n){const j=x.toString(2).length-1;if(rowB[j])x^=rowB[j];else{rowB[j]=x;return true;}}
 return x===0n;
}
for(const [f] of props(capT).F){const [a,b,c]=f.split(',').map(Number);assert(aff(bit(a,b)^bit(b,c)^bit(a,c)));}
for(const [u,x]of pair.entries()){
 const v=x.map((t,i)=>capT[t].filter(a=>capT[x[(i+1)%x.length]].includes(a)).sort((a,b)=>a-b)[0]);
 const ev=v.reduce((m,a,i)=>m^bit(a,v[(i+1)%v.length]),0n);
 assert(aff(ev|1n));
}
const moved=pairTest(D,pair[0],pair[1],D.mark);
assert(moved.named>0);
console.log('positive distinct essential pair matches',moved.named);
