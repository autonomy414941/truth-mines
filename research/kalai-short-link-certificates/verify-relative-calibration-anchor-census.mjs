import fs from 'node:fs';import os from 'node:os';import path from 'node:path';import {spawnSync} from 'node:child_process';import {addBoundaryGeometry} from './verify-relative-orbit-guard.mjs';
import assert from 'node:assert/strict';
import {testedScaffold,nodeCollective} from './verify-relative-anchored-cocycle.mjs';
const S=testedScaffold(4,3),Q=nodeCollective(S,{limit:0,rad:40,match:true}),M=new Map(Q.edgeMap),N=S.T.length,A=S.A.filter((_,i)=>i%4===0).map(v=>v/4),K=(u,v)=>u<v?u+','+v:v+','+u,rot=k=>K(...k.split(',').map(i=>A[+i]));
const L=S.T.map(()=>[]),P=S.T.map(()=>0),orig=new Set(),support=['17,25','1,27','9,27','10,27','11,28','12,28','20,28','26,28','22,31','10,32','31,32'].flatMap(k=>[k,rot(k),rot(rot(k))]);
for(const x of S.F.values()){if(x.length===1)P[x[0][0]]++;else{const [[u],[v]]=x;L[u].push(v);L[v].push(u);orig.add(K(u,v));}}
const paths=[];let total=0,fits=0,ranked=0,attach=0,zero=0,missing=0,over=0;
function ok(C){
 total++;let E=C.map((u,i)=>K(u,C[(i+1)%C.length]));const F=new Set([...E.flatMap(k=>[k,rot(k),rot(rot(k))]),...support]);
 if([...F].some(k=>!M.has(k))){missing++;return;}
 const X=Array.from({length:N},()=>[]),Z=new Map();for(const k of F){const [u,v]=k.split(',').map(Number);X[u].push(v);X[v].push(u);Z.set(k,1n<<BigInt(Z.size));}
 if(X.some((l,i)=>l.length+P[i]>4)){over++;return;}fits++;
 if(C.length===7&&X.some((l,i)=>!C.includes(i)&&l.filter(t=>C.includes(t)).length>1)){attach++;return;}
 const B=[];function red(x,add=false){while(x){const i=x.toString(2).length-1;if(!B[i]){if(add)B[i]=x;return x;}x^=B[i];}return 0n;}
 for(let s=0;s<N;s++)(function go(U,m){const u=U.at(-1);if(U.length>=3&&X[u].includes(s)){red(m^Z.get(K(u,s)),true);return;}if(U.length===6)return;for(const v of X[u])if(v>s&&!U.includes(v))go([...U,v],m^Z.get(K(u,v)));})([s],0n);
 if(!red(E.reduce((m,k)=>m^Z.get(k),0n))){zero++;return;}
 ranked++;const add=[...F].filter(k=>!orig.has(k)).length,port=C.filter(t=>P[t]).length;paths.push({C,add,port});
}
for(let r=0;r<N;r++)(function go(C){const u=C.at(-1);if(C.length>=3&&L[u].includes(r)){if(C.length>=7&&C[1]<u)ok(C);return;}if(C.length===8)return;for(const v of L[u])if(v>r&&!C.includes(v)&&!C.slice(1,-1).some(w=>L[w].includes(v)))go([...C,v]);})([r]);
assert.deepEqual({total,fits,ranked,attach,zero,missing,over},{total:44,fits:6,ranked:2,attach:2,zero:2,missing:0,over:38});
const expected=[{"anchor":[1,3,7,14,37,26,25,16],"support":["1,27","10,27","11,28","12,28","20,28","26,28","22,31","10,32","31,32"],"result":20},{"anchor":[0,3,7,14,13,10,11,12],"support":["10,27","11,28","12,28","20,28","26,28","10,32"],"result":20}];
assert.deepEqual(paths.map(c=>c.C).sort(),expected.map(c=>c.anchor).sort());
console.log('44 calibration anchors: 38 over degree, 2 forbidden 7-cycle contacts, 2 short-null, 2 geometry cases');

addBoundaryGeometry(Q,N);
const d=fs.mkdtempSync(path.join(os.tmpdir(),'kalai-calibration-anchor-census-'));
for(const {anchor,support:extra} of expected){
 const F=anchor.map((u,i)=>K(u,anchor[(i+1)%anchor.length]));
 assert(extra.every(k=>support.includes(k)));
 const units=F.concat(extra).map(k=>[M.get(k)]);assert(units.every(([v])=>Number.isInteger(v)&&v>0));
 const U=Q.cs.concat(units),f=path.join(d,'a'+anchor[0]+'.cnf'),p=f+'.drat';
 fs.writeFileSync(f,'p cnf '+Q.vars+' '+U.length+'\n'+U.map(c=>c.join(' ')+' 0').join('\n')+'\n');
 const q=spawnSync('cadical',['-q',f,p],{encoding:'utf8',timeout:35000});
 assert.equal(q.status,20,String(q.error??q.stderr));
 const c=spawnSync('drat-trim',[f,p,'-q'],{encoding:'utf8',timeout:20000});assert.equal(c.status,0);assert.match(c.stdout,/VERIFIED/);
 console.log('anchor',anchor[0],'+',extra.length,'extra orbit representatives: DRAT verified');
}
