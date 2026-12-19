import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {spawnSync} from 'node:child_process';
import {testedScaffold,nodeCollective} from './verify-relative-anchored-cocycle.mjs';
import {addBoundaryGeometry} from './verify-relative-orbit-guard.mjs';
const supports=[["10,13","10,18","10,27","10,32","11,28","12,22","12,28","17,18","17,22","17,25","17,35","18,21","18,34","20,28","21,34","22,31"],["10,11","10,13","10,27","10,32","11,12","11,28","12,24","12,28","17,18","17,25","17,34","17,35","18,21","18,37","20,28","21,22","22,31","31,32"]];
const S=testedScaffold(4,40),n=S.T.length;
const L=S.T.map(()=>[]);
for(const W of S.F.values())if(W.length===2){const [[u],[v]]=W;L[u].push(v);L[v].push(u);}
const reachable=new Set([0]);for(const u of reachable)for(const v of L[u])reachable.add(v);
assert.equal(reachable.size,n); // Any baseline distance is at most n-1.
const Q=nodeCollective(S,{limit:0,rad:n,match:true}), M=new Map(Q.edgeMap);
assert.equal(Q.ports.length,14);
addBoundaryGeometry(Q,n);
const d=fs.mkdtempSync(path.join(os.tmpdir(),'kalai-full-edge-supports-'));
for(const support of supports){
 assert.equal(new Set(support).size,support.length);
 const units=support.map(k=>[M.get(k)]);assert(units.every(([v])=>Number.isInteger(v)&&v>0));
 const C=Q.cs.concat(units),f=path.join(d,'g'+support.length+'.cnf'),p=f+'.drat';
 fs.writeFileSync(f,'p cnf '+Q.vars+' '+C.length+'\n'+C.map(q=>q.join(' ')+' 0').join('\n')+'\n');
 const z=spawnSync('cadical',['-q',f,p],{encoding:'utf8',timeout:30000});
 assert.equal(z.status,20,String(z.error??z.stderr));
 const c=spawnSync('drat-trim',[f,p,'-q'],{encoding:'utf8',timeout:20000});
 assert.equal(c.status,0);assert.match(c.stdout,/VERIFIED/);
 console.log(support.length,'positive orbit representatives: DRAT-verified contradiction in the full admissible edge pool');
}
