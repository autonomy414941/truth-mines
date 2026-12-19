import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import {spawnSync} from 'node:child_process';
import {addShortPathParity} from './short-path-parity.mjs';
const d=fs.mkdtempSync(path.join(os.tmpdir(),'short-path-parity-'));
for(const [n,odd,expect] of [[6,true,20],[6,false,10],[7,true,10]]){
 let vars=0;
 const fresh=()=>++vars,clauses=[],lambda=new Map(),edgeMap=[];
 for(let u=0;u<n;u++){
  const v=(u+1)%n,k=[u,v].sort((a,b)=>a-b).join(',');
  const e=fresh(),l=fresh();
  edgeMap.push([k,e]);lambda.set(k,l);
  clauses.push([e],[odd&&u===0?l:-l]);
 }
 addShortPathParity({edgeMap,lambda,n,clauses,fresh});
 const f=path.join(d,n+'-'+odd+'.cnf'),p=f+'.drat';
 fs.writeFileSync(f,'p cnf '+vars+' '+clauses.length+'\n'+clauses.map(c=>c.join(' ')+' 0').join('\n')+'\n');
 const x=spawnSync('cadical',['-q','--modelalllits=true',f,...(expect===20?[p]:[])],{encoding:'utf8',timeout:5000});
 assert.equal(x.status,expect);
 if(expect===20){const q=spawnSync('drat-trim',[f,p,'-q'],{encoding:'utf8',timeout:5000});assert.equal(q.status,0);assert.match(q.stdout,/VERIFIED/);}
 else{
  const M=new Set(x.stdout.split('\n').filter(s=>s.startsWith('v ')).flatMap(s=>s.slice(2).trim().split(/\s+/).map(Number).filter(Boolean)));
  assert(clauses.every(c=>c.some(l=>M.has(l))));
 }
 console.log('cycle',n,'odd parity',odd,expect===20?'checked UNSAT':'checked SAT');
}
