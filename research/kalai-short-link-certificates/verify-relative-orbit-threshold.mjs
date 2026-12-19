import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { nodeCollective, pgraph, testedScaffold } from './verify-relative-anchored-cocycle.mjs';
import { addBoundaryGeometry } from './verify-relative-orbit-guard.mjs';
import { solve } from './verify-relative-short-homology.mjs';

const S = testedScaffold(4, 2);
const required = ['17,25','1,27','9,27','10,27','11,28','12,28','20,28','26,28','22,31','10,32','31,32'];
const old = [...S.F.values()].filter(q => q.length === 2).map(q => q.map(([u]) => u).sort((a,b) => a-b).join(','));
const work = fs.mkdtempSync(path.join(os.tmpdir(), 'kalai-orbit-threshold-'));
for (const [limit, geometry, expect] of [[28,false,20],[29,false,10],[38,true,20],[39,true,10]]) {
  const Q = nodeCollective(S, { limit, rad: 2, match: true }), active = new Map(Q.edgeMap);
  if (geometry) addBoundaryGeometry(Q, S.T.length);
  for (const k of required) {
    const v = active.get(k);
    assert(Number.isInteger(v));
    Q.cs.push([v]);
  }
  for (const cl of Q.cs) assert(cl.every(v => Number.isInteger(v) && v && Math.abs(v) <= Q.vars));
  const cnf = path.join(work, 'cap-'+limit+'.cnf'), drat = cnf+'.drat';
  fs.writeFileSync(cnf, 'p cnf '+Q.vars+' '+Q.cs.length+'\n'+Q.cs.map(cl => cl.join(' ')+' 0').join('\n')+'\n');
  const res = spawnSync('cadical', ['-q', '--modelalllits=true', cnf, ...(expect === 20 ? [drat] : [])], {encoding:'utf8', timeout:60000});
  assert.equal(res.status, expect, String(res.error ?? res.stderr));
  if (expect === 20) {
    const checked = spawnSync('drat-trim', [cnf, drat, '-q'], {encoding:'utf8', timeout:30000});
    assert.equal(checked.status, 0);
    assert.match(checked.stdout, /VERIFIED/);
    console.log(limit, 'DRAT verified');
  } else {
    const model = new Set(res.stdout.split('\n').filter(x => x.startsWith('v ')).flatMap(x => x.slice(2).trim().split(/\s+/).map(Number).filter(Boolean)));
    assert([...model].every(x => !model.has(-x)));
    assert(Q.cs.every(cl => cl.some(v => model.has(v))));
    assert.equal(old.filter(k => !model.has(active.get(k))).length, limit);
    const F = new Map([...S.F].filter(([,q]) => q.length === 1));
    for (const [k,v] of active) if (model.has(v)) F.set('e'+k, k.split(',').map(u => [+u]));
    const result = solve(pgraph(F, S.T.length), {pathCap:45000,cspCap:45000});
    console.log(limit, 'all clauses checked', result.verdict);
  }
}
