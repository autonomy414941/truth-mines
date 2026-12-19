import {readFileSync,writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const [path, ...protectedArguments] = process.argv.slice(2);
const input = JSON.parse(readFileSync(path, 'utf8'));
const original = (Array.isArray(input) ? input : input.facets)
  .map(f => f.map(v => 'v'+v).sort());
const protectedEdges = new Set(protectedArguments.map(x => x.split(',').map(v => 'v'+v).sort().join('/')));
const cmb = (xs,k) => k===0 ? [[]] : xs.flatMap((x,i) => cmb(xs.slice(i+1),k-1).map(a=>[x,...a]));
const key = xs => [...xs].sort().join('/');
const id = (tag,xs) => tag+'('+key(xs)+')';
const counts = (tets,k) => {
  const map=new Map();
  for (const tet of tets) for (const s of cmb(tet,k)) {
    const x=key(s); map.set(x,(map.get(x)??0)+1);
  }
  return map;
};
const originalFaces = new Map(original.flatMap(t=>cmb(t,3).map(f=>[key(f),f])));
const originalEdges = new Map(original.flatMap(t=>cmb(t,2).map(e=>[key(e),e])));
const nd = counts(original,2);
assert([...counts(original,3).values()].every(x=>x===2));
assert(protectedEdges.size===protectedArguments.length);
assert([...protectedEdges].every(e=>originalEdges.has(e)));
const actual = [];
const expectedLong = new Set();
const expectedDegree = new Map();
const edgeKey = ([a,b])=>JSON.stringify([a,b].sort());
const ridgeKey = ([a,b,c])=>JSON.stringify([a,b,c].sort());
const assign = (a,b,d) => {
  const k=edgeKey([a,b]); assert(!expectedDegree.has(k) || expectedDegree.get(k)===d);
  expectedDegree.set(k,d);
};
for (const t of original) {
  const protectedInT=cmb(t,2).filter(e=>protectedEdges.has(key(e)));
  assert.equal(new Set(protectedInT.flat()).size, 2*protectedInT.length, 'Not a matching');
  const ct=id('t',t);
  for (const [u,v] of protectedInT) expectedLong.add(ridgeKey([u,v,ct]));
  for (const f of cmb(t,3)) {
    const cf=id('f',f);
    const m=cmb(f,2).filter(e=>protectedEdges.has(key(e))).length;
    assign(cf,ct,6-m);
    for (const e of cmb(f,2)) {
      const ce=id('e',e), [u,v]=e;
      if (protectedEdges.has(key(e))) {
        actual.push([u,v,cf,ct]); assign(u,v,2*nd.get(key(e)));
      } else {
        assign(ce,cf,4); assign(ce,ct,4);
        for (const w of e) {
          actual.push([w,ce,cf,ct]); assign(w,ce,2*nd.get(key(e)));
        }
      }
      for (const w of e) { assign(w,cf,4); assign(w,ct,6); }
    }
  }
}
const tally=(k,kf)=> {
  const map=new Map();
  for (const t of actual) for (const a of cmb(t,k)) {
    const x=kf(a); map.set(x,(map.get(x)??0)+1);
  }
  return map;
};
const actualEdges=tally(2,edgeKey), actualRidges=tally(3,ridgeKey);
assert.equal(new Set(actual.map(a=>JSON.stringify(a.sort()))).size,actual.length);
assert.deepEqual(actualEdges,expectedDegree);
assert([...actualRidges.values()].every(x=>x===2));
const actualLong=new Set([...actualRidges.keys()].filter(f=>cmb(JSON.parse(f),2).every(e=>actualEdges.get(edgeKey(e))>5)));
assert.deepEqual(actualLong,expectedLong);
// Independent combinatorial realization via successive stellar operations.
let stellar=original;
for(const [tag,simplices] of [['t',original],['f',originalFaces.values()],['e',[...originalEdges.values()].filter(e=>!protectedEdges.has(key(e)))]]) {
  for(const s of simplices) {
    const center=id(tag,s);
    stellar=stellar.flatMap(t=>s.every(v=>t.includes(v))
      ? s.map(v=>t.filter(w=>w!==v).concat(center)) : [t]);
  }
}
assert.deepEqual(new Set(stellar.map(a=>JSON.stringify(a.sort()))),new Set(actual.map(a=>JSON.stringify(a.sort()))));
console.log(JSON.stringify({inputFacets: original.length, protectedEdges:[...protectedEdges], outputFacets:actual.length, allLong:actualLong.size, ridges:actualRidges.size, degrees:actualEdges.size, independentStellarReplay:true}));

if (process.env.RELATIVE_FACETS_OUT) {
  const vertices=new Map();
  for(const v of new Set(actual.flat()))vertices.set(v,vertices.size);
  writeFileSync(process.env.RELATIVE_FACETS_OUT,actual.map(t=>t.map(v=>vertices.get(v)).join(' ')).join('\n')+'\n');
}
