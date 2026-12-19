// Exhaustive normalized 4-set sequences up to first-use names.
// For the pentagon-only non-edge sequences, certify all ten pairs in its link.
import assert from 'node:assert/strict';
const d=(a,b)=>a.filter(x=>b.includes(x)).length;
for(const length of [3,4,5]) {
  const byCommon=new Map();
  function visit(S,n) {
    if(S.length===length) {
      const common=S[0].filter(x=>S.every(f=>f.includes(x)));
      const c=common.length;
      byCommon.set(c,(byCommon.get(c)??0)+1);
      if(c===1){
        assert.equal(length,5);
        const v=common[0], L=S.map(a=>a.filter(x=>x!==v));
        const U=[...new Set(L.flat())];
        assert.equal(U.length,5);
        for(const [i,a] of U.entries())for(const b of U.slice(i+1))assert(L.some(f=>f.includes(a)&&f.includes(b)));
      }
      // c=3 forces three or more facets on one ridge, c=2 is a true link
      // (the short graph cycle then uses both neighbors in its edge link).
      assert(c===1||c===2||c===3);
      return;
    }
    const last=S.at(-1);
    for (const omitted of last) for(let x=0;x<=n;x++)if(!last.includes(x)){
      const a=[...last.filter(y=>y!==omitted),x];
      const lastStep=S.length===length-1;
      const good=S.every((b,i)=>i===S.length-1||
        (lastStep&&i===0?d(a,b)===3:d(a,b)<=2));
      if(good)visit([...S,a],n+(x===n?1:0));
    }
  }
  visit([[0,1,2,3]],4);
  console.log({length,common:Object.fromEntries(byCommon)});
}
