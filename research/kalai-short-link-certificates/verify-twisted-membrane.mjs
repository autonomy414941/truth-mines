import assert from 'node:assert/strict';
const labels=['a','b','c','u','v'];
const opposite='abc', ports=new Set(['abu','acu','bcu','abv','acv','bcv']);
const sides=a=>[[a[0],a[1]],[a[0],a[2]],[a[1],a[2]]].map(p=>p.join(''));
const boundary=['ab','ac','bc','bu','cu','bv','cv'];
function search(cap,missingOpposite){
  let states=0;
  function walk(odd,seen,R){
    states++;
    if(!odd.size)return R;
    if(odd.size>3*(cap-R.length)||R.length===cap)return null;
    const e=[...odd].sort()[0];
    // Any completion contains an unchosen triangle on the first odd edge.
    // Its third label is previously used, or can be renamed to the next name.
    for(const x of [...seen,String(seen.length)])if(!e.includes(x)){
      const a=[...e,x].sort(), f=a.join('');
      if((a.includes('u')&&a.includes('v'))||ports.has(f)||
        (missingOpposite&&f===opposite)||R.includes(f))continue;
      const parity=new Set(odd);
      for(const h of sides(a))if(!parity.delete(h))parity.add(h);
      const sol=walk(parity,seen.includes(x)?seen:[...seen,x],[...R,f]);
      if(sol)return sol;
    }
    return null;
  }
  const solution=walk(new Set(boundary),labels,[]);
  return {cap,missingOpposite,states,solution};
}
const tests=[search(3,false),search(5,true),search(5,false),search(7,true)];
assert(tests[0].solution===null&&tests[1].solution===null);
assert(tests[2].solution.length===5&&tests[3].solution.length===7);
console.log(JSON.stringify(tests));
