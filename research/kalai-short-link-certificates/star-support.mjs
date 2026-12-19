// Peripheral-cycle support in the complete list of surviving vertex-star candidates.
export function mutuallySupported(stars, G, refFacets){
  const make=slots=>{
    const byFacet=new Map(slots.map(c=>[Math.floor(c/4),c]));
    return {slots, byFacet, facets:new Set(byFacet.keys()), active:true};
  };
  const baseline=new Map();
  for(const [i,t]of refFacets.entries())for(const [j,v]of t.entries())
    (baseline.get(v)??baseline.set(v,[]).get(v)).push(4*i+j);
  const items=[...baseline.values()].map(slots=>({...make(slots),baseline:true}));
  const used=new Set(items.map(s=>s.slots.join(',')));
  for(const slots of stars)if(!used.has(slots.join(','))){used.add(slots.join(','));items.push(make(slots));}
  const index=new Map(),key=p=>p.slice().sort((a,b)=>a-b).join(',');
  function connected(adj,V,omit){
    const v=[...V].find(x=>!omit.has(x));
    if(v===undefined)return V.size===omit.size;
    const q=[v],seen=new Set(q);
    for(const x of q)for(const y of adj[x])if(!omit.has(y)&&!seen.has(y)){q.push(y);seen.add(y);}
    return seen.size===V.size-omit.size;
  }
  for(const s of items){
    const V=s.facets,adj=G.map(row=>row.filter(v=>V.has(v))),cycles=[];
    for(const first of V)(function visit(p){
      const last=p.at(-1),m=p.length;
      if(m>=3&&adj[last].includes(first)){
        if(p[1]<last&&connected(adj,V,new Set(p)))cycles.push({key:key(p),facets:new Set(p)});
        return;
      }
      if(m===10)return;
      for(const y of adj[last])if(y>first&&!p.includes(y)&&!p.slice(1,-1).some(x=>adj[x].includes(y)))visit([...p,y]);
    })([first]);
    s.cycles=cycles;
    for(const c of cycles)(index.get(c.key)??index.set(c.key,[]).get(c.key)).push(s);
  }
  const rounds=[];
  for(;;){
    let gone=0;
    for(const s of items)if(s.active&&s.cycles.some(c=>!index.get(c.key).some(t=>
      t!==s&&t.active&&[...s.facets].every(v=>
        c.facets.has(v)?t.facets.has(v)&&s.byFacet.get(v)!==t.byFacet.get(v):!t.facets.has(v))))){
      if(s.baseline)throw Error('Reference star lacks a mutually supported peripheral cycle');
      s.active=false;++gone;
    }
    if(!gone)break;
    rounds.push(gone);
  }
  return {rounds,surviving:items.filter(s=>s.active&&!s.baseline).length,baseline:baseline.size,input:stars.length};
}

