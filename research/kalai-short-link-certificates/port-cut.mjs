// Bounded terminal cut with explicit partition witness. G carries [end,ridge] rows.
export function boundedPortCut(G,on,same,opposite,cap){
  const n=G.length,s=n,t=n+1;
  const residual=Array.from({length:n+2},()=>new Map());
  const edge=(u,v,c)=>residual[u].set(v,(residual[u].get(v)??0)+c);
  for(const [u,row]of G.entries())for(const [v]of row)edge(u,v,1);
  for(const u of new Set([...on,...same]))edge(s,u,cap+1);
  for(const u of new Set(opposite))edge(u,t,cap+1);
  let flow=0;
  while(flow<=cap){
    const pred=new Map([[s,-1]]),q=[s];
    for(const u of q){
      if(pred.has(t))break;
      for(const [v,c]of residual[u])if(c>0&&!pred.has(v)){pred.set(v,u);q.push(v);}
    }
    if(!pred.has(t)){
      const cut=G.flatMap((row,u)=>pred.has(u)?row.filter(([v])=>!pred.has(v)).map(([,f])=>f):[]);
      if(cut.length!==flow||!on.every(v=>pred.has(v))||!same.every(v=>pred.has(v))||opposite.some(v=>pred.has(v)))
        throw Error('invalid terminal cut certificate');
      return cut;
    }
    let c=cap+1;
    for(let v=t;v!==s;v=pred.get(v))c=Math.min(c,residual[pred.get(v)].get(v));
    for(let v=t;v!==s;v=pred.get(v)){
      const u=pred.get(v);
      residual[u].set(v,residual[u].get(v)-c);edge(v,u,c);
    }
    flow+=c;
  }
  return null;
}
