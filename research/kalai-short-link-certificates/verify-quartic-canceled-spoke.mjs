// Exact necessary check for the canceled six-event forward word.
import assert from 'node:assert/strict';
const edge=(a,b)=>a<b?[a,b]:[b,a];
const key=(a,b)=>edge(a,b).join(',');
const face=xs=>[...xs].sort((a,b)=>a-b).join(',');
const forced=[[0,1],[0,2],[1,3],[0,4],[0,5],[1,6],[1,7]];
const known=new Map(forced.map(e=>[key(...e),e]));
const forbidden=new Set(Array.from({length:6},(_,i)=>face([0,1,2+i])));
const results=[];
for (const length of [5,6]) {
  let eligibleWords=0, placed=0;
  function word(pairs,next,usedFaces) {
    const last=pairs.at(-1);
    if (pairs.length<length) {
      for(let a=0;a<=next;++a) for(let b=a+1;b<=next;++b) {
        const t=face(new Set([...last,a,b]));
        if(t.split(',').length!==3||usedFaces.has(t)) continue;
        usedFaces.add(t); word([...pairs,[a,b]],Math.max(next,b+1),usedFaces); usedFaces.delete(t);
      }
      return;
    }
    const close=face(new Set([...last,...pairs[0]]));
    if(close.split(',').length!==3||usedFaces.has(close)) return;
    const order=[0,1], edges=new Map(), mod2=new Set(), movers=[], motions=[];
    for(let i=0;i<length;++i) {
      const p=pairs[i],q=pairs[(i+1)%length],x=p.find(v=>!q.includes(v)),y=q.find(v=>!p.includes(v));
      const j=order.indexOf(x), id=key(x,y);
      order[j]=y; movers.push(j); motions.push([x,y]); edges.set(id,edge(x,y));
      if(mod2.has(id)) mod2.delete(id); else mod2.add(id);
    }
    if(!mod2.size||(order[0]!==0)!==Boolean(length%2)) return;
    for(let mask=1;mask<(1<<length);mask+=2) {
      let parity=0;
      const centers=[], required=new Map(edges);
      for(let i=0;i<length;++i) {
        if((mask>>i)&1) { parity^=1; required.set(key(...pairs[i]),pairs[i]); }
        centers.push(movers[i]^parity);
      }
      const count=centers.reduce((a,b)=>a+b,0);
      if(parity!==length%2||Math.max(count,length-count)>3) continue;
      function distinguished(j) {
        const p=(j+length-1)%length;
        return ((mask>>j)&1)&&centers[j]===centers[p]&&motions[j].every(x=>!motions[p].includes(x));
      }
      if(!distinguished(0)) continue;
      for(let j=1;j<length;++j) {
        if(!pairs[j].every(x=>x!==0&&x!==1)||!distinguished(j)) continue;
        ++eligibleWords;
        for(const a of [[0,2],[2,0]]) for(const b of [[1,3],[3,1]]) {
          const map=new Map([[0,a[0]],[1,a[1]],[pairs[j][0],b[0]],[pairs[j][1],b[1]]]);
          const todo=Array.from({length:next},(_,x)=>x).filter(x=>!map.has(x));
          const used=new Set(map.values());
          function embed(i) {
            if(i<todo.length) {
              const hi=Math.max(7,...used)+1;
              for(let v=0;v<=hi;++v) if(!used.has(v)) {
                map.set(todo[i],v);used.add(v);embed(i+1);map.delete(todo[i]);used.delete(v);
              }
              return;
            }
            const union=new Map(known);
            for(const [x,y] of required.values()) {
              const a=map.get(x),b=map.get(y);
              union.set(key(a,b),edge(a,b));
            }
            const degree=new Map();
            for(const e of union.values()) for(const x of e) {
              const d=(degree.get(x)??0)+1;
              if(d>4) return;
              degree.set(x,d);
            }
            for(const t of [...usedFaces,close]) {
              if(forbidden.has(face(t.split(',').map(Number).map(x=>map.get(x))))) return;
            }
            ++placed;
          }
          embed(0);
        }
      }
    }
  }
  word([[0,1]],2,new Set());
  assert.equal(placed,0);
  results.push({length,eligibleWords,placed});
}
console.log(JSON.stringify(results));
