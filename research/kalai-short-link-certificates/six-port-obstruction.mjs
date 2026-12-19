// Necessary for a six-cycle to be an annular impostor in a closed 3-manifold.
// A positive answer is only a candidate; null means the node cap was reached.
export function possibleAnnularStar(G,C,budget=10000){
  const core=new Set(C), ports=C.map(i=>G[i].filter(j=>!core.has(j)));
  if(C.length!==6||ports.some(x=>x.length!==2))throw Error('not an induced hexagon');
  let nodes=0;
  const bits=[1,2,4]; // outside star, first disk, second disk
  function extend(A){
    if(++nodes>budget)return null;
    for(let fix=false;!fix;){
      fix=true;
      for(let i=0;i<A.length;i++)if(A[i]!==8){
        for(const a of [2,4])if(A[i]&a){
          const lo=G[i].filter(j=>A[j]===8||A[j]===a).length;
          const hi=G[i].filter(j=>A[j]&(8|a)).length;
          if(lo>3||hi<3||G[i].some(j=>A[j]===(6^a))){A[i]^=a;fix=false;}
        }
        if(!A[i])return false;
        if(A[i]===2||A[i]===4){
          const a=A[i],lo=G[i].filter(j=>A[j]===8||A[j]===a).length;
          const hi=G[i].filter(j=>A[j]&(8|a)).length;
          for(const j of G[i])if(A[j]!==8){
            const n=A[j]&(hi===3&&(A[j]&a)?a:lo===3&&A[j]!==a?1:1|a);
            if(!n)return false;
            if(n!==A[j]){A[j]=n;fix=false;}
          }
        }
      }
    }
    const i=A.findIndex(a=>a!==8&&!bits.includes(a));
    if(i<0){
      for(const a of [2,4]){
        const U=A.flatMap((x,j)=>x===a?[j]:[]);
        const seen=new Set([U[0]]),q=[U[0]];
        for(const x of q)for(const y of G[x])if(A[y]===a&&!seen.has(y)){seen.add(y);q.push(y);}
        if(q.length!==U.length)return false;
      }
      return true;
    }
    for(const a of bits)if(A[i]&a){
      const B=A.slice();B[i]=a;
      const found=extend(B);if(found!==false)return found;
    }
    return false;
  }
  for(let selector=0;selector<64;selector++)for(let split=0;split<32;split++){
    if(split.toString(2).replace(/0/g,'').length!==3)continue;
    const A=G.map((_,i)=>core.has(i)?8:7);
    let ok=true;
    for(let i=0;i<6;i++){
      const x=(selector>>i)&1, e=ports[i];
      A[e[x]]&=(split>>i)&1?2:4;
      A[e[1-x]]&=1;
      if(!A[e[0]]||!A[e[1]]){ok=false;break;}
    }
    if(ok){
      const found=extend(A);if(found!==false)return {possible:found,nodes};
    }
  }
  return {possible:false,nodes};
}
