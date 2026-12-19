// Necessary for a six-cycle to be an annular impostor in a closed 3-manifold.
// A positive answer is only a candidate; null means the node cap was reached.
export function possibleAnnularStar(G,C,budget=10000){
  const core=new Set(C), ports=C.map(i=>G[i].filter(j=>!core.has(j)));
  if(C.length!==6||ports.some(x=>x.length!==2))throw Error('not an induced hexagon');
  let nodes=0;
  const fours=[];
  for(const [i,N] of G.entries())for(let a=0;a<N.length;a++)for(let b=a+1;b<N.length;b++)
    for(let c=b+1;c<N.length;c++){
      const [x,y,z]=[N[a],N[b],N[c]];
      if([x,y,z].every(j=>j>i)&&G[x].includes(y)&&G[x].includes(z)&&G[y].includes(z))fours.push([i,x,y,z]);
    }
  const fourSupports=Q=>{
    // A true apex star larger than the four-clique meets it in
    // zero or three tets, by its actual degree-four vertex star.
    // Without a marked-cycle member those three all lie in one hole.
    const S=[[1,1,1,1]], hasCore=Q.some(i=>core.has(i));
    for(let i=0;i<4;i++){
      if(hasCore){
        for(let m=0;m<8;m++){
          let j=0;S.push(Q.map((x,h)=>h===i?1:core.has(x)?8:(m>>j++)&1?2:4));
        }
      }else for(const a of [2,4])S.push(Q.map((_,h)=>h===i?1:a));
    }
    return S;
  };
  const fourRules=fours.map(Q=>[Q,fourSupports(Q)]);
  const bits=[1,2,4]; // outside star, first disk, second disk
  function extend(A){
    if(++nodes>budget)return null;
    for(let fix=false;!fix;){
      fix=true;
      for(const [Q,S] of fourRules){
        const ok=S.filter(pattern=>Q.every((i,j)=>A[i]&pattern[j]));
        if(!ok.length)return false;
        for(const [j,i] of Q.entries()){
          const n=ok.reduce((m,a)=>m|a[j],0)&A[i];
          if(n!==A[i]){A[i]=n;fix=false;}
        }
      }
      for(const color of [2,4]){
        const seed=A.findIndex(x=>x===color);
        if(seed<0)return false; // three port seeds in every branch
        const q=[seed],seen=new Set(q);
        for(const i of q)for(const j of G[i])if((A[j]&color)&&!seen.has(j)){
          seen.add(j);q.push(j);
        }
        for(let i=0;i<A.length;i++)if((A[i]&color)&&!seen.has(i)){
          A[i]^=color;fix=false;if(!A[i])return false;
        }
      }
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
    if(C.some((_,i)=>[1,2].every(j=>((split>>((i+j)%6))&1)===((split>>i)&1))))continue;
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
