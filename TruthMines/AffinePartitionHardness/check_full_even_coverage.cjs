"use strict";

// These five fixed examples use at most nine unit coordinates; bitwise
// operations are exact for the entire checked domain.
function fullEvenCoverage(n,edges) {
  let dimension=edges.length;
  const vertexPoints=[];
  for(let v=0;v<n;v++){
    const support=[];
    for(let j=0;j<edges.length;j++)if(edges[j].includes(v)) support.push(j);
    while(support.length<3)support.push(dimension++);
    vertexPoints.push(support.reduce((mask,j)=>mask|(1<<j),0));
  }
  const points=Array.from({length:dimension},(_,j)=>1<<j).concat(vertexPoints);
  const bad=new Set();
  for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++){
    bad.add(points[i]^points[j]);
    for(let k=j+1;k<points.length;k++)for(let l=k+1;l<points.length;l++)
      bad.add(points[i]^points[j]^points[k]^points[l]);
  }
  bad.delete(0);
  const parity=x=>{let p=0;while(x){p^=1;x&=x-1;}return p;};
  for(let i=1;i<(1<<dimension);i++)if(!parity(i)&&!bad.has(i))throw new Error("missing even direction "+i);
  if(bad.size!==(1<<(dimension-1))-1)throw new Error("unexpected count");
  return {vertices:n,edges,pointCount:points.length,minimumWidth:dimension-1,directions:bad.size};
}

const examples = [[3,[[0,1]]],[4,[[0,1],[0,2],[0,3]]],[4,[[0,1],[0,3],[1,2]]],[4,[[0,1],[0,2],[0,3],[1,2]]],[4,[[0,2],[0,3],[1,2],[1,3]]]];
for (const example of examples) console.log(JSON.stringify(fullEvenCoverage(...example)));
