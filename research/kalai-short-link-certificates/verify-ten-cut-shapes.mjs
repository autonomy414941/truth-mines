// Exact bounded enumeration of 10-triangle closed mod-two supports with
// a repeated edge. Multiplicity >=6 is excluded by the spoke count.
const f=(...a)=>[...a].sort((x,y)=>x-y);
const id=a=>a.join(',');
const edges=a=>[[a[0],a[1]],[a[0],a[2]],[a[1],a[2]]].map(id);
const start=[f(0,1,2),f(0,1,3),f(0,1,4),f(0,1,5)];
const parity=(set,a)=>{for(const e of edges(a))if(!set.delete(e))set.add(e);};
const odd=new Set();for(const a of start)parity(odd,a);
let states=0,closed=0,minimal=0,oriented=0,orientedMinimal=0;
const seen=new Set(),example=[],minimalProfiles={};
function assess(S){
  const key=S.map(id).sort().join(';');if(seen.has(key))return;seen.add(key);
  closed++;
  const boundary=S.map(edges), all=1<<S.length;
  let reducible=false;
  const rows=new Map();
  for(const [i,a]of S.entries())for(const [j,e]of boundary[i].entries())
    (rows.get(e)??rows.set(e,[]).get(e)).push([i,j===1?-1:1]);
  const columns=boundary.map(E=>E.reduce((a,e)=>a|(1n<<BigInt([...rows.keys()].indexOf(e))),0n));
  // GF(2) nullity >1 is exactly reducibility of this nonzero closed support.
  const basis=new Map();
  for(let x of columns)while(x){
    const k=x&(-x);if(basis.has(k))x^=basis.get(k);else{basis.set(k,x);break;}
  }
  reducible=basis.size+1<S.length;
  if(!reducible)minimal++;
  for(let m=0;m<all;m+=2)if([...rows.values()].every(R=>
    R.reduce((s,[i,a])=>s+((m>>i)&1?-a:a),0)===0)){
    oriented++;
    if(!reducible){
      orientedMinimal++;
      const profile=`${new Set(S.flat()).size}:${[...rows.values()].map(a=>a.length).sort((a,b)=>a-b).join(',')}`;
      minimalProfiles[profile]=(minimalProfiles[profile]??0)+1;
      if(example.length<5)example.push({S,orientation:m});}
    break;
  }
}
function rec(odd,S,next){
  states++;
  if(!odd.size){if(S.length===10)assess(S);return;}
  if(odd.size>3*(10-S.length)||S.length===10)return;
  const [a,b]=[...odd].sort()[0].split(',').map(Number);
  for(let c=0;c<=next;c++)if(c!==a&&c!==b){
    const q=f(a,b,c);if(q[0]===0&&q[1]===1||S.some(t=>id(t)===id(q)))continue;
    const Q=new Set(odd);parity(Q,q);
    rec(Q,[...S,q],next+Number(c===next));
  }
}
rec(odd,start,6);
console.log(JSON.stringify({states,closed,minimal,oriented,orientedMinimal,minimalProfiles,example}));
