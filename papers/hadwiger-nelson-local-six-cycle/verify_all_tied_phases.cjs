'use strict';
// Finite check corresponding to the sign-cell and collar lemmas in README.md.
// Digits are angular slot indices, signs encode hemispheres, and words record
// one supporting label on each radial side of every angular slot.
// A switch mask selects ALL rays with one common phase. A path uses every
// ray exactly once. The terminal comparison increments angular slots once.
// The inner and outer label masks are only six bits; word relations use Sets.
const assert = require('node:assert/strict');
function check() {
const ix=[0,1,2,3,4,5],FULL=63,ed=ix.map(i=>(1<<i)|(1<<((i+5)%6)));
const mod=x=>(x+12)%6, pc=x=>x.toString(2).replace(/0/g,"").length, bits=x=>ix.map(i=>1<<i).filter(i=>i&x), idx=x=>ix.filter(i=>(1<<i)&x), key=x=>x.join("");
const dec=(c,m)=>c.map((d,i)=>mod(d-((m>>i)&1)));
function valid(c,m=0){return ix.every(i=>ix.every(j=>i===j||(ed[i]&ed[j])|| (c[i]!==c[j]&&(!((m>>i)&1)||!((m>>j)&1)||!([1,5].includes(mod(c[i]-c[j])))))));}
function cell(c){const sign=ix.map(j=>ix.map(l=>mod(j-c[l])<3)),inner=[],outer=[],options=[];
for(let s of sign){let a=0,b=0;for(let l of ix){if(s[l]&&s[mod(l-1)])a|=1<<l;if(!s[l]&&!s[mod(l-1)])b|=1<<l;}if(!a||!b)return null;inner.push(a);outer.push(b);options.push(bits(a).flatMap(x=>bits(b).map(y=>[x,y])));}
let words=[];function f(pre){if(pre.length===6){if(!((pre[0][0]|pre[0][1])&(pre[5][0]|pre[5][1])))words.push(pre);return;} for(const p of options[pre.length]){const q=pre.at(-1);if(!q||!((p[0]|p[1])&(q[0]|q[1])))f([...pre,p]);}}f([]);if(!words.length)return null;
const reach=words.map((w,i)=>new Set(words.flatMap((z,j)=>i===j||ix.every(k=>(inner[k]&~(w[mod(k-1)][0]|z[(k+1)%6][0]))&&(outer[k]&~(z[mod(k-1)][1]|w[(k+1)%6][1])))?[j]:[])));
for(let k=0;k<words.length;k++)for(let j=0;j<words.length;j++)if(reach[j].has(k))for(let l of reach[k])reach[j].add(l);
return {c,sign,words,reach,key:key(c),wordMap:new Map(words.map((w,i)=>[JSON.stringify(w),i]))}
}
function crossing(u,v){let neg=[],pos=[];for(let j of ix){let n=0,p=0;for(let l of ix){if(!u.sign[j][l]&&!v.sign[j][l])n|=ed[l];if(u.sign[j][l]&&v.sign[j][l])p|=ed[l]}neg[j]=n;pos[j]=p}
return u.words.map(w=>v.words.flatMap((z,k)=>{for(let j of ix){let opp=(j+3)%6,l=mod(j-1),r=(j+1)%6,trace=w[opp][0]|z[opp][0],ex=neg[j];for(let e of ed)if(e&trace)ex|=e;
if((ex|w[l][0]|w[l][1]|z[r][0]|z[r][1])===FULL||(pos[j]|z[l][0]|z[l][1]|w[r][0]|w[r][1])===FULL)return [];
if(ed.some(e=>((w[j][0]|z[j][0])&e)&&((w[opp][0]|z[opp][0])&e)))return [];}
return [k];}));}
function collars(path,links,target,start){let n=path.length,slots=[],nb=[],allow=[],boundary=[],next=[];const id=(t,s,j)=>12*t+6*s+j;
for(let t=0;t<n;t++)for(let s of [0,1])for(let j of ix){let v=id(t,s,j),u=path[t],w=path[(t+1)%n],k=(j+(t===n-1?1:0))%6,ban=0,sh=0;
for(let l of ix)if(u.sign[j][l]===Boolean(s)){ban|=ed[l];if(w.sign[k][l]===Boolean(s))sh|=ed[l];}
slots.push(v);allow[v]=FULL^ban;boundary[v]=FULL^sh;next[v]=id((t+1)%n,s,k);nb[v]=[0,1].flatMap(s=>[-1,1].map(d=>id(t,s,mod(j+d))));}
const mono=slots.map(v=>pc(allow[v])===1||nb[v].some(w=>pc(allow[v]|allow[w])<=2)),p=slots.slice();
function root(i){for(;i!==p[i];i=p[i]);return i;}
for(let v of slots)if(mono[v]&&nb[v].some(w=>pc(boundary[v]|boundary[w])<=2)){if(!mono[next[v]])throw Error("mono closure");p[root(v)]=root(next[v]);}
const domains={},graph={};
for(let v of slots)if(mono[v]){let a=root(v);domains[a]=allow[v]&(domains[a]??FULL);for(let w of nb[v])if(mono[w]){let b=root(w);if(a===b)return false;(graph[a]??=new Set()).add(b);}}
const colours={},keys=Object.keys(domains).map(Number).sort((a,b)=>pc(domains[a])-pc(domains[b])-(pc(domains[a])===pc(domains[b])?((graph[a]?.size??0)-(graph[b]?.size??0)):0));
function wordsPossible(){let q=new Set([start]);for(let t=0;t<n;t++){let c=path[t],z=new Set();function ok(w){return [0,1].every(s=>ix.every(j=>!mono[id(t,s,j)]||colours[root(id(t,s,j))]===w[j][s]));}
for(let a of q)if(ok(c.words[a]))for(let b of c.reach[a])if(ok(c.words[b]))for(let k of links[t][b])z.add(k);
q=z;if(!q.size)return false;}
return [...q].some(j=>cells.get(key(dec(path[0].c,FULL))).reach[j].has(target));}
function dfs(i){if(i===keys.length)return wordsPossible();let a=keys[i];for(let c of bits(domains[a]))if([...graph[a]??[]].every(b=>colours[b]!==c)){colours[a]=c;if(dfs(i+1))return true;delete colours[a];}return false;}return dfs(0);
}
const cells=new Map;
for(let K=0;K<46656;K++){let c=String(K.toString(6)).padStart(6,"0").split("").map(Number);if(!valid(c))continue;let u=cell(c);if(u)cells.set(key(c),u);}
const next=new Map;
for(let [a,u] of cells){let E=[];for(let m=1;m<=FULL;m++){if(!valid(u.c,m))continue;let v=cells.get(key(dec(u.c,m)));if(!v)continue;let r=crossing(u,v);if(r.some(s=>s.length))E.push([v,m,r]);}next.set(a,E);}
let counts={}, surv={},samples={};
for(let c of cells.values()){let end=cells.get(key(dec(c.c,FULL)));for(let j=0;j<c.words.length;j++){let w=c.words[j],target=end.wordMap.get(JSON.stringify(w.slice(1).concat(w.slice(0,1))));
function dfs(path,links,used,masks,possible){let u=path.at(-1);
if(used===FULL){if(![...possible].some(z=>u.reach[z].has(target)))return;const p=masks.map(pc).sort((a,b)=>b-a).join("");counts[p]=(counts[p]??0)+1;
if(collars(path.slice(0,-1),links,target,j)){if(p==="6" && ![1,-1].some(step=>path[0].c.every((d,i)=>d===(path[0].c[0]+step*i+6)%6)))throw Error("nonregular full tie");surv[p]=(surv[p]??0)+1;samples[p]??={path:path.map(x=>x.c),masks,j};}return;}
for(let [v,m,r] of next.get(u.key)){if(m&used)continue;let z=new Set;for(let j of possible)for(let k of u.reach[j])for(let h of r[k])z.add(h);if(z.size)dfs([...path,v],[...links,r],used|m,[...masks,m],z);}
}dfs([c],[],0,[],new Set([j]));}}
return {cells:cells.size, counts,surv,samples};
}
const result=check();
assert.equal(result.cells,1044);
assert.deepEqual(result.counts,{'6':72,'33':11808,'42':10440,'51':1152,'222':15552,'321':52848,'411':13968,'2211':42912,'3111':39168,'21111':29520});
assert.deepEqual(result.surv,{'6':48});
console.log('PASS: 217440 marked schedules; only 48 regular, single-phase survivors.');
