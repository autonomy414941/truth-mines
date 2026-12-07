from seams import *
from collections import Counter
def comps(n,k):
 if k==1:yield [n];return
 for x in range(n+1):
  for s in comps(n-x,k-1):yield [x]+s
def layouts(g,extra):
 n=len(g);row=[list(g[i]) for i in range(n)];opts=[[(a[0],)+t for t in itertools.permutations(a[1:])] for a in row]
 need=[max(3-len(a),0) for a in row];out=set()
 for rot in itertools.product(*opts):
  vis=set();fs=[]
  for u in range(n):
   for v in row[u]:
    if (u,v) in vis:continue
    s=[];a=u;b=v
    while (a,b) not in vis:
     vis.add((a,b));s.append(a);a,b=b,rot[b][(rot[b].index(a)-1)%len(rot[b])]
    fs.append(s)
  if n-len(g.edges)+len(fs)!=2:continue
  for face in fs:
   counts=Counter(face)
   if any(i not in counts and need[i] for i in range(n)):continue
   for surplus in comps(extra,len(counts)):
    ds={i:list(comps(need[i]+e,counts[i])) for i,e in zip(counts,surplus)}
    for weights in itertools.product(*ds.values()):
     it={v:iter(seq) for v,seq in zip(ds,weights)};word=sum(([i]*next(it[i]) for i in face),[])
     if len(word)<3:continue
     for t in (word,word[::-1]):
      for j in range(len(t)):out.add(tuple(t[j:]+t[:j]))
 return sorted(out)
def main(h,extra):
 gs=subprocess.check_output(['nauty-geng','-cq',str(h)]).splitlines()
 for g6 in gs:
  g=nx.from_graph6_bytes(g6);E=list(g.edges);layouts0=layouts(g,extra)
  for t in layouts0:
   print(h,len(E),*(i for e in E for i in e),len(t),*t)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
