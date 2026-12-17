from collections import defaultdict
from fractions import Fraction
from itertools import product, permutations, combinations, combinations_with_replacement
import json, sys


def check(ok,msg):
 if not ok:raise ValueError(msg)


def labels(V, E):
 S={v:{v} for v in V}
 for x,y in E:
  joined=S[x]|S[y]
  for v in joined:S[v]=joined
 return {v:min(A) for v,A in S.items()}


def verify(data, n):
 by_graph=defaultdict(set)
 N=2*n
 mE=3*n
 for record in data:
  E=tuple(map(tuple,record['E'])); c=record['cap']; src,dst=E[c]
  check(len(E)==len(set(E))==mE and all(0<=u<n<=v<N for u,v in E),'simple bipartite')
  for v in range(N):check(sum(v in e for e in E)==3,'cubic')
  for mask in range(1,1<<(N-1)):
   check(sum((mask>>u&1)!=(mask>>v&1) for u,v in E)>=3,'3-connected')
  check(c not in by_graph[E],'duplicate cap')
  by_graph[E].add(c)
  V=set(range(N))-{src,dst}
  Q=[e for e in E if set(e)<=V]
  for s in range(1,(1<<len(V))-1):
   U={v for i,v in enumerate(sorted(V)) if s>>i&1}
   check(sum((u in U)!=(v in U) for u,v in Q)>=2,'fresh open fragment not bridgeless')
  P=[i for i,e in enumerate(E) if i!=c and src in e]+[i for i,e in enumerate(E) if i!=c and dst in e]
  ports=[next(v for v in E[i] if v in V) for i in P]
  masks=[(P[i],P[j]) for i,j in product(range(2),range(2,4))]
  check(len(record['cert'])==6,'missing corner')
  for (a,sigma), W in zip(product((Fraction(1,9),Fraction(2,9)),range(3)),record['cert'],strict=True):
   m=Fraction(1,3)
   prescribed=[a,m-a,m-a,a]+[m if i==sigma else 0 for i in range(3)]
   mass=[Fraction(0)]*7;matching=[Fraction(0)]*mE;tree=[Fraction(0)]*mE
   profile=defaultdict(Fraction)
   for w,S,k,T in W:
    w=Fraction(w)
    check(w>0 and 0<=k<=6 and len(S)==n and len({v for j in S for v in E[j]})==N,'state')
    mask=tuple(i for i in P if i in S)
    if mask:
     check(0<=k<4 and mask==masks[k] and c not in S,'nonempty label')
     typ=0
    else:
     check(4<=k<=6 and c in S,'empty label')
     L=labels(V,[e for j,e in enumerate(E) if j not in S and set(e)<=V])
     typ=1 if L[ports[0]]==L[ports[2]] else 2 if L[ports[0]]==L[ports[3]] else 0
    VV=V if typ and typ==k-4 else range(N)
    z=labels(VV,[e for j,e in enumerate(E) if j not in S and set(e)<=set(VV)])
    check(all(j in S and set(E[j])<=V for j in T),'avoided removed cap edges')
    H=[tuple(z[v] for v in E[j]) for j in T]
    Z=set(z.values())
    check(len(H)==len(Z)-1 and len(set(labels(Z,H).values()))==1,'quotient spanning tree')
    mass[k]+=w
    for j in S:matching[j]+=w
    for j in T:tree[j]+=w
    for i,j in product(S,repeat=2):profile[i,j]+=w
   check(mass==prescribed,'corner masses')
   check(all(w==m for w in matching),'matching marginals')
   check(all(w<=Fraction(1,9) for w in tree),'tree budget')
   for j,(u,v) in enumerate(E):
    if u not in V or v not in V:continue
    for a,b in product([i for i,e in enumerate(E) if i!=j and u in e],[i for i,e in enumerate(E) if i!=j and v in e]):
     check(profile[a,b]>=Fraction(1,9),'internal profile floor')
 check(len(by_graph)=={5:2,6:5}[n] and all(len(C)==mE for C in by_graph.values()),'root census')
 orbit=set()
 for E in by_graph:
  A=[[v-n for u,v in E if u==i] for i in range(n)]
  O={tuple(sorted(tuple(sorted(pi[j] for j in row)) for row in A)) for pi in permutations(range(n))}
  check(orbit.isdisjoint(O),'duplicate orientation class')
  orbit.update(O)
 nchecked=0
 for r in combinations_with_replacement(combinations(range(n),3),n):
  if any(sum(j in s for s in r)!=3 for j in range(n)): continue
  nchecked+=1
  if r in orbit:continue
  E=[(i,n+j) for i,R in enumerate(r) for j in R]
  check(any(sum((s>>u&1) != (s>>v&1) for u,v in E)<3 for s in range(1,1<<(N-1))),'missing graph')
 check(nchecked>0, 'row census size')
 print('PASS exact fresh transfer corners', 6*len(data), 'order', N)


X=json.load(open(sys.argv[1],encoding="utf-8"))
if "--negative" in sys.argv[2:]:
 w=X["10"][0]["cert"][0][0];w[0]=str(Fraction(w[0])*2)
verify(X["10"],5)
verify(X["12"],6)
