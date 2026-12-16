"""Exact canonicalization using color refinement, then exhaustive residual ties."""
from fractions import Fraction as F
from itertools import permutations,product,groupby
from collections import Counter
from math import lcm
import json

def grps(items,key):
    return [tuple(q) for _,q in groupby(sorted(items,key=key),key=key)]
def arrangements(groups):
    for p in product(*(permutations(g) for g in groups)):
        yield sum(p,())
def canon(S):
    d=lcm(*(w.denominator for a,b,w in S))
    I=[[] for _ in range(11)]
    for a,b,w in S:
        x=int(w*d);I[a].append((b,x));I[b].append((a,x))
    U=[(3,4),(5,6),(7,8),(9,10)]
    for a,b in U:I[a].append((b,d+1));I[b].append((a,d+1))
    c=tuple(int(i>=3) for i in range(11))
    while True:
        sig=[(c[i],tuple(sorted((w,c[j]) for j,w in I[i]))) for i in range(11)]
        keys={x:j for j,x in enumerate(sorted(set(sig)))}
        t=tuple(keys[x] for x in sig)
        if t==c:break
        c=t
    P=grps(range(3),lambda i:c[i]);G=grps(U,lambda p:tuple(sorted(c[i] for i in p)))
    best=None;st=0
    for pp in arrangements(P):
        for UG in arrangements(G):
            for uv in product(*[((a,b),(b,a)) if c[a]==c[b] else
                              ((a,b),) if c[a]<c[b] else ((b,a),) for a,b in UG]):
                q=pp+sum(uv,());R=[0]*11
                for j,i in enumerate(q):R[i]=j
                k=tuple(sorted((min(R[a],R[b]),max(R[a],R[b]),w) for a,b,w in S))
                if best is None or k<best:best=k;st=1
                elif k==best:st+=1
    return best,st,d

if __name__=='__main__':
    V=json.load(open('eleven-excess-one-labels.json'))
    O={}
    for x in V:
        s=tuple((a,b,F(w)) for a,b,w in x)
        t,st,d=canon(s)
        if t in O and O[t]!=(st,d):raise ValueError('orbit normalization')
        O[t]=st,d
    print('orbits',len(O),'labeled',sum(2304//st for st,d in O.values()),
          'denominators',Counter(d for st,d in O.values()),flush=True)
    json.dump([[(a,b,str(w)) for a,b,w in x] for x in sorted(O)],
              open('eleven-excess-one-canonical.json','w'))
