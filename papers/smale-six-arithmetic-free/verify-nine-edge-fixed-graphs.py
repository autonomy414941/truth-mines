"""Exact six-fixed-edge graph inventory (nine varying edges)."""
from collections import Counter
from itertools import combinations, permutations

V=range(6)
E=tuple(combinations(V,2))
reps=(63,111,123,126,238,246,615,619,633,655,663,685,691,693,694,700,760,921,922,1880,5905)
orbits={}
for m in reps:
    H={e for i,e in enumerate(E) if (m>>i)&1}
    for p in permutations(V):
        J=frozenset(tuple(sorted((p[i],p[j]))) for i,j in H)
        assert J not in orbits or orbits[J]==m
        orbits[J]=m
n=Counter()
for es in combinations(E,6):
    n[orbits[frozenset(es)]]+=1
assert [n[m] for m in reps]==[60,360,360,180,60,180,15,360,180,90,360,360,120,360,720,360,360,90,360,60,10]
print(n)
