"""Exact six-vertex inventory for five fixed and ten variable distances."""
from collections import Counter
from itertools import combinations, permutations

V=range(6)
E=tuple(combinations(V,2))
reps=(31,47,61,103,107,110,121,122,617,632,659,662,684,692,920)
expected=(6,180,120,90,360,360,90,360,360,60,360,180,72,360,45)
orbits={}
for m in reps:
    H={e for i,e in enumerate(E) if (m>>i)&1}
    for p in permutations(V):
        J=frozenset(tuple(sorted((p[i],p[j]))) for i,j in H)
        assert J not in orbits or orbits[J]==m
        orbits[J]=m
n=Counter(orbits[frozenset(es)] for es in combinations(E,5))
assert tuple(n[m] for m in reps)==expected
# The sole four-position rigid representative is type 103.
# Its fixed edges include two triangles sharing their base 01.
assert 103==sum(1<<E.index(e) for e in [(0,1),(0,2),(0,3),(1,2),(1,3)])
assert sum(n.values())==3003
print(n)
