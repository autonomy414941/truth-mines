"""Exact eight-edge fixed-anchor closure inventory."""
from itertools import combinations, permutations
from collections import Counter

V = frozenset(range(6))
E = tuple(combinations(sorted(V), 2))
keys = (255,510,751,759,763,766,955,957,958,1743,1751,1781,1788,1883,1885,1916,2012,5873,5911,5941,5948)
reps = {mask: frozenset(e for i,e in enumerate(E) if mask >> i & 1) for mask in keys}
orb = {}
for k, G in reps.items():
    for p in permutations(sorted(V)):
        J = frozenset(tuple(sorted((p[i],p[j]))) for i,j in G)
        assert J not in orb or orb[J] == k
        orb[J] = k

def closure(S, H):
    while True:
        T = S | {v for v in V-S if sum(tuple(sorted((v,w))) in H for w in S)>=2}
        if T == S:
            return T
        S = T

def shape(G):
    H = frozenset(E)-G
    S = max((closure(set(e),H) for e in H),key=len)
    if len(S) != 4:
        return len(S), ()
    p,q = sorted(V-S)
    return 4, (tuple(sorted(s for s in S if tuple(sorted((p,s))) in H)),
               tuple(sorted(s for s in S if tuple(sorted((q,s))) in H)),
               (p,q) in H)

assert [shape(reps[k]) for k in keys[:9]] == [
    (4,((),(5,),False)), (4,((),(),True)),
    (4,((5,),(5,),False)), (4,((4,),(5,),False)),
    (4,((3,),(5,),False)), (4,((),(5,),True)),
    (4,((3,),(3,),False)), (4,((2,),(3,),False)), (4,((),(3,),True))]
assert [shape(reps[k])[0] for k in keys[9:]] == [3]*8+[2]*4
count=Counter()
for es in combinations(E,8):
    G=frozenset(es)
    if shape(G)[0] < 5:
        count[orb[G]]+=1
assert [count[k] for k in keys] == [120,15,180,180,720,360,180,180,360,90,360,720,180,360,720,360,90,120,180,180,180]
print(count)
