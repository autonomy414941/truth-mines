"""Exact seven-edge fixed-anchor closure inventory."""
from itertools import combinations, permutations
from collections import Counter

V = frozenset(range(6))
E = tuple(combinations(sorted(V), 2))
keys = (239,247,254,750,758,762,954,956,1749,1780,1881,1884,5872,5907)
reps = {mask: frozenset(e for i,e in enumerate(E) if mask >> i & 1) for mask in keys}
P = tuple(permutations(sorted(V)))
orb = {}
for k, G in reps.items():
    for p in P:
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

assert [shape(reps[k]) for k in keys[:8]] == [
    (4,((5,),(5,),False)), (4,((4,),(5,),False)), (4,((),(5,),True)),
    (4,((5,),(5,),True)), (4,((4,),(5,),True)),(4,((3,),(5,),True)),
    (4,((3,),(3,),True)), (4,((2,),(3,),True))]
assert [shape(reps[k])[0] for k in keys[8:]] == [3,3,3,3,2,2]
assert reps[5872] == frozenset({(0,5)} | set(combinations((1,2,3,4),2)))
count=Counter()
for es in combinations(E,7):
    G=frozenset(es)
    if shape(G)[0] < 5:
        count[orb[G]]+=1
assert [count[k] for k in keys] == [60,180,120,180,180,720,180,180,360,360,360,180,15,90]
print(count)
