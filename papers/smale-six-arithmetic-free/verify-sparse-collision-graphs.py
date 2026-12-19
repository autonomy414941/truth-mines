"""Exact finite graph check; no numerical geometry."""
from itertools import combinations, permutations
from collections import Counter

V = frozenset(range(6))
EDGES = tuple(combinations(sorted(V), 2))

def labelled(edge_list):
    return {
        frozenset(tuple(sorted((p[i], p[j]))) for i, j in edge_list)
        for p in permutations(sorted(V))
    }

cycle = labelled([(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)])
tails = labelled([(0,2),(2,1),(1,3),(3,0),(0,5),(1,4)])
tested = Counter()
residual = Counter()
for k in (5,6):
    for edges in combinations(EDGES, k):
        G = frozenset(edges)
        def closure(A, edge_set):
            while True:
                B = A | {v for v in V-A if sum(tuple(sorted((v,w))) in edge_set
                                                for w in A) >= 2}
                if A == B:
                    return A
                A = B
        def connected():
            A = {0}
            while True:
                B = A | {j for i,j in G if i in A} | {i for i,j in G if j in A}
                if A == B:
                    return A == V
                A = B
        if not connected():
            continue
        tested[k] += 1
        fixed = frozenset(EDGES) - G
        if any(len(closure(set(ab), fixed)) >= 5 for ab in fixed):
            continue
        assert k == 6
        if G in cycle:
            residual['cycle'] += 1
        else:
            assert G in tails, sorted(G)
            residual['tails'] += 1

assert tested == {5:1296, 6:3660}, tested
assert residual == {'cycle':60, 'tails':180}, residual
print(tested, residual)
