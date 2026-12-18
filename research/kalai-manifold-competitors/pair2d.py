import os, sys, subprocess, re
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from surfparse import parse_lex
from cx import relabel, dual_graph
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
L = dict(parse_lex(sys.argv[1]))
a, b = sys.argv[2], sys.argv[3]
A, _ = relabel(L[a]); B, _ = relabel(L[b])
def G(F):
    nb = dual_graph(F); return nx.Graph([(u, v) for u in range(len(F)) for v, _ in nb[u] if u < v])
GA, GB = G(A), G(B)
gm = GraphMatcher(GA, GB)
best = None
for iso in gm.isomorphisms_iter():
    # vertex stars of B pulled back to A's facet indices
    starsA = {frozenset(u for u in range(len(A)) if x in A[u]) for x in set(sum(map(list, A), []))}
    starsB = {frozenset(u for u in range(len(B)) if x in B[u]) for x in set(sum(map(list, B), []))}
    inv = {v: u for u, v in iso.items()}
    pb = {frozenset(inv[v] for v in S) for S in starsB}
    common = len(starsA & pb)
    if best is None or common > best[0]:
        best = (common, iso, starsA, pb)
common, iso, sA, sB = best
print('facets', len(A), 'vertices', len(sA), len(sB), 'common stars', common)
print('A-only stars', [sorted(s) for s in sA - sB])
print('B-only stars', [sorted(s) for s in sB - sA])
print('A facets', A)
