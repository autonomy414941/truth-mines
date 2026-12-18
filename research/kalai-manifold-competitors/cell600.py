import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import deque, defaultdict
from cx import parse_lutz, relabel
from recon2 import run, links_ok, fvec
from t3 import aut_sizes
(name, F), = parse_lutz(sys.argv[1])
F, n = relabel(F)
print(name, fvec(F))
adj = defaultdict(set)
for f in F:
    for a, b in itertools.combinations(f, 2):
        adj[a].add(b); adj[b].add(a)
def far(s):
    dist = {s: 0}; dq = deque([s])
    while dq:
        x = dq.popleft()
        for y in adj[x]:
            if y not in dist:
                dist[y] = dist[x] + 1; dq.append(y)
    m = max(dist.values())
    return [v for v, d in dist.items() if d == m], m
ant = {}
for v in range(n):
    fs, m = far(v)
    assert len(fs) == 1, (v, fs, m)
    ant[v] = fs[0]
print('antipodal distance', m)
rep = {v: min(v, ant[v]) for v in range(n)}
Q = sorted({tuple(sorted(rep[v] for v in f)) for f in F})
print('quotient facets', len(Q), 'distinct-vertex facets', all(len(set(q)) == 4 for q in Q))
Qr, nq = relabel(Q)
print('RP3 quotient fvec', fvec(Qr), 'links ok', links_ok(Qr))
print('600-cell aut (G, M):', aut_sizes(F))
print('RP3 aut (G, M):', aut_sizes(Qr))
sols = run(Qr, manifold_only=True, maxsol=10, verbose=True)
print('RP3 competitors', [(s['fvec'], s['iso'], s['links_ok']) for s in sols])
