"""Enumerate all pure simplicial complexes (optionally closed manifolds) with a prescribed
(d+1)-regular facet-ridge graph, up to isomorphism.  Reuses the encoder of recon2."""
import os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import recon2
from recon2 import Enc, star_cuts, links_ok, fvec
from cx import relabel, dreadnaut_canon
from pysat.solvers import Cadical153
def make_nb(adj):
    return [[(v, adj[v].index(u)) for v in adj[u]] for u in range(len(adj))]
class GEnc(Enc):
    def __init__(self, nb, k, N):
        orig = recon2.dual_graph
        recon2.dual_graph = lambda F: nb
        try:
            super().__init__([tuple(range(k))] * len(nb), N)
        finally:
            recon2.dual_graph = orig
def complexes(adj, maxsol=500, manifold_only=True, N=None, time_limit=None):
    m = len(adj); k = len(adj[0]); d = k - 1
    if N is None:
        N = (m + (d + 2) * (d - 1)) // d
    nb = make_nb(adj)
    enc = GEnc(nb, k, N)
    x = enc.x
    solver = Cadical153(bootstrap_with=enc.cl)
    classes = {}
    nsol = 0; t0 = time.time()
    while nsol < maxsol:
        if time_limit and time.time() - t0 > time_limit:
            return classes, nsol, 'timeout'
        if not solver.solve():
            break
        model = set(l for l in solver.get_model() if l > 0)
        lab = [[next(l for l in range(N) if x[u][i][l] in model) for i in range(k)] for u in range(m)]
        sets = [frozenset(r) for r in lab]
        viol = [(u, w) for u in range(m) for w in range(u + 1, m) if w not in enc.adj[u] and len(sets[u] & sets[w]) >= k - 1]
        if viol:
            for (u, w) in viol:
                for c in enc.pair_clauses(u, w):
                    solver.add_clause(c)
            continue
        if manifold_only:
            cuts = star_cuts(enc, sets)
            if cuts:
                for c in cuts:
                    solver.add_clause(c)
                continue
        K = [tuple(sorted(r)) for r in lab]
        KK, nvK = relabel(K)
        h = dreadnaut_canon(KK, nvK)
        if h not in classes:
            classes[h] = dict(count=0, fvec=fvec(KK), links_ok=links_ok(KK), facets=KK)
        classes[h]['count'] += 1
        nsol += 1
        solver.add_clause([-x[u][i][lab[u][i]] for u in range(m) for i in range(k)])
    solver.delete()
    return classes, nsol, 'complete' if nsol < maxsol else 'capped'
def torus_grid(a, b):
    idx = lambda i, j: (i % a) * b + (j % b)
    return [[idx(i + 1, j), idx(i - 1, j), idx(i, j + 1), idx(i, j - 1)] for i in range(a) for j in range(b)]
def circulant(n, s, t):
    return [[(u + s) % n, (u - s) % n, (u + t) % n, (u - t) % n] for u in range(n)]
def simple4(adj):
    if not all(len(set(a)) == len(a) and u not in a for u, a in enumerate(adj)):
        return False
    seen = {0}; st = [0]
    while st:
        u = st.pop()
        for v in adj[u]:
            if v not in seen: seen.add(v); st.append(v)
    return len(seen) == len(adj)
if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'grid':
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        for a in range(3, hi + 1):
            for b in range(a, hi + 1):
                if a * b < lo or a * b > hi * hi: continue
                adj = torus_grid(a, b)
                if not simple4(adj): continue
                t = time.time()
                cl, ns, st = complexes(adj, maxsol=2000, time_limit=600)
                summ = [(c['fvec'], c['links_ok'], c['count']) for c in cl.values()]
                print('grid', a, b, 'classes', len(cl), 'labelings', ns, st, summ, f'{time.time()-t:.1f}s', flush=True)
    elif mode == 'circ':
        lo, hi = int(sys.argv[2]), int(sys.argv[3])
        for n in range(lo, hi + 1):
            for s in range(1, n // 2):
                for t in range(s + 1, (n + 1) // 2):
                    adj = circulant(n, s, t)
                    if not simple4(adj): continue
                    tt = time.time()
                    cl, ns, st = complexes(adj, maxsol=2000, time_limit=600)
                    if not cl: continue
                    summ = [(c['fvec'], c['links_ok'], c['count']) for c in cl.values()]
                    print('circ', n, s, t, 'classes', len(cl), 'labelings', ns, st, summ, f'{time.time()-tt:.1f}s', flush=True)
