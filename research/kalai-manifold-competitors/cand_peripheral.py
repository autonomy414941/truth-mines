"""Count 'candidate stars' in the facet-ridge graph of a closed pseudomanifold of dim d:
nonempty connected node sets H with every node of H having exactly d neighbours in H.
Every vertex star is one; report candidates that are not vertex stars."""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cx import parse_lutz, relabel, dual_graph
from pysat.solvers import Cadical153
def candidates(F, maxextra=20, peripheral=True):
    d = len(F[0]) - 1
    nb = dual_graph(F)
    m = len(F)
    N = [[v for v, _ in nb[u]] for u in range(m)]
    y = lambda u: u + 1
    s = Cadical153()
    for u in range(m):
        s.add_clause([-y(u)] + [-y(v) for v in N[u]])          # not all d+1 neighbours
        for a, b in itertools.combinations(N[u], 2):           # at most one neighbour missing
            s.add_clause([-y(u), y(a), y(b)])
    s.add_clause([y(u) for u in range(m)])
    verts = sorted({x for f in F for x in f})
    stars = {x: frozenset(u for u in range(m) if x in F[u]) for x in verts}
    for x, S in stars.items():
        s.add_clause([-y(u) for u in S] + [y(u) for u in range(m) if u not in S])
    extra = []
    while len(extra) < maxextra and s.solve():
        mod = s.get_model()
        H = {u for u in range(m) if mod[u] > 0}
        # components
        comp = []; seen = set()
        for u in H:
            if u in seen: continue
            C = {u}; st = [u]; seen.add(u)
            while st:
                a = st.pop()
                for b in N[a]:
                    if b in H and b not in seen:
                        seen.add(b); C.add(b); st.append(b)
            comp.append(C)
        if len(comp) > 1:
            for C in comp:
                bd = {b for a in C for b in N[a] if b not in C}
                u0 = next(iter(C))
                for D in comp:
                    if D is C: continue
                    w0 = next(iter(D))
                    s.add_clause([-y(u0), -y(w0)] + [y(b) for b in bd])
            continue
        if peripheral:
            Hc = [u for u in range(m) if u not in H]
            comp2 = []; seen = set()
            for u in Hc:
                if u in seen: continue
                C = {u}; st = [u]; seen.add(u)
                while st:
                    a = st.pop()
                    for b in N[a]:
                        if b not in H and b not in seen:
                            seen.add(b); C.add(b); st.append(b)
                comp2.append(C)
            if len(comp2) > 1:
                for C in comp2:
                    bd = {b for a in C for b in N[a] if b not in C}
                    u0 = next(iter(C))
                    for D in comp2:
                        if D is C: continue
                        w0 = next(iter(D))
                        s.add_clause([y(u0), y(w0)] + [-y(b) for b in bd])
                continue
            if not Hc:
                s.add_clause([-y(u) for u in H]); continue
        extra.append(sorted(H))
        s.add_clause([-y(u) for u in H] + [y(u) for u in range(m) if u not in H])
    s.delete()
    return extra
if __name__ == '__main__':
    import time
    from multiprocessing import Pool
    def work(item):
        name, F = item
        Fr, n = relabel(F)
        return name, n, len(Fr), candidates(Fr)
    items = []
    for p in sys.argv[2:]:
        items += parse_lutz(p)
    t0 = time.time(); tot = 0; bad = 0
    with Pool(int(sys.argv[1])) as pool:
        for k, (name, n, m, ex) in enumerate(pool.imap_unordered(work, items, chunksize=32)):
            tot += 1
            if ex:
                bad += 1
                if bad <= 30: print('EXTRA', name, n, m, len(ex), [len(h) for h in ex], flush=True)
            if (k + 1) % 20000 == 0: print('progress', k + 1, 'with-extra-candidates', bad, f'{time.time()-t0:.0f}s', flush=True)
    print('done', tot, 'with-extra-candidates', bad, f'{time.time()-t0:.0f}s', flush=True)
