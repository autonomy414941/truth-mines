import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import networkx as nx
from cx import parse_lutz, relabel, dual_graph
from cand_peripheral import candidates
def analyse(F, H):
    nb = dual_graph(F); m = len(F)
    Hs = set(H)
    g = nx.Graph([(u, v) for u in H for v, _ in nb[u] if v in Hs and u < v])
    planar, _ = nx.check_planarity(g)
    conn3 = nx.node_connectivity(g) if len(g) > 3 else None
    apex = {}
    for u in H:
        out = [i for i, (v, _) in enumerate(nb[u]) if v not in Hs]
        assert len(out) == 1
        # slot i: vertex of facet u opposite ridge i -> need cx convention
        apex[u] = out[0]
    return planar, conn3
def apexes(F, H):
    Hs = set(H); nb = dual_graph(F)
    res = {}
    for u in H:
        for (v, j) in nb[u]:
            if v not in Hs:
                ridge = set(F[u]) & set(F[v])
                res[u] = (set(F[u]) - ridge).pop()
    return res
def region_euler(F, H):
    faces = set()
    for u in H:
        f = F[u]
        for k in range(1, 5):
            for c in itertools.combinations(sorted(f), k):
                faces.add(c)
    from collections import Counter
    c = Counter(len(x) for x in faces)
    return [c[1], c[2], c[3], c[4]], c[1] - c[2] + c[3] - c[4]
def boundary_surface(F, H):
    Hs = set(H); nb = dual_graph(F); tri = []
    for u in H:
        for (v, j) in nb[u]:
            if v not in Hs:
                tri.append(tuple(sorted(set(F[u]) & set(F[v]))))
    verts = {x for t in tri for x in t}
    edges = {e for t in tri for e in itertools.combinations(t, 2)}
    return len(verts), len(edges), len(tri), len(verts) - len(edges) + len(tri)
if __name__ == '__main__':
    want = set(sys.argv[2:])
    for name, F in parse_lutz(sys.argv[1]):
        if want and name not in want: continue
        Fr, n = relabel(F)
        ex = candidates(Fr, maxextra=50)
        if not ex: continue
        print(name, 'n', n, 'facets', len(Fr), 'extra', len(ex))
        for H in ex[:6]:
            pl, c3 = analyse(Fr, H)
            ap = apexes(Fr, H)
            from collections import Counter
            print('  |H|', len(H), 'planar', pl, 'conn', c3, 'apex-dist', sorted(Counter(ap.values()).values(), reverse=True),
                  'region f,chi', region_euler(Fr, H), 'bdry (v,e,t,chi)', boundary_surface(Fr, H))
