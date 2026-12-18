"""3-torus quotients of periodic Delaunay triangulations of tetrahedrally close-packed
structures (A15), whose edges have degree 5 or 6 only (dual graph girth >= 5)."""
import os, sys, itertools, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.spatial import Delaunay
from collections import Counter
from cx import relabel
from recon2 import run, links_ok, fvec
A15 = [(0, 0, 0), (.5, .5, .5), (.25, 0, .5), (.75, 0, .5), (.5, .25, 0), (.5, .75, 0), (0, .5, .25), (0, .5, .75)]
def periodic_delaunay(base, M):
    """base: fractional coords in the unit cube (lattice Z^3); M: integer 3x3 matrix whose rows span
    the quotient sublattice. Returns facets on vertices (orbit, coset)."""
    M = np.array(M); Minv = np.linalg.inv(M)
    pts, lab = [], []
    R = int(np.abs(M).sum(axis=0).max()) + 2
    for t in itertools.product(range(-R, R + 1), repeat=3):
        for k, b in enumerate(base):
            pts.append(np.array(b) + np.array(t)); lab.append((k, t))
    pts = np.array(pts)
    tri = Delaunay(pts)
    def coset(t):
        c = np.floor(np.array(t) @ Minv + 1e-9)        # coordinates in sublattice basis
        r = np.array(t) - c @ M
        return tuple(int(round(x)) for x in r)
    facets = set()
    for s in tri.simplices:
        cen = pts[s].mean(axis=0) @ Minv
        if np.all(cen >= -1e-9) and np.all(cen < 1 - 1e-9):
            f = tuple(sorted((lab[i][0], coset(lab[i][1])) for i in s))
            facets.add(f)
    return sorted(facets)
def check(F):
    ok = all(len(set(f)) == 4 for f in F) and len(set(map(frozenset, F))) == len(F)
    rid = Counter(r for f in F for r in itertools.combinations(f, 3))
    ok = ok and all(c == 2 for c in rid.values())
    return ok
if __name__ == '__main__':
    import json
    Ms = json.loads(sys.argv[1])
    for M in Ms:
        t = time.time()
        F = periodic_delaunay(A15, M)
        if not check(F):
            print(M, 'not a simplicial pseudomanifold', len(F), flush=True); continue
        Fr, n = relabel(F)
        ed = Counter(e for f in Fr for e in itertools.combinations(f, 2))
        degs = Counter(ed.values())
        print(M, 'fvec', fvec(Fr), 'links_ok', links_ok(Fr), 'edge degrees', dict(degs), flush=True)
        if not links_ok(Fr): continue
        sols = run(Fr, manifold_only=True, maxsol=10, verbose=True)
        print(M, 'competitors', [(s['fvec'], s['iso'], s['links_ok']) for s in sols], f'{time.time()-t:.0f}s', flush=True)
