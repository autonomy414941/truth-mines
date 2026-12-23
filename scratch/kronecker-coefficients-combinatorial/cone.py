# For a weight order: compute in(R) up to degree N, its indecomposable elements, the facets of the cone they span,
# and test whether in(R)_n = cone ∩ lattice for n <= N.
import itertools, sys, time, random, pickle, os
import numpy as np
from fractions import Fraction
from hwv import *
from orders_scan import precompute, in_R

def indecomposables(S, N):
    gens = []
    allset = {n: set(S.get(n, ())) for n in range(1, N + 1)}
    for n in range(1, N + 1):
        for t in sorted(allset[n]):
            dec = False
            for g in gens:
                dg = sum(g)
                if dg < n:
                    r = tuple(x - y for x, y in zip(t, g))
                    if min(r) >= 0 and r in allset[n - dg]:
                        dec = True; break
            if not dec: gens.append(t)
    return gens

def rational_nullspace(A):
    """Nullspace of integer/Fraction matrix (list of rows), as list of Fraction vectors."""
    A = [[Fraction(x) for x in row] for row in A]
    rows = len(A); cols = len(A[0]) if A else 0
    piv = []; r = 0
    for c in range(cols):
        pr = None
        for i in range(r, rows):
            if A[i][c] != 0: pr = i; break
        if pr is None: continue
        A[r], A[pr] = A[pr], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        piv.append(c); r += 1
        if r == rows: break
    free = [c for c in range(cols) if c not in piv]
    basis = []
    for f in free:
        v = [Fraction(0)] * cols
        v[f] = Fraction(1)
        for ri, pc in enumerate(piv):
            v[pc] = -A[ri][f]
        basis.append(v)
    return basis

def facets_of_cone(gens):
    """Facets of the cone spanned by integer vectors gens (list of tuples). Brute force over (rank-1)-subsets
    is too slow in general; use scipy ConvexHull on a cross-section."""
    from scipy.spatial import ConvexHull
    G = np.array(gens, dtype=float)
    deg = G.sum(axis=1, keepdims=True)
    Pts = G / deg
    # affine hull
    c0 = Pts.mean(axis=0)
    U, s, Vt = np.linalg.svd(Pts - c0)
    rank = int((s > 1e-9).sum())
    B = Vt[:rank]
    Q = (Pts - c0) @ B.T
    hull = ConvexHull(Q)
    # each facet: set of generator indices on it -> recover exact integer normal via nullspace
    facets = set()
    for eq in hull.equations:
        on = [i for i in range(len(gens)) if abs(Q[i] @ eq[:-1] + eq[-1]) < 1e-7]
        facets.add(tuple(on))
    # linear span equations
    lin = rational_nullspace([list(g) for g in gens])  # vectors v with g.v = 0 for all g
    res = []
    for on in facets:
        ns = rational_nullspace([list(gens[i]) for i in on])
        # choose a normal not vanishing on all gens: ns has dim = len(lin)+1; pick vector in ns not in span(lin)
        cand = None
        for v in ns:
            vals = [sum(x * y for x, y in zip(v, g)) for g in gens]
            if any(x != 0 for x in vals):
                cand = v; break
        if cand is None: continue
        vals = [sum(x * y for x, y in zip(cand, g)) for g in gens]
        if all(x <= 0 for x in vals): cand = [-x for x in cand]
        # normalize to primitive integers
        from math import gcd
        den = 1
        for x in cand: den = den * x.denominator // gcd(den, x.denominator)
        iv = [int(x * den) for x in cand]
        g0 = 0
        for x in iv: g0 = gcd(g0, abs(x))
        iv = [x // g0 for x in iv]
        res.append(tuple(iv))
    return rank, res, lin

if __name__ == "__main__":
    dims = tuple(int(x) for x in sys.argv[1].split('x'))
    N = int(sys.argv[2])
    pat = eval(sys.argv[3])   # dict cell(0-indexed)->weight
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    data = precompute(dims, N)
    a, b, c = dims
    cells = [(i, j, k) for i in range(a) for j in range(b) for k in range(c)]
    random.seed(seed)
    omega = tuple(pat.get(cl, 0) for cl in cells)
    tb = tuple(random.random() for _ in cells)
    S = in_R(data, omega, tb)
    gens = indecomposables(S, N)
    name = lambda t: "+".join(("%d*" % x if x > 1 else "") + "".join(str(u + 1) for u in cells[i]) for i, x in enumerate(t) if x)
    print("indecomposables up to degree %d: %d" % (N, len(gens)))
    for g in gens: print("  deg %d: %s" % (sum(g), name(g)))
    sup = [i for i in range(len(cells)) if any(g[i] for g in gens)]
    print("support:", ["".join(str(u + 1) for u in cells[i]) for i in sup])
    rank, fac, lin = facets_of_cone(gens)
    print("rank of cone:", rank, " #facets:", len(fac))
    for f in fac:
        pos = " + ".join(("%d*" % f[i] if f[i] != 1 else "") + "t" + "".join(str(u + 1) for u in cells[i]) for i in range(len(cells)) if f[i] > 0)
        neg = " + ".join(("%d*" % -f[i] if f[i] != -1 else "") + "t" + "".join(str(u + 1) for u in cells[i]) for i in range(len(cells)) if f[i] < 0)
        print("   %s >= %s" % (pos or "0", neg or "0"))
    if lin:
        print("linear equations on the span:", len(lin))
        for v in lin: print("   ", [str(x) for x in v])
