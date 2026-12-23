# Layer-independent degeneration for c layers (W = C^c): GL(W)-characters of the pieces A_0[M], decomposed into
# Schur functions of c variables.  Usage: python3 partial_c.py AxBxC nmax
import itertools, sys, random
import numpy as np
from collections import defaultdict
from hwv import *
from partial import hw12_space, matrix_of

def compositions(n, c):
    if c == 1:
        yield (n,); return
    for x in range(n + 1):
        for rest in compositions(n - x, c - 1): yield (x,) + rest

def kostka(lam, wt):
    """number of SSYT of shape lam and content wt (brute force)"""
    from sym3k import ssyt
    return len(ssyt(tuple(x for x in lam if x), tuple(wt)))

def schur_decomp(chi, n, c):
    """chi: dict weight(tuple, len c) -> dim, symmetric; returns dict partition -> multiplicity"""
    chi = dict(chi)
    res = {}
    parts = sorted([p + (0,) * (c - len(p)) for p in partitions(n) if len(p) <= c], reverse=True)
    for lam in parts:   # decreasing lex order = compatible with dominance
        m = chi.get(lam, 0)
        if m:
            res[tuple(x for x in lam if x)] = m
            for mu in parts:
                k = kostka(lam, mu)
                if k:
                    for perm in set(itertools.permutations(mu)):
                        chi[perm] = chi.get(perm, 0) - m * k
    assert all(v == 0 for v in chi.values()), ("not symmetric / leftover", {k: v for k, v in chi.items() if v})
    return res

def A0_chars(dims, lam, mu, omega0, p=P):
    a, b, c = dims
    n = sum(lam)
    out = defaultdict(dict)
    for w in compositions(n, c):
        cells, tabs, basis = hw12_space(dims, (lam, mu, w))
        if basis.shape[0] == 0: continue
        Ms = [matrix_of(t, cells, dims) for t in tabs]
        wt = lambda M: sum(omega0(i + 1, j + 1) * M[i][j] for i in range(a) for j in range(b))
        order = sorted(range(len(tabs)), key=lambda i: (wt(Ms[i]), Ms[i]), reverse=True)
        Mat = basis[:, order].copy() % p
        rows, cols = Mat.shape
        r = 0
        for cidx in range(cols):
            if r >= rows: break
            nz = np.nonzero(Mat[r:, cidx])[0]
            if len(nz) == 0: continue
            pr = r + nz[0]
            if pr != r: Mat[[r, pr]] = Mat[[pr, r]]
            inv = pow(int(Mat[r, cidx]), p - 2, p)
            Mat[r] = (Mat[r] * inv) % p
            for o in np.nonzero(Mat[:, cidx])[0]:
                if o != r: Mat[o] = (Mat[o] - Mat[o, cidx] * Mat[r]) % p
            M = Ms[order[cidx]]
            out[M][w] = out[M].get(w, 0) + 1
            r += 1
    return out

if __name__ == "__main__":
    dims = tuple(int(x) for x in sys.argv[1].split('x'))
    nmax = int(sys.argv[2]); nmin = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    a, b, c = dims
    random.seed(5)
    pert = {(i, j): random.random() * 1e-3 for i in range(1, a + 1) for j in range(1, b + 1)}
    omega0 = lambda i, j: i * j + pert[(i, j)]
    for n in range(nmin, nmax + 1):
        for lam in partitions(n):
            if len(lam) > a: continue
            for mu in partitions(n):
                if len(mu) > b: continue
                L = lam + (0,) * (a - len(lam)); Mu = mu + (0,) * (b - len(mu))
                out = A0_chars(dims, L, Mu, omega0)
                if not out: continue
                print("lam=%s mu=%s" % (lam, mu))
                tot = defaultdict(int)
                for M in sorted(out, reverse=True):
                    try:
                        dec = schur_decomp(out[M], n, c)
                    except AssertionError as e:
                        print("    M=%s  NOT GL-symmetric: %s" % (M, str(e)[:200])); continue
                    for nu, m in dec.items(): tot[nu] += m
                    print("    M=%s  dim=%d  schur: %s" % (M, sum(out[M].values()), dec))
                for nu in partitions(n):
                    if len(nu) <= c: assert tot.get(nu, 0) == kron(lam, mu, nu), (lam, mu, nu, tot.get(nu, 0), kron(lam, mu, nu))
        print("n=%d done, all totals equal Kronecker coefficients" % n, flush=True)
