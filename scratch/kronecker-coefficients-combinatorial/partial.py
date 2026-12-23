# Partial degeneration: weight omega0(i,j) independent of the layer k.  For each contingency matrix M (a x b),
# compute the GL(W)-weight multiplicities of A0[M] = (initial forms of U_a x U_b invariants with (i,j)-multidegree M).
import itertools, sys, time, random, pickle, os
import numpy as np
from collections import defaultdict
from hwv import *

def hw12_space(dims, margs):
    """U_a x U_b invariants (highest weight for directions 0 and 1 only) of weight margs (third = W-weight, any composition)."""
    cells, tabs = tables_with_margins(dims, margs)
    if not tabs:
        return cells, tabs, np.zeros((0, 0), dtype=np.int64)
    cellidx = {cl: i for i, cl in enumerate(cells)}
    rowsblocks = []
    for d in range(2):
        for r in range(dims[d] - 1):
            tm = [list(m) for m in margs]
            tm[d][r] += 1; tm[d][r + 1] -= 1
            if tm[d][r + 1] < 0: continue
            _, ttabs = tables_with_margins(dims, tuple(tuple(m) for m in tm))
            if not ttabs: continue
            tindex = {t: i for i, t in enumerate(ttabs)}
            block = np.zeros((len(ttabs), len(tabs)), dtype=np.int64)
            for col, t in enumerate(tabs):
                for cl in cells:
                    if cl[d] == r + 1 and t[cellidx[cl]] > 0:
                        cl2 = list(cl); cl2[d] = r
                        t2 = list(t)
                        t2[cellidx[cl]] -= 1
                        t2[cellidx[tuple(cl2)]] += 1
                        block[tindex[tuple(t2)], col] += t[cellidx[cl]]
            rowsblocks.append(block)
    if not rowsblocks:
        return cells, tabs, np.eye(len(tabs), dtype=np.int64)
    return cells, tabs, nullspace_mod(np.vstack(rowsblocks))

def matrix_of(t, cells, dims):
    a, b, c = dims
    M = [[0] * b for _ in range(a)]
    for cl, x in zip(cells, t):
        M[cl[0]][cl[1]] += x
    return tuple(tuple(r) for r in M)

def A0_dims(dims, lam, mu, omega0, p=P):
    """Returns dict M -> list over k (size of second layer, c=2) of dim A0[M]_{(n-k,k)}."""
    a, b, c = dims
    assert c == 2
    n = sum(lam)
    out = defaultdict(lambda: [0] * (n + 1))
    for k in range(n + 1):
        margs = (lam, mu, (n - k, k))
        cells, tabs, basis = hw12_space(dims, margs)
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
            out[Ms[order[cidx]]][k] += 1
            r += 1
    return out

def sl2_decomp(dimsk):
    """dimsk[k] = dim of weight (n-k,k) space; returns dict k -> multiplicity of V_{(n-k,k)} (k <= n/2)."""
    n = len(dimsk) - 1
    res = {}
    for k in range(n // 2 + 1):
        m = dimsk[k] - (dimsk[k - 1] if k > 0 else 0)
        if m: res[k] = m
    # sanity: symmetric
    assert all(dimsk[k] == dimsk[n - k] for k in range(n + 1)), dimsk
    return res

if __name__ == "__main__":
    dims = tuple(int(x) for x in sys.argv[1].split('x'))
    n = int(sys.argv[2])
    which = sys.argv[3] if len(sys.argv) > 3 else 'diag'
    a, b, c = dims
    random.seed(5)
    pert = {(i, j): random.random() * 1e-3 for i in range(1, a + 1) for j in range(1, b + 1)}
    if which == 'diag': omega0 = lambda i, j: i * j + pert[(i, j)]
    elif which == 'anti': omega0 = lambda i, j: -i * j + pert[(i, j)]
    for lam in partitions(n):
        if len(lam) > a: continue
        for mu in partitions(n):
            if len(mu) > b: continue
            L = lam + (0,) * (a - len(lam)); Mu = mu + (0,) * (b - len(mu))
            out = A0_dims(dims, L, Mu, omega0)
            if not out: continue
            print("lam=%s mu=%s" % (lam, mu))
            tot = defaultdict(int)
            for M in sorted(out, reverse=True):
                dec = sl2_decomp(out[M])
                for k, m in dec.items(): tot[k] += m
                print("    M=%s  char=%s  sl2: %s" % (M, out[M], dec))
            # check against Kronecker
            for k in range(n // 2 + 1):
                nu = (n - k, k) if k else (n,)
                assert tot[k] == kron(lam, mu, nu), (lam, mu, nu, tot[k], kron(lam, mu, nu))
