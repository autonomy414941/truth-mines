# Claim D test: for a partition lam, the pointwise products f*g (f, g in S^lam, viewed as functions on
# lam-tabloids) span exactly the functions invariant under permutations of rows of equal length.
# Equivalent: the Gram matrix  Z([t],[t']) = P(t,t')^2  on classes of tabloids is nonsingular, where P is
# the orthogonal projector of M^lam onto S^lam.
import sys, itertools, time
import numpy as np
from kron import partitions
from qm import syts, perm_sign


def class_reps(lam):
    """tabloids of shape lam up to permutation of equal-length rows; as tuples row_of[k]"""
    n = sum(lam)
    a = len(lam)
    res = []
    row_of = [-1] * n
    counts = [0] * a

    def rec(k):
        if k == n:
            res.append(tuple(row_of)); return
        for i in range(a):
            if counts[i] >= lam[i]: continue
            # canonical form: among rows of equal length, an empty row may be opened only if the previous
            # row of the same length is already non-empty
            if counts[i] == 0 and i > 0 and lam[i - 1] == lam[i] and counts[i - 1] == 0: continue
            counts[i] += 1; row_of[k] = i
            rec(k + 1)
            counts[i] -= 1; row_of[k] = -1

    rec(0)
    return res


def gamma_order(lam):
    from math import factorial
    from collections import Counter
    g = 1
    for v, m in Counter(lam).items(): g *= factorial(m)
    return g


def eval_matrix(lam, reps):
    n = sum(lam)
    T = syts(lam)
    ncols = lam[0]
    E = np.zeros((len(T), len(reps)), dtype=np.int8)
    R = np.array(reps, dtype=np.int16)          # reps x n
    for r, t in enumerate(T):
        cols = [[k for k in range(n) if t[k][1] == c] for c in range(ncols)]
        val = np.ones(len(reps), dtype=np.int8)
        for col in cols:
            L = len(col)
            ents = sorted(col, key=lambda k: t[k][0])
            sub = R[:, ents]                     # rows assigned to the entries of this column
            # must be a permutation of 0..L-1
            ok = np.ones(len(reps), dtype=bool)
            srt = np.sort(sub, axis=1)
            ok &= (srt == np.arange(L)).all(axis=1)
            # sign of permutation: count inversions
            inv = np.zeros(len(reps), dtype=np.int16)
            for x in range(L):
                for y in range(x + 1, L):
                    inv += (sub[:, x] > sub[:, y])
            sg = np.where(inv % 2 == 0, 1, -1).astype(np.int8)
            val = np.where(ok, val * sg, 0).astype(np.int8)
        E[r] = val
    return E


def test(lam, verbose=True):
    reps = class_reps(lam)
    E = eval_matrix(lam, reps).astype(np.float64)
    G = E @ E.T                       # proportional to the Gram matrix of polytabloids
    Pm = E.T @ np.linalg.solve(G, E)  # |Gamma| * projector kernel restricted to representatives
    Z = Pm * Pm
    w = np.linalg.eigvalsh(Z)
    tol = 1e-9 * max(1.0, w[-1])
    rank = int((w > tol).sum())
    return len(reps), rank, w[0], w[-1], E.shape[0]


if __name__ == "__main__":
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    cap = int(sys.argv[3]) if len(sys.argv) > 3 else 6000
    for n in range(nmin, nmax + 1):
        for lam in partitions(n):
            from math import factorial
            sz = factorial(n)
            for l in lam: sz //= factorial(l)
            sz //= gamma_order(lam)
            if sz > cap:
                print(lam, "skipped, classes =", sz, flush=True); continue
            t0 = time.time()
            N, rank, wmin, wmax, f = test(lam)
            flag = "OK " if rank == N else "FAIL"
            print(f"{flag} {lam}: classes {N}, rank {rank}, f={f}, eig min {wmin:.3e} max {wmax:.3e}  [{time.time()-t0:.1f}s]", flush=True)
