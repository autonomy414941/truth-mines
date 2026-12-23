# Is the piece Q_M of S^lam (x) S^mu the intersection of the two one-sided pieces?
#
#   Q'_M  = leading-block piece of S^lam (x) M^mu   (columns: product of skew Specht modules)
#   Q''_M = leading-block piece of M^lam (x) S^mu   (rows)
#   Q_M   = leading-block piece of S^lam (x) S^mu,  always contained in Q'_M /\ Q''_M.
# The script compares dim Q_M with dim (Q'_M /\ Q''_M) for every block M.
# Usage: python3 inter.py nmin nmax maxrows [kind]      kind in prod, exp, negsq (weight family)
import sys, random
import numpy as np
from collections import defaultdict
from qm import specht_matrix, rref_mod, P
from kron import partitions

def mk(kind, seed):
    def om(i, j):
        rnd = random.Random(seed * 1000003 + i * 1009 + j)
        eps = rnd.randrange(1000); K = 10**7
        if kind == 'prod': return K * i * j + eps
        if kind == 'exp': return K * 3 ** (i + j) + eps
        if kind == 'negsq': return K * (-(i - j) ** 2 * 3 + 20 * (i + j)) + eps
    return om

def rank_mod(A):
    if A.shape[0] == 0: return 0
    R, piv = rref_mod(A.copy())
    return len(piv)

def pieces(Hmat, order, colM):
    """leading-block pieces of the row space of Hmat: dict M -> matrix (rows = leading components, all columns kept
    in the sorted order but zero outside the block)"""
    R, piv = rref_mod(Hmat[:, order].copy())
    out = defaultdict(list)
    blk = [colM[c] for c in order]
    blk_arr = {}
    for M in set(blk):
        blk_arr[M] = np.array([1 if x == M else 0 for x in blk], dtype=np.int64)
    for r, c in enumerate(piv):
        M = blk[c]
        out[M].append(R[r] * blk_arr[M])
    return {M: np.array(v, dtype=np.int64) for M, v in out.items()}

def analyse(lam, mu, omega):
    a, b = len(lam), len(mu)
    wA, EA = specht_matrix(lam)
    wB, EB = specht_matrix(mu)
    NA, NB = len(wA), len(wB)
    def Mof(u, v):
        M = [[0] * b for _ in range(a)]
        for x, y in zip(u, v): M[x][y] += 1
        return tuple(tuple(r) for r in M)
    colM = [Mof(u, v) for u in wA for v in wB]
    wt = {M: sum(omega(i + 1, j + 1) * M[i][j] for i in range(a) for j in range(b)) for M in set(colM)}
    assert len(set(wt.values())) == len(wt)
    order = sorted(range(NA * NB), key=lambda c: -wt[colM[c]])
    H = np.kron(EA, EB)
    H1 = np.kron(EA, np.eye(NB, dtype=np.int64))
    H2 = np.kron(np.eye(NA, dtype=np.int64), EB)
    Q = pieces(H, order, colM); Q1 = pieces(H1, order, colM); Q2 = pieces(H2, order, colM)
    res = {}
    for M in set(colM):
        d = Q[M].shape[0] if M in Q else 0
        if M in Q1 and M in Q2:
            r1 = Q1[M].shape[0]; r2 = Q2[M].shape[0]
            r12 = rank_mod(np.vstack([Q1[M], Q2[M]]))
            inter = r1 + r2 - r12
        else:
            inter = 0
        if d or inter: res[M] = (d, inter)
    return res

if __name__ == "__main__":
    nmin, nmax, maxrows = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    kind = sys.argv[4] if len(sys.argv) > 4 else 'prod'
    for n in range(nmin, nmax + 1):
        parts = [p for p in partitions(n) if len(p) <= maxrows]
        for lam in parts:
            for mu in parts:
                if mu > lam: continue
                res = analyse(lam, mu, mk(kind, 1))
                bad = {M: v for M, v in res.items() if v[0] != v[1]}
                dl = len(set(lam)) == len(lam); dm = len(set(mu)) == len(mu)
                tag = "distinct" if (dl and dm) else ("semi" if (dl or dm) else "repeated")
                tot = sum(v[1] for v in res.values()); dimH = sum(v[0] for v in res.values())
                print(lam, mu, tag, "dim", dimH, "sum of intersections", tot, "EQUAL" if not bad else "DIFFER " + str(bad), flush=True)
