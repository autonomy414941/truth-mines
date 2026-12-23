# Per-level test of the corner spectral sequence.
# Level N = number of cells outside the first row and column.  If the spectral sequence degenerates at the second
# page, the level-N piece Q(N) of S^lam (x) S^mu (for the corner weight) has character
#       sum_k (-1)^k [E_1^k at level N - k],
# where the E_1 terms are the Kostant terms of corner.py.  The script compares that prediction with the pieces
# computed directly (qm.refine with the corner weight, ties broken by a small generic perturbation).
# Usage: python3 levels.py nmax maxrows
import sys, random, runpy
from collections import defaultdict
args = sys.argv[1:]
sys.argv = [sys.argv[0], "0"]
mod = runpy.run_path("corner.py")
lr = mod["lr"]; kr = mod["kr"]; partitions = mod["partitions"]
from qm import refine

def e1_terms(lam, mu, nu):
    """dict (N, k) -> [E_1^k at level N : S^nu]"""
    n = sum(lam); lamm = lam[1:]; mum = mu[1:]
    out = defaultdict(int)
    for N in range(0, n + 1):
        m11 = N + lam[0] + mu[0] - n
        x = mu[0] - m11; y = lam[0] - m11
        if x < 0 or y < 0: continue
        for gamma in partitions(n - N):
            g = list(gamma) + [0] * (n + 2)
            for k in range(0, len(gamma) + 1):
                if g[k] - k != m11: continue
                gp = tuple(v for v in ([g[i] + 1 for i in range(k)] + g[k + 1:len(gamma) + 1]) if v > 0)
                for rho in partitions(N):
                    c1 = lr(gamma, rho, nu)
                    if c1 == 0: continue
                    s = 0
                    for sigma in partitions(x):
                        for tau in partitions(y):
                            c2 = lr(sigma, tau, gp)
                            if c2 == 0: continue
                            for rho1 in partitions(N):
                                c3 = lr(sigma, rho1, lamm)
                                if c3 == 0: continue
                                for rho2 in partitions(N):
                                    c4 = lr(tau, rho2, mum)
                                    if c4: s += c2 * c3 * c4 * kr(rho1, rho2, rho)
                    out[(N, k)] += c1 * s
    return out

def corner_weight(seed):
    def om(i, j):
        rnd = random.Random(seed * 1000003 + i * 1009 + j)
        return 10**7 * (1 if (i >= 2 and j >= 2) else 0) + rnd.randrange(1000)
    return om

nmax, maxrows = int(args[0]), int(args[1])
for n in range(2, nmax + 1):
    parts = [p for p in partitions(n) if len(p) <= maxrows]
    tested = 0; bad = 0; negpred = 0
    for lam in parts:
        for mu in parts:
            if mu > lam: continue
            res = refine(lam, mu, corner_weight(1))
            actual = defaultdict(int)
            for M, dec in res.items():
                N = sum(M[i][j] for i in range(1, len(M)) for j in range(1, len(M[0])))
                for nu, m in dec.items(): actual[(N, nu)] += m
            for nu in partitions(n):
                t = e1_terms(lam, mu, nu)
                for N in range(0, n + 1):
                    pred = sum((-1) ** k * t.get((N - k, k), 0) for k in range(0, n + 1))
                    tested += 1
                    if pred < 0: negpred += 1
                    if pred != actual.get((N, nu), 0):
                        bad += 1
                        if bad <= 6: print("  DIFF", lam, mu, nu, "level", N, "predicted", pred, "actual", actual.get((N, nu), 0))
    print("n", n, "level tests", tested, "differences", bad, "negative predictions", negpred, flush=True)
