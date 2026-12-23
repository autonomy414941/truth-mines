# Check of the bound  d(M, nu) <= min(LRcol_M(nu), LRrow_M(nu))  for the pieces Q_M of the leading-block
# filtration of S^lam (x) S^mu, for several strictly supermodular weights.
#
# LRcol_M(nu) = <s_nu, prod_j s_{B_j / B_{j-1}}>, B_j = sum of the first j columns of M (zero unless all B_j
# are partitions); LRrow_M is the same for the transposed matrix.  The proof of the bound is in the notes:
# the one-sided filtration of S^lam (x) M^mu is the Littlewood-Richardson chain decomposition for every
# strictly supermodular weight.
# Usage: python3 skbound.py nmax maxrows
import sys, random, functools
from fractions import Fraction
from collections import defaultdict
from qm import refine
from kron import partitions, chi, zee

@functools.lru_cache(maxsize=None)
def lr(alpha, gamma, beta):
    """Littlewood-Richardson coefficient <s_alpha s_gamma, s_beta> via characters of S_k x S_m."""
    k = sum(alpha); m = sum(gamma)
    if k + m != sum(beta): return 0
    tot = Fraction(0)
    for rho in partitions(k):
        ca = chi(alpha, rho)
        if ca == 0: continue
        for sig in partitions(m):
            cg = chi(gamma, sig)
            if cg == 0: continue
            tot += Fraction(ca * cg * chi(beta, tuple(sorted(rho + sig, reverse=True))), zee(rho) * zee(sig))
    assert tot.denominator == 1
    return int(tot)

def norm(p):
    return tuple(x for x in p if x)

def is_part(p):
    return all(p[i] >= p[i + 1] for i in range(len(p) - 1))

def skew(beta, alpha):
    """s_{beta/alpha} as dict gamma -> coefficient"""
    m = sum(beta) - sum(alpha)
    return {g: c for g in partitions(m) for c in [lr(norm(alpha), g, norm(beta))] if c}

def mult(f, g):
    out = defaultdict(int)
    for a, ca in f.items():
        for b, cb in g.items():
            for c in partitions(sum(a) + sum(b)):
                x = lr(a, b, c)
                if x: out[c] += ca * cb * x
    return dict(out)

def lrcol(M):
    a = len(M); b = len(M[0])
    prev = tuple([0] * a)
    f = {(): 1}
    for j in range(b):
        cur = tuple(prev[i] + M[i][j] for i in range(a))
        if not is_part(cur): return {}
        f = mult(f, skew(cur, prev))
        prev = cur
    return f

def transpose(M):
    return tuple(zip(*M))

def mk(kind, seed):
    def om(i, j):
        rnd = random.Random(seed * 1000003 + i * 1009 + j)
        eps = rnd.randrange(1000); K = 10**7
        if kind == 'prod': return K * i * j + eps
        if kind == 'exp': return K * 3 ** (i + j) + eps
        if kind == 'negsq': return K * (-(i - j) ** 2 * 3 + 20 * (i + j)) + eps
    return om

nmax = int(sys.argv[1]); maxrows = int(sys.argv[2])
for n in range(2, nmax + 1):
    parts = [p for p in partitions(n) if len(p) <= maxrows]
    tested = 0; tight = 0; slack = 0; viol = 0; slack_ex = None
    for lam in parts:
        for mu in parts:
            if mu > lam: continue
            for kind in ('prod', 'exp', 'negsq'):
                for seed in (1, 2):
                    r = refine(lam, mu, mk(kind, seed))
                    for M, dec in r.items():
                        c1 = lrcol(M); c2 = lrcol(transpose(M))
                        nus = set(dec) | (set(c1) & set(c2))
                        for nu in nus:
                            d = dec.get(nu, 0); bnd = min(c1.get(nu, 0), c2.get(nu, 0))
                            tested += 1
                            if d > bnd:
                                viol += 1; print("VIOLATION", lam, mu, kind, seed, M, nu, d, bnd)
                            elif d == bnd: tight += 1
                            else:
                                slack += 1
                                if slack_ex is None: slack_ex = (lam, mu, kind, seed, M, nu, d, bnd)
    print("n", n, "tested", tested, "violations", viol, "tight", tight, "slack", slack, "first slack", slack_ex, flush=True)
