# Test: for lambda with distinct parts, g(lambda,lambda,nu) >= K_{nu,lambda} for all nu  (Claim D consequence)
import sys, functools
from kron import partitions, chi, kron, zee
from math import factorial

@functools.lru_cache(maxsize=None)
def kostka(nu, mu):
    # number of SSYT of shape nu, content mu: remove horizontal strips
    mu = tuple(x for x in mu if x)
    if not mu:
        return 1 if not nu else 0
    k = mu[-1]; rest = mu[:-1]
    tot = 0
    nu = list(nu)
    def rec(i, left, cur):
        nonlocal tot
        if i == len(nu):
            if left == 0:
                tot += kostka(tuple(x for x in cur if x), rest)
            return
        lo = nu[i + 1] if i + 1 < len(nu) else 0
        for r in range(0, min(left, nu[i] - lo) + 1):
            rec(i + 1, left - r, cur + [nu[i] - r])
    rec(0, k, [])
    return tot

nmax = int(sys.argv[1])
for n in range(2, nmax + 1):
    bad = 0; tested = 0; tight = 0
    for lam in partitions(n):
        if len(set(lam)) != len(lam): continue
        for nu in partitions(n):
            K = kostka(nu, lam)
            if K == 0: continue
            g = kron(lam, lam, nu); tested += 1
            if g < K:
                bad += 1
                print("VIOLATION", lam, nu, g, K)
            if g == K: tight += 1
    print(n, "tested", tested, "violations", bad, "tight", tight, flush=True)
