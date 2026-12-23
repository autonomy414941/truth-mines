# Numerical check of the Euler-characteristic ("corner") formula predicted by the spectral sequence of the
# degeneration that separates the corner cell (1,1):
#
#   g(lam, mu, nu) = sum_{k>=0} (-1)^k sum_{N} sum_{gamma |- n-N, gamma_{k+1}-k = m11} sum_{rho |- N}
#                    c^{nu}_{gamma, rho} * sum_{sigma, tau} c^{gamma+}_{sigma, tau}
#                    * sum_{rho1, rho2 |- N} g(rho1, rho2, rho) c^{lam-}_{sigma, rho1} c^{mu-}_{tau, rho2}
#
# with m11 = N + lam_1 + mu_1 - n (possibly negative when k > 0), lam- = lam without its first part, mu- likewise,
# gamma+ = (gamma_1+1, ..., gamma_k+1, gamma_{k+2}, ...)   (Kostant's theorem for the unipotent radical of the
# stabiliser of a line).  The term k = 0 alone is the stable (Murnaghan-Littlewood type) expression.
# Usage: python3 corner.py nmax
import sys, functools
from fractions import Fraction
from kron import partitions, chi, zee, kron

@functools.lru_cache(maxsize=None)
def lr(alpha, gamma, beta):
    k = sum(alpha); m = sum(gamma)
    if k + m != sum(beta): return 0
    if k == 0: return 1 if gamma == beta else 0
    if m == 0: return 1 if alpha == beta else 0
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

@functools.lru_cache(maxsize=None)
def kr(a, b, c):
    if sum(a) == 0: return 1
    return kron(a, b, c)

def corner(lam, mu, nu, only_k0=False):
    n = sum(lam)
    lamm = lam[1:]; mum = mu[1:]
    total = 0; k0 = 0
    for N in range(0, n + 1):
        m11 = N + lam[0] + mu[0] - n
        x = mu[0] - m11; y = lam[0] - m11          # m11 may be negative for k > 0
        if x < 0 or y < 0: continue
        for gamma in partitions(n - N):
            g = list(gamma) + [0] * (n + 2)
            for k in range(0, len(gamma) + 1):
                if g[k] - k != m11: continue
                gp = tuple(v for v in ([g[i] + 1 for i in range(k)] + g[k + 1:len(gamma) + 1]) if v > 0)
                assert sum(gp) == x + y
                inner = 0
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
                                    if c4 == 0: continue
                                    s += c2 * c3 * c4 * kr(rho1, rho2, rho)
                    inner += c1 * s
                total += (-1) ** k * inner
                if k == 0: k0 += inner
    return total, k0

nmax = int(sys.argv[1])
for n in range(1, nmax + 1):
    bad = 0; tested = 0; k0_exact = 0; k0_excess = 0
    for lam in partitions(n):
        for mu in partitions(n):
            if mu > lam: continue
            for nu in partitions(n):
                t, k0 = corner(lam, mu, nu)
                g = kron(lam, mu, nu)
                tested += 1
                if t != g:
                    bad += 1
                    if bad <= 5: print("MISMATCH", lam, mu, nu, "formula", t, "g", g)
                if k0 == g: k0_exact += 1
                else:
                    k0_excess += 1
                    assert k0 > g
    print("n", n, "triples", tested, "mismatches", bad, "| k=0 term alone exact in", k0_exact, "too large in", k0_excess, flush=True)
