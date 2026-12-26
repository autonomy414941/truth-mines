"""Finite checks for TraceProjectors.md, using only Python's standard library."""
from fractions import Fraction as F
from math import gcd, prod, factorial, comb
from collections import Counter


def divides(d, n):
    return n % d == 0


def divs(n):
    return [d for d in range(1, n + 1) if divides(d, n)]


def kronecker(n, d):
    a = 1
    for p in range(2, d + 1):
        while d % p == 0:
            d //= p
            if n % p == 0:
                return 0
            if p == 2:
                a *= 1 if n % 8 in (1, 7) else -1
            else:
                a *= 1 if pow(n, (p - 1) // 2, p) == 1 else -1
    return a


def zagier(m, D):
    return sum(b * kronecker(D // (b*b), m // (b*b))
               for b in divs(m) if divides(b*b, m) and divides(b*b, D)
               and (D // (b*b)) % 4 in (0, 1))


def root(m, D):
    return sum(divides(4*m, x*x-D) for x in range(2*m))


def squarefree(m):
    return all(d == 1 or not divides(d*d, m) for d in divs(m))


def root_tests():
    for m in list(range(1, 65)) + [72, 81, 100, 125, 128, 144, 225, 256]:
        for D in range(-72, 76):
            if D % 4 not in (0, 1):
                continue
            assert root(m, D) == sum(zagier(m//d, D) for d in divs(m)
                                     if squarefree(d))
        for n in [1, 2, 4, 6, 8, 9, 12, 18, 24, 30, 36]:
            # Each (l,b) summand in the definition has period 4m.
            mean = F(sum(zagier(m, t*t-4*n) for t in range(4*m)), 4*m)
            # Coefficient of zeta(2z) sigma_{-z}(n) / zeta(1+z).
            def mu(d):
                if not squarefree(d):
                    return 0
                primes = sum(len(divs(t)) == 2 for t in divs(d))
                return (-1)**primes
            pred = sum(F(mu(m//(a*a*c)), m//(a*a*c))
                       for a in divs(m) for c in divs(gcd(m, n))
                       if divides(a*a*c, m))
            assert mean == pred, (m, n, mean, pred)
    print("All-prime root and mean identities OK")


def powers():
    hh = [6, 2, 3, 4, 5, 7]
    al = {h:F(2*h-1, 2) for h in hh}
    d = {h:prod(al[h]**2-al[i]**2 for i in hh if i != h) for h in hh}
    c = {h:al[6]*d[6]/(al[h]*d[h]) for h in hh}
    print("weight, coefficient", [(2*h, str(c[h])) for h in hh])
    for j in range(6):
        val = sum(c[h]*al[h]**(2*j+1) for h in hh)
        assert (val == 0) == (j < 5)
    for w in range(-13, 14):
        v = sum(c[h]*al[h]/(w*w-al[h]**2) for h in hh)
        assert v == al[6]*d[6]/prod(w*w-al[h]**2 for h in hh)
    for k in range(1, 31):
        W = list(range(k, -k-1, -2))
        lead = sum(F(1, prod(a-b for b in W if b != a))
                   for a in W if a > 0)
        j = (k-1)//2
        assert lead == F((-1)**j * comb(k-1, j), 2**k * factorial(k))
    print("Hyperbolic cancellation and residue identities OK")


def plethysm():
    # Full Satake evaluation in (8), and decomposition into normalized T_{p^j}.
    for k in range(1, 15):
        M = 15
        poly = [Counter() for _ in range(M+1)]
        poly[0][0] = 1
        for a in range(-k, k+1, 2):
            for i in range(1, M+1):
                for b, v in poly[i-1].items():
                    poly[i][a+b] += v
        for i, P in enumerate(poly):
            assert sum(P.values()) == comb(i+k, k)
            Q = Counter()
            for j in range(k*i, -1, -2):
                c = P[j] - P[j+2]
                assert c >= 0
                for a in range(-j, j+1, 2):
                    Q[a] += c
            assert Q == P
    print("All tested Hecke expansions OK")


if __name__ == "__main__":
    root_tests()
    powers()
    plethysm()
