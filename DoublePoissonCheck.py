"""Independent finite checks for TraceFrequency and DoublePoisson.
Run with Python 3 and SymPy. The independence and rank proofs are in the papers.
"""
from collections import Counter
from math import comb, gcd
from sympy import divisors, kronecker_symbol, primitive_root, primerange
from cmath import exp, pi


def phases(m):
    return [exp(2j * pi * a / m) for a in range(m)]


def units(m):
    return [(x, pow(x, -1, m)) for x in range(m) if gcd(x, m) == 1]


def kloosterman(a, b, c):
    z = phases(c)
    return sum(z[(a * u + b * v) % c] for u, v in units(c))


def group(m, n):
    # Evaluate the original discriminant clauses, before any Fourier grouping.
    values = [0] * (4 * m)
    for t in range(4 * m):
        delta = t * t - 4 * n
        for f in divisors(m):
            square = f * f
            if m % square or delta % square:
                continue
            d = delta // square
            if d % 4 in (0, 1):
                values[t] += f * int(kronecker_symbol(d, m // square))
    return values


def check_group():
    count = 0
    for n in (-2, 0, 1, 2, 3, 4, 12, 36, 60):
        zeros = {}
        for m in range(1, 65):
            values = group(m, n)
            zeros[m] = sum(values)
            assert sum(zeros[d] for d in divisors(m)) == 4 * m * sum(
                m % (d * d) == 0 and n % (m // (d * d)) == 0
                for d in divisors(m))
            z = phases(4 * m)
            for v in range(4 * m):
                lhs = sum(c * z[v * t % (4 * m)] for t, c in enumerate(values))
                rhs = 0
                if v % 4 == 0:
                    a = v // 4
                    rhs = 4 * sum(d * d * kloosterman(n, (a // (d * d)) ** 2,
                                                      m // (d * d))
                                  for d in divisors(m)
                                  if m % (d * d) == a % (d * d) == 0)
                assert abs(lhs - rhs) < 1e-7, (m, n, v, lhs, rhs)
                count += 1
    return count


def expanded(m, k, t, restricted=False):
    return Counter((x + y + t * pow(x, k, m) * yinv) % m
                   for x in range(m) if not restricted or gcd(x, m) == 1
                   for y, yinv in units(m))


def evaluate(m, counts):
    zz = phases(m)
    return sum(v * zz[u] for u, v in counts.items())


def check_moments():
    total = 0
    for p in primerange(11, 150):
        n = p - 1
        for k in range(3, 8):
            jobs = [j for j in range(1, n + 1) if
                    (k * j - n) * (k - 1) * (k - 2) > -n and k * j < n]
            if not jobs:
                continue
            for t in (1, 2, p - 3):
                for ell in range(3, k + 1):
                    values = expanded(p, ell, t)
                    for j in jobs:
                        d = n - (k - 2) * j
                        lhs = sum(v * pow(u, d, p) for u, v in values.items())
                        rhs = (comb(d, j) * comb(d - j, j) * pow(t, j, p)
                               if ell == k else 0)
                        assert (lhs - rhs) % p == 0
                        total += 1
    return total


def check_crt():
    total = 0
    for p, q in ((5, 7), (7, 11), (11, 13), (13, 17)):
        for t in (1, -2, 4):
            for k in range(2, 8):
                for restricted in (True, False):
                    lhs = evaluate(p*q, expanded(p*q, k, t, restricted))
                    rhs = evaluate(p, expanded(p, k, t * q**(k-2), restricted))
                    rhs *= evaluate(q, expanded(q, k, t * p**(k-2), restricted))
                    assert abs(lhs - rhs) < 1e-7
                    total += 1
    return total


def check_axis():
    total = 0
    for m in (7, 11, 13, 31, 41, 77, 121, 143, 341):
        for w in (1, 2, 5, -1):
            if gcd(m, w) != 1:
                continue
            z = phases(m)
            roots = [p for p in primerange(2, m+1) if m % p == 0]
            # Enumerate primitive characters as products of local characters.
            chars = [[1] * m]
            for p in roots:
                if m % (p*p) == 0 or p % 5 != 1:
                    chars = []
                    break
                g = int(primitive_root(p))
                ind = {pow(g, a, p): a for a in range(p-1)}
                chars = [[chi[x] * phases(5)[j * ind[x % p] % 5] if x % p else 0
                          for x in range(m)] for chi in chars for j in (1, 2, 3, 4)]
            lhs = sum(z[(y+w*pow(x, 5, m)*v) % m] for x in range(m)
                      for y, v in units(m))
            rhs = sum(chi[w % m].conjugate() *
                      sum(z[y]*chi[y] for y in range(m))**2 for chi in chars)
            assert abs(lhs - rhs) < 1e-6, (m, w, lhs, rhs)
            total += 1
    return total


if __name__ == "__main__":
    print("Grouped frequencies:", check_group())
    print("Prime moments:", check_moments())
    print("CRT:", check_crt())
    print("Fifth-power axis:", check_axis())
