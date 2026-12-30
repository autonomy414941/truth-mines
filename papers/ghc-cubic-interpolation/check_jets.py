"""Exact integer tests for jet costs and lower-degree interpolation."""

from math import comb, factorial
from fractions import Fraction


def check(test, data):
    if not test:
        raise ArithmeticError(data)


def count(i, rho):
    lo, hi = 0, 1
    while comb(hi + i, i) <= rho:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if comb(mid + i, i) <= rho:
            lo = mid
        else:
            hi = mid
    return hi


def cost(n, i, beta):
    # ceil(n-i*beta) = n - floor(i*beta)
    q = n - (i * beta) // 1
    return comb(i + q - 1, i) if q > 0 else 0


def jet(n, i, rho):
    return 1 + ((i - 2) * n + 2 * count(i, rho)) // i


def shifts(d, k, rho):
    R = d * (count(d, rho) + 1)
    B, s = min((j * k + (count(j, rho) - 1) * max(d - 2, j), j)
               for j in range(1, d + 1))
    return R, max(B, d - 2), s


def row(d, c, s=0):
    n = 2 * (c - s) + 1
    N = d * (c + 1) - 1
    rho = (n + 1) * (N - n)
    E = (c - s + 1) * d - n - 1
    k, i = min((jet(n, l, rho), l) for l in range(2, d + 1))
    R, B, j = shifts(d, k, rho)
    return (d, c, i, j, k, R, B, E, E - R - B)

def test_shifts():
    trials = 0
    for d in range(3, 19):
        for i in range(2, d + 1):
            for n in range(5, 151, 3):
                for rho in (1, 5, n, n * n, n ** 3, n ** i // factorial(i) + 1):
                    u = count(i, rho)
                    check(comb(u + i - 1, i) <= rho < comb(u + i, i), (i, rho, u))
                    if u < n:
                        beta = Fraction(n - u, i) - Fraction(1, 2 * i)
                        check(cost(n, i, beta) > rho, (n, i, rho, beta))
                    k = jet(n, i, rho)
                    width = Fraction(n * (i - 2) + 2 * u, i)
                    check(k - 1 <= width < k, (i, k, width))
                    R, B, j = shifts(d, k, rho)
                    check(B <= d * (k + count(d, rho) - 1), (d, B))
                    check(R + B <= (i - 2) * n + (d + 2 + max(d - 2, i)) * u + 2 * d + i,
                          (d, i, rho, n, R, B))
                    trials += 1
    print("Verified", trials, "shift and spectral thresholds.")


def test_table():
    tab = [(3, 1000, 3, 3, 820, 687, 3141, 1001),
           (4, 1000, 3, 3, 859, 392, 3435, 2002),
           (5, 10000, 3, 3, 7688, 735, 27654, 30003),
           (6, 10000, 3, 3, 7791, 534, 30109, 40004),
           (7, 1000, 3, 4, 928, 217, 4322, 5005),
           (12, 100, 4, 5, 124, 120, 890, 1010)]
    for t in tab:
        actual = row(t[0], t[1])
        check(t == actual[:-1], actual)
        print("d, c, i, j, k, R, B, E, margin", *actual)


def test_cost():
    from itertools import combinations_with_replacement
    trials = 0
    for n in range(1, 8):
        for exps in combinations_with_replacement(range(2, 10), n):
            # For sum x_j^a_j test the predicted jet cost at the
            # exponent sum(1/a_j). In the family of perturbations
            # of weight >=1, monomials of degree i in the variables
            # of exponent > i alone already pay the predicted cost.
            beta = sum(Fraction(1, a) for a in exps)
            for i in range(2, max(exps) + 1):
                v = sum(1 for a in exps if a > i)
                check(cost(n, i, beta) <= comb(i + v - 1, i), (exps, i))
            trials += 1
    print("Verified jet terms for", trials, "diagonal exponent lists.")


def test_grids():
    # Use the flat monomial model (x^i,y^i)^k with an extra variable z.
    # A degree t monomial gives a basis element exactly when its x,y
    # exponents have sum of integer quotients by i less than k.
    trials = 0
    for i in range(1, 12):
        for k in range(1, 15):
            socle = (k + 1) * i - 2
            terms = [a + b for a in range(i * k) for b in range(i * k)
                     if a // i + b // i < k]
            check(len(terms) == i * i * comb(k + 1, 2), (i, k))
            check(max(terms) == socle and terms.count(socle) == k, (i, k))
            trials += 1
    print("Verified sharp shifts for", trials, "powers of grid ideals.")


if __name__ == '__main__':
    test_cost()
    test_grids()
    test_shifts()
    test_table()
