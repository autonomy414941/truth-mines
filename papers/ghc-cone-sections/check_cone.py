"""Small exact tests for the fixed cone and the residual summand."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb


def check(value, data):
    if not value:
        raise ArithmeticError(data)


@lru_cache(None)
def coeff(v, d, j):
    if not 0 <= j <= v * (d - 2):
        return 0
    # Coefficient of (1 - t^(d-1))^v / (1 - t)^v.
    return sum((-1) ** b * comb(v, b) * comb(v - 1 + j - (d - 1) * b, v - 1)
               for b in range(j // (d - 1) + 1))


@lru_cache(None)
def hod(n, d):
    return tuple(coeff(n + 1, d, (j + 1) * d - n - 1) for j in range(n))


def residual(n, d, r):
    x = hod(n, d)
    k = (0,) * r + hod(n - 2 * r, d) + (0,) * r
    R = [a - b for a, b in zip(x, k)]
    check(len(R) == n and R == R[::-1], (n, d, r))
    c = n // d
    check(all((u > 0) if c <= i <= n - c - 1 else (u == 0)
              for i, u in enumerate(R)), (n, d, r, R))
    if (n - 1) % 2 == 0:
        check(R[c + 1] > 0 and sum(R) >= 3, R)
    else:
        check(sum(R) % 2 == 0, R)
    check(sum(x) == ((d - 1) ** (n + 1) + (-1) ** (n - 1) * (d - 1)) // d, x)
    return k, R


def plane(n, d):
    c = n // d
    return c > 0 and c * (n - c) + c + 1 >= comb(d + c, c)


def hodge_tests():
    count = 0
    for n in range(4, 75):
        for d in range(3, 15):
            for r in range(1, (n - 1) // 2 + 1):
                residual(n, d, r)
                count += 1
    for n, r, ok in [(12, 5, True), (11, 4, True), (10, 4, False)]:
        k, R = residual(n, 5, r)
        check(plane(n, 5) == ok and R[2] > 0, n)
        if n != 11:
            check(sum(k) == 12 and k[r] == 6, k)
        else:
            check(sum(k) == 52 and k[r] == 4, k)
    return count


def solve(M, y):
    n = len(M)
    aug = [list(map(Fraction, row + [v])) for row, v in zip(M, y)]
    for i in range(n):
        p = next(j for j in range(i, n) if aug[j][i])
        aug[p], aug[i] = aug[i], aug[p]
        aug[i] = [x / aug[i][i] for x in aug[i]]
        for j in range(n):
            if j != i and aug[j][i]:
                aug[j] = [u - aug[j][i] * v for u, v in zip(aug[j], aug[i])]
    return [row[-1] for row in aug]


def exceptional(n, d, r):
    """Compare the two ambient pairings before and after blowing down."""
    m, mu = n - 1, n - 1 - 2 * r
    s = m - r + 1

    def basis(k):
        # Exceptional basis E^e H^(k-e).
        return [e for e in range(1, s) if 0 <= k - e <= r - 1]

    def invchern(i):
        # Coefficient in (1 + d u) / (1 + u)^(s+1).
        def term(j):
            return (-1) ** j * comb(s + j, j) if j >= 0 else 0
        return term(i) + d * term(i - 1)

    def pair(e):
        return (-1) ** (e - 1) * invchern(e - s)

    def cone_pair(i, e):
        # Integral on W of h^i (H-h)^e H^(m-r-i-e).
        return d * sum((-1) ** j * comb(e, j) for j in range(min(e, mu - i) + 1))

    for i in range(mu + 1):
        left, right = basis(r + i), basis(r + mu - i)
        check(len(left) == len(right) and left, (n, r, i))
        M = [[pair(e + f) for f in right] for e in left]
        # Project w_(mu-i) onto the exceptional block in complementary degree.
        vec = solve(M, [cone_pair(mu - i, e) for e in left])
        correction = sum(u * cone_pair(i, f) for u, f in zip(vec, right))
        raw = d * (1 - d) ** r
        check(raw - correction == d, (n, d, r, i, raw, correction))
    return mu + 1


def pencil(n, d, r, p):
    check(d * (d - 1) % p, (p, d))
    chart, fixed = 0, 0
    for pivot in range(n + 1):
        for tail in product(range(p), repeat=n - pivot):
            a = (0,) * pivot + (1,) + tail
            x, y, z = a[:r], a[r:2 * r], a[2 * r:]
            F = sum(u ** d for u in z) + sum(v * u ** (d - 1) + v ** d for u, v in zip(x, y))
            dx = [(d - 1) * v * u ** (d - 2) for u, v in zip(x, y)]
            dy = [u ** (d - 1) + d * v ** (d - 1) for u, v in zip(x, y)]
            dz = [d * u ** (d - 1) for u in z]
            check(any(g % p for g in dx + dy + dz), (a, d, p))
            members = [t for t in range(p) if (F + t * y[0] ** d) % p == 0]
            if y[0]:
                check(len(members) == 1, (a, members))
                chart += 1
            elif F % p == 0:
                check(len(members) == p, (a, members))
                fixed += 1
            else:
                check(not members, a)
    check(chart == p ** n and fixed > 0, (n, d, r, p))
    return chart + p * fixed


if __name__ == '__main__':
    print('Hodge and residual tests:', hodge_tests())
    total = sum(exceptional(n, d, r) for n in range(4, 18) for d in (3, 4, 5, 7)
                for r in range(1, (n - 1) // 2 + 1))
    print('Exceptional projections:', total)
    data = [(4, 3, 1, 5), (5, 4, 2, 5), (6, 5, 2, 3), (5, 3, 1, 7), (7, 5, 3, 3)]
    print('Pencil point counts:', [pencil(*a) for a in data])
