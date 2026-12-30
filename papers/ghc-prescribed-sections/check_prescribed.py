"""Exact finite tests for prescribed sections. Python standard library."""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb


def check(value, where):
    if not value:
        raise ArithmeticError(where)


def primitive(d, m):
    value, rem = divmod((d - 1) ** (m + 2) + (-1) ** m * (d - 1), d)
    check(rem == 0, (d, m))
    return value


@lru_cache(None)
def cohomology(d, m):
    a = [1]
    for _ in range(m + 2):
        row = [0] * (len(a) + d - 2)
        for i, v in enumerate(a):
            for j in range(d - 1):
                row[i + j] += v
        a = row
    out = []
    for j in range(m + 1):
        u = (j + 1) * d - m - 2
        out.append(a[u] if 0 <= u < len(a) else 0)
    check(sum(out) == primitive(d, m), (d, m))
    return out


def ranks():
    cases = 0
    for d in range(3, 13):
        for n in range(4, 66):
            m = n - 1
            for r in range(1, m // 2 + 1):
                mu = m - 2 * r
                P = cohomology(d, m)
                K = [0] * r + cohomology(d, mu) + [0] * r
                check(sum(P) > sum(K), (n, d, r))
                check(all(x >= y for x, y in zip(P, K)), (n, d, r))
                check(P[n // d] > K[n // d], (n, d, r))
                if mu % 2:
                    k = (mu + 1) // 2
                    check(k * d - mu - 2 >= 0, (d, mu))
                    check(2 * k == mu + 1 and k - 1 == mu // 2, mu)
                cases += 1
    return cases


def examples():
    for n, d, r, mu, c, p, test in [
        (10, 5, 4, 1, 2, 12, False),
        (11, 5, 4, 2, 2, 52, True),
        (12, 5, 5, 1, 2, 12, True),
        (13, 5, 6, 0, 2, 4, True),
        (18, 3, 6, 5, 6, 42, False),
    ]:
        check(mu == n - 1 - 2 * r and c == n // d and p == primitive(d, mu), n)
        check(test == (c * (n - c) + c + 1 >= comb(c + d, c)), n)


def chart(p, d, r, q):
    # x = s a, t = s b, [x : t z] = [a : b z] after removing s.
    def G(x, z):
        return (sum(u ** d for u in x + z) + sum(x) * z[0] ** (d - 1)) % p
    ordinary = exceptional = discarded = 0
    for az in product(range(p), repeat=r + q):
        a, z = az[:r], az[r:]
        if not any(z):
            continue
        for s in range(p):
            val = G(tuple(s * u for u in a), z)
            for b in range(p):
                if not b and not any(a):
                    continue
                t = s * b
                rhs = G(tuple(t * u for u in a), tuple(b * u for u in z))
                check(rhs == b ** d * val % p, (p, d, a, s, b, z))
                if val:
                    continue
                if not s:
                    check(G((0,) * r, z) == 0 and t == 0, z)
                    exceptional += 1
                elif not b:
                    check(any(a), a)
                    discarded += 1
                else:
                    ordinary += 1
    check(ordinary and exceptional and discarded, (p, d, r, q))
    return ordinary, exceptional, discarded


def rank(rows):
    pivots = {}
    for row in rows:
        a = list(map(Fraction, row))
        for i in range(len(a)):
            if a[i]:
                if i not in pivots:
                    pivots[i] = [v / a[i] for v in a]
                    break
                a = [v - a[i] * u for v, u in zip(a, pivots[i])]
    return len(pivots)


def derivative_test():
    # G is a sum of dth powers of q independent mixed linear forms.
    # Evaluate all derivatives at q+2 Vandermonde points.
    count = 0
    for d in range(3, 9):
        for r in range(1, 5):
            for q in range(2, 9):
                forms = [[int(i == j) for j in range(q)] + [(i + 2) ** j for j in range(r)]
                         for i in range(q)]
                gradients = []
                for t in range(1, q + 3):
                    point = [t ** i for i in range(q)] + [0] * r
                    values = [sum(u * v for u, v in zip(row, point)) for row in forms]
                    g = [sum(d * v ** (d - 1) * row[j] for v, row in zip(values, forms))
                         for j in range(r + q)]
                    gradients.append(g)
                check(rank(gradients) == q, (d, r, q))
                for j in range(r):
                    direction = [-row[q + j] for row in forms] + [int(e == j) for e in range(r)]
                    check(all(sum(a * b for a, b in zip(g, direction)) == 0 for g in gradients),
                          (d, r, q, j))
                count += 1
    return count


if __name__ == '__main__':
    examples()
    print('Rank and Hodge checks:', ranks())
    print('Blow-up charts (ordinary, exceptional, strict only):',
          [chart(*a) for a in [(5, 3, 1, 3), (3, 5, 2, 3), (3, 4, 2, 4)]])
    print('Cone derivative systems:', derivative_test())
