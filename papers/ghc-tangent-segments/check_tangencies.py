"""Exact checks of a tangency and the even-degree obstruction.

Work in the square-free cohomology ring of a product of projective lines.
The inertia calculation uses entire cup matrices, without a primitive split.
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb, lcm, prod


def check(valid):
    if not valid:
        raise ArithmeticError("tangent segment check failed")


def inertia(matrix):
    """Symmetric fraction-free elimination with congruence pivots."""
    den = lcm(*(F(x).denominator for row in matrix for x in row))
    a = [[int(den * x) for x in row] for row in matrix]
    n = len(a)
    positive = negative = 0
    old = 1
    for k in range(n):
        pivot = next((i for i in range(k, n) if a[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i in range(k, n) for j in range(i + 1, n)
                         if a[i][j]), None)
            if pair is None:
                break
            i, j = pair
            # Replace the i-th vector by its sum with the j-th.
            for l in range(k, n):
                a[i][l] += a[j][l]
            for l in range(k, n):
                a[l][i] += a[l][j]
            pivot = i
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            for row in a:
                row[k], row[pivot] = row[pivot], row[k]
        d = a[k][k]
        check(d != 0)
        if d * old > 0:
            positive += 1
        else:
            negative += 1
        row = a[k]
        for i in range(k + 1, n):
            ai = a[i]
            x = ai[k]
            for j in range(i, n):
                y, r = divmod(d * ai[j] - x * row[j], old)
                check(not r)
                ai[j] = a[j][i] = y
        old = d
    return positive, negative, n - positive - negative


def signed_powers(n):
    a = F(4 * (n - 2), 3 * n)
    b = a / 2
    check(a > b > 0 and n * (a*a - b*b) == (n - 2) * a)
    sig = [1] * (n // 2) + [-1] * (n // 2)
    plus = [a + b * x for x in sig]
    minus = [a - b * x for x in sig]
    lam = -2 * n * b * (a*a - b*b)**(n // 2 - 1)
    for missing in [None] + list(range(n)):
        subset = [i for i in range(n) if i != missing]
        coeff = sum(sig[i] * (prod(plus[j] for j in subset if i != j)
                              - prod(minus[j] for j in subset if i != j)) for i in subset)
        check(coeff == lam)
    return plus, minus, lam


def matrix(weights, length, k):
    mons = list(map(frozenset, combinations(range(length), k)))
    w = weights.copy()
    for degree in range(4, 2*k, -1):
        w = {s: sum(w[s | {i}] for i in range(length) if i not in s)
             for s in map(frozenset, combinations(range(length), degree - 1))}
    return [[0 if s & t else w[s | t] for t in mons] for s in mons]


def act(a, v):
    return [sum(x * y for x, y in zip(row, v)) for row in a]


def product_test(d):
    # X=(P^1)^d, N=4, m=2, U=the complete primitive degree-two space.
    n = 4
    offset = d * n
    length = offset + n
    sig = [1, 1, -1, -1]
    basis = list(combinations(range(length), 2))
    plus, minus, lam = signed_powers(n)
    omega, gamma = {}, {}
    for s in map(frozenset, combinations(range(length), 4)):
        x = [i for i in s if i < offset]
        b = [i - offset for i in s if i >= offset]
        omega[s] = F(1)
        if len(x) == 2 and x[0] // d != x[1] // d:
            theta = F(1, d) - int(x[0] % d == x[1] % d)
            coeff = F(-1, n - 2) if sig[b[0]] == sig[b[1]] else F(1, n)
            omega[s] -= theta * coeff / (n - 1)
        if d == 2:
            gamma[s] = (prod(plus[t] for t in range(n) if t not in b)
                        - prod(minus[t] for t in range(n) if t not in b))
    check(min(omega.values()) > 0)
    form = matrix(omega, length, 2)
    sign = inertia(form)
    expected = {2: (54, 11, 1), 3: (102, 15, 3), 5: (248, 24, 4)}
    check(sign == expected[d])
    for a in range(1, d):
        v = [int(i % d == 0) - int(i % d == a) for i in range(offset)] + [0] * n
        kernel = [v[i] * sig[j-offset] if i < offset <= j else 0 for i, j in basis]
        check(not any(act(form, kernel)))
        if d == 2:
            # Gamma (v R) = lambda L^[s+1] v in the whole degree-four dual.
            cross = act(matrix(gamma, length, 2), kernel)
            check(cross == [lam * (sum(v) - v[i] - v[j]) for i, j in basis])
            check(sum(x * y for x, y in zip(cross, kernel)) == 0 and any(cross))
    if d == 2:
        for t in [F(1, 512), F(-1, 512)]:
            endpoint = {s: w + t * gamma[s] for s, w in omega.items()}
            check(min(endpoint.values()) > 0)
            for k, goal in enumerate([(1, 0, 0), (1, 11, 0), (55, 11, 0)]):
                check(inertia(matrix(endpoint, length, k)) == goal)
    return length, len(basis), sign


def norm_checks():
    for n in range(4, 42, 2):
        signed_powers(n)
        sig = [1] * (n // 2) + [-1] * (n // 2)
        pairs = list(combinations(range(n), 2))
        mu = F(n-1, 2*(n-2))
        check(sum((F(-1, n - 2) if sig[i] == sig[j] else F(1, n))**2
                  for i, j in pairs) == mu)
        check(sum((2*sig[i]*sig[j] + F(2, n-1))**2 for i, j in pairs) == n*n/mu)
        for p in range(1, 7):
            for r in [1, 2**(p+1)-1, 2**(p+1)]:
                value = F(comb(n, 2) * r, (n - 1)**2) * mu**p
                check(value > F(r, 2**(p+1)))
                check(r < 2**(p+1) or value > 1)
    check(F(4, 5*199*198)**2 * 1200**3 < 1)


if __name__ == "__main__":
    norm_checks()
    for d in (2, 3, 5):
        print("D, size, (positive, negative, zero)", product_test(d))
