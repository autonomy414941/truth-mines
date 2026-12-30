"""Exact ideal certificates in degrees 5 and 15, with no class group oracle.

The integral bases are theta^i and theta^i*z^j (0 <= i < 5, 0 <= j < 3).
The lists of coefficients put the exponent of theta first within each block.
"""

from itertools import product
from math import isqrt

F = [1, -2, 2, 4, 1, 1]
D = 317029
THETA = [0, 1, 0, 0, 0]
Z = [0]*5+[1]+[0]*9
ALPHA = [0, 2, 5, 1, 1]
BETA_NUM = [-11, 4, 17, -10, 2, 12, -9, 0, 31, 4, 9, -11, 0, 19, 3]

# (q, theta mod q, e, b) certifies (b) = (q,theta-r) Q^e,
# where Q is the degree-two prime at 2.
TABLE = [
    (5, 2, 1, [1, -3, -4, -1, -1]),
    (5, 3, 2, [-3, 3, 4, 1, 1]),
    (7, 4, 1, [-1, -1, -1, 0, 0]),
    (7, 1, 0, [-1, 2, 4, 1, 1]),
    (7, 5, 1, [1, -1, -4, -1, -1]),
    (13, 6, 2, [4, -5, -4, -2, -1]),
    (17, 2, 2, [-2, 0, 3, 1, 1]),
    (17, 11, 2, [1, 3, 4, 1, 1]),
    (23, 14, 2, [0, 5, 4, 2, 1]),
]


def det(rows):
    """Bareiss determinant, including pivoting and exact divisibility checks."""
    a = [list(row) for row in rows]
    n = len(a)
    prev, sgn = 1, 1
    for j in range(n-1):
        piv = next((i for i in range(j, n) if a[i][j]), None)
        if piv is None:
            return 0
        if piv != j:
            a[piv], a[j] = a[j], a[piv]
            sgn *= -1
        p = a[j][j]
        for i in range(j+1, n):
            for k in range(j+1, n):
                a[i][k], rem = divmod(p*a[i][k] - a[i][j]*a[j][k], prev)
                assert rem == 0
            a[i][j] = 0
        prev = p
    return sgn*a[-1][-1]


def mul(u, v):
    assert len(u) == len(v) and len(u) in (5, 15)
    a = [[0]*9 for _ in range(5)]
    for i, x in enumerate(u):
        for j, y in enumerate(v):
            a[i//5+j//5][i % 5+j % 5] += x*y
    for k in [4, 3]:
        for i in range(9):
            a[k-3][i] -= a[k][i]
            a[k-2][i] += 3*a[k][i]
    out = []
    for b in a[:len(u)//5]:
        for k in range(8, 4, -1):
            for j, c in enumerate(F[:5]):
                b[k-5+j] -= c*b[k]
        out.extend(b[:5])
    return out


def norm(u):
    n = len(u)
    return det([mul(u, [int(i == j) for i in range(n)]) for j in range(n)])


def evaluate(u, t, z=1):
    return sum(x*t**(i % 5)*z**(i//5) for i, x in enumerate(u))


def value_f(t):
    return sum(x*t**i for i, x in enumerate(F))


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p)+1))


def rem(a, b, p):
    assert b[-1] == 1
    a = list(a)
    while len(a) >= len(b):
        x = a[-1]
        for i in range(1, len(b)+1):
            a[-i] = (a[-i]-x*b[-i]) % p
        a.pop()
    return [x % p for x in a]


def logrow(u):
    v = [1, 0, 0, 0, 0]
    for _ in range(242):
        v = [j % 9 for j in mul(v, u)]
    v[0] -= 1
    assert all(x % 3 == 0 for x in v)
    return [x//3 % 3 for x in v]


def base():
    assert prime(D) and norm([-2, 4, 12, 4, 5]) == D
    # Minkowski bound < 36, using pi > 3.14 and sqrt(D) < 564.
    assert 400**2*120*564 < 36*314**2*5**5 and D < 564**2
    # Irreducible modulo 3, no quadratic factor at 5.
    for p in (3, 5):
        for a, b in product(range(p), repeat=2):
            if any((t*t+b*t+a) % p == 0 for t in range(p)):
                continue
            assert any(rem(F, [a, b, 1], p))
    assert all(value_f(t) % 3 for t in range(3))
    g2, g3 = [1, 1, 1], [1, 1, 0, 1]
    for g in [g2, g3]:
        assert not any(rem(F, g, 2))
        assert all(sum(x*t**i for i, x in enumerate(g)) % 2 for t in range(2))
    assert abs(norm(ALPHA)) == 4**3
    assert not any(rem(ALPHA, g2, 2)) and any(rem(ALPHA, g3, 2))
    roots = {(q, t) for q in range(3, 36) if prime(q)
             for t in range(q) if value_f(t) % q == 0}
    assert roots == {(q, t) for q, t, _, _ in TABLE}
    for q, t, e, b in TABLE:
        assert evaluate(b, t) % q == 0
        assert abs(norm(b)) == q*4**e and any(rem(b, g3, 2))
        assert any(rem(b, g2, 2)) == (e == 0)
    units = [THETA, [1, 1, 0, 0, 0]]
    assert all(abs(norm(x)) == 1 for x in units)
    rows = list(map(logrow, units+[ALPHA]))
    assert rows == [[2, 1, 1, 2, 0], [0, 1, 1, 1, 1], [1, 1, 1, 0, 1]]
    assert det([[r[i] for i in [0, 1, 4]] for r in rows]) % 3
    print("discriminant =", D, "degree-one relations =", len(TABLE))
    print("Q^3 is principal, local rows for theta, theta+1, alpha =", rows)


def first_layer():
    # beta=BETA_NUM/17 maps the ideal with (theta,z)=(11,7) into
    # the one with (theta,z)=(11,13). Equality follows from |Norm beta|=1.
    assert value_f(11) % 17 == 0
    assert [y for y in range(17) if (y**3-3*y+1) % 17 == 0] == [7, 13, 14]
    assert abs(norm(BETA_NUM)) == 17**15
    t11 = [-11, 1]+[0]*13
    z7 = [-7]+Z[1:]
    for gen in [[17]+[0]*14, t11, z7]:
        prod = mul(BETA_NUM, gen)
        assert all(x % 17 == 0 for x in prod)
        v = [x//17 for x in prod]
        assert evaluate(v, 11, 13) % 17 == 0
    print("beta*P_7 = P_13, |Norm beta| = 1, common norm ideal = (17, theta-11)")


if __name__ == "__main__":
    base()
    first_layer()
