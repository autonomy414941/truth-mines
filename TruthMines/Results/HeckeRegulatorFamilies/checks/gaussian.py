"""Class and transfer certificate in Z[a,i], a^5=2*a^3+a^2-1, i^2=-1."""

from fractions import Fraction
from itertools import product
from math import factorial, isqrt

UNITS = [
    [0, -1, -2, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -1, -1, 0, 0, 0],
    [1, 0, -2, 0, 1, 0, -2, 0, 1, 0],
]

HIGHER_DEGREE = {
    # 2, the two maps at 11, then the two maps at 13.
    'two': [1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    11: [-1, -1, 1, 0, 0, 0, 1, 0, 0, 0],
    -11: [1, -1, 1, 1, -1, 1, 0, -1, 0, 0],
    13: [0, -1, 0, 1, 0, 1, 2, 0, -1, 0],
    -13: [0, 1, 0, -1, 0, 1, 2, 0, -1, 0],
}

# One triple for each pair interchanged by complex conjugation over the quintic.
PRINCIPAL = {
    (13, 2, 5): [-1, -1, 0, 1, 0, -1, 0, 0, 0, 0],
    (13, 8, 5): [1, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    (17, 9, 4): [-1, 0, 1, 0, 0, 0, -2, 0, 1, 0],
    (37, 30, 6): [1, 0, 0, 0, 0, -1, -1, 0, 0, 0],
    (41, 16, 9): [-1, 0, 0, 0, 0, -1, -1, -1, 0, 1],
    (53, 33, 23): [0, 1, 0, 0, 0, 1, 1, 1, 0, -1],
    (61, 19, 11): [0, 2, 0, -1, 0, -1, 0, 0, 0, 0],
    (61, 37, 11): [1, -1, 1, 1, -1, 0, 0, -2, 0, 1],
    (73, 58, 27): [1, 1, -2, -1, 1, -1, 0, 0, 0, 0],
    (89, 78, 34): [1, 1, 0, -1, 0, 1, 0, -1, 0, 0],
    (97, 57, 22): [1, 0, -1, 0, 0, 1, 1, 1, 0, -1],
    (101, 92, 10): [0, 1, 0, 0, 0, -1, -2, -1, 1, 1],
    (101, 13, 10): [-1, 0, -1, 0, 1, -1, 0, 0, 0, 0],
    (101, 46, 10): [1, 0, 0, 0, 0, -1, 1, 2, 0, -1],
    (109, 61, 33): [0, 1, 1, -1, 0, -1, 0, 0, 0, 0],
    (137, 126, 37): [-1, -1, -2, 0, 1, 0, -1, -1, 1, 0],
    (137, 51, 37): [0, 2, 0, -1, 0, -1, 1, 1, -1, 0],
    (137, 74, 37): [0, 1, 0, -1, 0, -1, -2, -2, 1, 1],
    (157, 151, 28): [0, 1, -1, -1, 1, 0, 1, 2, 0, -1],
    (173, 44, 80): [-1, -1, -2, 0, 1, 0, 1, 0, 0, 0],
    (173, 152, 80): [0, 2, 0, -1, 0, 0, -1, 0, 0, 0],
}

POLY = [1, 0, -1, -2, 0, 1]
ONE = [1] + [0]*9


def reduced(v, f, p):
    n = len(f)-1
    assert f[-1] == 1
    z = [x % p for x in v] + [0]*max(n-len(v), 0)
    while len(z) > n:
        x = z.pop()
        for j in range(n):
            z[len(z)-n+j] = (z[len(z)-n+j] - x*f[j]) % p
    return z


def mul(u, v):
    assert len(u) == len(v) == 10
    c = [[0]*9 for _ in range(2)]
    for j, x in enumerate(u):
        for k, y in enumerate(v):
            m = j//5 + k//5
            c[m % 2][j % 5+k % 5] += x*y*(-1 if m == 2 else 1)
    for b in c:
        while len(b) > 5:
            x = b.pop()
            for j in range(5):
                b[len(b)-5+j] -= x*POLY[j]
    return c[0]+c[1]


def norm(u):
    t = [mul(u, [int(j == k) for k in range(10)]) for j in range(10)]
    sign, last = 1, 1
    for i in range(9):
        j = next(k for k in range(i, 10) if t[k][i])
        if i != j:
            t[j], t[i] = t[i], t[j]
            sign = -sign
        for b in t[i+1:]:
            for j in range(i+1, 10):
                a = b[j]*t[i][i] - t[i][j]*b[i]
                assert a % last == 0
                b[j] = a//last
            b[i] = 0
        last = t[i][i]
    return sign*t[-1][-1]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def roots(a, q, p):
    return [x for x in range(p) if (x*x+a*x+q) % p == 0]


def check_factors():
    # A degree-five reducible polynomial has a monic factor of degree 1 or 2.
    for p in (2, 3, 5, 7):
        for d in (1, 2):
            for t in product(range(p), repeat=d):
                assert any(reduced(POLY, list(t)+[1], p))
    assert not any(reduced(POLY, [2, -4, 1], 11))
    assert not roots(-4, 2, 11)
    assert not roots(0, 1, 11)
    assert not any(reduced(POLY, [-5, 1, 4, 1], 11))
    assert all((x**3+4*x*x+x-5) % 11 for x in range(11))
    for p, u, v, b, c in [(13, 5, -2, -1, 2), (347, 132, -38, -56, -76)]:
        assert prime(p) and p**2 % 5 == 4 and not roots(b, c, p)
        assert (v-u) % p
        for x in range(p):
            assert (x**5 - 2*x**3 - x*x + 1 -
                    (x+u)*(x+v)**2*(x*x+b*x+c)) % p == 0
    # Squaring the discriminant by extending to the compositum.
    assert norm([0, -2, -6, 0, 5]+[0]*5) == 4511**2


def higher_degree(p, f, i):
    u = HIGHER_DEGREE[i]
    assert norm(u) == p*p
    sol = []
    for b, c in product(range(p), repeat=2):
        if any(reduced([b*b+1, 2*b*c, c*c], f, p)):
            continue
        z = u[:5]+[0]
        for j, x in enumerate(u[5:]):
            z[j] += b*x
            z[j+1] += c*x
        if not any(reduced(z, f, p)):
            sol.append((b, c))
    assert len(sol) == 1
    return sol[0]


def class_number():
    # Use the strict lower bound 3.14 for pi.
    assert (Fraction(400, 314)**5 * 4511 * 32 * factorial(10) < 176 * 10**10)
    maps = {(p, a, b) for p in range(2, 176) if prime(p)
            for a in range(p) if (a**5-2*a**3-a*a+1) % p == 0
            for b in roots(0, 1, p) if b < p-b}
    assert maps == PRINCIPAL.keys()
    for (p, a, b), w in PRINCIPAL.items():
        assert norm(w) == p and 2*b % p
        assert sum(x * a**(j % 5) * b**(j//5) for j, x in enumerate(w)) % p == 0
    assert norm(HIGHER_DEGREE['two']) == 32
    for p, f in [(11, [2, -4, 1]), (13, [2, -1, 1])]:
        residues = {higher_degree(p, f, i) for i in (p, -p)}
        assert len(residues) == 2
        print("i=b+ca mod prime above", p, ":", sorted(residues))
    print(2*len(maps), "degree-one primes and 5 additional primes verified")


def row(u):
    a, n = ONE, 5**5-1
    while n:
        if n % 2:
            a = [v % 25 for v in mul(a, u)]
        n //= 2
        u = [v % 25 for v in mul(u, u)]
    assert all((x-y) % 5 == 0 for x, y in zip(a, ONE))
    return [((x-y)//5) % 5 for x, y in zip(a, ONE)]


def units():
    assert all(norm(u) == 1 for u in UNITS)
    rows = [row(u) for u in UNITS+[ [6]+[0]*9, [1, 0, 0, 0, 0, 5, 0, 0, 0, 0] ]]
    assert len(rows) == 6
    pivots = []
    for r in range(6):
        j = next(i for i in range(10) if rows[r][i])
        pivots.append(j)
        for k in range(r+1, 6):
            rows[k] = [(x*rows[r][j]-y*rows[k][j]) % 5
                       for x, y in zip(rows[k], rows[r])]
    assert len(set(pivots)) == 6
    print("independent local rows, pivots", pivots)


if __name__ == "__main__":
    check_factors()
    class_number()
    units()
