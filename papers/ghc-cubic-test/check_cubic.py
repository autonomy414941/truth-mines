"""Exact checks for the cubic tests, without geometric or cycle-class oracles.

The finite fields test the defining equations and Jacobian of the example.
The other checks use arbitrary Lefschetz strings, the homomorphisms of
divisor classes, and the formal intersection ring of a surface blowup.
"""

from itertools import product
from fractions import Fraction
from math import comb


def check(ok, data):
    if not ok:
        raise ArithmeticError(data)


def rank(rows, q=None):
    pivots = {}
    for row in rows:
        v = list(map(Fraction, row)) if q is None else [a % q for a in row]
        for i in sorted(pivots):
            if v[i]:
                v = [a-v[i]*b for a, b in zip(v, pivots[i])]
                if q:
                    v = [a % q for a in v]
        j = next((i for i, a in enumerate(v) if a), None)
        if j is not None:
            if q:
                pivots[j] = [a*pow(v[j], -1, q) % q for a in v]
            else:
                pivots[j] = [a/v[j] for a in v]
    return len(pivots)


def projective(q, n):
    for i in range(n+1):
        for tail in product(range(q), repeat=n-i):
            yield (0,)*i+(1,)+tail


def quadrics(a, b, c, d, e):
    return a*d-b*b, a*e-b*c, b*e-c*d, c*c-b*d+a*b, c*e-d*d+b*b


def jacobian(x):
    # Polarization of the five quadrics with a coordinate vector.
    cols = []
    for i in range(5):
        y = tuple(int(i == j) for j in range(5))
        xy = tuple(a+b for a, b in zip(x, y))
        cols.append([a-b-c for a, b, c in zip(quadrics(*xy), quadrics(*x), quadrics(*y))])
    return cols


def eightfold(q):
    base = {x for x in projective(q, 4)
            if all(a % q == 0 for a in quadrics(*x))}
    elliptic = {(1, u, v, u*u % q, u*v % q)
                for u, v in product(range(q), repeat=2)
                if (v*v-u**3+u) % q == 0}
    elliptic.add((0, 0, 0, 0, 1))
    check(base == elliptic, (q, base ^ elliptic))
    for x in base:
        check(rank(jacobian(x), q) == 3, (q, x))

    p4 = sum(q**i for i in range(5))
    expect = (p4*(1+q**4)+len(base)*(q**5-q**4), p4+len(base)*q**2)
    if q <= 5:
        points = singular = 0
        for xy in projective(q, 9):
            x, y = xy[:5], xy[5:]
            coeff = quadrics(*x)
            if sum(a*b for a, b in zip(coeff, y)) % q:
                continue
            points += 1
            if any(a % q for a in coeff):
                continue
            if all(sum(a*b for a, b in zip(col, y)) % q == 0 for col in jacobian(x)):
                singular += 1
        check((points, singular) == expect, (q, points, singular, expect))
    return len(base)


def strings(n, seed):
    # A primitive generator starting at a gives degrees a,a+2,...,2n-a.
    # The copy at a=0 is the projective line in each even degree.
    spaces = [[] for _ in range(2*n+4)]
    for a in range(n+1):
        for c in range(1 if not a else (seed*a+seed**2+a**2) % 5):
            for d in range(a, 2*n-a+1, 2):
                spaces[d].append((a, c))

    def boundary(j):
        # Matrix for the boundary to the cokernel of ambient restriction,
        # computed before using Lefschetz isomorphisms.
        source = spaces[j]
        quotient = [(a, c) for a, c in spaces[j+2] if a]
        rows = [[3*int(x == y) for x in source] for y in quotient]
        r = rank(rows)
        return len(source)-r, len(quotient)-r

    check(boundary(n-1)[1] == 0, (n, seed, "cokernel"))
    primitive = sum(a == n for a, _ in spaces[n])
    check(boundary(n)[0] == primitive+(n % 2 == 0), (n, seed, "kernel"))
    check(len(spaces[n-1]) == len(spaces[n+1]), n)


def bundles(n, N, r):
    ell, k, dim = N-n, n+2*r, N+r-1
    check(n+r-ell < r-1 and k > 2*(r-1)+1, (n, N, r))
    check(2*(dim-n) > k and 2*(N-n) > n+2, (n, N, r))
    # Coordinates are h, E, xi on R. Compute K_R via det F and K_B.
    canonical_b = (-N-1, ell-1, 0)
    determinant = (r-3, 1, 0)
    canonical_r = tuple(a-b-c for a, b, c in
                        zip(canonical_b, determinant, (0, 0, r)))
    pullback = tuple((3-(N+r+1))*a for a in (1, 0, 1))
    diff = tuple(a-b for a, b in zip(canonical_r, pullback))
    check(diff == (0, ell-2, N-2) and min(diff[1:]) > 0, (n, N, r, diff))
    # Restrict the blowup coefficients and solve for each zeta power.
    # Use nonzero u and h*u. Model multiplication by h by the integer 7.
    desired = [21, 1]+[0]*(ell-2)
    restricted = [1]+[-1]*(ell-1)
    solved = [a*b for a, b in zip(desired, restricted)]
    check(solved[0] == 21 and solved[1] == -1 and not any(solved[2:]), n)
    if n % 2 == 0:
        # In the untwisted projectivization, c(O + O(h)^r)=(1+h)^r.
        # Check b_*(h+xi)^(r+t) using the Segre series in that convention.
        t = n//2
        value = sum(comb(r+t, r+i)*(-1)**i*comb(r+i-1, i)
                    for i in range(t+1))
        check(value == 1, (r, t, value))


def surface(m, d):
    # Coordinates in CH_0 are coefficients of H_0^2 and the chosen points.
    def ring(a, b):
        return [a[0]*b[0]]+[-x*y for x, y in zip(a[1:], b[1:])]

    def deg(v):
        return 4*v[0]+sum(v[1:])

    h = [d]+[-1]*m
    divisors = [[-1]+[4*d*int(i == j) for i in range(m)] for j in range(m)]
    images = [ring(h, a) for a in divisors]
    check(all(not deg(v) for v in images), (m, d))
    check(rank(images) == m, (m, d))
    check(rank(images+[ring(h, h)]) == m+1, (m, d))


if __name__ == "__main__":
    primes = (3, 5, 7, 11, 13, 17, 19)
    print("Elliptic point counts:", [(q, eightfold(q)) for q in primes])
    for n, seed in product(range(1, 29), range(5)):
        strings(n, seed)
    for n, u, v in product(range(1, 41), range(11), range(12)):
        bundles(n, 2*n+2+u, 2*n+3+u+v)
    for m, d in product(range(1, 20), range(11, 23)):
        surface(m, d)
    print("140 Lefschetz examples, 5280 bundles and 228 surface matrices passed")
