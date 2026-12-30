"""Finite consistency tests for the support type and suspension calculations."""

from itertools import product
from math import gcd
from fractions import Fraction


def check(condition, *data):
    if not condition:
        raise ArithmeticError(data)


def weights():
    n = 0
    for d in range(1, 21):
        for j in range(1, 2*d + 1):
            for r in range(j + 1):
                for a in range(1 + (j-r)//2):
                    m = j-r-2*a
                    i = 2*d-j
                    for e in range(max(0, d-a-r) + 1):
                        if not 0 <= i-r <= 2*e:
                            continue
                        extra = d-a-r-e
                        source = 2*e-i+r
                        check(extra >= 0 and source == m-2*extra, d, j, r, e)
                        check(-i+r+2*d == j+r == m+2*(a+r), d, j, r, a)
                        if r == 1 and extra == 0:
                            check(e == d-a-1 and source == m, d, j, a)
                        n += 1
    return n


def suspension():
    n = 0
    for d in range(1, 25):
        for k in range(1, d+1):
            for c in range(1+k//2):
                # Same BM degree and support dimensions on the common boundary.
                check(2*d-k-1 == 2*(d+1)-(k+2)-1, d, k)
                check(d-c-1 == d+1-(c+1)-1, d, c)
                if c:
                    # In the chart at infinity the filling cylinder still fits.
                    check(d-c <= d-1 and d-c+1 == d+2-(c+1), d, c)
                n += 1
    return n


def points():
    n = 0
    for q in (2, 3, 5, 7, 11, 13, 17):
        for fn in (lambda x, y: x, lambda x, y: x*y, lambda x, y: x**2-y**3,
                   lambda x, y: (x-y)**2*(x+1), lambda x, y: x**2+y**2+1):
            vals = [fn(x, y) % q for x, y in product(range(q), repeat=2)]
            start = sum(z != 0 for z in vals)
            lifted = sum((z+u*v) % q != 0 for z in vals
                         for u, v in product(range(q), repeat=2))
            check(lifted == q*start + q**2*(q-1)**2, q, start, lifted)
            n += 1
    return n


def dimensions():
    n = 0
    # Singular sets for a plane cusp, a crossing, and a smooth line,
    # with b unused variables, over fields of characteristic zero.
    for b in range(13):
        for a in range(1, 10):
            dim = 2+b+2*a-1
            for df in (lambda x, y: (x**2-y**3, 2*x, -3*y**2),
                       lambda x, y: (x*y, y, x), lambda x, y: (x, 1, 0)):
                pts = [(x, y) for x, y in product(range(-4, 5), repeat=2)
                       if df(x, y) == (0, 0, 0)]
                check(pts == [(0, 0)] or pts == [], pts)
                if pts:
                    # Both derivatives of every pair force both coordinates to zero.
                    check(dim-b == 2*a+1, b, a)
                n += 1
    return n


def residue_rank():
    n = 0
    for size in range(1, 8):
        for orders in product((1, 2, 5), repeat=size):
            common = gcd(*orders)
            v = [e//common for e in orders]
            # Residue at i minus its prescribed multiple of the first residue.
            quotient = [[Fraction(int(i == j)) -
                         (Fraction(v[i], v[0]) if j == 0 else 0)
                         for j in range(size)] for i in range(1, size)]
            check(all(sum(x*y for x, y in zip(row, orders)) == 0
                      for row in quotient), orders)
            for i, row in enumerate(quotient):
                check(row[1:] == [int(i == j) for j in range(size-1)], orders)
            check(len(quotient) == size-1, orders)
            n += 1
    return n


if __name__ == "__main__":
    for test in (weights, suspension, points, dimensions, residue_rank):
        print(test.__name__, test())
