"""Exact checks of the lattice calculations. Uses only the standard library."""

from collections import Counter
from itertools import combinations
from math import comb, prod


def check(ok):
    if not ok:
        raise ArithmeticError("consistency check failed")


def det(rows):
    # Fraction-free elimination over Z.
    a = [r[:] for r in rows]
    old, sign = 1, 1
    n = len(a)
    for j in range(n - 1):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            return 0
        if p != j:
            a[j], a[p] = a[p], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, n):
            for r in range(j + 1, n):
                v = pivot * a[i][r] - a[i][j] * a[j][r]
                a[i][r], rem = divmod(v, old)
                check(rem == 0)
        old = pivot
    return sign * a[-1][-1]


def inclusion():
    for r in range(5):
        subsets = [set(s) for s in combinations(range(2*r+1), r)]
        m = [[int(x.isdisjoint(y)) for x in subsets] for y in subsets]
        c = [0] + [comb(2*r+1, j) for j in range(r+1)]
        want = prod((r+1-j)**(c[j+1]-c[j]) for j in range(r+1))
        check(abs(det(m)) == want)
        print("Disjointness", r, "dimension", len(m), "absolute determinant", want)


def mul(a, b):
    out = Counter()
    for (i, j), x in a.items():
        for (u, v), y in b.items():
            out[i+u, j+v] += x*y
    return out


def cumulative(a, k, c):
    return sum(a[2*k, i] for i in range(c, k+1))


def count(k, c):
    # p paired and q single H^1 choices after deleting the first pair.
    total = 0
    for p in range(k):
        for q in range(0, k-p, 2):
            r = k-1-p-q//2
            j = c-1-r
            if 0 <= j <= p:
                total += (comb(k-1, p) * comb(k-1-p, q) * 4**q *
                          comb(2*r+1, r) * comb(p, j) * 3**(p-j))
    return total


def multiplicities():
    point = Counter({(0, 0): 1, (2, 1): 1})
    single = point + Counter({(1, 0): 2})
    independent = mul(single, single)
    paired = independent.copy()
    paired[2, 0] -= 1
    paired[2, 1] += 1
    other = point
    tests = 0
    for k in range(1, 31):
        gen = mul(other, independent)
        iso = mul(other, paired)
        for c in range(1, k+1):
            jump = cumulative(iso, k, c)-cumulative(gen, k, c)
            check(jump == count(k, c) == other[2*k-2, c-1] > 0)
            if c == 1:
                check(jump == 3**(k-1))
            if k == 2:
                ranks = cumulative(gen, k, c), cumulative(iso, k, c)
                check(ranks == [(86, 89), (13, 17)][c-1])
            tests += 1
        other = iso
    print(tests, "multiplicities and rank jumps agree")


def valuation(x, p):
    check(x != 0)
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def one(i):
    return {i: 1}


def wedge(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            if set(i).isdisjoint(j):
                sign = (-1)**sum(u > v for u in i for v in j)
                out[tuple(sorted(i+j))] += sign*x*y
    return {i: x for i, x in out.items() if x}


def pair(basis, h):
    top = tuple(range(10))
    return [[wedge(x, y).get(top, 0) for y in basis]
            for x in (wedge(b, h) for b in basis)]


def bases(d):
    # Indices 8 and 9 always occur together for the P^1 class.
    pts = [one((2*i, 2*i+1)) for i in range(5)]
    eta = {(0, 3): 1, (1, 2): -d}
    theta = {(4, 7): 1, (5, 6): -1}
    check(wedge(eta, eta) == {(0, 1, 2, 3): -2*d})
    ambient = list(combinations(range(8), 4))
    ambient += [s+(8, 9) for s in combinations(range(8), 2)]
    generic1 = [one(s) for s in ambient if len({i//2 for i in s}) <= 3]
    generic1 += [wedge(one((i, j)), theta) for i in range(2) for j in (2, 3)]
    # Orthogonal complement of theta. This change of basis has determinant
    # of absolute value two, a unit at all the primes under consideration.
    rank3 = [one((4, 6)), one((5, 7)), {(4, 7): 1, (5, 6): 1}]
    jump1 = [wedge(eta, x) for x in rank3]
    generic2 = [wedge(x, y) for x, y in combinations(pts, 2)]
    generic2 += [wedge(theta, pts[j]) for j in (0, 1, 4)]
    jump2 = [wedge(eta, x) for x in pts[2:]+[theta]]
    basis = [one(s) for s in ambient]
    check([len(b) for b in (basis, generic1, jump1, generic2, jump2)]
          == [98, 86, 3, 13, 4])
    h0 = {(2*i, 2*i+1): 4 for i in range(5)}
    h1 = {**h0, **eta, (0, 1): 4+d, (2, 3): 5}
    h2 = {**h1, **theta, (4, 5): 5, (6, 7): 5}
    return basis, [(generic1, jump1), (generic2, jump2)], [h0, h1, h2]


def fivefold():
    tests = 0
    shifts = [0, 0, 0]
    primes = [5, 7, 11, 13, 17, 19]
    for d in [1, 4, 5, 7, 11, 25, 49, 55, 175, 19**3]:
        full, steps, hh = bases(d)
        for i, h in enumerate(hh):
            df = det(pair(full, h))
            check(df and df % 6 == 0)
            ps = [p for p in primes if df % p]
            check(i != 0 or len(ps) == len(primes))
            for gen, new in steps:
                m = pair(gen+new, h)
                dg = det([row[:len(gen)] for row in m[:len(gen)]])
                dw = det(m)
                for p in ps:
                    exp = valuation(d, p)
                    if exp:
                        shifts[i] += 1
                        check(dg % p != 0)
                        check(all(v % p**exp == 0 for row in m[len(gen):] for v in row))
                    check(valuation(dw, p) == exp*len(new))
                    tests += 1
    check(min(shifts) > 0)
    print(tests, "local lattice checks. Nontrivial cases by polarization", shifts)


if __name__ == "__main__":
    inclusion()
    multiplicities()
    fivefold()
