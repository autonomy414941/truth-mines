"""Direct proper-quotient counterexamples for the conductors 79, 97, 337.

Use the elementary tensor resolution before any minor formula and the
rational Bernoulli sums, independently of the proof using cup products.
Tests are exact local lattice membership, including the full order.
Python 3.10+, standard library. Allow about a minute.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, gcd, isqrt, lcm, prod


if not __debug__:
    raise RuntimeError("Assertions are required")


PRIMES = (79, 97, 337)
G = tuple(product(range(3), repeat=3))
INDEX = {g: i for i, g in enumerate(G)}
ADD = [[INDEX[tuple((x+y) % 3 for x, y in zip(g, h))] for h in G] for g in G]
VARS = range(3)
GENS = (9, 3, 1)
BERNOULLI = [Q(1), Q(-1, 2), Q(1, 6), Q(0), Q(-1, 30), Q(0), Q(1, 42)]


def scalar(a):
    return [a]+[0]*26


def times(a, x):
    return [a*y for y in x]


def plus(x, y):
    return [a+b for a, b in zip(x, y)]


def minus(x, y):
    return [a-b for a, b in zip(x, y)]


def multiply(x, y):
    out = [0]*27
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                if b:
                    out[ADD[i][j]] += a*b
    return out


def translate(x, i):
    out = [0]*27
    for j, v in enumerate(x):
        out[ADD[i][j]] = v
    return out


ONE = scalar(1)
TAU = [minus(translate(ONE, i), ONE) for i in GENS]
NORM = [plus(plus(ONE, translate(ONE, i)), translate(ONE, ADD[i][i])) for i in GENS]


def prepare(ell):
    assert all(ell % q for q in range(2, isqrt(ell)+1))
    assert ell % 9 in (4, 7)
    k = (ell-1)//3
    assert all(pow(o, k, ell) == 1 for o in PRIMES if o != ell)
    w = next(pow(a, k, ell) for a in range(2, ell) if pow(a, k, ell) != 1)
    table = {0: -1, 1: 0, w: 1, w*w % ell: 2}
    return [table[pow(a, k, ell)] for a in range(ell)]


def sums(mask, tables):
    cond = prod(PRIMES[i] for i in VARS if mask[i])
    powers = [[0]*27 for _ in range(7)]
    # The entry at 0 in an omitted factor carries the trivial action.
    maps = [tab if flag else [0] for flag, tab in zip(mask, tables)]
    aa, bb, cc = maps
    p, q, r = map(len, maps)
    for a in range(1, cond+1):
        i, j, k = aa[a % p], bb[a % q], cc[a % r]
        if min(i, j, k) < 0:
            continue
        idx, t = 9*i+3*j+k, 1
        for row in powers:
            row[idx] += t
            t *= a
    assert sum(powers[0]) == prod(PRIMES[i]-1 for i in VARS if mask[i])
    return cond, powers


def theta(n, tables, cache):
    total = scalar(0)
    for mask in product((0, 1), repeat=3):
        if mask not in cache:
            cache[mask] = sums(mask, tables)
        cond, powers = cache[mask]
        # -N^(n-1) B_n(a/N) / n with the rational Frobenius convention.
        values = scalar(0)
        for j in range(n+1):
            coeff = -Q(comb(n, j)*cond**j, n*cond)*BERNOULLI[j]
            values = plus(values, times(coeff, powers[n-j]))
        frob3 = sum(GENS[i]*tables[i][3] for i in VARS if mask[i])
        values = minus(values, times(3**(n-1), translate(values, frob3)))
        for i, flag in enumerate(mask):
            exact = times(Q(1, 3), NORM[i])
            projector = minus(ONE, exact) if flag else exact
            values = multiply(values, projector)
            if not flag:
                values = times(1-PRIMES[i]**n, values)
        total = plus(total, values)
    assert sum(total) == (-BERNOULLI[n]/n)*(1-3**(n-1))*prod(1-p**n for p in PRIMES)
    return total


def minors(x):
    """All nonzero maximal minors of the stacked presentation at T=x."""
    z = scalar(0)
    edges = list(combinations(VARS, 2))
    rows = []
    for i, j in permutations(VARS, 2):
        rows.append([NORM[i] if {i, j} == set(ab) else z for ab in edges])
    rows.append([TAU[2], times(-1, TAU[1]), TAU[0]])
    for i in VARS:
        rows.append([scalar(x) if i == j else z for j in VARS])
    for triple in combinations(rows, 3):
        det = scalar(0)
        for p in permutations(VARS):
            s = (-1)**sum(p[i] > p[j] for i, j in edges)
            y = times(s, triple[0][p[0]])
            for i in (1, 2):
                y = multiply(y, triple[i][p[i]])
            det = plus(det, y)
        if any(det):
            yield det


def reduce_local(y, mod):
    out = []
    for a in y:
        assert a.denominator % 3
        out.append(a.numerator*pow(a.denominator, -1, mod) % mod)
    return out


def lines():
    for i, g in enumerate(G):
        if i and next(x for x in g if x) == 1:
            cosets = set(tuple(sorted((j, ADD[i][j], ADD[ADD[i][i]][j])))
                         for j in range(27))
            assert len(cosets) == 9
            yield sorted(cosets)


def project(y, block, mod):
    return [sum(y[i] for i in h) % mod for h in block]


def smith_test(columns, y, mod):
    """Diagonalize over Z/3^N, carrying the same row operations onto y."""
    a = [list(row) for row in zip(*columns)]
    target = y[:]
    dim = len(a)
    elementary = []
    for i in range(dim):
        d, h, j = min((gcd(v, mod), k, j)
                      for k in range(i, dim) for j, v in enumerate(a[k]))
        # All pivots are nonzero. A lift of each diagonal generator, with
        # the same p-adic unit and the same pivot valuation, exists over
        # Z_3. The image therefore contains mod times the ambient lattice.
        assert 0 < d < mod and (not elementary or d % elementary[-1] == 0)
        elementary.append(d)
        target[i], target[h] = target[h], target[i]
        a[i], a[h] = a[h], a[i]
        u = pow(a[i][j]//d, -1, mod)
        a[i] = [(x*u) % mod for x in a[i]]
        target[i] = target[i]*u % mod
        for k in range(i+1, dim):
            assert a[k][j] % d == 0
            b = a[k][j]//d
            if b:
                a[k] = [(v-b*w) % mod for v, w in zip(a[k], a[i])]
                target[k] = (target[k]-b*target[i]) % mod
            assert not a[k][j]
        # Clearing the other columns in pivot row i changes nothing below it.
        # Discard the pivot column before taking the next minimum.
        for row in a:
            row.pop(j)
    order = lcm(*(v//gcd(v, x) for v, x in zip(elementary, target)))
    return elementary, order


def verify(n, tables, cache):
    value = theta(n, tables, cache)
    x = 4**(n//2)-1
    mod = 3**30
    reduce_local(value, mod)
    dirs = []
    for delta in minors(x):
        col = times(Q(1, x*x), multiply(value, delta))
        dirs.append(reduce_local(col, mod))
    columns = [translate(col, j) for col in dirs for j in range(27)]
    candidate = times(Q(1, 3), value)
    for t in TAU:
        candidate = multiply(candidate, t)
    y = reduce_local(candidate, mod)
    basis, order = smith_test(columns, y, mod)
    assert order == 3
    assert min(gcd(sum(col), mod) for col in columns) == 27
    count = 0
    for block in lines():
        small = [project(v, block, mod) for v in columns]
        _, small_order = smith_test(small, project(y, block, mod), mod)
        assert small_order == 1
        count += 1
    assert count == 13
    print("weight", n, "nonzero minors", len(dirs), "Smith powers", basis,
          "missed order", order, "quotients passed", count)


if __name__ == "__main__":
    data = [prepare(p) for p in PRIMES]
    saved = {}
    for n in (2, 4, 6):
        verify(n, data, saved)
