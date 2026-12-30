#!/usr/bin/env python3
"""Exact sums in Z[zeta_6] for the partial comparisons, including rank drops."""
from functools import lru_cache
from itertools import product


ZETA = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c+b*d


def times(p, x):
    a, b = x
    return p*a, p*b


def points(p, m):
    for k in range(m):
        for tail in product(range(p), repeat=m-k-1):
            yield (0,)*k+(1,)+tail


def trace(p, letters, values):
    g = next(g for g in range(2, p) if len({pow(g, i, p) for i in range(p-1)}) == p-1)
    logs = {pow(g, i, p):i for i in range(p-1)}
    a, b = 0, 0
    for row in values:
        if len(row) != len(letters):
            raise ValueError(row)
        if all(u % p for u in row):
            e = sum(logs[u % p]*v for u, v in zip(row, letters)) % 6
            c, d = ZETA[e]
            a += c
            b += d
    return a, b


@lru_cache(None)
def fermat(p, gamma):
    return trace(p, gamma, (row+(-sum(row),) for row in points(p, len(gamma)-1)))


def check(p, l, nu):
    # A has rows of a Vandermonde matrix.
    t = len(nu)
    if t > p or t <= l:
        raise ValueError((t, p, l))
    A = [tuple(pow(i, j, p) for j in range(l)) for i in range(t)]
    tau = -sum(nu) % 6
    e = t-l-1-int(not tau)
    gamma = nu + ((tau,) if tau else ())
    F = fermat(p, gamma)
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b)) % p
    # Kernel vectors of A^t by Lagrange interpolation weights.
    inv = []
    for i in range(t):
        c = 1
        for j in range(t):
            if j != i:
                c = c*(i-j) % p
        inv.append(pow(c, -1, p))
    Q = [tuple(inv[i]*sum(v*pow(i, j, p) for j, v in enumerate(w)) % p
               for i in range(t)) for w in points(p, t-l)]
    if not all(not dot(y, z) for y in Q for z in zip(*A)):
        raise ArithmeticError("wrong kernel")
    cases = [0, 0, 0]
    for tail in product(range(p), repeat=t-l):
        b = (0,)*l+tail
        def source():
            if tau:
                for v in product(range(p), repeat=l):
                    yield tuple(dot(row, v)+c for row, c in zip(A, b))
            else:
                for row in points(p, l+1):
                    yield tuple(dot(a, row[:-1])+c*row[-1] for a, c in zip(A, b))
        def dual():
            for y in Q:
                if tau:
                    yield y+(-dot(b, y),)
                elif not dot(b, y):
                    yield y
        x = trace(p, nu, source())
        z = trace(p, tuple(-j for j in gamma), dual())
        if times(p**max(e, 0), x) != times(p**max(-e, 0), mul(F, z)):
            raise ArithmeticError((p, l, nu, b, x, z, F))
        if not any(tail):
            cases[0] += 1
        elif any(not dot(b, y) and y.count(0) >= t-l-1 for y in Q):
            cases[1] += 1
        else:
            cases[2] += 1
    return cases


if __name__ == "__main__":
    tally = {}
    for p in (7, 13):
        for l, nu in [(1, (2, 4)), (1, (2, 2)), (2, (1, 2, 3)),
                      (2, (5, 5, 3)), (2, (1, 2, 1, 2)),
                      (2, (5, 3, 3, 3)), (1, (1, 2, 3, 2, 4))]:
            if len(nu)-l > 3 and p > 7:
                continue
            k = "zero" if sum(nu) % 6 == 0 else "nonzero"
            c = check(p, l, nu)
            a = tally.setdefault(k, [0, 0, 0])
            for i, v in enumerate(c):
                a[i] += v
    print("rank drop, dependent nonzero, general", tally)
