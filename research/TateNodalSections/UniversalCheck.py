#!/usr/bin/env python3
"""Exact arithmetic controls for simultaneous Frobenius generation."""
from itertools import permutations
from math import gcd
from random import Random


def check(z):
    if not z:
        raise ArithmeticError("unexpected test result")


def primitive(z):
    c = gcd(*z)
    if c == 0:
        return ()
    return tuple(x//c for x in z)


def insert(echelon, z):
    z = primitive(z)
    while z:
        i = next(j for j, x in enumerate(z) if x)
        if i not in echelon:
            echelon[i] = z
            return z
        b = echelon[i]
        z = primitive(tuple(x*b[i]-y*z[i] for x, y in zip(z, b)))
    return ()


def closure(gens, bracket):
    echelon = {}
    basis = []
    for g in gens:
        u = insert(echelon, g)
        if u:
            basis.append(u)
    i = 0
    while i < len(basis):
        for j in range(i):
            u = insert(echelon, bracket(basis[j], basis[i]))
            if u:
                basis.append(u)
        i += 1
    return len(basis)


def sl2(x, y):
    a, b, c = x
    d, e, f = y
    return b*f-c*e, 2*(a*e-b*d), 2*(c*d-a*f)


def action(t, u, std, adj):
    a, b, c = t
    v = []
    for j in range(std):
        x, y = u[2*j:2*j+2]
        v += [a*x+b*y, c*x-a*y]
    for j in range(adj):
        k = 2*std+3*j
        v += sl2(t, u[k:k+3])
    return tuple(v)


def sl2_lifts(std, adj, rng):
    n = 3+2*std+3*adj
    k = max(2, (2+std+1)//2, (3+adj+1)//2 if adj else 0)

    def bracket(x, y):
        a = action(x[:3], y[3:], std, adj)
        b = action(y[:3], x[3:], std, adj)
        return sl2(x[:3], y[:3])+tuple(z-w for z, w in zip(a, b))

    def torus():
        a, b = rng.randrange(1, 11), rng.randrange(1, 11)
        t = 1+2*a*b, -2*a*(1+a*b), 2*b
        check(t[0]**2+t[1]*t[2] == 1)
        u = tuple(rng.randrange(-6, 7) for _ in range(n-3))
        return t+tuple(-x for x in action(t, u, std, adj))

    for _ in range(20):
        gens = [torus() for _ in range(k)]
        lo = closure(gens[:-1], bracket)
        hi = closure(gens, bracket)
        check(lo < n)
        if hi == n:
            print("SL2 standard,adjoint copies, threshold, two ranks", std, adj, k, lo, hi)
            return
    raise ArithmeticError("no generating configuration in the given sample")


def translations(r):
    def bracket(x, y):
        return (0,)+tuple(x[0]*b-y[0]*a for a, b in zip(x[1:], y[1:]))

    t = (1,)+(0,)*r
    ts = [t]+[tuple(int(j == 0 or j == i) for j in range(r+1))
              for i in range(1, r+1)]
    check(closure(ts[:-1], bracket) == r)
    check(closure(ts, bracket) == r+1)
    # Frobenius-like matrices [D, (D-1)u; 0, I]. Check their powers
    # directly on the fixed-space equations, including one omission.
    for omit in range(r+2):
        E = {}
        rows = ts+[(1,)+tuple(range(2, r+2))]
        for i, row in enumerate(rows):
            if i == omit:
                continue
            D, k = 3+i, i+2
            v = [0]*r
            e = 1
            for _ in range(k):
                e *= D
                v = [D*a+(D-1)*b for a, b in zip(v, row[1:])]
            check(tuple([e-1]+v) == tuple((e-1)*x for x in row))
            insert(E, tuple([e-1]+v))
        check(len(E) == r+1)


def compose(x, y):
    return tuple(x[i] for i in y)


def cycle_type(x):
    todo = set(range(len(x)))
    lengths = []
    while todo:
        i, j = min(todo), 0
        while i in todo:
            todo.remove(i)
            i, j = x[i], j+1
        lengths.append(j)
    return tuple(sorted(lengths))


def components(n):
    rng = Random(5300+n)
    buckets = {}
    for x in permutations(range(n)):
        buckets.setdefault(cycle_type(x), []).append(x)
    identity = tuple(range(n))
    buckets.pop(cycle_type(identity))
    reps = [rng.choice(b) for b in buckets.values() for _ in range(2)]
    for j in range(len(reps)):
        gens = reps[:j]+reps[j+1:]
        group = {identity}
        todo = [identity]
        while todo:
            x = todo.pop()
            for y in gens:
                w = compose(x, y)
                if w not in group:
                    group.add(w)
                    todo.append(w)
        check(len(group) == 1+sum(map(len, buckets.values())))
    print("symmetric group degree, classes, omissions", n, len(buckets)+1, len(reps))


def unipotent():
    # N^2=0 while every nonzero multiple of N has rank one.
    for k in range(1, 50):
        image = lambda x, y: (k*y, 0)
        check(image(0, 1) != (0, 0) and image(*image(0, 1)) == (0, 0))


def main():
    rng = Random(316)
    for std, adj in [(0, 0), (1, 0), (2, 0), (3, 0), (9, 0),
                     (0, 1), (0, 2), (0, 3), (0, 6), (3, 2), (4, 5), (7, 4)]:
        sl2_lifts(std, adj, rng)
    for r in range(1, 19):
        translations(r)
    print("Kummer sizes 1 through 18 with all omissions")
    for n in range(2, 7):
        components(n)
    unipotent()
    print("additive control fixed rank 1 generalized rank 2")


if __name__ == "__main__":
    main()
