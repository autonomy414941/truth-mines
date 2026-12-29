"""Arithmetic of the two pencils for cubic spin support. Python 3, SymPy."""

from itertools import permutations, product
from math import gcd

from sympy import Poly, Symbol, discriminant, resultant


def require(condition, *info):
    if not condition:
        raise ValueError(info)


N = 18
UNITS = [g for g in range(N) if gcd(g, N) == 1]
POS = [g for g in UNITS if g % 6 == 1]


def data(m, g, n=9):
    return tuple((g*x) % N for x in (m*N//n - 3, -m*N//n - 3, 3, 3))


def hodge(indices, rank):
    # Nonzero inertia eigenvalues are recorded by fractional indices.
    # In each application a nontrivial scalar or full-rank inertia
    # excludes global invariants.
    require(all(0 <= a < N for a in indices))
    v, r = divmod(sum(indices), N)
    require(r == 0)
    antihol = v-rank
    hol = sum(a != 0 for a in indices) - v - rank
    require(hol >= 0 and antihol >= 0, hol, antihol, indices)
    return hol, antihol


def first(g):
    x, y = data(1, g), data(2, g)
    h = tuple((x[i]+y[i]) % N for i in range(2))
    require(h == ((0, 6) if g % 6 == 1 else (0, 12)))
    fiber = h + x[2:] + y[2:]
    require(hodge(fiber, 1) == ((3, 0) if g % 6 == 1 else (0, 3)))
    # At zero the stationary side has b_1,b_2 and the glued zero;
    # at infinity it has b_1,b_2 and the glued infinity.
    d0, di = (1 + int(i != 0) for i in h)
    for j in range(2):
        require((sum(y[2:])+h[j]) % N != 0)
    zero = (x[0],)*d0 + (y[1],)*di
    inf = (x[1],)*di + (y[0],)*d0
    collisions = tuple((a+b) % N for a, b in product(x[2:], y[2:]))
    require(all(collisions) and all(zero) and all(inf))
    # (t,u) general, one coincidence, and two coincidences.
    for blocks in ((1, 1, 1, 1), (2, 1, 1), (2, 2)):
        rem = tuple(i for b in blocks for i in
                    ((collisions[0],)*b+(0,)*(3-b)))
        require(hodge(zero+inf+rem, 3) == hodge(zero+inf+collisions, 3))
    return (zero, inf) + tuple((a, 0, 0) for a in collisions)


def second(f, z, match):
    out = []
    for i, a in enumerate(f):
        y = z[match[i]] if i in match else 0
        out.extend((x+y) % N for x in a)
    for j, b in enumerate(z):
        if j not in match.values():
            out.extend((b,)*3)
    return tuple(out)


def all_pencils():
    require(len(UNITS) == 6 and POS == [1, 7, 13])
    for g in UNITS:
        plus = g in POS
        dims = [hodge(data(i, g), 1) for i in (1, 2, 5)]
        require(sorted(dims) == sorted([(1, 1)]+[(2, 0) if plus else (0, 2)]*2))
        require(all(sum(d) == 2 for d in dims))
        f = first(g)
        a, b = hodge(sum(f, ()), 3)
        require(a+b == 4)
        z = data(5, g)
        require(b == 2*(sum(z) == N) if plus else a == 2*(sum(z) == 3*N))
        t = second(f, z, {0: 0, 1: 1})
        require(t[:6] == ((6, 0, 0, 0, 0, 6) if plus else (12, 0, 0, 0, 0, 12)))
        require(hodge(t, 3) == ((6, 0) if plus else (0, 6)))
        print("g =", g, "first", f[:2], "H^1", (a, b),
              "second", t[:6], "H^1", hodge(t, 3))
    # Unordered pairs on the base with ordered choices on the third curve.
    good = []
    for i in range(6):
        for j in range(i+1, 6):
            for s, t in permutations(range(4), 2):
                match = {i: s, j: t}
                if all(hodge(second(first(g), data(5, g), match), 3)[1] == 0
                       for g in POS):
                    good.append((i, j, s, t))
    require(good == [(0, 1, 0, 1)], good)
    print("generic second pencil, 1/180 endpoint assignments work")


def symbols():
    s = Symbol("s")
    for n, ms, a, norm in [(9, [1, 2, 5], 1, 1), (18, [1, 5, 7], -1, 3)]:
        require([hodge(data(m, 1, n), 1) for m in ms] == [(1, 1), (2, 0), (2, 0)])
        f = s**3-3*s+a
        require(discriminant(f, s) == 81)
        require(Poly(f, s, modulus=2).is_irreducible)
        require(Poly(f, s, modulus=3) == Poly((s+a)**3, s, modulus=3))
        for t in (s+2, s-1):
            require(resultant(f, t, s) == norm)
        # One root in (1,2), both others in (-2,1).
        require(all(f.subs(s, l)*f.subs(s, r) < 0 for l, r in [(-2, -1), (-1, 1), (1, 2)]))
        if n == 18:
            require(Poly(f.subs(s, s+1), s) == Poly(s**3+3*s**2-3, s))
        print("n =", n, "norms", (norm, norm), "discriminant 81")


if __name__ == "__main__":
    all_pencils()
    symbols()
