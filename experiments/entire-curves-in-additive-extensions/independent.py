#!/usr/bin/env python3
"""Local algebra of rational sections of additive (G_a) torsors, exact over Q.

[1] A chart change [a:b] -> [a+hb:b] with h regular keeps the pole orders and
    the indeterminacy of a rational section; the non-unit chart
    [a:b] -> [xa+hb:b] is the negative control.
[2] On E: y^2 = x^3 - x, a principal part p at the origin O (the point at
    infinity) glues a G_a-torsor over E. It is nonsplit iff Res_O(p dx/y) != 0,
    cross-checked against the Weierstrass gap at O. Principal parts of
    functions regular on E - O are the trivial negative control.
[3] Local sections at O of such a nonsplit torsor form a translate of an
    additive subgroup that is not a subgroup, yet is a group under the
    translated law q*r = q + r - e.
Exit status 0 iff every check passes.
"""
import random
import sys
from fractions import Fraction as F
from itertools import product
from math import comb

FAILED = []


def check(name, ok):
    print(("ok    " if ok else "FAIL  ") + name)
    if not ok:
        FAILED.append(name)


def dadd(*ds):  # sum of sparse vectors {key: coefficient}
    r = {}
    for d in ds:
        for k, c in d.items():
            r[k] = r.get(k, 0) + c
    return {k: c for k, c in r.items() if c}


def dscale(d, t):
    return {k: t * c for k, c in d.items() if t * c}


# [1] charts over the local ring of the origin in A^2 = Spec Q[x, y]


def pmul(p, q):
    r = {}
    for (i, j), c in p.items():
        for (k, l), d in q.items():
            r[i + k, j + l] = r.get((i + k, j + l), 0) + c * d
    return {m: c for m, c in r.items() if c}


def poly(*terms):  # poly((c, i, j), ...) = sum of c x^i y^j
    return dadd(*({(i, j): F(c)} for c, i, j in terms))


def val(p, w):  # monomial valuation of weight w; a valuation on Q[x, y]
    return min((w[0] * i + w[1] * j for i, j in p), default=float("inf"))


def pole(a, b, w):  # pole order of a/b along w (0 if none)
    return max(val(b, w) - val(a, w), 0)


def chart(u, h):  # [a:b] -> [u a + h b : b]
    return lambda a, b: (dadd(pmul(u, a), pmul(h, b)), b)


ARCS = [arc for arc in product(range(-2, 3), repeat=3) if any(arc)]


def on_arc(p, arc):  # p(lam t, mu t + nu t^2) as {power of t: coefficient}
    lam, mu, nu = arc
    r = {}
    for (i, j), c in p.items():
        for k in range(j + 1):
            r[i + j + k] = r.get(i + j + k, 0) + c * lam**i * comb(j, k) * mu ** (j - k) * nu**k
    return {e: c for e, c in r.items() if c}


def limits(a, b):  # limit [alpha:beta] of [a:b] at t = 0 on each arc; None if a = b = 0 there
    out = []
    for arc in ARCS:
        A, B = on_arc(a, arc), on_arc(b, arc)
        m = min([*A, *B], default=None)
        out.append(None if m is None else (A.get(m, F(0)), B.get(m, F(0))))
    return out


def n_points(ls):  # distinct limit points; more than one means indeterminate at the origin
    return len({l[0] / l[1] if l[1] else "inf" for l in ls if l})


def part_charts():
    print("[1] charts [a:b] -> [a+hb:b] at the origin of A^2")
    one, x, y = poly((1, 0, 0)), poly((1, 1, 0)), poly((1, 0, 1))
    sections = {
        "3+xy": (poly((3, 0, 0), (1, 1, 1)), one),
        "1/x^2": (one, poly((1, 2, 0))),
        "y/x": (y, x),
        "(y+x^3)/(x^2-y^3)": (poly((1, 0, 1), (1, 3, 0)), poly((1, 2, 0), (-1, 0, 3))),
    }
    hs = [poly((2, 0, 0), (1, 1, 0), (-3, 0, 2)), poly((F(-1, 2), 0, 0), (1, 1, 1)), poly((5, 0, 3))]
    weights = [(1, 0), (0, 1), (1, 1), (2, 1), (1, 3)]
    base = {s: limits(a, b) for s, (a, b) in sections.items()}
    check("test sections: 1/x^2 has a pole of order 2 on x=0; y/x and (y+x^3)/(x^2-y^3) "
          "are indeterminate at the origin, 3+xy and 1/x^2 are not",
          pole(*sections["1/x^2"], (1, 0)) == 2
          and [n_points(base[s]) > 1 for s in sections] == [False, False, True, True])
    inverse = kept_pole = moved = kept_indet = True
    for s, (a, b) in sections.items():
        for h in hs:
            a2, b2 = chart(one, h)(a, b)
            h0 = h.get((0, 0), F(0))
            new = limits(a2, b2)
            inverse &= chart(one, dscale(h, -1))(a2, b2) == (a, b)
            kept_pole &= all(pole(a, b, w) == pole(a2, b2, w) for w in weights)
            moved &= new == [l and (l[0] + h0 * l[1], l[1]) for l in base[s]]
            kept_indet &= n_points(new) == n_points(base[s])
    check("[a:b] -> [a+hb:b] is undone by [a:b] -> [a-hb:b]", inverse)
    check("pole orders along x=0, y=0 and three valuations centred at the origin are unchanged", kept_pole)
    check(f"limits along {len(ARCS)} arcs move by the fibre map [a+h(0)b:b], which fixes the pole point [1:0]",
          moved)
    check("indeterminacy at the origin is unchanged", kept_indet)
    a2, b2 = chart(x, hs[0])(*sections["1/x^2"])
    a3, b3 = chart(x, hs[0])(*sections["y/x"])
    check("negative control [a:b] -> [xa+hb:b]: the pole of 1/x^2 on x=0 drops to order 1",
          pole(a2, b2, (1, 0)) == 1)
    check("negative control [a:b] -> [xa+hb:b]: y/x becomes determinate at the origin",
          n_points(limits(a3, b3)) == 1)


# [2] Laurent expansions at O on E: y^2 = x^3 - x, uniformizer z = -x/y

N = 32  # working precision in powers of the uniformizer
LONG = 4 * N


def smul(p, q, n):  # product of power series modulo t^n
    r = [F(0)] * n
    for i, a in enumerate(p[:n]):
        if a:
            for j, b in enumerate(q[: n - i]):
                r[i + j] += a * b
    return r


def sinv(p, n):  # inverse of a power series with p[0] != 0, modulo t^n
    r = [1 / p[0]]
    for k in range(1, n):
        r.append(-sum(p[i] * r[k - i] for i in range(1, min(k, len(p) - 1) + 1)) / p[0])
    return r


def fixed_point(step):  # solution of u = step(u) in t Q[[t]], modulo t^N
    u = [F(0)] * N
    for _ in range(N):
        u = step(u)
    return u


def mono(k):
    return [F(int(i == k)) for i in range(N)]


class Laurent:
    """t^v (c[0] + c[1] t + ...), known modulo t^(v + len(c))."""

    def __init__(self, v, c):
        self.v, self.c = v, [F(a) for a in c]

    def top(self):
        return self.v + len(self.c)

    def __getitem__(self, e):
        if e >= self.top():
            raise ValueError("coefficient beyond working precision")
        return self.c[e - self.v] if e >= self.v else F(0)

    def __add__(self, o):
        o = o if isinstance(o, Laurent) else const(o)
        v = min(self.v, o.v)
        return Laurent(v, [self[e] + o[e] for e in range(v, min(self.top(), o.top()))])

    def __neg__(self):
        return Laurent(self.v, [-a for a in self.c])

    def __sub__(self, o):
        return self + -o

    def __mul__(self, o):
        if not isinstance(o, Laurent):
            return Laurent(self.v, [a * o for a in self.c])
        return Laurent(self.v + o.v, smul(self.c, o.c, min(len(self.c), len(o.c))))

    __rmul__ = __mul__

    def __pow__(self, e):
        r = const(1)
        for _ in range(e):
            r = r * self
        return r

    def inv(self):
        k = next(i for i, a in enumerate(self.c) if a)
        return Laurent(-self.v - k, sinv(self.c[k:], len(self.c) - k))

    def d(self):
        return Laurent(self.v - 1, [(self.v + k) * a for k, a in enumerate(self.c)])

    def pp(self):  # principal part {k: coefficient of t^-k}
        return {-e: self[e] for e in range(self.v, 0) if self[e]}


def const(a):
    return Laurent(0, [a] + [0] * LONG)


Z = Laurent(1, [1] + [0] * LONG)
# w = -1/y satisfies w = z^3 - z w^2; then x = z/w and y = -1/w
W_INV = Laurent(0, fixed_point(lambda w: [a - b for a, b in zip(mono(3), [F(0)] + smul(w, w, N - 1))])).inv()
X, Y = Z * W_INV, -W_INV
OMEGA = X.d() * Y.inv()  # dx/y = OMEGA dz, regular and nonvanishing
# near (0,0) the uniformizer is s = y, and x = x^3 - s^2
X_AT_P = Laurent(0, fixed_point(lambda u: [a - b for a, b in zip(smul(smul(u, u, N), u, N), mono(2))]))


def res(f):  # Res_O(f dx/y)
    return (f * OMEGA)[-1]


def res_pp(p):  # Res_O(p dx/y) for a principal part p = {k: coefficient of z^-k}
    return sum((c * OMEGA[k - 1] for k, c in p.items()), F(0))


def from_pp(p):  # the Laurent tail sum of p[k] z^-k
    K = max(p, default=0)
    return Laurent(-K, [p.get(K - i, 0) for i in range(K)] + [0] * LONG)


def gap_function(n):  # regular on E - O, pole of exact order n >= 2 at O
    return X ** (n // 2) if n % 2 == 0 else X ** ((n - 3) // 2) * Y


M = 16  # largest pole order in the principal-part space
BASIS = {n: gap_function(n).pp() for n in range(2, M + 1)}


def reduce_pp(p):  # (c, f) with f regular on E - O and p = PP_O(f) + c z^-1
    f = const(0)
    for n in range(max(p, default=1), 1, -1):
        t = p.get(n, 0) / BASIS[n][n]
        if t:
            f, p = f + t * gap_function(n), dadd(p, dscale(BASIS[n], -t))
    return p.get(1, F(0)), f


NONSPLIT = {
    "z^-1": {1: F(1)},
    "PP_O(y/x)": (Y * X.inv()).pp(),
    "3z^-5 - z^-2 + z^-1/2": {5: F(3), 2: F(-1), 1: F(1, 2)},
}
TRIVIAL = {"PP_O(x)": X.pp(), "PP_O(x^2 - 3xy + 5y)": (X**2 - 3 * X * Y + 5 * Y).pp()}


def part_elliptic():
    print("[2] principal parts at O on E: y^2 = x^3 - x, z = -x/y")
    check("the expansions of x and y satisfy y^2 = x^3 - x and z = -x/y to working precision",
          not any((Y * Y - X**3 + X).c) and not any((-X * Y.inv() - Z).c))
    check("Weierstrass gap: x^i y^j (j < 2) has a pole of exact order 2i+3j at O, "
          "so no function regular on E - O has a simple pole there",
          all(max(b) == n for n, b in BASIS.items()))
    check("residue theorem: Res_O(x^i y^j dx/y) = 0 for all 2i+3j <= 20",
          all(res(X**i * Y**j) == 0 for i in range(11) for j in range(7) if 2 * i + 3 * j <= 20))
    r1 = OMEGA[0]
    r_o = res(Y * X.inv())
    r_p = (X_AT_P.d() * X_AT_P.inv())[-1]
    check(f"Res_O(z^-1 dx/y) = {r1}; (y/x) dx/y = dx/x has residues {r_o} at O and {r_p} at (0,0), "
          "its only poles, summing to 0",
          r1 == 2 and r_o == -2 and r_p == 2)
    for name, p in {**NONSPLIT, **TRIVIAL}.items():
        c, f = reduce_pp(p)
        r = res_pp(p)
        best = (from_pp(p) - f).pp()  # the section is -f on E - O and p - f near O
        if name in TRIVIAL:
            check(f"{name} (control): Res_O = {r}; split, with a section regular on all of E",
                  r == 0 and c == 0 and best == {})
        else:
            check(f"{name}: Res_O = {r} = {r1} * {c} != 0; nonsplit, best section has a simple pole at O",
                  r == r1 * c != 0 and best == {1: c})


# [3] translated subgroups


def coset_facts(p, rng):
    """Sample sections p + PP_O(f), f regular on E - O; membership is tested by the residue only."""
    target = res_pp(p)

    def inside(q):
        return max(q, default=0) <= M and res_pp(q) == target

    def coeff():
        return F(rng.randint(-9, 9), rng.randint(1, 5))

    S = [dadd(p, *(dscale(b, coeff()) for b in BASIS.values())) for _ in range(5)]
    e = S[0]

    def star(q, r):  # translated law with identity e
        return dadd(q, r, dscale(e, -1))

    def inverse(q):
        return dadd(dscale(e, 2), dscale(q, -1))

    group = (all(map(inside, S))
             and all(inside(star(q, r)) and star(q, r) == star(r, q) for q in S for r in S)
             and all(star(star(q, r), s) == star(q, star(r, s)) for q in S for r in S for s in S)
             and all(star(e, q) == q and inside(inverse(q)) and star(q, inverse(q)) == e for q in S))
    translate = all(res_pp(dadd(q, dscale(e, -1))) == 0 for q in S)
    return group, translate, inside({}), [inside(dadd(q, r)) for q in S for r in S]


def part_cosets():
    print(f"[3] sections regular on E - O with pole order <= {M} at O, as translated subgroups")
    rng = random.Random(0)
    for name, p in NONSPLIT.items():
        group, translate, zero, sums = coset_facts(p, rng)
        check(f"{name}: a translate of a subgroup and a group under q*r = q+r-e, "
              "yet it misses 0 and contains no sum of two of its elements",
              group and translate and not zero and not any(sums))
    for name, p in TRIVIAL.items():
        group, translate, zero, sums = coset_facts(p, rng)
        check(f"{name} (control): the same construction gives a subgroup",
              group and translate and zero and all(sums))


if __name__ == "__main__":
    part_charts()
    part_elliptic()
    part_cosets()
    print(f"{len(FAILED)} check(s) failed" if FAILED else "all checks passed")
    sys.exit(1 if FAILED else 0)
