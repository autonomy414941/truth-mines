"""Stationary Palm sums: a marked square sampled with its own action.
Double all geometric coordinates throughout. Group averages include reflections.
"""

import boxstar as b
from boxstar import origin, lower, upper, tau, tiles, lin, Form, mat, cache
from clusterstar import Cluster
from pivotpath import Pivot
from itertools import permutations, product


@cache
def change(r):
    return tau(r) + tuple(i for i in b.J if i not in tau(r))


def place(r, p):
    return tuple(p[i] - r[i] for i in change(r))


def order(r, p):
    i, j = tau(p)
    q = change(r)
    return 1 if q.index(i) < q.index(j) else -1


@cache
def flatword(word):
    # A sequence of link centers determines its circuit up to cyclic shift
    # and reversal. Translate using its first link center.
    W = []
    for w in (word, word[::-1]):
        for k in range(len(word)):
            x = w[k]
            (a,) = tau(x)
            for tail in permutations([i for i in b.J if i != a]):
                p = (a,) + tail
                for s in product((1, -1), repeat=4):
                    W.append(
                        tuple(
                            tuple(h * (y[i] - x[i]) for i, h in zip(p, s)) for y in w[k:] + w[:k]
                        )
                    )
    return min(W)


class Ordinary(Cluster, Pivot):
    def local(self, d, r, cap, dmax, cd, wd, pd, pm, top):
        self.build(0, d, r, cap, dmax, 0, 0)
        if cd:
            self.supplement(cd, 3)
        if wd:
            self.add(wd, 1)
        if pd:
            self.more(pd, pm, 1, 2)
        if top:
            self.masks(1, top, 1)
        if cap < 200:
            self.pos(1076685 - 100000 * self.obj)
        return self


class Palm(Ordinary):
    @cache
    def a(self, x, y):
        # scalar triple rooted at any of its factors
        return self.unroot((origin, x, y))

    @cache
    def third(self, x, y, z):
        return self.unroot((origin, x, y, z))

    @cache
    def unroot(self, W):
        out = []
        for i, r in enumerate(W):
            R = tuple(place(r, p) for p in W[:i] + W[i + 1 :])
            out.append(b.shape(*R))
        return self.variable(("a" if len(W) == 3 else "h3", min(out)), 0, 4 if len(W) == 3 else 8)

    @cache
    def sv(self, t, x, y):
        a = super().sv(t, x, y)
        if x != y:
            r = order(t, x) * order(t, y)
            b1 = super().sv(place(t, origin), place(t, x), place(t, y))
            self.zero(a - r * b1)
        return a

    @cache
    def sd3(self, t, x, y, z):
        a = super().sd3(t, x, y, z)
        b1 = super().sd3(*[place(t, i) for i in (origin, x, y, z)])
        self.zero(a - b1)
        return a

    @cache
    def s(self, x):
        return self.variable(("s", min(b.shape(x), b.shape(place(x, origin)))), 0, 2)

    def two(self, i, j):
        return self.s(place(i, j))

    def glob(self, t):
        # constant (vacuum), then finite integrated difference
        h, X = t
        if h == "s":
            return 0, lin(1)
        if h == "a":
            return 0, self.two(*X)
        if h == "v":
            p, q = X
            r = order(p, q)
            k = place(p, q)
            A, u = b.signedpair(origin, k)
            y = u * self.variable(("plain", h, A), -2, 2)
            j = place(q, p)
            D, w = b.signedpair(origin, j)
            v = w * self.variable(("plain", h, D), -2, 2)
            self.zero(r * y - order(q, p) * v)
            return 0, r * y
        if h == "h3":
            p, q, r = X
            return 0, self.a(place(p, q), place(p, r))
        if h == "sv":
            t, p, q = X
            return 0, order(t, p) * order(t, q) * self.v(place(t, p), place(t, q))
        if h == "three":
            p, e = sorted(X, key=lambda i: len(tau(i)), reverse=True)
            R = upper(place(p, e))
            return 0, sum(self.a(i, j) for i in R for j in R)
        if h == "sd3":
            t, Q = X
            return 0, self.d3(*(place(t, i) for i in Q))
        if h == "d3":
            return 0, self.variable(("plain", h), 0, 9)
        if h == "loop":
            return 1, -self.variable(("plain", h, flatword(X)), 0, len(X) ** 4)
        raise ValueError(h, X)

    def uniform(self, fixture=False):
        base = Ordinary()
        base.local(
            1,
            1,
            200 if fixture else 50,
            1200 if fixture else 150,
            1,
            1,
            1,
            2,
            4800 if fixture else 524,
        )
        c, e, g, p, bx = base.package()
        v = [1]
        linparts = [Form()]
        for t, i in base.keys.items():
            if i != len(v):
                raise ArithmeticError
            a, z = self.glob(t)
            v.append(a)
            linparts.append(z)

        def scalar(t):
            return sum(a * v[i] for i, a in t.items())

        def lift(t):
            return sum((a * linparts[i] for i, a in t.items()), Form())

        for eq in e:
            if scalar(eq):
                raise ValueError(eq)
            self.zero(lift(eq))
        for f in g:
            if scalar(f) == 0:
                self.pos(lift(f))
        for M in p:
            A = [[scalar(z) for z in row] for row in M]
            d = len(A)
            m = range(d)
            F = [[lift(z) for z in row] for row in M]
            Z = [i for i in m if A[i][i]]
            if not Z:
                if any(any(row) for row in A):
                    raise ArithmeticError("vacuum")
                self.psd(F)
                continue
            r = Z[0]
            b0 = A[r][r]
            if b0 <= 0:
                raise ArithmeticError("pivot")
            if any(b0 * A[i][j] != A[i][r] * A[r][j] for i in m for j in m):
                raise ValueError("rank", A)
            self.psd(
                mat(
                    [i for i in m if i != r],
                    lambda i, j: (
                        b0 * F[i][j] - A[i][r] * F[r][j] - A[r][j] * F[i][r] + A[i][j] * F[r][r]
                    ),
                )
            )
        return self

    def make(self, d, r, cd, wd, pd, un, mode):
        self.local(d, r, 50, 150, cd, wd, pd, 2, 524)
        if un:
            self.uniform()

        def corners(dual):
            go = upper if dual else lower
            W = sorted({q for z in go(origin) for q in go(z)})
            return sum(self.s(t) for q in W for t in tiles(q))

        if mode in [0, 1]:
            self.obj = -corners(mode)
        elif mode == 2:
            self.obj = -self.s(origin)
        elif mode == 3:
            self.obj = -sum(self.s(t) for e in lower(origin) for t in upper(e))
        elif mode == 4:
            self.obj = -corners(0) - corners(1)
        else:
            raise ValueError(mode)
        return self
