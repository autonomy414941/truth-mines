"""Equivariant linear and Gram inequalities from stationary Wilson links.
All analysis of the action is in the paper. No data files or optimizer needed
to generate the integer constraints in this module.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, combinations, product
from fractions import Fraction
from math import gcd
import detours as dt
from detours import move, center

cache = lru_cache(None)
origin = (0, 0, 0, 0)
J = (0, 1, 2, 3)


def tau(x):
    return tuple(j for j in J if (x[j] + int(j < 2)) % 2)


def neighborhood(x, idx):
    return [move(x, i, u) for i in idx for u in (-1, 1)]


def joins(x):
    return neighborhood(x, J)


def lower(x):
    return neighborhood(x, tau(x))


def upper(x):
    return neighborhood(x, [j for j in J if j not in tau(x)])


def tiles(x):
    if len(tau(x)) == 1:
        return upper(x)
    if len(tau(x)) == 3:
        return lower(x)
    if len(tau(x)) in (0, 4):
        return [
            move(move(x, i, d), j, e)
            for i, j in combinations(J, 2)
            for d, e in product((-1, 1), repeat=2)
        ]
    raise ValueError(x)


def boxes(n):
    P = {origin}
    for k in range(n + 1):
        N = {y for x in P for y in joins(x)}
        yield P, N
        P = P.union(t for y in N for t in tiles(y))


def signed(p, q):
    return 1 if tau(p)[0] == tau(q)[0] else -1


rotations = [
    (i + j, s)
    for i in permutations((0, 1))
    for j in permutations((2, 3))
    for s in product((-1, 1), repeat=4)
]


@cache
def orbit(x):
    return tuple(tuple(x[i] * h for i, h in zip(p, s)) for p, s in rotations)


@cache
def shape(*args):
    return min(tuple(sorted(b)) for b in zip(*map(orbit, args)))


def reps(xs):
    return sorted(set(min(orbit(x)) for x in xs))


@cache
def flip(x):
    a, b = tau(x)
    return tuple(1 if i.index(a) < i.index(b) else -1 for i, _ in rotations)


@cache
def signedpair(x, y):
    A = shape(x, y)
    sig = {
        u * v
        for p, q, u, v in zip(orbit(x), orbit(y), flip(x), flip(y))
        if (p, q) == A or (q, p) == A
    }
    return (A, next(iter(sig)) if len(sig) == 1 else 0)


@cache
def cyclic(q):
    return min(
        w[j:] + w[:j]
        for row in zip(*map(orbit, q))
        for w in (row, row[::-1])
        for j in range(len(q))
        if w[j] == min(w)
    )


def red(x):
    return {i: v for i, v in x.items() if v}


class Form(dict):
    def __add__(p, q):
        r = Form(p)
        for i, a in q.items() if isinstance(q, Form) else [(0, q)]:
            w = r.get(i, 0) + a
            if w:
                r[i] = w
            else:
                r.pop(i, None)
        return r

    __radd__ = __add__

    def __neg__(p):
        return p * (-1)

    def __sub__(p, q):
        return p + (-q)

    def __rsub__(p, q):
        return (-p) + q

    def __mul__(p, n):
        return Form({i: v * n for i, v in p.items() if v * n})

    __rmul__ = __mul__


def lin(f):
    return f if isinstance(f, Form) else Form({0: f}) if f else Form()


def reduced(r):
    v = tuple(sorted(r.items()))
    h = gcd(*(a for i, a in v))
    return tuple((i, a // h) for i, a in v) if h > 1 else v


def pick(eq):
    piv = {}
    for z in eq:
        w = {i: Fraction(a) for i, a in z.items() if i}
        while w:
            k = max(w)
            if k not in piv:
                piv[k] = {j: c / w[k] for j, c in w.items()}
                yield z
                break
            a = w[k]
            for j, c in piv[k].items():
                b = w.get(j, 0) - c * a
                if b:
                    w[j] = b
                else:
                    w.pop(j, None)


def mat(T, fun):
    return [[lin(fun(i, j)) for j in T] for i in T]


def dropcols(eq, N):
    # remove one coordinate per independent exact stationarity equation
    # An arbitrary principal minor is valid. The chosen one retains full rank
    # on the subspace of solutions of the incidence equations.
    piv = {}
    for row in eq:
        w = {i: Fraction(a) for i, a in row.items() if i}
        while w:
            k = max(w)
            if k not in piv:
                piv[k] = {j: c / w[k] for j, c in w.items()}
                break
            a = w[k]
            for j, c in piv[k].items():
                w[j] = w.get(j, 0) - a * c
                if not w[j]:
                    w.pop(j)
    return [t for i, t in enumerate(N, 1) if i not in piv]


class Program:
    def __init__(self):
        self.keys = {}
        self.ends = [(1, 1)]
        self.eq = {}
        self.ge = {}
        self.ps = []
        self.tags = set()

    def variable(self, t, lo, hi):
        if t not in self.keys:
            self.keys[t] = len(self.ends)
            self.ends.append((lo, hi))
        i = self.keys[t]
        if self.ends[i] != (lo, hi):
            raise ValueError(t)
        return Form({i: 1})

    @cache
    def s(self, x):
        return self.variable(("s", shape(x)), 0, 2)

    @cache
    def a(self, x, y):
        return self.variable(("a", shape(x, y)), 0, 4)

    @cache
    def v(self, x, y):
        if x == y:
            return 2 * self.s(x) - self.a(x, x)
        t, u = signedpair(x, y)
        return self.variable(("v", t), -1, 1) * u if u else Form()

    @cache
    def dot(self, e, x, y):
        return self.v(x, y) * (signed(x, e) * signed(y, e))

    @cache
    def B(self, x, y):
        (e,) = set(lower(x)).intersection(lower(y))
        return self.a(x, y) + self.dot(e, x, y)

    @cache
    def d3(self, x, y, z):
        (h,) = set(upper(x)).intersection(upper(y), upper(z))
        a, b, c = (tuple(2 * j - i for i, j in zip(p, h)) for p in (x, y, z))
        return self.variable(("d3", min(shape(x, y, z), shape(a, b, c))), 0, 2)

    @cache
    def real(self, t):
        h = dt.labels(t)
        if h[0] == "one":
            return lin(1)
        if h[0] == "s":
            return 1 - self.s(h[1])
        if h[0] == "b":
            _, x, y = h
            return 1 - self.s(x) - self.s(y) + self.B(x, y)
        if h[0] == "d":
            return 1 - self.d3(*h[1:])
        if h[0] == "f":
            _, z, x, y, r = h
            return 1 - self.s(x) - self.s(y) + self.a(x, y) - r * self.v(x, y)
        return self.variable(("loop", cyclic(h[1])), -1, 1)

    def psd(self, M):
        M = [[lin(a) for a in row] for row in M]
        t = tuple(tuple(sorted(a.items())) for i, row in enumerate(M) for a in row[: i + 1])
        if len(M) == 1:
            self.pos(M[0][0])
        elif M and t not in self.tags:
            self.tags.add(t)
            self.ps.append(M)

    def pos(self, *r):
        for x in r:
            if x:
                self.ge[reduced(lin(x))] = 0

    def zero(self, z):
        if z:
            self.eq[reduced(z)] = 0

    def gram(self, T):
        return mat(T, lambda x, y: self.real(dt.join(x, y)))

    def scalar(self, X):
        Y = [None, origin] + [x for x in X if x != origin]

        def el(x, y):
            if x is None and y is None:
                return 1
            return self.s(y) if x is None else self.s(x) if y is None else self.a(x, y)

        self.psd(mat(Y, el))

    def package(self):
        return (
            self.obj,
            list(pick(map(lambda x: Form(dict(x)), self.eq))),
            [Form(dict(x)) for x in self.ge],
            self.ps,
            self.ends,
        )

    def force(self, e):
        a, s, v = self.a, self.s, self.v
        W = upper(e)
        for p in W:
            self.zero(sum(self.dot(e, p, q) for q in W))
        self.psd(mat(W[:-1], v))
        self.scalar(W)
        self.linkbound(e, [origin] + W)

    def linkbound(self, e, X):
        if not self.limit:
            return
        u, t = self.limit
        a, s = self.a, self.s
        W = upper(e)
        self.pos(u - t * sum(s(p) for p in W))
        for p in X:
            d = u * s(p) - t * sum(a(p, q) for q in W)
            self.pos(d, u * s(origin) - t * sum(a(origin, q) for q in W) - d)

    def vertex(self, x, P):
        W = sorted(set(tiles(x)).intersection(P))
        if len(W) < 6:
            return
        incidence = []
        self.scalar(W)
        for e in upper(x):
            T = upper(e)
            if set(T).issubset(W):
                self.linkbound(e, [origin] + W)
                incidence.append({W.index(p) + 1: signed(p, e) for p in T})
                for q in W:
                    self.zero(sum(signed(p, e) * self.v(p, q) for p in T))
        I = dropcols(incidence, W)
        self.psd(mat(I, self.v))

    def pair(self, i, j):
        x = self.s(i)
        y = self.s(j)
        t = self.a(i, j)
        for u in [t + self.v(i, j), t - self.v(i, j)]:
            b = 2 * t
            self.psd([[1, x, y, u], [x, 2 * x, b - u, b], [y, b - u, 2 * y, b], [u, b, b, 2 * b]])

    def tri(self, i, j, k):
        a, b, c = (self.s(h) for h in (i, j, k))
        u, h, w = self.B(i, j), self.B(j, k), self.B(i, k)
        t = self.d3(i, j, k) - a - b - c + u + h + w
        r = 2 * self.a(i, j)
        self.psd(
            [
                [1, a, b, c, u],
                [a, 2 * a, r - u, w, r],
                [b, r - u, 2 * b, h, r],
                [c, w, h, 2 * c, t],
                [u, r, r, t, 2 * r],
            ]
        )

    def poly(self, z, tri):
        X = lower(z)
        self.scalar(X)
        if tri:
            for A in product(X[:2], X[2:4], X[4:]):
                for i in range(3):
                    self.tri(*(A[i:] + A[:i]))

    def shortest(self, z, full=False):
        I = tau(z)
        if full:
            self.scalar(tiles(z))

        def paths(x):
            for pi in permutations(I):
                B = [x]
                for i in pi:
                    B.append(move(B[-1], i, 2 * (z[i] - x[i])))
                yield tuple(B)

        for ss in product((-1, 1), repeat=len(I) - 1):
            x = z
            for i, e in zip(I, (1,) + ss):
                x = move(x, i, e)
            self.psd(self.gram(list(paths(x))))

    def money(self, plist):
        s = self.s
        a = self.a
        o = origin
        l, h, w = self.lhw
        self.pos(w * s(o) - l, h - w * s(o), w * (l + h) * s(o) - w * w * a(o, o) - h * l)
        for p in reps(plist):
            self.pos(
                s(p),
                s(o) - s(p),
                w * a(o, p) - l * s(p),
                h * s(p) - w * a(o, p),
                w * (a(o, o) - a(o, p)) - l * (s(o) - s(p)),
                h * (s(o) - s(p)) - w * (a(o, o) - a(o, p)),
            )
        K = [t[1] for t in self.keys if t[0] == "a"]
        for i, j in K:
            self.pos(
                a(i, j),
                a(o, i) - a(i, j),
                a(o, j) - a(i, j),
                a(o, o) - a(o, i) - a(o, j) + a(i, j),
            )

    def diagonal(self, p, level):
        A, B = {}, {}
        a, s = self.a, self.s
        for f in [1, -1]:
            paths, W = dt.diagonals(p, *tau(p), 1, f)
            G = self.gram(paths)
            self.psd(G)
            if level < 2:
                continue
            for e, L in W[:2]:
                for g, R in W[2:]:
                    M = sum(a(i, j) for i in upper(e) for j in upper(g))
                    D = (
                        36 * G[0][1]
                        - 6 * sum(G[i][1] for i in L[1:])
                        - 6 * sum(G[0][j] for j in R[1:])
                    )
                    D += sum(G[i][j] for i in L[1:] for j in R[1:])
                    if (e, g) in B:
                        self.zero(B[e, g] - M + D)
                    A[e, g] = A[g, e] = M
                    B[e, g] = B[g, e] = M - D
        if level < 2:
            return
        A[None, None] = lin(1)
        B[None, None] = s(p)
        Y = lower(p)
        for e in Y:
            X = upper(e)
            A[None, e] = A[e, None] = sum(s(t) for t in X)
            B[None, e] = B[e, None] = sum(a(p, t) for t in X)
            A[e, e] = sum(a(t, u) for t in X for u in X)
            B[e, e] = self.variable(("three", shape(p, e)), 0, 288)
        l, h, w = self.lhw
        low = l if p == origin else 0
        for b, c in [(h, -w), (-low, w)]:
            self.psd(mat([None] + Y, lambda i, j: b * A[i, j] + c * B[i, j]))

    def setup(
        self,
        lo=140,
        hi=141,
        depth=3,
        det=2,
        level=2,
        dim4=1,
        stars=1,
        tri=1,
        pairs=1,
        cap=(4, 1),
        den=100,
    ):
        Z = list(boxes(depth))
        P = Z[depth][0]
        N = Z[depth - 1][1]
        self.limit = cap
        self.lhw = (lo, hi, den)
        self.obj = sum(self.s(p) for p in sorted(P))
        for y in reps(N):
            if len(tau(y)) == 1:
                self.force(y)
            else:
                self.shortest(y)
                self.poly(y, tri)
        if stars:
            for x in reps([t for y in N if len(tau(y)) == 1 for t in lower(y)]):
                self.vertex(x, P)
        if dim4:
            for z in reps([t for y in N if len(tau(y)) == 3 for t in upper(y)]):
                if set(tiles(z)).issubset(P):
                    self.shortest(z, True)
        if det:
            for p in reps(Z[det - 1][0]):
                self.diagonal(p, level)
        if pairs:
            V = [t[1] for t in self.keys if t[0] == "v"]
            for x, y in V:
                self.pair(x, y)
        self.money(P)
        return self
