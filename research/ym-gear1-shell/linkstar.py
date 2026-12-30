"""Isolated max-link program. Run in a fresh process so the caches use the
link stabilizer throughout. Reuses the face proof without modifying its files.
"""

import boxstar as b
from boxstar import Program, move, upper, lower, tau, Form, shape, tiles, reps, mat, origin
from functools import lru_cache
from itertools import permutations, product
from fractions import Fraction

E = (0, 1, 0, 0)


def linkshells(n):
    P = set(upper(E))
    for k in range(n + 1):
        N = set(t for x in P for t in b.joins(x))
        yield P, N
        P = P.union(q for y in N for q in tiles(y))


@lru_cache(None)
def image(x):
    return tuple(
        tuple(E[a] + h * (x[i] - E[i]) for a, (i, h) in enumerate(zip(p, s)))
        for p, s in b.rotations
    )


def configure():
    if (
        b.shape.cache_info().currsize
        or b.orbit.cache_info().currsize
        or b.flip.cache_info().currsize
        or b.cyclic.cache_info().currsize
    ):
        raise RuntimeError("Run max-link calculation in fresh process")
    b.rotations = [
        ((0,) + t, s) for t in permutations((1, 2, 3)) for s in product((-1, 1), repeat=4)
    ]
    b.orbit = image
    b.boxes = linkshells


class Link(Program):
    @lru_cache(None)
    def D(self, e):
        return sum(self.s(j) for j in upper(e))

    @lru_cache(None)
    def R(self, e, p):
        return sum(self.a(i, p) for i in upper(e))

    @lru_cache(None)
    def DD(self, e, f):
        return sum(self.R(e, p) for p in upper(f))

    def scalar(self, X):
        Y = [None, E] + list(X)

        def entry(i, j):
            if i == None and j == None:
                return 1
            if i == None or j == None:
                r = i or j
                return self.D(E) if r == E else self.s(r)
            if i == E and j == E:
                return self.DD(E, E)
            if i == E or j == E:
                return self.R(E, j if i == E else i)
            return self.a(i, j)

        self.psd(mat(Y, entry))

    def linkbound(self, e, X):
        cap = self.cap
        delta = self.D(E) - self.D(e)
        self.pos(delta)
        l, h = self.dom
        z = self.DD(E, E) - self.DD(E, e)
        self.pos(100 * z - l * delta, h * delta - 100 * z)
        for p in X:
            dp = self.R(E, p) - self.R(e, p)
            self.pos(dp, cap * delta - 100 * dp)

    def money(self, P):
        cap = self.cap
        y = self.D(E)
        yy = self.DD(E, E)
        l, h = self.dom
        self.pos(100 * y - l, h - 100 * y, 100 * (l + h) * y - 10000 * yy - l * h)
        for p in reps(P):
            t = self.s(p)
            z = self.R(E, p)
            self.pos(
                t,
                cap - 100 * t,
                100 * z - l * t,
                h * t - 100 * z,
                cap * (100 * y - l) - 100 * (100 * z - l * t),
                cap * (h - 100 * y) - 100 * (h * t - 100 * z),
            )
        K = [t[1] for t in self.keys if t[0] == "a"]
        for i, j in K:
            s = self.s(i)
            t = self.s(j)
            z = self.a(i, j)
            self.pos(
                z, cap * s - 100 * z, cap * t - 100 * z, cap**2 - 100 * cap * (s + t) + 10000 * z
            )
        # Positive products of differences of adjacent link sums
        Y = set(t for p in upper(E) for t in lower(p))
        for e in Y:
            for f in Y:
                self.pos(yy - self.DD(E, e) - self.DD(E, f) + self.DD(e, f))

    def build(self, l, h, depth, det, cap):
        self.dom = (l, h)
        self.cap = cap
        return self.setup(0, cap, depth, det)


if __name__ == "__main__":
    import sys
    from starfind import log, solve, compress

    configure()
    for kw in sys.argv[1:]:
        q = Link().build(*map(int, kw.split(",")))
        pr = q.package()
        log(kw, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        y, H, ans = solve(*pr)
        lb, pack = compress(pr, y, H)
        open("link" + kw + ".xz", "wb").write(pack)
