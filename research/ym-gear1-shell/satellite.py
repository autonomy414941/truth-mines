"""Cubic lift on stars and cubes. Same-orbit terms require a joint orbit."""

import boxstar as b
import detours as dt
from boxstar import (
    tiles,
    tau,
    reps,
    mat,
    shape,
    origin,
    upper,
    lower,
    cache,
    Form,
    lin,
    product,
    permutations,
    combinations,
    signed,
    flip,
)


@cache
def signed3(t, x, y):
    rows = list(zip(b.orbit(t), b.orbit(x), b.orbit(y), flip(x), flip(y)))
    z = min((c, min(p, q), max(p, q)) for c, p, q, _, _ in rows)
    s = {i * j for c, p, q, i, j in rows if (c, min(p, q), max(p, q)) == z}
    return z, next(iter(s)) if len(s) == 1 else 0


class Twist(b.Program):
    @cache
    def third(self, x, y, z):
        return self.variable(("h3", shape(x, y, z)), 0, 8)

    @cache
    def sv(self, t, x, y):
        if x == y:
            return 2 * self.a(t, x) - self.third(t, x, x)
        lab, r = signed3(t, x, y)
        return r * self.variable(("sv", lab), -2, 2) if r else Form()

    @cache
    def sb(self, t, x, y):
        (e,) = set(lower(x)) & set(lower(y))
        return self.third(t, x, y) + signed(x, e) * signed(y, e) * self.sv(t, x, y)

    @cache
    def sd3(self, t, x, y, z):
        (c,) = set(upper(x)) & set(upper(y)) & set(upper(z))
        alt = tuple(tuple(2 * j - i for i, j in zip(p, c)) for p in (x, y, z))
        key = min(
            (d, tuple(sorted(ps)))
            for a in ((x, y, z), alt)
            for d, *ps in zip(*map(b.orbit, (t,) + a))
        )
        return self.variable(("sd3", key), 0, 4)

    @cache
    def weighted(self, q, t):
        h = dt.labels(t)
        if h[0] == "one":
            return self.s(q)
        if h[0] == "s":
            return self.s(q) - self.a(q, h[1])
        if h[0] == "b":
            x, y = h[1:]
            return self.s(q) - self.a(q, x) - self.a(q, y) + self.sb(q, x, y)
        if h[0] == "d":
            return self.s(q) - self.sd3(q, *h[1:])
        raise ValueError(t)

    def price(self, X, G):
        l, h, w = self.lhw
        self.psd(G)
        self.psd([[h * a - w * u for a, u in zip(r, s)] for r, s in zip(X, G)])

    def orient(self, T):
        # Order around axes a,b,c. The 3-component sign is absorbed by sv.
        seq = sorted(T, key=tau)
        return seq[0], seq[2], seq[1]

    def corner(self, T):
        i, j, k = self.orient(T)
        # v = Im(1-P), directed a,b; b,c; c,a.
        sg = {i: 1, j: 1, k: -1}
        I = (i, j, k)

        def vv(p, q):
            return sg[p] * sg[q] * self.v(p, q)

        def sv(t, p, q):
            return sg[p] * sg[q] * self.sv(t, p, q)

        E = (
            self.d3(i, j, k)
            - sum(self.s(p) for p in I)
            + sum(self.B(p, q) for p, q in combinations(I, 2))
        )
        T3 = (
            self.third(i, j, k)
            - sum(sv(t, p, q) for t, p, q in ((i, j, k), (j, k, i), (k, i, j)))
            - E
        )
        for o in range(3):
            r = I[o]
            A = I[o:] + I[:o]
            J = [None] + list(I)
            S = [(0, q) for q in J] + [(1, q) for q in I]
            # X_r times constant 1 already belongs to the unmultiplied list.
            K = S[1:]

            def G(x, y):
                a, p = x
                b, q = y
                if a != b:
                    return Form()
                if a:
                    return vv(p, q)
                if p is None:
                    return self.s(q) if q is not None else lin(1)
                if q is None:
                    return self.s(p)
                return self.a(p, q)

            def H(x, y):
                a, p = x
                b, q = y
                if a != b:
                    return Form()
                if a:
                    return 2 * sv(r, p, q)
                return 2 * self.third(r, p, q)

            def L(x, y):
                # < X_r x, y >
                a, p = x
                b, q = y
                if a == 0 and b == 0:
                    return self.a(r, p) if q is None else self.third(r, p, q)
                if a == 0:
                    return sv(p, r, q)
                if b == 0:
                    return -vv(r, p) if q is None else -sv(q, r, p)
                T = (1 if (p, q) == A[1:] else -1 if (q, p) == A[1:] else 0) * T3
                return sv(r, p, q) + T

            M = [[G(x, y) for y in S] + [L(y, x) for y in K] for x in S]
            M.extend([[L(x, y) for y in S] + [H(x, y) for y in K] for x in K])
            self.psd(M)

    def cubiccell(self, c, level):
        link = len(tau(c)) == 1
        P = tiles(c)
        I = [None] + P

        def S(x, y):
            if x is None:
                return self.s(y) if y is not None else lin(1)
            if y is None:
                return self.s(x)
            return self.a(x, y)

        def U(t, x, y):
            if x is None:
                return self.a(t, y) if y is not None else self.s(t)
            if y is None:
                return self.a(t, x)
            return self.third(t, x, y)

        A = mat(I, S)
        h = self.lhw[1]
        w = self.lhw[2]
        for t in P:
            self.price(A, mat(I, lambda x, y: U(t, x, y)))
            if self.limit and link:
                l, b1 = self.limit
                # The conditional <(Dcap-D) [1,s] [1,s]^t> is only added once.
                if t == P[0]:
                    self.psd(mat(I, lambda x, y: l * S(x, y) - b1 * sum(U(q, x, y) for q in P)))
            for x, y in combinations(P, 2):
                u = self.third(x, y, t)
                self.pos(
                    u,
                    h * self.a(x, t) - w * u,
                    h * h * self.s(t) - h * w * (self.a(x, t) + self.a(y, t)) + w * w * u,
                )
            if link:
                for x in P:
                    self.zero(sum(signed(q, c) * self.sv(t, x, q) for q in P))
                self.price(mat(P[:-1], self.v), mat(P[:-1], lambda x, y: self.sv(t, x, y)))
        if not link:
            if level >= 2:
                for Q in product(P[:2], P[2:4], P[4:]):
                    self.corner(Q)
            if level >= 3:
                for ss in product((-1, 1), repeat=2):
                    x = c
                    for k, e in zip(tau(c), (1,) + ss):
                        x = b.move(x, k, e)
                    paths = []
                    for pi in permutations(tau(c)):
                        W = [x]
                        for k in pi:
                            W.append(b.move(W[-1], k, 2 * (c[k] - x[k])))
                        paths.append(tuple(W))
                    G = self.gram(paths)
                    for t in P:
                        self.price(G, mat(paths, lambda i, j: self.weighted(t, dt.join(i, j))))

    def supplement(self, depth, level):
        if not depth:
            return self
        P, N = next(s for i, s in enumerate(b.boxes(depth)) if i == depth - 1)
        for c in reps(N):
            self.cubiccell(c, level)
        return self


if __name__ == "__main__":
    from starfind import log, solve, compress
    import sys

    for a in sys.argv[1:]:
        l, h, d, r, cap, cdep, level = map(int, a.split(","))
        obj = Twist().setup(l, h, d, r, cap=(cap, 100) if cap else None).supplement(cdep, level)
        pr = obj.package()
        log(a, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        y, H, val = solve(*pr)
        lb, pack = compress(pr, y, H)
        open("sat" + a + ".xz", "wb").write(pack)
