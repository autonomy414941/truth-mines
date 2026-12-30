"""A separate pin on the sum of D around any plaquette, without a maximum assumption on its own s."""

from boxstar import *


class Cluster(Program):
    def linkbound(self, e, X):
        u, t = self.limit
        W = upper(e)
        delta = u - t * sum(self.s(q) for q in W)
        self.pos(delta)
        for p in X:
            z = u * self.s(p) - t * sum(self.a(p, q) for q in W)
            self.pos(z, self.cap * delta - 100 * z)

    def money(self, P):
        cap = self.cap
        for p in reps(P):
            self.pos(self.s(p), cap - 100 * self.s(p))
        T = [p for e in lower(origin) for p in upper(e)] + [origin] * self.k
        z = sum(self.s(t) for t in T)
        L = self.lo
        self.pos(100 * z - L)
        self.psd(
            mat(
                [None] + sorted(set(T)),
                lambda i, j: (
                    self.a(i, j)
                    if i is not None and j is not None
                    else self.s(i or j)
                    if (i or j) is not None
                    else 1
                ),
            )
        )
        if self.level:
            for p in reps(set(T)):
                v = 100 * sum(self.a(t, p) for t in T) - L * self.s(p)
                self.pos(v, cap * (100 * z - L) - 100 * v)
        if self.level > 1:
            U = 100 * self.k * cap + 4 * self.limit[0] * 100
            self.pos(
                (100 * L + U) * z
                - 10000 * sum(self.a(t, q) for t in T for q in T)
                - self.lo * (U // 100)
            )
        for i, j in [t[1] for t in self.keys if t[0] == "a"]:
            x = self.a(i, j)
            s = self.s(i)
            t = self.s(j)
            self.pos(
                x, cap * s - 100 * x, cap * t - 100 * x, cap**2 - 100 * cap * (s + t) + 10000 * x
            )

    def build(self, L, d, r, cap, dmax, k=0, level=1):
        self.cap = cap
        self.lo = L
        self.k = k
        self.level = level
        return self.setup(0, cap, d, r, cap=(dmax, 100))


if __name__ == "__main__":
    from starfind import solve, log, compress
    import sys

    for a in sys.argv[1:]:
        p = Cluster().build(*map(int, a.split(",")))
        pr = p.package()
        log(a, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        y, H, val = solve(*pr)
        lb, pack = compress(pr, y, H)
        open("clu" + a + ".xz", "wb").write(pack)
