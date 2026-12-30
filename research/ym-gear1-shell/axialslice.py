"""A translated 3D Green load on one time layer."""

import boxstar as b
from pivotlink import PivotLink
from linkstar import E, configure
from clusterstar import Cluster
from boxstar import origin, tau, lower, upper, reps

# 10^4 units. Entries keyed by sorted triple of absolute displacements.
G = {
    0: 2528,
    1: 861,
    2: 429,
    3: 276,
    4: 203,
    5: 162,
    6: 134,
    11: 552,
    12: 360,
    13: 256,
    14: 196,
    15: 158,
    22: 281,
    23: 221,
    24: 179,
    33: 188,
    111: 436,
    112: 320,
    113: 241,
    114: 189,
    122: 262,
    123: 212,
    222: 227,
}


def rank(e):
    if e[0] != E[0] or tau(e) != (0,):
        raise ValueError(e)
    u, v, w = sorted(abs(x - y) // 2 for x, y in zip(e[1:], E[1:]))
    return u * 100 + v * 10 + w


def cost(p, a):
    if 0 not in tau(p) or p[0] != E[0]:
        return 0
    h = [rank(e) for e in lower(p) if tau(e) == (0,)]
    if len(h) != 2:
        raise ArithmeticError
    return sum(G[z] - (a if z == 0 else 0) for z in h)


class Sheet(PivotLink):
    linkbound = Cluster.linkbound

    def money(self, P):
        cap = self.cap
        for p in reps(P):
            self.pos(self.s(p), cap - 100 * self.s(p))
        for i, j in [t[1] for t in self.keys if t[0] == "a"]:
            x = self.a(i, j)
            s = self.s(i)
            t = self.s(j)
            self.pos(
                x, cap * s - 100 * x, cap * t - 100 * x, cap**2 - 100 * cap * (s + t) + 10000 * x
            )

    def assemble_sheet(self, d, r, smax, dmax, cd, wd, pd, pm, a, tail):
        self.cap = smax
        self.setup(0, smax, d, r, cap=(dmax, 100))
        if cd:
            self.supplement(cd, 3)
        if wd:
            self.add(wd, 1)
        if pd:
            self.more(pd, pm, 1, 1)
        P, N = list(b.boxes(d))[d]
        self.pos(1076685 - 100000 * self.obj)
        self.obj = sum((tail - cost(p, a)) * self.s(p) for p in sorted(P))
        return self


if __name__ == "__main__":
    import sys
    from starfind import log, solve, compress

    configure()
    for name in sys.argv[1:]:
        par = list(map(int, name.split(",")))
        Q = Sheet().assemble_sheet(*par)
        pr = Q.package()
        log(name, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        y, H, ans = solve(*pr)
        lb, pack = compress(pr, y, H)
        open("sheet" + name + ".xz", "wb").write(pack)
        log(
            "cost",
            float((par[-1] * 10.76685 - lb) / 10000),
            "target",
            1 - par[-2] / 10000 * par[3] / 100,
        )
        import collections

        V = collections.defaultdict(float)
        for p in sorted(list(b.boxes(par[0]))[-1][0]):
            if cost(p, 0) > 0:
                (j,) = Q.s(p)
                V[cost(p, 0)] += float(ans.x[j - 1])
        log(sorted((k, round(v, 5)) for k, v in V.items()))
