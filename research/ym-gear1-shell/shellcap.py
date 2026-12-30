"""Moment consequences of upper bounds on a square's four link sums."""

import boxstar as b
from boxstar import tau, upper, lower, origin, mat, shape
from clusterstar import Cluster
from sixward import Ward


class Tower(Ward):
    def masks(self, depth, up, level=1):
        P, N = list(b.boxes(depth))[depth - 1]
        for p in b.reps(P):
            W = [t for f in lower(p) for t in upper(f)]
            delta = up - 100 * sum(self.s(t) for t in W)
            self.pos(delta)
            _, h, w = self.lhw
            T = sorted(set(W) | {origin})
            R = {}
            for q in T:
                k = up * self.s(q) - 100 * sum(self.a(t, q) for t in W)
                self.pos(k, h * delta - w * k)
                R[q] = k
            for e in lower(p):
                self.pos(self.limit[0] * delta - self.limit[1] * sum(R[q] for q in upper(e)))
            if level:
                self.scalar(T)
        return self


class Ceiling(Cluster, Tower):
    def buildcap(self, d, r, cap, dmax, k, cdep, wdep, level):
        self.build(0, d, r, cap, dmax, k, 0).supplement(cdep, 3).add(wdep, level)
        self.pos(1076685 - 100000 * self.obj)
        self.obj = -sum(self.s(t) for e in lower(origin) for t in upper(e)) - k * self.s(origin)
        return self


if __name__ == "__main__":
    from starfind import log, solve, compress
    import sys

    for a in sys.argv[1:]:
        par = list(map(int, a.split(",")))
        if len(par) == 8:
            obj = Ceiling().buildcap(*par)
        else:
            l, h, d, r, cap, cdep, wdep, level, md, top, mt = par
            obj = (
                Tower()
                .setup(l, h, d, r, cap=(cap, 100))
                .supplement(cdep, 3)
                .add(wdep, level)
                .masks(md, top, mt)
            )
        pr = obj.package()
        log(a, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        y, H, val = solve(*pr)
        lb, pack = compress(pr, y, H)
        open("scap" + a + ".xz", "wb").write(pack)
