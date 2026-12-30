"""Maximal link lift, with the sum of its neighbors localized before averaging."""

from pivotpath import Pivot
from wlink import CLink, configure
import boxstar as b
from boxstar import reps, lower, upper
from linkstar import E


class PivotLink(CLink, Pivot):
    def focus(self, md, top):
        l, h = self.dom
        self.limit = (h, 100)
        P, N = list(b.boxes(md))[md - 1]
        for p in reps(P):
            W = [t for f in lower(p) for t in upper(f)]
            delta = top - 100 * sum(self.s(t) for t in W)
            self.pos(delta)
            T = sorted(set(W) | set(upper(E)))
            R = {}
            for q in T:
                k = top * self.s(q) - 100 * sum(self.a(t, q) for t in W)
                self.pos(k, self.cap * delta - 100 * k)
                R[q] = k
            C = sum(R[q] for q in upper(E))
            self.pos(h * delta - 100 * C, 100 * C - l * delta)
            for e in lower(p):
                self.pos(C - sum(R[q] for q in upper(e)))
            self.scalar(T)
        return self

    def assemble(self, l, h, d, r, cap, cdep, wdep, md, top, dep, mode, edges, slevel):
        return (
            self.build(l, h, d, r, cap)
            .focus(md, top)
            .supplement(cdep, 3)
            .add(wdep, 1)
            .more(dep, mode, edges, slevel)
        )


if __name__ == "__main__":
    from starfind import log, solve, compress
    import sys

    configure()
    for a in sys.argv[1:]:
        obj = PivotLink().assemble(*map(int, a.split(",")))
        pr = obj.package()
        log(a, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        y, H, val = solve(*pr)
        lb, pack = compress(pr, y, H)
        open("pivl" + a + ".xz", "wb").write(pack)
