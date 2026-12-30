"""Four-corner mean around an arbitrary face, primal or dual."""

import boxstar as b
from boxstar import tau, upper, lower, tiles, origin, mat, reps
from clusterstar import Cluster
from pivotpath import Pivot


class Weave(Cluster, Pivot):
    def local(self, d, r, cap, dmax, cd, wd, pd, pm, top, dual, order):
        self.build(0, d, r, cap, dmax, 0, 0)
        self.supplement(cd, 3).add(wd, 1)
        if pd:
            self.more(pd, pm, 1, 2)
        if top:
            self.masks(1, top, 1)
        self.pos(1076685 - 100000 * self.obj)
        go = upper if dual else lower
        K = sorted({q for c in go(origin) for q in go(c)})
        if len(K) != 4:
            raise ValueError
        self.obj = -sum(self.s(t) for q in K for t in tiles(q))
        if order > 1:
            self.obj = -sum(self.a(t, s) for q in K for t in tiles(q) for s in tiles(q))
        return self
