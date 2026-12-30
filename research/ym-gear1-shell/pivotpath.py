"""Add scalar columns and neighboring transport stationarity at a square diagonal."""

import boxstar as b
import detours as dt
from shellcap import Tower
from boxstar import tau, lower, upper, origin, reps, mat, shape, lin
from itertools import combinations
from sixward import straights


class Pivot(Tower):
    def insert(self, T, L, p, mode, edges):
        # List L of (shortest path index, link, list of the indices of the staples)
        x = {r for r, e, w in L}
        use = {r: set() for r in x}
        for r, e, w in L:
            if mode >= 2:
                use[r].update(upper(e))
            if mode == 1:
                use[r].add(p)
            if mode == -1 and origin in upper(e):
                use[r].add(origin)
        C = sorted((r, q) for r in x for q in use[r])
        G = self.gram(T)
        if mode >= 2 or edges:
            for r, e, w in L:
                for j, t in enumerate(T):
                    u = dt.join(T[r], t)
                    a = 6 * G[r][j] - sum(G[i][j] for i in w)
                    self.zero(a - sum(self.weighted(q, u) for q in upper(e)))
        H = [[self.weighted(q, dt.join(T[i], T[j])) for i, q in C] for j in range(len(T))]

        def h(x, y):
            i, q = x
            j, r = y
            z = self.a(q, r)
            if i != j:
                return z - self.third(p, q, r)
            return z

        Y = mat(C, h)
        for i, e, w in L:
            for k, (j, r) in enumerate(C):
                val = 6 * H[i][k] - sum(H[l][k] for l in w)
                self.zero(val - sum(h((i, q), (j, r)) for q in upper(e)))
        # Choose a principal minor retaining the combinations independent of the force.
        skip = {w[-1] for i, e, w in L if set(upper(e)) <= use[i]}
        keep = sorted(set(range(len(T))) - skip)
        if C:
            M = [[G[i][j] for j in keep] + H[i] for i in keep]
            M += [[H[i][k] for i in keep] + Y[k] for k in range(len(C))]
            self.psd(M)

    def more(self, depth, mode, edges=0, slevel=0):
        P, N = list(b.boxes(depth))[depth - 1]
        for p in reps(P):
            for f in (1, -1):
                T, W = dt.diagonals(p, *tau(p), 1, f)
                self.insert(T, [(r[0], e, r[1:]) for e, r in W], p, mode, edges)
        if slevel:
            V = {u for y in N if len(tau(y)) == 1 for u in lower(y)}
            for x in reps(V):
                for k in b.J:
                    T = list(straights(x, k))
                    W = [
                        (0, b.center(T[0][i : i + 2]), list(range(i + 1, 19, 3))) for i in range(2)
                    ]
                    self.insert(T, W, None, 2 if slevel >= 2 else 0, 1)
        return self

    def build(self, l, h, d, r, cap, cdep, wdep, level, md, top, mt, dep, mode, edges, slevel):
        return (
            self.setup(l, h, d, r, cap=(cap, 100))
            .supplement(cdep, 3)
            .add(wdep, level)
            .masks(md, top, mt)
            .more(dep, mode, edges, slevel)
        )


if __name__ == "__main__":
    from starfind import log, solve, compress
    import sys

    for a in sys.argv[1:]:
        par = list(map(int, a.split(",")))
        obj = Pivot().build(*par)
        pr = obj.package()
        log(a, len(pr[1]), len(pr[2]), len(pr[3]), len(pr[4]))
        if par[0]:
            y, H, val = solve(*pr)
            lb, pack = compress(pr, y, H)
            open("pivot" + a + ".xz", "wb").write(pack)
