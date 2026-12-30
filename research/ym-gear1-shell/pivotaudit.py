"""Direct common-frame transport test on exact noncommuting links and a full stationary fixture."""

from pivotpath import Pivot
from wardaudit import Unforced, prod, D, F, lin, tt, instance, require
from boxstar import upper
import sys


def get(h):
    return lin(h).get(0, 0)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


class Probe(Unforced, Pivot):
    num = 0
    entries = 0

    def insert(self, T, L, p, mode, edges):
        require(mode in (0, 2) and edges, "mode")
        U = [tuple(F(a, D ** (len(t) - 1)) for a in prod(t)) for t in T]
        states = sorted({(r, q) for r, e, I in L for q in upper(e)}) if mode == 2 else []
        V = [tuple(get(self.s(q)) * z for z in U[r]) for r, q in states]
        Y = []
        for r, e, I in L:
            d = sum(get(self.s(q)) for q in upper(e))
            Y.append(tuple((6 - d) * a - sum(U[i][j] for i in I) for j, a in enumerate(U[r])))
        self.res = [dot(x, u) for group in (U, V) for x in Y for u in group][::-1]
        keep = [i for i in range(len(T)) if i not in {w[-1] for _, _, w in L}]
        self.cols = [U[i] for i in keep] + V
        self.wanted = bool(V)
        super().insert(T, L, p, mode, edges)
        require(not self.res and not self.wanted, "coverage")

    def zero(self, z):
        require(get(z) == self.res.pop(), "nonzero force residual")
        self.num += 1

    def psd(self, M):
        require(self.wanted and len(M) == len(self.cols), "size")
        for u, row in zip(self.cols, M):
            require(len(row) == len(M), "row size")
            for h, v in zip(row, self.cols):
                require(get(h) == dot(u, v), "mixed gram")
                self.entries += 1
        self.wanted = False


if __name__ == "__main__":
    tt.instance = instance
    if sys.argv[1:] == ["link"]:
        from pivotlink import PivotLink, configure

        configure()
        tt.run(PivotLink().assemble(1050, 1100, 3, 2, 180, 2, 2, 1, 4300, 1, 2, 1, 1))
    elif len(sys.argv) == 1:
        p = Probe().more(2, 2, 1, 1)
        print("forced residual tests", p.num, "direct Gram entries", p.entries, flush=True)
        tt.run(Pivot().build(175, 180, 3, 2, 1100, 2, 2, 1, 2, 4300, 1, 2, 2, 1, 1))
    else:
        raise ValueError(sys.argv)
