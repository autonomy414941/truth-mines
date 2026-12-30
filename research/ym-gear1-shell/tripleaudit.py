"""Check oriented triple paths and all Gram entries on a nonstationary fixture."""

from triples import Three, tag, path3
from boxstar import *
from starwalk import plaq, faceform, vs, prod, conj, mul, D, require
from fractions import Fraction as F
import tetrastar as tt
import sataudit as sa


def dot(p, q):
    return sum(x * y for x, y in zip(p, q))


def triple(u, v, w):
    return dot(mul((0,) + u[1:], (0,) + v[1:])[1:], w[1:])


def charge(k):
    t, x = k
    if t == "tx":
        return F(triple(*map(tt.plaquette, x[1:])), 9**3)
    return sa.instance(k)


class Actual(sa.Concrete, Three):
    def real(self, t):
        return lin(F(prod(t + t[:1])[0], D ** len(t)))

    def detorder(self, x, p, q, r):
        if path3(x, p, q, r) is None:
            return lin(F(triple(*(plaq(a, x) for a in (p, q, r))), D**12))
        return super().detorder(x, p, q, r)

    def psd(self, M):
        pass

    def assess(self, x):
        W = sorted(tiles(x))
        h = {6: 0, 8: 0, 0: 0}
        for a, b, c in combinations(W, 3):
            t = path3(x, a, b, c)
            h[len(t[-1]) if t else 0] += 1
            want = F(triple(*(plaq(p, x) for p in (a, b, c))), D**12)
            w = self.det(x, a, b, c)
            require(lin(w) == lin(want), "triple")
        self.lhw = (0, 200, 100)
        count = 0
        for r in W:
            C = self.lift(x, W, r, 3)
            I = [(D**4, 0, 0, 0)] + [(0,) + plaq(p, x)[1:] for p in W]
            s, a, b, c = plaq(r, x)
            H = [tuple(q * D**4 for q in p) for p in I] + [
                mul((D**4 - s, -a, -b, -c), p) for p in I[1:]
            ]
            for u, row in zip(H, C):
                for v, z in zip(H, row):
                    require(lin(z) == lin(F(dot(u, v), D**16)), "Gram entry")
                    count += 1
        print(h, count, "oriented and Gram tests", flush=True)


if __name__ == "__main__":
    x = min(map(lambda x: x, vs(origin)))
    Actual().assess(x)
    tt.instance = charge
    tt.run(Three().setup(175, 180, 2, 1, cap=(11, 1)).add3(x, 3))
