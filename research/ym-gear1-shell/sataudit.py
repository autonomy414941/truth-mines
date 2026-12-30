from satellite import *
import tetrastar as tt
from starwalk import vs, D, plaq, faceform, prod, conj, mul, require
from fractions import Fraction as F

v0 = tt.instance


def instance(key):
    k, x = key
    if k == "h3":
        return F(16, 9) ** 3
    if k == "sv":
        return F(16, 9) * v0(("v", x[1:]))
    if k == "sd3":
        return F(16, 9) * v0(("d3", x[1]))
    return v0(key)


class Concrete(Twist):
    def s(self, p):
        return lin(1 - F(plaq(p, min(vs(p)))[0], D**4))

    def a(self, p, q):
        return self.s(p) * self.s(q).get(0, 0)

    def third(self, p, q, r):
        return self.a(p, q) * self.s(r).get(0, 0)

    def v(self, p, q):
        x = min(vs(p) & vs(q))
        return lin(F(sum(a * b for a, b in zip(plaq(p, x)[1:], plaq(q, x)[1:])), D**8))

    def sv(self, t, p, q):
        return self.v(p, q) * self.s(t).get(0, 0)

    def d3(self, p, q, r):
        a, d = faceform(("d", p, q, r))
        return lin(1 - F(a, D**d))

    def sd3(self, t, p, q, r):
        return self.d3(p, q, r) * self.s(t).get(0, 0)

    def psd(self, A):
        m = D**12
        H = [[lin(x).get(0, 0) * m for x in row] for row in A]
        require(all(a % 1 == 0 for row in H for a in row), "degree")
        tt.psd([[int(a) for a in row] for row in H])
        self.num += 1

    def pos(self, *r):
        require(all(lin(v).get(0, 0) >= 0 for v in r), "nonnegative slot")


if __name__ == "__main__":
    p = Concrete()
    p.limit = None
    p.lhw = (0, 200, 100)
    p.num = 0
    for c in upper(origin):
        p.cubiccell(c, 3)
    print(p.num, "concrete cube checks")
    tt.instance = instance
    tt.run(Twist().setup(175, 180, 3, 2, cap=(11, 1)).supplement(2, 3))
