"""Direct rational checks, separate from the universal integer certificate."""

from sixward import *
from sataudit import Concrete, instance, tt
from starwalk import checkfamily, prod, mul, conj, D, require, faceform
from fractions import Fraction as F
from collections import Counter


class Unforced(Concrete):
    def real(self, w):
        u, m = faceform(dt.labels(w))
        return lin(F(u, D**m))

    def pos(self, *r):
        require(all(lin(v).get(0, 0) >= 0 for v in r), "unconditional bound")


def check_direct(z):
    stats = Counter()
    X, N = list(b.boxes(2))[1]
    for x in b.reps({v for y in N if len(tau(y)) == 1 for v in lower(y)}):
        for k in J:
            checkfamily(list(straights(x, k)), stats)
    for p in b.reps(X):
        for T in morepaths(p):
            checkfamily(T, stats)
    count = 0
    for y in b.reps(N):
        for t in six(y):
            U = prod(t + t[:1])
            s = 1 - F(U[0], D**6)
            require(1 - z.real(t).get(0, 0) == s, "six label")
            h = dt.labels(t)
            P = h[1:]
            if h[0] == "d":
                (c,) = set(upper(P[0])) & set(upper(P[1])) & set(upper(P[2]))
                other = tuple(tuple(2 * j - i for i, j in zip(p, c)) for p in P)
                require(z.d3(*other).get(0, 0) == s, "other fill")
            for i in range(6):
                v = t[i:] + t[:i]
                a, r = v[:2]
                Z = prod(v + v[:1])
                R = F(0)
                G = [0, 0, 0, 0]
                C = F(0)
                for p in upper(center((a, r))):
                    w = squarewith(p, a, r)
                    loop = dt.circuit(w[:-1] + v[1:])
                    W = prod(w + v[2:] + v[:1])
                    P = mul(prod(w), conj(prod(v[:2])))
                    require(mul(P, Z) == tuple(D**2 * u for u in W), "detour product")
                    G = [u + w for u, w in zip(G, P)]
                    require(F(W[0], D**8) == z.real(loop).get(0, 0), "reduced loop")
                    C += z.s(p).get(0, 0)
                    R += F(W[0], D**8)
                    require(z.weighted(p, t).get(0, 0) == z.s(p).get(0, 0) * (1 - s), "weight")
                    count += 1
                residual = -F(sum(u * w for u, w in zip(G[1:], Z[1:])), D**10)
                require(R - 6 * (1 - s) + C - C * s == residual, "residual")
    print("path labels", stats, "detours incl. residuals", count)


if __name__ == "__main__":
    import sys

    if len(sys.argv) == 1:
        check_direct(Unforced())
        tt.instance = instance
        tt.run(Ward().setup(175, 180, 4, 3, cap=(11, 1)).supplement(2, 3).add(2, 1))
    elif sys.argv[1:] == ["link"]:
        from wlink import CLink, configure

        configure()
        tt.instance = instance
        tt.run(CLink().build(1050, 1100, 3, 2, 180).supplement(2, 3).add(2, 1))
    else:
        raise ValueError(sys.argv)
