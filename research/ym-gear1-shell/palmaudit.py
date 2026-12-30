"""The noncommuting stationary tetrahedron, plus integration versus conditioning."""

from palm import *
from sataudit import instance, tt
from fractions import Fraction as Q
from starproof import require

s0 = Q(16, 9)


def test(d):
    P = Palm().local(d, 1, 200, 1200, 1, 1, 1, 2, 4800)
    P.uniform(True)
    z = [Q(1)]
    for key, i in P.keys.items():
        require(i == len(z), "index")
        if key[0] == "plain":
            _, t, u = key if len(key) > 2 else (*key, None)
            if t == "v":
                val = instance(("v", u)) / s0
            elif t == "d3":
                M = upper(origin)[0]
                W = lower(M)
                val = instance(("d3", tuple(W[::2]))) / s0
            elif t == "loop":
                # Restore doubled coordinates from offsets relative to a 0-link
                W = tuple(tuple(a + b for a, b in zip(q, (0, 1, 0, 0))) for q in u)
                val = (1 - instance(("loop", W))) / s0
            else:
                raise ValueError(t)
        else:
            val = instance(key)
        z.append(val)
    c, e, g, p, dom = P.package()
    from math import lcm

    scale = lcm(*(y.denominator for y in z))
    x = [int(y * scale) for y in z]

    def v(f):
        return sum(x[i] * y for i, y in f.items())

    require(all(a * scale <= x[j] <= h * scale for j, (a, h) in enumerate(dom)), "bounds")
    for j, f in enumerate(e):
        require(v(f) == 0, ("eq", j, f, v(f)))
    for j, f in enumerate(g):
        require(v(f) >= 0, ("ge", j, f, v(f)))
    for j, M in enumerate(p):
        tt.psd([[v(f) for f in r] for r in M])
    print("tetrahedron PASS", len(dom), len(e), len(g), len(p), flush=True)


if __name__ == "__main__":
    test(2)
