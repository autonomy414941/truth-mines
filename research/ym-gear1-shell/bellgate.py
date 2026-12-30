"""Reproduce the short-torus bounds. Use Python 3 with python-flint and assertions."""

import belllayer as layer
from bellprice import settings, test
from bellcert import certified
from qbbridge import R, q, I, hi, lo, G, wbar, certify
from slanttrial import checks, trial, gate
import sys

if not __debug__:
    raise RuntimeError("Use assertions")


def sumrules(j, save):
    h = R(j) / 100
    y = q(h)
    assert I(h, 3) / I(h, 1) < R(".69") * y * y
    assert R(".69") ** 4 < R("1.02") / 2
    m = 2 * q(lo)
    assert 3 * I(lo, 3) / I(lo, 1) > R("0.162")
    assert m * m > R(".316") and (2 * q(hi)) ** 2 < R(".322")
    assert 192 * (20 * m) ** 2 / (192 + 48 * G + 120 * m * m - 160 * m) > 115
    assert 192**2 * R(".840") ** 2 / 193 + 230 * R(".316") > 207
    z = R("1.02") * y**8 * 255 / R("1.92")
    r = R(".05949168" if j == 119 else ".06812767")
    assert 0 < save < r and (r - save) ** 2 > r * r - z * z > 0
    print("center", j, z, r - save, flush=True)


def layercaps():
    layer.pieces = layer.plane()
    for h in [119, 120]:
        m, x, y, r, A, T, K = settings(h)
        d, z, u, g, B, k = layer.plane_bounds(layer.Q(h, 100))
        assert (
            all(d[i] <= m[i] for i in range(9))
            and z <= x
            and u <= y
            and g <= r
            and B <= A
            and k <= K
        )
        assert A * (1 + 2 * r + 2 * r * r + 2 * r**3 + r**4) + 4 * r * r * A * A < T
        sumrules(h, R(".00022" if h == 119 else ".00023"))


def price(H):
    C = R(".354432526357")
    D = R(".441931898377")
    th = (q(H) / q(lo)).log() / (q(hi) / q(lo)).log()
    t = 48 * G * (hi - lo) ** 2
    assert (D / C).log() > t and 0 < th < 1
    return C * (th * (D / C).log() + t * th * (1 - th)).exp()


def propagate():
    certify()
    checks()
    p = R(".0204")
    X = wbar / (1 - R(".51") / 8)
    assert R(".51") * X * X < R(".013") * wbar
    assert 1 + p > R(".51") * (1 + (1 + X * X).sqrt())
    data = [
        (19674, 150, ".020637", ".00032"),
        (19688, 150, ".020799", ".00017"),
        (19697, 149, ".020904", ".000068"),
        (19700, 149, ".020934", ".000040"),
        (19702, 148, ".020958", ".000016"),
        (19703, 148, ".020969", ".000005"),
    ]
    a = R("1.19652")
    for b, t, w, e in data:
        H = R(b + 100000) / 100000
        F = trial(a, H, R(t) / 100000)[-1]
        phi = (price(H) / F) ** 3
        upper = phi * (1 + R(".013") * (1 - phi / wbar))
        print(H, "F", F, "W", upper, flush=True)
        assert a < H and p < phi < upper < R(w) < wbar
        gate(w, e)
        a = H


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["fast"]):
        raise ValueError(sys.argv)
    layercaps()
    if len(sys.argv) == 1:
        test()
    certified()
    propagate()
    print("PASS Wilson interval through 1.19703")
