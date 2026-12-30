"""Bridge A extension on [1.19703,1.19850]. Requires python-flint and the prior checks."""

from wallcert import certified, rows
from wallmark import mixed
from wallopen import openprice
from wallplane import measure, local
from bellgate import sumrules
from qbbridge import R, q, lo, hi, G, wbar, certify
from slanttrial import checks, trial, gate

if not __debug__:
    raise RuntimeError("Use assertions")


def ball(z):
    return R(z.numerator) / z.denominator


def products(j):
    # The winding and planar pieces are independent input ceilings.
    w, B, d = map(
        R, ("5.951 36.854 103.53" if j == 119 else "6.005 37.69 105.773").split()
    )
    p = ball(mixed(j))
    c = 3 * (ball(openprice(j)) + B)
    x = q(R(j) / 100)
    a, b = R("1.02") * x**8 / R(".96"), R("1.06") * x**10 / R(".96")
    sq = a * (p * p + 3 * w * w) / 2
    pr = b * (p * c + 3 * w * d)
    val = [
        (sq * sq - (a * 255 / 2) ** 2).sqrt() + pr,
        a * p * w + b * (p * d + w * c),
        a * w * w + 2 * b * w * d,
    ]
    print("residual", j, *[float(z) for z in [c, sq, pr, *val]], flush=True)
    assert all(v < ball(r[2]) for v, r in zip(val, rows(j)[0], strict=True))


def price(H):
    C, D = R(".344195507297"), R(".429109020162")
    u = (q(H) / q(lo)).log() / (q(hi) / q(lo)).log()
    t = 48 * G * (hi - lo) ** 2
    assert (D / C).log() > t and 0 < u < 1
    return C * (u * (D / C).log() + t * u * (1 - u)).exp()


def intervals():
    certify()
    checks()
    p = R(".0204")
    X = wbar / (1 - R(".51") / 8)
    assert R(".51") * X * X < R(".013") * wbar
    assert 1 + p > R(".51") * (1 + (1 + X * X).sqrt())
    data = [
        (19800, 99, ".020466", ".00049"),
        (19824, 87, ".020676", ".00029"),
        (19835, 82, ".020795", ".00017"),
        (19843, 78, ".020890", ".00008"),
        (19845, 77, ".020908", ".000065"),
        (19848, 75, ".020946", ".000028"),
        (19849, 75, ".020956", ".000018"),
        (19850, 74, ".020969", ".000005"),
    ]
    a = R("1.19703")
    for k, t, w, e in data:
        H = R(1) + R(k) / 100000
        F = trial(a, H, R(t) / 100000)[-1]
        raw = (price(H) / F) ** 3
        ceiling = raw * (1 + R(".013") * (1 - raw / wbar))
        assert a < H and p < raw < ceiling < R(w) < wbar
        print("interval", H, "trial", F, "w", ceiling)
        gate(w, e)
        a = H


if __name__ == "__main__":
    local()
    for j in (119, 120):
        measure(j)
        sumrules(j, R(".00022" if j == 119 else ".00023"))
        products(j)
    certified()
    intervals()
    print("PASS Wilson interval through 1.19850")
