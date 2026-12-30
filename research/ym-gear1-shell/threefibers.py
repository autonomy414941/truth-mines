"""Exact constants, leading Wilson coefficient on two time periods, and
non-Wilson tests of the complex geometry. Only the last part uses floats."""

from fractions import Fraction as Q
from math import cos, cosh, exp, tan, tanh, pi, atanh, log
from firsttube import need, walks, tube


def start(group, d, N):
    # Use n=N/2 time steps and transverse periods N.
    n = N // 2
    V, E = tube(d, n)
    rings = walks(d, N)
    need(V == 2 * N and E == 4 * N and rings == (d - 1) * (d - 2) * N ** (d - 1) // 2)
    moment = Q(1, 2) ** V * (2 if group == "U1" else Q(2) ** (V - E))
    h = 2 * rings * moment
    a, g = (2, 2) if group == "U1" else (4, 1)
    need(h * a ** (2 * N) == 2 * g * rings)
    print(group, d, N, "m", 2 * N, "amplitude times a^m", h * a ** (2 * N))


def constants():
    # Curvature comparison 2^(-5) / 2^4 / 2^(5/4) > (1/64)^2.
    need((Q(64**2, 32 * 16)) ** 4 > 2**5)
    t = lambda w: -(w + 1) / (w + 3)
    need(t(Q(1)) - t(Q(26, 25)) == Q(1, 202))
    need((Q(3, 5) * Q(8, 5)) ** 3 < 1)
    e = Q(0)
    u = Q(1)
    for j in range(18):
        e += u
        u /= j + 1
    need(e > Q(8, 3) and e**16 > 200000)
    a = Q(1, 200000)
    need(2 * a / (1 - a * a) < Q(1, 256 * 202))
    h = Q("0.01981") * 2
    need(1 + h + h * h / 2 > Q(26, 25))
    need(1 - Q(3, 8) > 0 and (1 - Q(3, 8)) ** 2 * Q(8, 3) > 1)
    k = Q(51, 121)
    need(Q(11, 3) ** 2 * k == Q(17, 3))
    print("Curvature, length, end correction and two-loop checks passed")


def demo():
    # Numerical stress tests on prescribed defects, not Wilson measurements.
    n = 0
    for i in range(1, 171):
        u = i / 171
        a = atanh(u)
        for j in range(61):
            d = j / 10
            ell = atanh(u / cosh(d))
            r = exp(-ell)
            slit = log((1 + r) ** 2 / (4 * r))
            need(abs(slit - 2 * log(cosh(ell / 2))) < 2e-14)
            need(slit <= ell**2 / 4 + 1e-14 and ell * cosh(d) <= a + 1e-12)
            n += 1
    print(n, "slit and linear estimates")
    for q in (1, 1.25, 1.5):
        for k in (8, 12, 16):
            N = 2**k
            W = log(N)
            x = W - 2
            y = pi / (2 * q)
            # In F=1+2 tanh(qz/2)^(2N), F=-1 on the following lines.
            cells = set()
            if q > 1:
                for i in range(2 * N):
                    a = (2 * i + 1) * pi / (2 * N)
                    t = log(abs(1 / tan(a / 2))) / q
                    if abs(t) < W:
                        cells.add(int(t // 1))
            price = atanh(cos(y)) if q > 1 else 0
            lo = len(cells) * min(price, price**2)
            D = 0.5 * log(1 + 2 * tanh(q * x / 2) ** (2 * N))
            need((q > 1 or D < 0.01981) and lo >= 0)
            print(
                "toy", q, N, "occupied cells", len(cells), "A >=", round(lo, 4), "D", round(D, 8)
            )


if __name__ == "__main__":
    for g, d in [("U1", 4), ("SU2", 5), ("SU2", 4)]:
        for N in (16, 28, 32, 64):
            start(g, d, N)
    constants()
    demo()
