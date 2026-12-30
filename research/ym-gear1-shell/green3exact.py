"""Only integer arithmetic is needed for the transient lattice Green majorant."""

from fractions import Fraction as Q
from math import factorial
from itertools import combinations_with_replacement
from axialslice import G
from starproof import require


def evaluate(k, M):
    # n! coefficient in three modified Bessel factors, all eight derivative shifts.
    a = [sum(-(v + 1) if m >> j & 1 else v for j, v in enumerate(k)) for m in range(8)]
    n = sum(k)
    z = factorial(n)
    for i in k:
        z //= factorial(i)
    w = [z] + [0] * 7
    c = z
    for t in range(n + 1, M):
        w = [2 * t * (w[m ^ 1] + w[m ^ 2] + w[m ^ 4]) // (t - h) for m, h in enumerate(a)]
        c = 6 * c + w[0]
    return Q(c, 6**M)


def run():
    # (1+1/n)^3 <= 1+4/n, n>=4. M-1>64^2.
    M = 4098
    require(Q(3, 2) ** 3 / Q("3.14159") ** 3 < 9 * Q(11, 100) ** 2, "majorant")
    require(24 * 6**4 * 64 < 4096**2, "exponential")
    tail = Q(11, 100) * (Q(1, 64) + Q(4, 3 * 64**3))
    count = 0
    for k in combinations_with_replacement(range(7), 3):
        if sum(k) > 6:
            continue
        i, j, l = k
        v = 100 * i + 10 * j + l
        u = 10000 * (evaluate(k, M) + tail)
        require(u < G[v], ("overrun", v, float(u)))
        count += 1
        if sum(k) == 6:
            require(G[v] <= 227, "outside shell")
        if sum(k) == 5:
            require(G[v] <= 262, "last shell")
    print(count, "rational 3D Green checks")


if __name__ == "__main__":
    run()
