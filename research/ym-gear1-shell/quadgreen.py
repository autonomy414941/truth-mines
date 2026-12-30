"""Transient four-dimensional walk sum with normalized adjacency 1/8."""

from itertools import combinations_with_replacement
from math import factorial
from fractions import Fraction as Q


def green(k, M):
    a = [sum(-(v + 1) if m >> j & 1 else v for j, v in enumerate(k)) for m in range(16)]
    d = sum(k)
    z = factorial(d)
    for i in k:
        z //= factorial(i)
    w = [z] + [0] * 15
    c = z
    for t in range(d + 1, M):
        numer = [2 * t * (w[m ^ 1] + w[m ^ 2] + w[m ^ 4] + w[m ^ 8]) for m in range(16)]
        check(all(u % (t - h) == 0 for u, h in zip(numer, a)), "walk")
        w = [u // (t - h) for u, h in zip(numer, a)]
        c = 8 * c + w[0]
    return Q(c, 8**M)


M = 1536


def check(v, info):
    if not v:
        raise ArithmeticError(info)


def upper(k):
    return green(k, M) + Q(52, 1000 * (M - 1))


def base():
    # For n >= 1536, e^(-n/8) < sqrt(2/(pi n))/n.
    # Thus the heat integral times exp(-n/4) is <= sqrt(2/(pi n))*(1+2/n).
    p = Q("3.14159")
    check((6 * 8**3) ** 2 * 2 < M**3, "exp")
    check(8 * (1 + Q(2, M)) ** 4 / p**2 < Q(".82"), "kernel")
    check(Q(82, 100) / 16 < Q(52, 1000), "tail")
    check(upper((0, 0, 0, 0)) < Q(".155"), "G4")
    print("integer Green table base PASS", flush=True)


if __name__ == "__main__":
    base()
