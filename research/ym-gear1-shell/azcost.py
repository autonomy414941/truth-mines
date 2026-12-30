"""Tensor interpolation for a positive-input Green comparison. Integer price units 10^-9."""

from math import factorial
from fractions import Fraction as F
from functools import lru_cache
from itertools import product, combinations_with_replacement
from azderive import bern, pieces

S = 10**9


def need(b):
    if not b:
        raise ArithmeticError


def derivative():
    n = 10
    den, v = zip(*(pieces(x) for x in product(range(n + 1), repeat=4)))
    D = bern(den, n)
    P = bern(v, n)
    need(
        len(P) == 14641 and min(D) == 0 and all(15 * b <= 34 * d for b, d in zip(P, D))
    )
    print("d2", sum(15 * b == 34 * d for b, d in zip(P, D)), len(P), flush=True)


@lru_cache(None)
def cosine(i, n):
    i %= 2 * n
    x = F("3.141592653589793") * min(i, 2 * n - i) / n
    z = S * sum((-1) ** j * x ** (2 * j) / factorial(2 * j) for j in range(16))
    need(F(4) ** 32 / factorial(32) + F(1, 10**15) < F(1, S))
    return min(S, max(-S, z.numerator // z.denominator))


def prepare(n):
    def one(i):
        u = cosine(i, n)
        v = cosine(2 * i, n)
        a = max(0, 2 * (S - u - 2))
        b = min(4 * S, 2 * (S - u + 2))
        h = 6 * S - a
        k = 6 * S - b
        l = 120 * S * S - 30 * S * a + a * a
        r = max(0, 2 * (S - cosine(max(i - 1, 0), n) - 2))
        return a, b * h, k * k, l, r, u, v, 1 + int(0 < i < n)

    p = list(map(one, range(n + 1)))
    z = {}
    for i, j in combinations_with_replacement(range(n + 1), 2):
        a, b, c, d, r, u, v, e = p[i]
        f, g, h, k, s, x, y, q = p[j]
        z[i, j] = (a + f, b * k + g * d, c * h, d * k, r + s, u * x, v * y, e * q)
    return z


def compute(n, cut=300, c1=180, c2=80):
    need(n >= 2 and 0 < cut < 1000 and 0 <= c1 and 0 <= c2)
    z = prepare(n)
    c = cut * S // 1000
    A = (cut + c1 + c2) * S // 1000
    total = D = 0
    FF = 6 * 120**3 * S
    GG = 6**7
    freq = c1 + 4 * c2
    for i, j, k, t in combinations_with_replacement(range(n + 1), 4):
        a, b, h, d, r, u, v, e = z[i, j]
        f, g, H, l, s, x, y, q = z[k, t]
        w = e * q
        if i == t:
            m = 1
        elif i == k or j == t:
            m = 4
        elif i == j and k == t:
            m = 6
        elif i == j or j == k or k == t:
            m = 12
        else:
            m = 24
        w *= m
        D += w
        if r + s == 0:
            price = A + 2 * S
            need(n >= 8 and freq <= 1000)
        else:
            P = (
                (c1 * u * x + c2 * v * y) // (1000 * S**3)
                + 1
                + 8 * (c1 + c2) // 1000
                + 1
            )
            W = max(
                0, S - (6 * S * S // (a + f) + 1) + FF * h * H // (GG * (b * l + g * d))
            )
            eps = (10 * S * (freq * 15 * (r + s) + 34000 * S)) // (
                2 * n * n * 15000 * (r + s)
            ) + 1
            price = max(0, c + P - W + eps)
        total += w * price * price
    need(D == (2 * n) ** 4)
    return F(total, D * S * S)


def verify():
    derivative()
    cost = compute(80)
    need(cost < F(".023356") ** 2)
    print("angular", cost, flush=True)


if __name__ == "__main__":
    verify()
