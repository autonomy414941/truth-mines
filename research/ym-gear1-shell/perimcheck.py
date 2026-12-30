"""Exact finite checks for the Wilson rectangle estimate. No solver or simulation."""

from fractions import Fraction as Q
from math import prod, comb, factorial
from itertools import product
from collections import Counter


def need(b):
    if not b:
        raise ArithmeticError


def multi(m):
    return product(*(range(i + 1) for i in m))


def falling(m, k):
    return prod(factorial(i) // factorial(i - j) for i, j in zip(m, k))


def minus(m, k):
    return tuple(i - j for i, j in zip(m, k))


def power(x, m):
    return prod(z**i for z, i in zip(x, m))


def evaluate(f, x, k):
    return sum(
        c * falling(m, k) * power(x, minus(m, k))
        for m, c in f.items()
        if all(i >= j for i, j in zip(m, k))
    )


def test():
    # Derive the derivative kernel two ways, using direct shifted monomials
    # versus the multiindex sum of all non-empty overlaps.
    from random import Random

    rnd = Random(415)
    for testno in range(12):
        x, y = [[Q(rnd.randint(-9, 9), 7) for _ in range(3)] for _ in range(2)]
        b = Q(testno + 3, 3)
        f = {m: rnd.randrange(-5, 6) for m in multi((2, 2, 2)) if sum(m) <= 4}
        o = (0, 0, 0)
        F = evaluate(f, x, o)
        G = evaluate(f, y, o)
        # (F(Dx/b)-F(x)) first turns exp(b x.y) into (F(y)-F(x))exp(...)
        h = f.copy()
        h[o] -= F
        s = -(G - F) * G
        for m, c in f.items():
            for j in multi(m):
                s += (
                    c
                    * evaluate(h, y, j)
                    * power(x, minus(m, j))
                    * prod(comb(i, t) for i, t in zip(m, j))
                    / b ** sum(j)
                )
        t = -((F - G) ** 2)
        for j in multi((2, 2, 2)):
            if j != o:
                t += evaluate(f, x, j) * evaluate(f, y, j) / b ** sum(j) / prod(map(factorial, j))
        need(s == t)
    print("polynomial identity: 12 exact tests")


def difference(w, a):
    x = Counter({0: 1})
    for k in range(a):
        y = Counter()
        for i in range(w):
            for j in range(w):
                for v, n in x.items():
                    y[i - j + v] += n
        x = y
    need(sum(x.values()) == w ** (2 * a))
    need(max(x.values()) <= w ** (2 * a - 1))
    return x


def trunc(p, w):
    return p // w if p >= 0 else -((-p) // w)


def load(w, a, b):
    N = 4 * w * w - 1
    x = difference(w, a)
    y = difference(w, b)
    counts = Counter()
    for i, t in x.items():
        for j, u in y.items():
            m = t * u
            counts[0, 0, 0, 0] += m
            s = 1
            while s < w:
                ix = lambda i, k: 0 if k == 1 else trunc(i * k, w)
                v, r = ix(i, s), ix(j, s)
                V, R = ix(i, 2 * s), ix(j, 2 * s)
                need(abs(V - v) <= 4 * s and abs(R - r) <= 4 * s)
                for h in range(s, 2 * s):
                    for g in range(s, h):
                        counts[0, g, v, r] += Q(m, s)
                    for g in range(min(v, V), max(v, V)):
                        counts[1, h, g, r] += Q(m, s)
                    for g in range(min(r, R), max(r, R)):
                        counts[2, h, V, g] += Q(m, s)
                    for g in range(h, 2 * s):
                        counts[0, g, V, R] += Q(m, s)
                s *= 2
    M = w ** (2 * a + 2 * b)
    for (z, l, r, t), v in counts.items():
        if not l:
            continue
        s = 2 ** (l.bit_length() - 1)
        need(v * s * s <= 4 * M)
    H = sum(Q(v, M) ** 2 for v in counts.values())
    p = sum(Q(v, w ** (2 * a)) ** 2 for v in x.values()) * sum(
        Q(v, w ** (2 * b)) ** 2 for v in y.values()
    )
    B = 2 * H + (N - 2 * w) * p
    need(H <= 73 and B <= 150)
    print("fan", w, a, b, "squared load", B)


def constants():
    # e^4<55 by a geometric tail.
    need(sum(Q(4**j, factorial(j)) for j in range(16)) + Q(4**16, factorial(16)) * Q(17, 13) < 55)
    need(Q(17, 18) ** 12 > Q(1, 2))
    need((Q(7, 5)) ** 2 < 2 and Q(6, 1) / (Q(7, 5) - 1) <= 15)
    need(5 * (40 + 110 * 5) * 18 <= 53100)
    need((2 * (53100 + 40 + 512) + 110 * 13) < 2**17)
    need(2**34 * 2**36 == 2**70)
    print("recursion, final fan, area constants passed")


if __name__ == "__main__":
    test()
    for w, a, b in [(2, 1, 2), (4, 2, 2), (8, 2, 1), (8, 2, 2)]:
        load(w, a, b)
    constants()
