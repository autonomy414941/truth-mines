"""Rational fixtures for differentiated coherent vectors and finite charge compression."""

from fractions import Fraction as Q
from math import prod, factorial, comb
from perimcheck import multi, power, minus, evaluate, need
from collections import defaultdict


def mul(p, q):
    t = defaultdict(Q)
    for (i, j), x in p.items():
        for (a, b), y in q.items():
            t[i + a, j + b] += x * y
    return dict(t)


def exp_poly(a, f, m):
    y = {(0, 0): Q(1)}
    r = defaultdict(Q, y)
    for k in range(1, m + 1):
        y = mul(f, y)
        for j, u in y.items():
            r[j] += u * a**k / factorial(k)
    return dict(r)


def coherent():
    f = {(1, 0): Q(2, 5), (0, 1): -Q(1, 4), (1, 1): Q(1, 3)}
    x, y = (Q(1, 3), -Q(1, 2)), (Q(2, 7), Q(1, 4))
    o = (0, 0)
    gx = {**f, o: -evaluate(f, x, o)}
    gy = {**f, o: -evaluate(f, y, o)}
    for m in range(1, 6):
        for j in (-3, 0, 3):
            b = Q(11 * m + j, 5)
            a, c = Q(1, 6), Q(j, 10)
            p = exp_poly(a, gx, m)
            q = exp_poly(c, gy, m)
            # Direct product rule, then the Gram pairing.
            s = sum(
                h * evaluate(p, y, k) * power(x, minus(t, k))
                * prod(comb(i, l) for i, l in zip(t, k)) / b ** sum(k)
                for t, h in q.items() for k in multi(t)
            )
            v = sum(
                evaluate(p, y, t) * evaluate(q, x, t)
                / b ** sum(t) / prod(map(factorial, t))
                for t in multi((m, m))
            )
            need(s == v)
            # Check the nonconstant grouping of (6) before the scalar exponential.
            delta = gy[o] * (-1) + gx[o]
            r = defaultdict(Q)
            g = {o: Q(1)}
            for i in range(m + 1):
                t = sum((a * delta)**k / factorial(k) for k in range(m + 1 - i))
                for k, z in g.items():
                    r[k] += a**i * z * t / factorial(i)
                g = mul(g, gy)
            need(dict(r) == p)
    print("15 rational coherent pairings and recenterings")


def insert(v, degree, sign):
    # Derivative jets of multiplication by exp(sign z * (x + 1/x)),
    # where x is the fundamental circle character.
    w = defaultdict(int)
    for (d, j), a in v.items():
        for l in range(degree - d + 1):
            for i in range(l + 1):
                w[d + l, j + l - 2 * i] += (
                    a * comb(d + l, l) * sign**l * comb(l, i)
                )
    return w


def transfer(k, h, cutoff):
    v = {(0, 0): 1}
    for _ in range(h):
        a = insert(v, 2 * k, 1)
        a = {i: t * (1 + 200 // (1 + i[1]**2)) for i, t in a.items()}
        v = insert(a, 2 * k, -1)
        v = {i: t for i, t in v.items() if abs(i[1]) <= cutoff and t}
    return [v.get((d, 0), 0) for d in range(2 * k + 1)]


def compress():
    for k in range(1, 7):
        for h in range(1, 8):
            f = transfer(k, h, 2 * k)
            need(f == transfer(k, h, 4 * k))
            need(f[0] == 201**h and not any(f[1::2]))
            if h > 1:
                need(f != transfer(k, h, 0))
    print("42 integer charge checks, including 36 with failure of vacuum-only truncation")


def constants():
    d = Q(1, 4096)
    j = 2 * d + (6 * d)**2 / (1 - 6 * d)
    need(j < Q(1, 512))
    need(3 * Q(1, 2)**64 + j**2 < Q(1, 1024))
    need((1025 * 256 < 1023 * 257) and 225 * 3 * 16 < 128**2)
    # m>=64R. Use e<3, sqrt(6/64)*exp(1/64)<.4.
    need(Q(6, 64) * Q(64, 63)**2 < Q(2, 5)**2)
    need(2 * Q(2, 5)**64 < Q(1, 2)**64)
    need(Q(260, 2**20) * 2 + Q(32, 2**20) + Q(256 * 3, 2**34) < Q(1, 100))
    need(Q(2 * 6 * 10, 2**24) < d and Q(2 * 13, 2**24) < d)
    need(3 * (288 * 3 + 1) * 5 < 13000)
    need((2 * (13000 + 144 + 256) + 1) * 2**31 <= 2**50)
    for n in range(64, 2000):
        w = 2 ** ((n.bit_length() - 1) // 2)
        while w > 1:
            r = 2 ** (2 * (w.bit_length() - 1) // 3)
            need((8 * r**3 + n)**3 * w**4 <= (100 * n * r**2)**3)
            w = r
    print("Schur, compression and cost margins, 1936 dyadic sequences")


if __name__ == "__main__":
    coherent()
    compress()
    constants()
