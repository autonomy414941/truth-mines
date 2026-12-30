#!/usr/bin/env python3
"""Two independent log Euler computations and an orbit test. No geometry oracle."""
from functools import lru_cache
from math import comb, gcd


def require(cond, data):
    if not cond:
        raise ArithmeticError(data)


def series(n, j):
    return int(not j) if n == 0 else comb(n + j - 1, j)


def multiply(p, n, sign):
    return tuple(sign * sum((-1)**k * comb(n, k) * p[i-k]
                            for k in range(min(n, i)+1))
                 for i in range(len(p)))


def bundle(a, l, r, t, A, B, delta):
    """Directly on the blowup P(O(-1) + V)."""
    d = a+l
    p = [0]*(d+2)
    for i in range(len(p)):
        for j in range(len(p)-i):
            c = series(r-a-1, i) * series(t-l, j)
            for v in range(min(delta, len(p)-i-j-1)+1):
                b = B+j+v
                for z in range(1, b-l+1):
                    p[i+j+v] += ((-1)**v * c * comb(b-z-1, l-1)
                                 * comb(A+i+z-v-1, a))
    return multiply(p, r+t-1-delta, 1)


def incidence(a, l, r, t, A, B, delta):
    """Via the bilinear incidence on P^a times P^h."""
    h = t-l-1
    n = a+h-delta
    p = [0]*(n+2)
    for i in range(len(p)):
        for j in range(len(p)-i):
            c = series(r-a-1, i) * series(l, j)
            for k in range(len(p)-i-j):
                for v in range(delta+1):
                    u = A+i+k+v-delta
                    w = t-B+j+k+v-delta
                    p[i+j+k] += ((-1)**v * c * comb(u, a) * comb(w, h))
    return multiply(p, r+t-1-delta, (-1)**delta)


@lru_cache(None)
def test(a, l, r, t, A, B, delta):
    x = bundle(a, l, r, t, A, B, delta)
    y = incidence(a, l, r, t, A, B, delta)
    s2 = l+1-B
    s1 = s2+a-A
    xx = {i:v for i, v in enumerate(x) if v}
    yy = {i+s2:v for i, v in enumerate(y) if v}
    args = (a, l, r, t, A, B, delta)
    require(xx == yy and xx and min(xx.values()) > 0, (args, xx, yy))
    require(not x[-1] and not y[-1] and min(xx) == max(0, s1, s2),
            (args, x, y))
    neg = bundle(a, l, r, t, r-A-1+delta, t-B+1-delta, delta)
    require(neg[:-1] == x[-2::-1] and not neg[-1], (args, x, neg))
    return x[:-1]


def sweep():
    for delta in (0, 1):
        n = 0
        for a in range(1, 5):
            for l in range(1, 5):
                for r in range(a+2, a+6):
                    for t in range(l+1, l+6):
                        for A in range(delta, r):
                            for B in range(1, t+1-delta):
                                test(a, l, r, t, A, B, delta)
                                n += 1
        print("formal Hodge pairs", delta, n)


def gaps():
    for N in (2, 3, 4, 6):
        require(set(u for u in range(1, N) if gcd(u, N) == 1) ==
                {1, N-1}, N)
        counts = [0, 0]
        sizes = [0, 0]
        unaccounted = [0, 0]
        for a in range(1, 5):
            for l in range(1, 5):
                for r in range(a+2, a+6):
                    for t in range(l+1, l+6):
                        for x in range(r, (N-1)*r+1):
                            for z in range(t, (N-1)*t+1):
                                if (x+z) % N:
                                    continue
                                delta = int(x % N == 0)
                                A = x // N
                                B = (z+N-1) // N
                                a1 = r-A-1+delta
                                b1 = t-B+1-delta
                                y = test(a, l, r, t, A, B, delta)
                                active = [i for i, v in enumerate(y) if v]
                                c = min(min(active), a+l-max(active))
                                scores = [(a+l+1-U-V, l+1-V)
                                          for U, V in ((A, B), (a1, b1))]
                                g = max(0, *map(min, zip(*scores)))
                                sizes[delta] += 1
                                if g == c:
                                    continue
                                require(c > g and N != 2, (N, scores))
                                counts[delta] += 1
                                if min(A, a1) != delta:
                                    unaccounted[delta] += 1
                                    require(a > 1 and r > a+2, (a, r, x))
                                else:
                                    require(r+1-delta <= N, (r, x, N))
        print("N", N, "by delta", sizes, "strict gaps", counts,
              "outside sufficient criterion", unaccounted)


if __name__ == "__main__":
    sweep()
    gaps()
    for a, l, r, t, A, B, delta in [
            (2, 3, 5, 5, 0, 4, 0),
            (1, 2, 4, 4, 0, 3, 0),
            (2, 3, 4, 7, 1, 4, 1),
            (2, 1, 5, 2, 1, 2, 0)]:
        args = a, l, r, t, A, B, delta
        print(args, test(*args))
