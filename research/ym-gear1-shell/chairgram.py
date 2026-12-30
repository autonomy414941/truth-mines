"""Recompute the common six-strand open table and a rank-one subtraction.
Uses only Python integers and fractions. The old coefficient grid uses 1e-16.
"""

from fractions import Fraction as Q
from math import isqrt
from functools import lru_cache
from itertools import product
from collections import Counter
from powerratio import root, cb as small_cb, up, ceil_num
from bellprice import square, faces, check

S = 10**10
T = 10**16
PEN = 10**13


def cb(x):
    return 8 * small_cb(x / 512)


def high(x):
    return up(x, T)


def low(x):
    return -high(-x)


def rat(h, k):
    a, b = Q(0), Q(1)
    for i in range(k + 80, k, -1):
        a, b = low(h / (2 * i + h * b)), high(h / (2 * i + h * a))
    return a, b


def z(h):
    a = b = Q(1)
    for i in range(1, 40):
        a *= h * h / (4 * i * (i + 1))
        b += a
    r = h * h / (4 * 40 * 41)
    check(0 < r < 1, "Bessel tail")
    return low(b), high(b + a * r / (1 - r))


def plane(h):
    w = z(h)[0] ** 2
    a, b = (high((z(2 * h)[1] + s) / (2 * w)) for s in [1, -1])
    x = rat(h, 1)[1]
    v = rat(2 * h, 1)[1]
    r = 2 * ((a + b) * v / 2) ** 16 / (1 - v**16)
    d = [high(a ** (16 - i) * b**i + b ** (16 - i) * a**i + r) for i in range(17)]
    check(d == d[::-1], "complement")
    return x, d


def froot(y):
    return isqrt(y - 1) + 1 if y else 0


def prodroot(a, b, v):
    return froot(ceil_num(a * b * v * v))


# Order each unoriented right angle by traversing the horizontal edge first.
def step(v, j):
    x, y = divmod(v, 4)
    return ((x + (j == 0) - (j == 2)) % 4) * 4 + (y + (j == 1) - (j == 3)) % 4


def arm(i, j, k):
    v = i
    w = 0
    for l in (j, k):
        t = step(v, l)
        w ^= 1 << (2 * (t if l >= 2 else v) + l % 2)
        v = t
    return w


paths = list(product(range(16), [0, 2], [1, 3]))
arms = [arm(*x) for x in paths]
turn = [paths.index((step(step(i, j), k), j ^ 2, k ^ 2)) for i, j, k in paths]
check(
    len(set(arms)) == 64
    and all(arms[k] ^ arms[i] in square for i, k in enumerate(turn)),
    "angles",
)


def relative(i, j):
    p, q, r = paths[i]
    s, t, u = paths[j]
    a = ((s // 4 - p // 4) * (1 - q)) % 4
    b = ((s % 4 - p % 4) * (2 - r)) % 4
    return paths.index((4 * a + b, q ^ t, 1 ^ r ^ u))


def record(h):
    x, d = plane(h)
    M = high(2 * x + 2 * x**15 / (1 - x**15))
    X = x * x
    weights = [x**k for k in range(33)]
    std = {}
    for i, u in enumerate(d):
        for j in range(3):
            v = Q(1, 4**j)
            std[i, j] = 4 * u * (v + X * (1 - v))

    def single(r):
        p = arms[0]
        t = p ^ r
        l = t.bit_count()
        a = Q(0)
        count = Counter()
        for L, k in faces.items():
            K = t ^ L
            if not K:
                b = M * M / 4 if t else 1
                a += b + x**4 * (4 * d[k] - b)
            elif not L and t not in faces:
                b = 1 if l == 2 else 4
                a += weights[l] * (b + X * (4 * d[0] - b))
            else:
                count[
                    k, int(bool(t & L & p)) + int(bool(t & L & r)), K.bit_count()
                ] += 1
        a += sum(weights[l] * std[k, j] * v for (k, j, l), v in count.items())
        return ceil_num(S * a)

    diag = [single(p) for p in arms]

    def sep(i, j):
        return min(diag[0], diag[relative(i, j)])

    def rad(p, r, L, K):
        # Return the unweighted price at the exceptional masks.
        t = p ^ r
        if not K:
            a = d[faces[t]] / 4 if t else 1
            return a + x**4 * (4 * d[faces[t]] - a)
        if L:
            return std[faces[L], int(bool(t & L & p)) + int(bool(t & L & r))]
        # An edge union of two right angles can cycle only around a square.
        v = (d[0] - 1) / 8 if t in square else Q(0)
        a = 4 * (1 + v) if not p & r else (1 + 2 * root(v, T)) ** 2
        a = min(a, 4 * d[0])
        return a + X * (4 * d[0] - a)

    @lru_cache(None)
    def prodcost(k, j, l, i, m):
        return ceil_num(prodroot(std[k, j], std[l, i], T) * weights[m] / 1000)

    def joint(p, q, r, s):
        t = p ^ r
        z = q ^ s
        b = t ^ z
        check(b in faces, "matching endpoint parity")
        u, v = t & p, t & r
        U, V = z & q, z & s
        c = Counter()
        f = 0
        for L, k in faces.items():
            R = L ^ b
            K = L ^ t
            m = K.bit_count()
            if not K or not L or not R:
                a = rad(p, r, L, K)
                y = rad(q, s, R, K)
                if not K:
                    f += prodroot(a, y, PEN)
                else:
                    f += ceil_num(prodroot(a, y, T) * weights[m] / 1000)
                continue
            j = int(bool(L & u)) + int(bool(L & v))
            i = int(bool(R & U)) + int(bool(R & V))
            c[k, j, faces[R], i, m] += 1
        return f + sum(n * prodcost(*idx) for idx, n in c.items())

    def row(i, j, k):
        a = turn[0] if i else 0
        b = turn[k] if j else k
        den = 3 ** (i + j)
        first = froot((sep(0, k) * sep(a, b) + den - 1) // den)
        val = joint(arms[0], arms[a], arms[k], arms[b]) * S
        second = froot((val**2 + PEN**2 * den - 1) // (PEN**2 * den))
        return min(first, second)

    F = [[[row(i, j, k) for k in range(64)] for j in [0, 1]] for i in [0, 1]]
    H = [
        [F[i // 64][j // 64][relative(i % 64, j % 64)] for j in range(128)]
        for i in range(128)
    ]
    check(H == list(map(list, zip(*H))), "symmetry")
    return H


def analyze(h=Q("1.20")):
    A = record(h)
    for n in (0, 64):
        print(
            "blocks",
            n,
            [(sum(A[n][j : j + 64]), min(A[n][j : j + 64])) for j in [0, 64]],
            flush=True,
        )
    s = Q(".031")
    x0 = rat(Q("1.19"), 1)[0]
    for i in range(64):
        for j in range(64):
            a = Q(A[i][j], S)
            check(
                a >= s and a + (0 if arms[i] & arms[j] else 4 * x0**4) >= 2 * s,
                "chair price",
            )
    a, b, c = [Q(sum(A[i][j : j + 64]), S) for i, j in ((0, 0), (0, 64), (64, 64))]
    cube = Q(
        sum(q * sum(x * y for x, y in zip(r, t)) for r in A for t, q in zip(A, r)), S**3
    )
    e = (a + c + root((a - c) ** 2 + 4 * b * b)) / 2
    print("original", float(e), float(cb(cube)))
    check(Q("5.3654") < e - Q(1, 10**11) < e < Q("5.36544"), "old op")
    check(Q("6.8699") ** 3 < cube < Q("6.86993") ** 3, "old third")
    D = 64 * s
    trace = cube - 3 * D * (a * a + b * b) + 3 * D**2 * a - D**3
    p = (a - D + c + root((a - D - c) ** 2 + 4 * b * b)) / 2
    x = rat(h, 1)[1]
    m = 2 * x + 2 * x**15 / (1 - x**15)
    n = 2 * x * x + 2 * x**14 / (1 - x**14)
    Z = 1 + 16 * m * m * x**4 + 32 * n * n * x**6 + Q(".007219")
    k = 64 * (2 * x0**2 * (1 + x0**2)) ** 2 / Z
    u = a + c - k
    check(0 < D - k < Q(".2") and a > D and u > 0, "shift")
    # If the shifted two-by-two trace is negative, charge the negative cubic separately.
    y = D - k
    small = y**3 + 3 * y**2 * D
    loss = max(small + y**3, u**3 - (a - D) ** 3 - c**3)
    print(
        "shift",
        *[float(t) for t in (Z, k, p, u, trace, loss, cb(trace + loss))],
        flush=True,
    )
    return max(p, u), cb(trace + loss)


if __name__ == "__main__":
    analyze()
