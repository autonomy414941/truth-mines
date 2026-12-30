"""Exact checks for the normalized planar fan winding. Pure stdlib."""

from math import prod, comb
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from perimcheck import need


def load(m):
    r = 1 << ((m // 2).bit_length() - 1)
    e = defaultdict(Q)
    for y in range(r):
        e[0, 0, 0] += Q(1, r)
        e[0, m - 1, 0] += Q(1, r)
        for x in range(r, m - r):
            e[0, x, y] += Q(1, r)
        s = 1
        while s < r:
            for t in range(s, 2 * s):
                l, h = y * s // r, y * (2 * s) // r
                for x in range(s, 2 * s):
                    a = l if x < t else h
                    e[0, x, a] += Q(1, r * s)
                    e[0, m - 1 - x, a] += Q(1, r * s)
                for a in range(l, h):
                    e[1, t, a] += Q(1, r * s)
                    e[1, m - t, a] += Q(1, r * s)
            s *= 2
    need(all(v <= 1 for v in e.values()))
    need(all(not i or 0 < x < m for i, x, y in e))
    need(sum(e.values()) == m + r - 1)
    z = sum(v * v for v in e.values())
    need(z <= 6 + 4 * (r.bit_length() - 1))
    return z


def normcheck():
    for p in range(1, 50):
        t = [Q(comb(2 * j, j), 4**j) for j in range(p + 1)]
        w = [sum(t[i] * t[k - i] for i in range(max(k - p, 0), min(k, p) + 1))
             for k in range(2 * p + 1)]
        need(w[:p + 1] == [1] * (p + 1))
        need(min(w) > 0 and max(w) == 1)
    print("49 squared normalization polynomials")


def multiply(x, y):
    a, b, c, d = x
    p, q, r, s = y
    return (a*p-b*q-c*r-d*s, a*q+b*p+c*s-d*r, a*r+c*p+d*q-b*s, a*s+b*r+d*p-c*q)


def sq(x):
    return sum(z*z for z in x)


def conj(x):
    a, b, c, d = x
    return a, -b, -c, -d


def R(x):
    out = []
    for e in [(0,1,0,0), (0,0,1,0), (0,0,0,1)]:
        out.extend(multiply(multiply(x, e), conj(x))[1:])
    return out


def reflection():
    v = list(product(range(-1, 2), repeat=4))
    w = [R(x) for x in v]
    for i, x in enumerate(v):
        for j, y in enumerate(v):
            q = multiply(x, conj(y))
            need(4*q[0]**2 - sq(q) == sum(a*b for a,b in zip(w[i],w[j])))
    print(len(v)**2, "reflected quaternion pairs")
    basis = [v[2], v[19], v[25], v[57]]
    for n in range(1, 8):
        # Two terms per block, with a fresh indeterminate for each block.
        a = [(basis[j % 4], basis[(j + 1) % 4]) for j in range(n)]
        val = Q(0)
        for u in product((0, 1), repeat=n):
            if not any(u):
                continue
            q = (1, 0, 0, 0)
            for x, k in zip(a, u):
                q = multiply(q, x[k])
            val += Q(sq(q), 7**sum(u))
        need(val == prod(sq(x) + Q(sq(y), 7) for x, y in a) - prod(sq(x) for x, y in a))
    print("7 disjoint quaternion Taylor products")


if __name__ == "__main__":
    normcheck()
    reflection()
    for n in range(2, 50):
        load(n)
    for n in (4, 8, 17, 32, 67, 128):
        v = load(n)
        print("m", n, "A", v)
