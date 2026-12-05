#!/usr/bin/env python3
"""Exact check of the two Laguerre ratio constants.

Z(m, v) = int_{R_+^m} prod_{i<j}(x_i-x_j)^2 prod_i x_i^v e^{-x_i} dx,
computed as m! * det[(i+j+v)!]_{i,j<m} (Heine identity with factorial
moments), independently of the closed product formula.
"""
import sys
from fractions import Fraction as Fr
from math import comb, factorial as fac, prod


def det(a):
    # Bareiss fraction-free elimination; exact. Moment matrices are
    # positive definite, so no pivot vanishes.
    a = [row[:] for row in a]
    n, prev = len(a), 1
    for k in range(n - 1):
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                a[i][j] = (a[i][j] * a[k][k] - a[i][k] * a[k][j]) // prev
        prev = a[k][k]
    return a[-1][-1] if n else 1


def Z(m, v):
    return fac(m) * det([[fac(i + j + v) for j in range(m)] for i in range(m)])


bad, count = [], 0


def check(label, ok):
    global count
    count += 1
    if not ok:
        bad.append(label)


for m in range(7):
    for v in range(7):
        check(f"Z m={m} v={v}",
              Z(m, v) == fac(m) * prod(fac(j) * fac(j + v) for j in range(m)))

# Square: binom(s,l) Z_{s-l,2l} / Z_{s,0} for all 1 <= l <= s (incl. l = s).
for s in range(1, 9):
    for l in range(1, s + 1):
        got = Fr(comb(s, l) * Z(s - l, 2 * l), Z(s, 0))
        num = prod(fac(s + j) // fac(s - l + j) for j in range(l))
        den = fac(l) * prod(fac(j) for j in range(2 * l))
        check(f"square s={s} l={l}", got == Fr(num, den))
        check(f"square num s={s} l={l}", num <= (2 * s) ** (l * l))
        check(f"square C=45 s={s} l={l}", got <= Fr(45 * s, l * l) ** (l * l))

# Wide: m Z_{m-1,v+2} / ((v+1) Z_{m,v}) for all m >= 1 (incl. m = 1).
for m in range(1, 7):
    for v in range(11):
        got = Fr(m * Z(m - 1, v + 2), (v + 1) * Z(m, v))
        check(f"wide m={m} v={v}",
              got == Fr(fac(m + v), fac(m - 1) * fac(v + 1) ** 2))
        check(f"wide binom m={m} v={v}",
              got == Fr(comb(m + v, m - 1), fac(v + 1)))

# Wide bound for m <= q, m + v = 4q: ratio <= (C/q)^{v+1} with C = 23/10.
for q in range(1, 7):
    for m in range(1, q + 1):
        v = 4 * q - m
        got = Fr(m * Z(m - 1, v + 2), (v + 1) * Z(m, v))
        check(f"wide C=2.3 q={q} m={m}", got <= (Fr(23, 10) / q) ** (v + 1))

print(f"{count} exact checks, {len(bad)} failed")
for label in bad:
    print("FAIL", label)
sys.exit(1 if bad else 0)
