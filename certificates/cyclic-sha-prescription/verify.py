"""Exact arithmetic certificate for the odd-rank case in README.md.

The curve is y^2+y=x^3-7x+6 at 7. All modular symbols are reconstructed
from oriented adjacent paths. There are no numerical L-value tests.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
import sys

N = 5077


def check(ok, message):
    if not ok:
        raise ValueError(message)


def prime(n):
    return n > 1 and all(n % j for j in range(2, isqrt(n)+1))


def rhs(x):
    return x**3-7*x+6


@lru_cache(None)
def ap(q):
    check(prime(q) and q != N, "trace at invalid prime")
    return q-sum((y*y+y-rhs(x)) % q == 0 for x in range(q) for y in range(q))


def add(A, B, q):
    if A is None or B is None:
        return B if A is None else A
    x, y = A
    u, v = B
    if x == u:
        if (1+y+v) % q == 0:
            return None
        slope = (3*x*x-7)*pow(2*y+1, -1, q) % q
    else:
        slope = (v-y)*pow(u-x, -1, q) % q
    X = (slope**2-x-u) % q
    Y = ((x-X)*slope-y-1) % q
    check((Y*Y+Y-rhs(X)) % q == 0, "off curve")
    return X, Y


def multiple(k, A, q):
    B = None
    for _ in range(k):
        B = add(B, A, q)
    return B


def arithmetic():
    b4, b6 = -14, 25
    check(prime(N) and -8*b4**3-27*b6**2 == N and -24*b4 % N != 0,
          "discriminant or c4")
    check(pow(216*b6, (N-1)//2, N) == N-1, "multiplicative type")
    check([ap(q) for q in [2, 7, 43]] == [-2, -4, -8], "traces")
    check(all(n % 7 for n in (N+1, 8-ap(7), 44-ap(43))), "local condition")
    check(all((x*x+2*x+2) % 7 for x in range(7)), "residual Frobenius at two")
    points = [(-1, 3), (-3, 0), (11, 35)]
    check(all(y*y+y == rhs(x) for x, y in points), "rational points")
    data = [(3, (2, 0), (1, 2, 6)), (41, (14, 10), (1, 2, 2)),
            (113, (78, 103), (0, 1, 6))]
    for q, H, row in data:
        m = q+1-ap(q)
        check(m % 7 == 0 and m % 49 != 0, "wrong reduction order")
        x, y = H
        check((y*y+y-rhs(x)) % q == 0 and multiple(7, H, q) is None, "7-line")
        for (x, y), t in zip(points, row):
            check(multiple(m//7, (x % q, y % q), q) == multiple(t, H, q),
                  "wrong reduction")
    (a, b, c), (d, e, f), (g, h, i) = [row for _, _, row in data]
    check((a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)) % 7, "point dependence")


def coefficients(n):
    a = [0, 1]
    for i in range(2, n+1):
        q = next(d for d in range(2, i+1) if i % d == 0)
        a.append(ap(q)*a[i//q] - (q*a[i//(q*q)] if i % (q*q) == 0 else 0))
    return a[1:]


def negative(poly, left, right):
    # H(t) = (100*(1+t))^d P((left+right*t)/(100*(1+t))).
    # All coefficients of H + (100*(1+t))^d / 2 must be negative.
    H = [poly[-1]]
    scale = 1
    for n, c in enumerate(reversed(poly[:-1]), 1):
        scale *= 100
        H = [left*x+right*y+c*scale*comb(n, i)
             for i, (x, y) in enumerate(zip(H+[0], [0]+H))]
    check(all(2*x+scale*comb(len(poly)-1, i) < 0 for i, x in enumerate(H)),
          "failed interval sign")


def mellin(n):
    h = Fraction(92, 100)
    check(70**2 < N < 72**2 and 1/(1+Fraction(628, 7200)) < h
          and 1-Fraction(8, 70) > Fraction(4, 5), "endpoint")
    tail = 4/(1-h)**3-sum(2*i*(i-1)*h**(i-2) for i in range(2, n+1))
    check(0 < tail < Fraction(1, 10), "insufficient Mellin cutoff")
    g = coefficients(n)
    deriv = [k*g[k] for k in range(1, n)]
    negative(deriv, 0, 50)
    negative(g, 50, 80)
    negative([-x for x in deriv], 80, 92)
    print("Verified three point reductions and all Mellin interval signs.")


def index(c, d):
    check(c % N or d % N, "invalid edge")
    return d*pow(c, -1, N) % N if c % N else N


def path(a, b):
    """Edge indices from infinity to a/b."""
    before, current = 1, 0
    while b:
        q, r = divmod(a, b)
        a, b = b, r
        before, current = current, before+q*current
        yield index(before, current)


def equations():
    for i in range(N+1):
        c, d = (1, i) if i < N else (0, 1)
        yield [(i, 1), (index(-c, d), -1)]
        yield [(i, 1), (index(d, c), 1)]
        yield [(i, 1), (index(c, c+d), -1), (index(c+d, d), -1)]
    for i in range(N+1):
        (a, c), (b, d) = ((0, 1), (1, i)) if i < N else ((1, 0), (0, 1))
        row = [(i, -ap(2))]
        for u, v, sign in ((a, c, -1), (b, d, 1)):
            for x, y in ((2*u, v), (u, 2*v), (u+v, 2*v)):
                row.extend((k, sign) for k in path(x, y))
        yield row


def rank_test(symbol):
    check(len(symbol) == N+1 and 1 in symbol and symbol[N] == 0, "normalization")
    p = 1009
    check(prime(p), "elimination modulus")
    pivots = {}
    count = 0
    for eq in equations():
        count += 1
        check(sum(u*symbol[i] for i, u in eq) == 0, "false path relation")
        if len(pivots) == N:
            continue
        row = {}
        for i, u in eq:
            row[i] = (row.get(i, 0)+u) % p
        while row:
            j = min(row)
            u = row.pop(j)
            if not u:
                continue
            if j not in pivots:
                r = pow(u, -1, p)
                pivots[j] = [(i, r*x % p) for i, x in row.items() if x]
                break
            for i, x in pivots[j]:
                t = (row.get(i, 0)-u*x) % p
                if t:
                    row[i] = t
                else:
                    row.pop(i, None)
    check(count == 20312 and len(pivots) == N, "rank bound")
    print("Verified 20312 positive-symbol equations of rank 5077.")


def order_test(symbol, expected):
    residues = [pow(3, i, 43) for i in range(42)]
    check(set(residues) == set(range(1, 43)), "generator at 43")
    S = [sum(symbol[i] for i in path(a, 43)) for a in residues]
    weights = [sum(s*comb(i % 7, j) for i, s in enumerate(S)) for j in range(7)]
    check(weights == expected, "Fourier coefficient at 43")
    check(weights[:3] == [0, 0, 0] and weights[3] % 7 != 0, "order three")
    print("Verified conductor 43 coefficients:", *weights)


def main():
    check(sys.argv[1:] in ([], ["--bad-path"], ["--bad-cubic"], ["--short-tail"]),
          "unknown control")
    arithmetic()
    mellin(140 if "--short-tail" in sys.argv else 200)
    symbol = list(map(int, Path(__file__).with_name("plus.txt").read_text().split()))
    if "--bad-path" in sys.argv:
        symbol[5] += 1
    rank_test(symbol)
    expected = [0, 0, 0, -12, -18, -10, -2]
    if "--bad-cubic" in sys.argv:
        expected[3] += 1
    order_test(symbol, expected)


if __name__ == "__main__":
    try:
        main()
    except ValueError as exc:
        print(f"Rejected: {exc}", file=sys.stderr)
        sys.exit(1)
