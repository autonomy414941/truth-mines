"""Exact arithmetic checks for the support and connectivity ranges."""
from fractions import Fraction
from itertools import combinations
from math import comb


def need(cond, case):
    if not cond:
        raise ArithmeticError(case)


def ranges():
    ext = cuts = tests = endpoint = 0
    for n in range(1, 81):
        for a in range(n):
            for i in range(max(1, a), 2*a+1):
                c, k, u = n-a, 2*n-i, 2*a-i
                need(k < 2*n and u+2*c == k, (n, a, i))
                for v in range(u+1):
                    # degree of the Gysin component + coefficient degree
                    # + the one degree needed for extension.
                    lim = (2*c+v)+v+1
                    if v == u == a:
                        need(lim == 2*n+1 and k > n, ("edge", n, a, i))
                        endpoint += 1
                    else:
                        need(lim <= 2*n-1, ("extension", n, a, i, v))
                        ext += 1
        for m in range(3, n+1):
            r = n-m+1
            for d in range(m-1):
                i = 2*n-m
                need(d < n and i >= d and i-2*r >= d, (n, d, m))
                need(i-2*r == m-2 and d+1 <= m-1, (n, d, m, r))
                need(m+r <= n+1 and m+2*r < 2*n, ("HL", n, m))
                cuts += 1
    for k in range(3, 401):
        for c in range(1, k//2+1):
            e = c - (2*c == k)
            n = k-e
            i, d = 2*n-k, n-c
            need(e > 0 and i >= 1 and 0 <= d <= i and d < n < k, (k, c))
            need((i, d) == ((2, 1) if 2*c == k else (k-2*c, k-2*c)),
                 ("test", k, c))
            tests += 1
    print("Gysin extensions", ext, "fixed-part endpoints", endpoint,
          "primitive cutoffs", cuts, "tests", tests)


def signature():
    # Compare the differential equation for tanh(z) with the coefficients
    # obtained by dividing sinh(z) by cosh(z).
    a = [Fraction(1)]
    for m in range(1, 41):
        a.append(sum(a[i]*a[m-1-i] for i in range(m))/(2*m+1))
        need(0 < a[m] < 1, ("signature", m))
    for m in range(len(a)):
        # coefficient of z^(2m+1) in cosh(z) tanh(z), times (2m+1)!
        fac, total = 1, 0
        for j in range(m+1):
            total += (-1)**j * a[j] * fac * comb(2*m+1, 2*j+1)
            fac *= (2*j+2)*(2*j+3)
        need(total == 1, ("tanh", m, total))
    print("absolute signature coefficient below 1 for n=2..80 even")


def rank(columns):
    pivots = {}
    for col in columns:
        v = col.copy()
        while v:
            p = min(v)
            if p not in pivots:
                pivots[p] = {key: Fraction(x, v[p]) for key, x in v.items()}
                break
            coeff = v[p]
            for key, x in pivots[p].items():
                value = v.get(key, 0)-coeff*x
                if value:
                    v[key] = value
                else:
                    v.pop(key, None)
    return len(pivots)


def ambient(t, a):
    # Basis on B = blowup of the plane at a points: 1, line,
    # a exceptional classes, point. Then subsets of the line factors.
    # Use the ample class (a+2) line - sum E_i on B.
    top = a+2
    count = 2*t-1

    def basis(k):
        for b in range(top+1):
            r = k-(0 if b == 0 else 2 if b == top else 1)
            if r >= 0:
                for subset in combinations(range(count), r):
                    yield (b, sum(1 << j for j in subset))

    def times_h(v):
        out = {}

        def add(key, x):
            out[key] = out.get(key, 0)+x

        for (b, mask), x in v.items():
            if b == 0:
                add((1, mask), (a+2)*x)
                for e in range(2, top):
                    add((e, mask), -x)
            elif b != top:
                add((top, mask), (a+2)*x if b == 1 else x)
            for j in range(count):
                if not (mask >> j) & 1:
                    add((b, mask | (1 << j)), x)
        return {k: x for k, x in out.items() if x}

    # Compute the rank of H^2 from ambient codimension t to t+2.
    u = list(basis(t))
    r = rank(times_h(times_h({key: 1})) for key in u)
    need(r == len(list(basis(t-1))), ("surjection", t, a))
    vectors = []
    for e in range(2, top):
        v = {(1, 0): 1, (e, 0): -(a+2)}
        for j in range(t-1):
            v = {(b, mask | (1 << (2*j+h))): x*(-1)**h
                 for (b, mask), x in v.items() for h in (0, 1)}
        need(times_h(v) and not times_h(times_h(v)), ("primitive", t, a, e))
        vectors.append(v)
    need(rank(vectors) == a <= len(u)-r, ("span", t, a))
    def catalan(k):
        return comb(2*k, k)//(k+1)

    need(len(u)-r == catalan(t+1)+(a-1)*catalan(t), ("Catalan", t, a))
    return len(u)-r


def main():
    ranges()
    signature()
    for t in range(2, 151):
        beta = [1]*(2*t+2)
        for p in range(1, t+2):
            for q in range(t):
                beta[p+q] += 1
        need(beta[t]-beta[t-1] == 1, ("one plane", t))
    print("each plane adds one primitive class at t=2..150")
    for t in range(2, 5):
        print(f"ambient primitive ranks at t={t}, a=1..4:",
              [ambient(t, a) for a in range(1, 5)])


if __name__ == "__main__":
    main()
