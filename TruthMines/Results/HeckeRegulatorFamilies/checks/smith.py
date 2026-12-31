"""Truncated integral Smith tests, including displaced roots and the two-adic edge."""
from itertools import combinations
from math import comb
from random import Random


def v(x, p, cap):
    if not x:
        return cap
    k = 0
    while k < cap and not x % p:
        x //= p
        k += 1
    return k


def profile(rows, cols, p, cap):
    """Smith exponents capped at cap, including zeros and missing pivots."""
    mod = p**cap
    a = [[x % mod for x in row] for row in rows]
    assert all(len(row) == cols for row in a)
    out = []
    while a and len(out) < cols:
        u = mod
        for i, row in enumerate(a):
            for j, x in enumerate(row):
                if x % u:
                    u, ri, cj = p**v(x, p, cap), i, j
                    if u == 1:
                        break
            if u == 1:
                break
        if u == mod:
            break
        val = v(u, p, cap)
        assert not out or val >= out[-1]
        out.append(val)
        pivot = a.pop(ri)
        scale = pow(pivot.pop(cj) // u, -1, mod)
        for row in a:
            x = row.pop(cj)
            assert x % u == 0
            if x:
                c = (x//u)*scale % mod
                row[:] = [(y-c*z) % mod for y, z in zip(row, pivot)]
    return out+[cap]*(cols-len(out))


def mul(g, f, mod):
    z = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(g):
        for j, b in enumerate(f):
            z[i+j] += a*b
    return [x % mod for x in z]


def factor(p, b):
    if not b:
        return [0, 1]
    r = p**(b-1)
    return [sum(comb(j*r, a) for j in range(p)) for a in range((p-1)*r+1)]


def order(p, B, mod):
    f = [1]
    for b in B:
        f = mul(f, factor(p, b), mod)
    return f


def matrix(Q, f, mod):
    """Rows for T^i Q mod f."""
    assert f[-1] == 1
    n = len(f)-1
    if not n:
        return []

    def step(row, c):
        return [(x-row[-1]*y) % mod for x, y in zip([c]+row[:-1], f)]

    row = [0]*n
    for x in reversed(Q):
        row = step(row, x)
    out = []
    for _ in range(n):
        out.append(row)
        row = step(row, 0)
    return out


def length(p, B, m, D, E):
    if not B or not D:
        return 0
    h = max(B)
    if h == 0:
        return min(E, D)
    ranks = sum(len(factor(p, b))-1 for b in B)
    return min(D*ranks, m+length(p, [b for b in B if b != h], m, D-1, E))


def norm_cost(p, h, D, m, E):
    return min(E, max(D-h, 0)) + sum(
        m >= p**(h-j-1)*((D-j)*(p-1)+1) for j in range(min(h, D)))


def check(p, B, Q, cap):
    mod = p**cap
    m, E = len(Q)-1, v(Q[0], p, cap)
    f = order(p, B, mod)
    left = profile(matrix(Q, f, mod), len(f)-1, p, cap)
    g = order(p, [b for b in B if b > 0], mod)
    ref = [0]*(m-(0 in B))+[1]
    right = profile(matrix(ref, g, mod), len(g)-1, p, cap)
    if 0 in B:
        right.append(min(cap, len(B)-1+E))
    assert left == sorted(right), (p, B, Q, left, right)
    for D in range(1, cap+1):
        assert sum(min(x, D) for x in left) == length(p, B, m, D, E)


def test_displacement():
    rng = Random(616207)
    count = 0
    for p, n in [(2, 5), (3, 3), (5, 2), (7, 2)]:
        for k in range(1, n+2):
            for B in combinations(range(n+1), k):
                e = min([len(factor(p, b))-1 for b in B if b] or [1])
                for m in [1, 2, 3, 8, 13, e, e+1, 2*e+4]:
                    a = [p**(1+(m-i)//e)*rng.randrange(-p*p, p*p+1)
                         for i in range(m)]+[1]
                    check(p, B, a, 12)
                    count += 1
    # Equality in the coefficient bound is insufficient.
    f = order(3, [0, 1], 9)
    assert profile(matrix([9, 0, 3, 0, 1], f, 9), 3, 3, 2) == [2, 2, 2]
    assert length(3, [0, 1], 4, 2, 2) == 5
    print("Smith comparisons", count, "and the strictness counterexample")


def test_norms():
    count = 0
    for p, h, cap in [(2, 1, 7), (2, 4, 10), (3, 3, 8), (5, 2, 7), (5, 3, 4)]:
        q, mod = p**h, p**cap
        f = order(p, range(h+1), mod)
        norm = f[1:]
        points = {1, 2}
        for D in range(1, cap+1):
            for j in range(min(h, D)):
                t = p**(h-j-1)*((D-j)*(p-1)+1)
                points.update([t-1, t])
        for m in sorted(points):
            Q, E = [1], 0
            step = 2 if p == 2 else 1
            for i in range(1, m+1):
                y = pow(1+p**step, i, mod)-1
                E += v(y, p, cap)
                Q = mul(Q, [-y, 1], mod)
            rows = matrix(Q, f, mod)
            old = profile(rows, q, p, cap)
            new = profile(rows+[norm], q, p, cap)
            for D in range(1, cap+1):
                delta = sum(min(a, D)-min(b, D) for a, b in zip(old, new))
                assert delta == norm_cost(p, h, D, m, E), (p, h, D, m, delta)
                count += 1
        print("layer", q, "precision", cap, "list sizes", len(points))
    print("direct norm orders", count)


def test_two():
    cap = 12
    mod = 2**cap
    for h in (1, 2, 3, 4):
        f = order(2, range(h+1), mod)
        g = f[1:]
        Q, a, b = [1], 1, 1
        for m in range(1, 26):
            y = 2*m
            Q = mul(Q, [-y, 1], mod)
            a *= -y
            b *= -2-y
            E, C = v(a, 2, cap), v(b, 2, cap)
            c = min(E, C, v((a-b)//2, 2, cap))
            # Capping E,C suffices since c is no larger than either of them.
            L = profile(matrix(Q, f, mod), len(f)-1, 2, cap)
            S = profile(matrix(Q, g, mod), len(g)-1, 2, cap)
            for D in range(1, cap+1):
                d = max(0, D-h+1)
                tail = min(d, c)+min(d, E+C-c)-min(d, C)
                predicted = tail + sum(m >= 2**(h-j-1)*(D-j+1)
                                       for j in range(min(h-1, D)))
                assert sum(min(u, D) for u in L)-sum(min(u, D) for u in S) == predicted
    print("two-adic extra case", 4*25*cap, "orders")


if __name__ == "__main__":
    test_displacement()
    test_norms()
    test_two()
