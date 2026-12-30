"""Finite cylinder and Hodge locus criteria. No external packages."""

from math import comb, isqrt


def check(condition, data):
    if not condition:
        raise ArithmeticError(data)


def excess(d, p):
    if p < 0:
        raise ValueError(p)
    q = (1 + isqrt(1 + 4 * p * d * (d - 1))) // 2
    return min(p + d - 1 - int(p >= d), max(d - 1, q))


def cuts(d, rho):
    lo, hi = -1, 1
    while comb(hi + d, d) <= rho:
        hi *= 2
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if comb(mid + d, d) <= rho:
            lo = mid
        else:
            hi = mid
    return hi


def test(d, N, n):
    c, e = divmod(N, d)
    a, r = n - 1 - c, N - n
    t = cuts(d, (n + 1) * r)
    p = t + a - c
    gap = r + d - 1 - e - (d - 1) * t
    L = excess(d, p) if p >= 0 else None
    return t <= c - 1 and (p < 0 or gap > L), (t, p, gap, L)


def span(d, N):
    c = N // d
    if (c + 1) * (N - c) >= comb(c + d, d):
        return c
    return next(n for n in range(c + 1, N + 1) if not test(d, N, n)[0])


def hodge(d, a):
    return max(t for t in range(a) if (a + 1) * (d - 2) > (d - 1) * t + excess(d, t))

def check_tables():
    spans = [
        (3, 300, 100, 189, 49, 37, 15, 15),
        (3, 1000, 333, 765, 101, 199, 34, 35),
        (3, 10000, 3333, 9154, 358, 2845, 131, 131),
        (4, 1000, 250, 812, 42, 353, 65, 65),
        (5, 1000, 200, 807, 26, 432, 93, 93),
        (7, 10000, 1428, 9312, 28, 6483, 522, 522),
    ]
    for row in spans:
        d, N, c, n, *rest = row
        check(divmod(N, d)[0] == c and span(d, N) == n, row)
        check(test(d, N, n) == (False, tuple(rest)), row)
        check(test(d, N, n - 1)[0], row)
    check(span(3, 62) == 26, 'comparison')
    for d, t, lower, fixed in [(3, 42, 14190, 176851), (4, 58, 557845, 4598126),
                               (5, 66, 13019909, 96560646)]:
        check(t == hodge(d, 100), (d, t))
        check((comb(d + t, d), comb(d + 100, d)) == (lower, fixed), d)
        check(cuts(d, lower - 1) == t and cuts(d, lower) == t + 1, d)
    for d in range(3, 10):
        for p in range(1000):
            q = (1 + isqrt(1 + 4 * p * d * (d - 1))) // 2
            check(q * (q - 1) <= p * d * (d - 1) < q * (q + 1), (d, p))
        for N in range(2 * d, 125):
            c = N // d
            for n in range(c + 1, N + 1):
                excluded, (t, p, gap, L) = test(d, N, n)
                a = n - c - 1
                left = (a + 1) * d - n - 1 + t
                check(gap == left - p * d, (d, N, n))
                check(excluded == (t < c and (p < 0 or left > d * p + L)), (d, N, n))


def check_gradings():
    for d in range(3, 8):
        for a in range(9):
            for c in range(2, 9):
                v = a + c + 2
                for h in (0, 1, 3, 10, 24):
                    for Q in range(a + 1):
                        P = 2 * a - Q
                        total = v * (d - 1) + h * d
                        ext = P + Q + 2
                        for bx in range(max(0, ext - h), min(ext, v) + 1):
                            by = ext - bx
                            j = v - bx + h - by
                            b = (Q + 1) * d - bx + (v - bx) * (d - 1) + (h - by) * d
                            check((j, b) == (h + c - a, total - (P + 1) * d), (j, b))
                            for t in range(c):
                                g = v - t
                                check(v + h - g - j == t + a - c, j)
                                check(total - g - b == (P + 1) * d - v + t, b)


def add(out, key, x):
    z = out.get(key, 0) + x
    if z:
        out[key] = z
    else:
        out.pop(key, None)


def combine(*terms):
    out = {}
    for k, terms_k in terms:
        for key, x in terms_k.items():
            add(out, key, k * x)
    return out


def shift(e, f):
    return tuple(i + j for i, j in zip(e, f))


def check_forms(d):
    # Three spatial variables and two base differentials.
    F = {(d, 0, 0): 1, (0, d, 0): -3, (0, 0, d): 2, (1, d - 1, 0): 4}
    gradient = [{}, {}, {}, {(1, 0, d - 1): 3}, {(d - 2, 1, 1): -2}]
    unit = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for e, k in F.items():
        for i, u in enumerate(unit):
            if e[i]:
                add(gradient[i], shift(e, tuple(-z for z in u)), k * e[i])

    def times_F(A):
        out = {}
        for (e, m), x in A.items():
            for f, y in F.items():
                add(out, (shift(e, f), m), x * y)
        return out

    def op(A, wedge):
        out = {}
        for (e, m), x in A.items():
            for i in range(5 if wedge else 3):
                bit = 1 << i
                if bool(m & bit) == wedge:
                    continue
                sign = (-1) ** ((m & (bit - 1)).bit_count())
                poly = gradient[i] if wedge else {unit[i]: 1}
                for f, y in poly.items():
                    add(out, (shift(e, f), m ^ bit), x * y * sign)
        return out

    def D(A):
        return op(A, True)

    def iota(A):
        return op(A, False)

    for mask in range(32):
        for q in range(4):
            b = d * q - (mask & 7).bit_count()
            if b < 0:
                continue
            eta = {((b // 2, 0, b - b // 2), mask): 1}
            zeta = D(eta)
            xi = iota(zeta)
            check(not D(zeta) and not iota(iota(eta)) and not iota(xi), (mask, q))
            check(xi == combine((d, times_F(eta)), (-1, D(iota(eta)))), (mask, q))
            check(D(xi) == combine((d, times_F(zeta))), (mask, q))
            if q == 0:
                check(not iota(eta), mask)
            for e, m in xi:
                check(sum(e) + (m & 7).bit_count() == (q + 1) * d, (mask, q, e, m))
                check(m.bit_count() == mask.bit_count(), m)


if __name__ == '__main__':
    check_tables()
    check_gradings()
    for degree in range(3, 10):
        check_forms(degree)
    print('Passed both tables, shifts, strict bounds and homogeneous exterior tests.')
