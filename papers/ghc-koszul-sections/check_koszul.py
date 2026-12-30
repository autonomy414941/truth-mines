"""Arithmetic and exact rational chain checks for Koszul sections."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb


def check(statement, data):
    if not statement:
        raise ArithmeticError(data)


def lower(D, e, i):
    if i == 0:
        return 1
    return comb(i + (D - i) // max(e - 1, i), i)


def inversion():
    count = 0
    for e in range(2, 15):
        for D in range(1, 121):
            for i in range(1, D + 1):
                u = max(e, i + 1)
                t = 0
                while D + t > t * u + i - 1:
                    t += 1
                check(comb(t + i - 1, i) == lower(D, e, i), (e, D, i))
                count += 1
        for b in range(1, 60):
            D = b * (e - 1)
            for i in range(e):
                check(lower(D, e, i) == comb(b + i - 1, i), (e, b, i))
    for d in range(3, 16):
        for m in range(2, 170):
            for q in range((m + 1) // d + 1, m // 2 + 1):
                D = (q + 1) * d - m - 2
                check(lower(D, d - 1, d) ==
                      comb(q - (m + 1) // d + d - 1, d), (d, m, q))
    print(count, "inversions and all low-degree and period checks passed")


def weights():
    # For each remaining plane equation record the two exponent vectors,
    # predicted excess, and the Milnor number.
    table = [((j + 1, 0), (0, 2), Q(1, j + 1), j)
             for j in range(1, 128)]
    table += [((j - 1, 0), (1, 2), Q(1, 2 * (j - 1)), j)
              for j in range(4, 128)]
    table += [((3, 0), (0, 4), Q(1, 12), 6),
              ((3, 0), (1, 3), Q(1, 18), 7),
              ((3, 0), (0, 5), Q(1, 30), 8)]
    for (a, b), (c, d), excess, mu in table:
        x, y = Q(d - b, a * d - b * c), Q(a - c, a * d - b * c)
        check((1 / x - 1) * (1 / y - 1) == mu, (x, y, mu))
        for half in [1, 2, 6, 100]:
            n = 2 * half + 1
            alpha = x + y + Q(n - 2, 2)
            top = (1 - 2 * x) + (1 - 2 * y)
            check(alpha == half + excess and top == n - 2 * alpha
                  and top < half + 1 - alpha, (x, y, half))
    print(len(table), "ADE weight pairs passed")


def housing(d, c, s):
    D, r = (c - s + 1) * (d - 2), 2 * c + 1 - s
    if D < d:
        return None
    vals = [lower(D, d - 1, i) for i in range(d + 1)]
    vec = vals[:]
    for _ in range(s):
        for i in range(1, d + 1):
            vec[i] += vec[i - 1]
    H = sum(v * comb(s + d - i - 1, d - i)
            for i, v in enumerate(vals)) if s else vals[-1]
    check(H == vec[-1], (d, c, s))
    N = c * d + d - 1
    G = (r + 1) * (N - r)
    if H > G and comb(s + d, d) > (s + 1) * (N - r):
        return (d, c, N, s, r, H, G)
    return None


def numbers():
    table = [(3, 20, 62, 12, 29, 1196, 990),
             (3, 50, 152, 18, 83, 9517, 5796),
             (3, 100, 302, 26, 175, 50804, 22352),
             (4, 6, 27, 5, 8, 191, 171),
             (4, 20, 83, 8, 33, 6252, 1700),
             (5, 5, 29, 4, 7, 231, 176),
             (5, 20, 104, 7, 34, 33699, 2450)]
    for row in table:
        d, c = row[:2]
        best = next(v for s in range(c) if (v := housing(d, c, s)))
        check(row == best, (row, best))
    # Recover the Hilbert lower bound by successive sums from a set
    # of linearly independent points. Test the ratio and its growth.
    for codim in range(15):
        row = [1] + [1 + codim] * 15
        for t in range(80):
            h = t + codim
            for d in range(1, len(row)):
                A = comb(t + d, d)
                check(A + codim * comb(t + d - 1, d - 1) == row[d]
                      and (t + 1) * row[d] >= (h + 1) * A
                      and (t + 1) * comb(t + 1 + d, d) >= (t + 2) * A
                      and d * A == (t + d) * comb(t + d - 1, d - 1),
                      (t, h, d))
                row[d] += row[d - 1]
    print(len(table), "threshold rows, summation and singular-locus checks passed")


@lru_cache(None)
def monoms(r, k):
    if r == 0:
        return ((),) if k == 0 else ()
    return tuple((a,) + b for a in range(k + 1)
                 for b in monoms(r - 1, k - a))


def expand(poly, lin):
    """Multiply by a linear form with coefficients lin."""
    ans = {}
    for v, k in poly.items():
        for j, w in enumerate(lin):
            if w:
                u = v[:j] + (v[j] + 1,) + v[j + 1:]
                ans[u] = ans.get(u, 0) + k * w
    return ans


def equations(n, e, point, r):
    # Independent cuts x_k = sum_{j<k} x_j in descending k.
    xs = [tuple(int(i == j) for j in range(r)) for i in range(r)]
    while len(xs) < n:
        xs.append(tuple(map(sum, zip(*xs))))
    out = []
    for j in range(n):
        f = {(0,) * r: 1}
        for k in range(e):
            x = xs[0] if point and j == n - 1 and k == 0 else xs[j]
            f = expand(f, x)
        out.append(f)
    return out


def diff(fs, v):
    mask, mon = v
    col = {}
    for p, j in enumerate(mask):
        target = mask[:p] + mask[p + 1:]
        for m, val in fs[j].items():
            row = (target, tuple(x + y for x, y in zip(m, mon)))
            col[row] = (-1) ** p * val
    return col


def rank(fs, basis):
    pivots = {}
    for w in basis:
        col = diff(fs, w)
        check2 = {}
        for v, a in col.items():
            for u, b in diff(fs, v).items():
                check2[u] = check2.get(u, 0) + a * b
        check(not any(check2.values()), ("square", w))
        while col:
            lead = min(col)
            val = col[lead]
            if lead not in pivots:
                pivots[lead] = {i: Q(c, val) for i, c in col.items()}
                break
            for i, c in pivots[lead].items():
                col[i] = col.get(i, 0) - val * c
                if not col[i]:
                    del col[i]
    return len(pivots)


def homdim(fs, r, e, p, k):
    def basis(j):
        return [(mask, v) for mask in combinations(range(len(fs)), j)
                for v in monoms(r, k - e * j)]
    space = basis(p)
    h = len(space) - rank(fs, space) - rank(fs, basis(p + 1))
    check(h >= 0, (r, e, p, k, h))
    return h


def chains():
    cases = 0
    for n, e in [(2, 2), (3, 2), (4, 2), (2, 3), (3, 3), (3, 4)]:
        for point in [False, True]:
            # L=(x_1^e,...,x_{n-1}^e,f) with f=x_n^e (empty base)
            # or x_1*x_n^(e-1) (a single projective base point).
            # In the second case the saturated ideal is
            # (x_1,x_2^e,...,x_{n-1}^e).
            D = n * (e - 1) - int(point)
            fs = equations(n, e, point, n)
            for k in range(D + 3):
                h = homdim(fs, n, e, 0, k)
                sat = sum(v[0] == 0 and max(v[1:-1], default=0) < e
                          for v in monoms(n, k)) if point else 0
                check((h > sat) == (k <= D and (not point or k > 0)),
                      ("saturation", n, e, point, k))
            prev = D
            for t in range(1, n + 1):
                r = n - t
                fs = equations(n, e, point, r)
                i = next(k for k in range(1, D + 2)
                         if not homdim(fs, r, e, 0, k))
                u = max(e, i + 1)
                check(D <= i - 1 + t * (u - 1), ("cost", D, t, u, i))
                # After a cut the first r entries are a regular
                # sequence of pure powers. Their quotient has top
                # r*(e-1), so homology in degree t is zero above
                # r*(e-1)+t*e by reducing to the last t entries.
                top = max(k for k in range(t * e, r * (e - 1) + t * e + 2)
                          if homdim(fs, r, e, t, k))
                check(prev < top <= t * u + i - 1, (prev, top, i, t))
                prev = top
                cases += 1
    print(cases, "successive cuts passed exact rational Koszul tests")


if __name__ == "__main__":
    inversion()
    weights()
    numbers()
    chains()
