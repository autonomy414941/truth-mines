"""Exact splitting tests, allowing arbitrary rational auxiliary letters."""

from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, lcm


WORDS = """
4211100001201
4210011020110
4202100002101
4201200101011
4201111000120
3311100010201
3311001100210
3310200011101
3310111000120
3310102000210
3310020020110
3310011020200
3302100002110
3302001101110
3301200011110
3301101020200
3221010020020
3221002001020
3220120000120
3220102002001
3220021010020
3220020021010
3211200110020
3210220010020
3210200002012
3210200001202
3202200102010
3202010010202
3201220100020
2222100200020
2222100020200
""".split()

P = 13
MOD = 10007


def check(b, *where):
    if not b:
        raise ArithmeticError(*where)


@lru_cache(None)
def units(n):
    return [i for i in range(1, n) if gcd(i, n) == 1]


def moduli():
    # Given phi(q) <= 13 * 2^omega(q), every individual prime-power
    # factor in phi(q)/2^omega(q) is at most 26.
    primes = [i for i in range(2, 54) if i != P and
              all(i % j for j in range(2, isqrt(i) + 1))]
    current = [(1, 1, 1)]
    for r in primes:
        nxt = current.copy()
        for q, phi, bound in current:
            y = 1
            while (r - 1) * y <= 52:
                if phi * (r - 1) * y <= P * 2 * bound:
                    nxt.append((q * r * y, phi * (r - 1) * y, 2 * bound))
                y *= r
        current = nxt
    return sorted(q for q, _, _ in current if q > 1)


def points(d, possible):
    # D just after each j/13 in each unit order.
    cuts = {}
    for u in units(P):
        h = []
        for j in range(P):
            t = sum(a * ((i * u - j - 1) % P) for i, a in enumerate(d))
            check(t % P == 0)
            h.append(t // P)
        cuts[u] = h
    check(max(abs(x) for t in cuts.values() for x in t) == 2)
    pts = {Fraction(i, P) for i in range(P)}
    for q in possible:
        gaps = {P * i // q for i in units(q)}
        if len(gaps) == P:
            continue
        for a in range(P):
            if all(abs(h[(a * u + j) % P]) < 2
                   for u, h in cuts.items() for j in gaps):
                pts.update((Fraction(a, P) + Fraction(i, q)) % 1 for i in units(q))
    return sorted(pts), cuts


def interval(h, k):
    # Total after this letter is h+2, widths k and 4-k.
    return max(0, h + k - 2), min(k, h + 2)


def constraints(w, n, cuts, k):
    yield (1,) * len(w), (0,)
    used = set()
    # Start at a saturated cut so that the offset is determined.
    for target in [2, 1, 0]:
        for u in units(n):
            if u % P > 6:
                continue
            h = cuts[u % P]
            anchor = next((j for j in range(P) if abs(h[j]) == 2), None)
            if anchor is None:
                continue
            base = k if h[anchor] == 2 else 0
            start = anchor * n // P
            angles = [(i * u) % n for i in w]
            for a in angles:
                t = h[a * P // n]
                if abs(t) != target or a == start:
                    continue
                lo, hi = interval(t, k)
                row = tuple(int((i - start - 1) % n < (a - start) % n)
                            for i in angles)
                values = tuple(range(lo - base, hi - base + 1))
                if (row, values) not in used:
                    used.add((row, values))
                    yield row, values


def candidates(w, n, cuts, k):
    # Maintain equations r.E = t.Y for the independent row values Y.
    size = len(w)
    pivots = {}
    assignments = [()]
    for a, choices in constraints(w, n, cuts, k):
        row, form = list(a), [0] * size
        for j, (r, t) in pivots.items():
            if row[j]:
                form = [(x + row[j] * y) % MOD for x, y in zip(form, t)]
                row = [(x - row[j] * y) % MOD for x, y in zip(row, r)]
        if not any(row):
            allowed = {x % MOD for x in choices}
            terms = [(i, x) for i, x in enumerate(form) if x]
            assignments = [v for v in assignments
                           if sum(v[i] * x for i, x in terms) % MOD in allowed]
            if not assignments:
                return
            continue
        j = next(j for j, x in enumerate(row) if x)
        inv = pow(row[j], -1, MOD)
        form[len(pivots)] = -1
        pivots[j] = ([x * inv % MOD for x in row],
                     [-x * inv % MOD for x in form])
        assignments = [v + (z,) for v in assignments for z in choices]
        if len(pivots) == size:
            break
    check(len(pivots) == size, "incomplete system")
    # Back substitution, stopping as soon as an entry is too large.
    sparse = [(j, [(i, x) for i, x in enumerate(r) if x and i != j],
               [(i, x) for i, x in enumerate(t) if x])
              for j, (r, t) in reversed(pivots.items())]
    for v in assignments:
        e = [0] * size
        for j, r, t in sparse:
            z = sum(v[i] * x for i, x in t) - sum(e[i] * x for i, x in r)
            e[j] = (z + MOD // 2) % MOD - MOD // 2
            if abs(e[j]) > k:
                break
        else:
            if not sum(e):
                yield tuple(e)


def validate(e, w, n, cuts, k):
    # Recover all interval restrictions independently over the integers.
    centered = True
    for u in units(n):
        angles = [(i * u) % n for i in w]
        h = cuts[u % P]
        value = sum(i * x for i, x in zip(angles, e))
        lo, hi = None, None
        for j in sorted(range(len(e)), key=angles.__getitem__):
            value += n * e[j]
            a, b = interval(h[angles[j] * P // n], k)
            a, b = n * a - value, n * b - value
            lo = a if lo is None else max(lo, a)
            hi = b if hi is None else min(hi, b)
            if lo > hi:
                return None
            if not 2 * lo <= k * n <= 2 * hi:
                centered = False
    return centered


def counts(d, possible):
    pts, cuts = points(d, possible)
    n = lcm(*(x.denominator for x in pts))
    w = [int(x * n) for x in pts]
    out = []
    for k in (1, 2):
        good = {}
        for e in candidates(w, n, cuts, k):
            test = validate(e, w, n, cuts, k)
            if test is not None:
                good[e] = test
        out.extend((len(good), sum(good.values())))
    return len(w), n, *out


def short_check():
    from itertools import product

    d = [int(c) - 1 for c in "3201220100020"]
    pts, cuts = points(d, moduli())
    n = 156
    check(all(n % a.denominator == 0 for a in pts))
    w = [int(x * n) for x in pts]
    check(w == [0, 3, 12, 24, 30, 36, 38, 48, 52, 60, 72,
                81, 84, 96, 102, 104, 108, 120, 132, 142, 144])
    basis = [(1, 60, 120), (1, 60, 144), (17, 60, 84), (17, 60, 132),
             (17, 60, 144), (19, 72, 120), (19, 72, 144), (29, 36, 132),
             (41, 24, 84), (43, 60, 84), (43, 60, 132), (53, 60, 120)]
    basis.extend((1, 60, t) for t in [12, 48, 52, 72, 81, 84, 108])
    basis.append((5, 132, 0))

    def arc(triple):
        u, a, b = triple
        check(gcd(u, n) == 1)
        return [int((u * i - a - 1) % n < (b - a) % n) for i in w]

    def options(triple, k):
        u, a, b = triple
        s = cuts[u % P][a // 12]
        check(abs(s) == 2)
        base = k if s == 2 else 0
        h = cuts[u % P][b // 12]
        return range(max(0, h + k - 2) - base, min(k, h + 2) + 1 - base)

    size = len(w)
    rows = [[1] * size] + [arc(t) for t in basis]
    a = [list(map(Fraction, row + [int(i == j) for j in range(size)]))
         for i, row in enumerate(rows)]
    det = 1
    for i in range(size):
        j = next(j for j in range(i, size) if a[j][i])
        if j != i:
            a[i], a[j] = a[j], a[i]
            det *= -1
        det *= a[i][i]
        a[i] = [x / a[i][i] for x in a[i]]
        for j in range(size):
            if j != i:
                a[j] = [x - a[j][i] * y for x, y in zip(a[j], a[i])]
    check(det == 1)
    inv = [r[size:] for r in a]
    check(all(x.denominator == 1 for r in inv for x in r))
    inv = [list(map(int, r)) for r in inv]

    def dot(x, y):
        return sum(i * j for i, j in zip(x, y))

    for k, extra, expected in [
        (1, [(17, 60, 24), (41, 24, 138)], [256, 10, 0]),
        (2, [(17, 60, 22), (19, 72, 48), (5, 132, 84), (5, 132, 150)],
         [256, 24, 6, 2, 0]),
    ]:
        rhs = product([0], *(options(t, k) for t in basis))
        values = [[dot(row, v) for row in inv] for v in rhs]
        numbers = [len(values)]
        for t in extra:
            row = arc(t)
            values = [e for e in values if dot(row, e) in options(t, k)]
            numbers.append(len(values))
        check(numbers == expected, k, numbers)
        print("short check", k, numbers)


def run():
    check(all(MOD % j for j in range(2, isqrt(MOD) + 1)))
    possible = moduli()
    print("numbers of candidate moduli and maximum", len(possible), max(possible))
    print("word, points, denominator, width 1, centered 1, width 2, centered 2")
    for word in WORDS:
        d = [int(c) - 1 for c in word]
        check(len(d) == P and sum(d) == 0)
        print(word, *counts(d, possible))


if __name__ == "__main__":
    short_check()
    run()
