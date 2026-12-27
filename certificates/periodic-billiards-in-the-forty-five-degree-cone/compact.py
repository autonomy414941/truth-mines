"""Replay the finite part of the angular cover using scaled integers."""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import factorial

UNIT = 1 << 100


def ceildiv(x, y):
    return -((-x) // y)


def exact_product(x, y):
    value, residue = divmod(x * y, UNIT)
    if residue:
        raise ArithmeticError("dyadic grid exhausted")
    return value


def product_interval(x, y):
    ends = tuple(a * b for a, b in product(x, y))
    return min(ends) // UNIT, ceildiv(max(ends), UNIT)


@lru_cache(maxsize=8192)
def sincos(t):
    """Closed intervals for sine and cosine of t / UNIT in units of 1/UNIT."""
    halves = 0
    while abs(t) > UNIT:
        if t % 2:
            raise ArithmeticError("inexact argument reduction")
        t //= 2
        halves += 1
    square = product_interval((t, t), (t, t))

    def series(first, degree):
        term = result = (first, first)
        for k in range(degree + 2, 23, 2):
            lo, hi = product_interval(term, square)
            den = k * (k - 1)
            term = -ceildiv(hi, den), -(lo // den)
            result = result[0] + term[0], result[1] + term[1]
        err = ceildiv(UNIT, factorial(k + 1))
        return result[0] - err, result[1] + err

    sine, cosine = series(t, 1), series(UNIT, 0)
    for _ in range(halves):
        sc = product_interval(sine, cosine)
        cc = product_interval(cosine, cosine)
        sine, cosine = (2 * sc[0], 2 * sc[1]), (2 * cc[0] - UNIT, 2 * cc[1] - UNIT)
    return sine, cosine


def angular_jets(box, directions):
    (al, ah), (ul, uh), (dl, dh) = box
    a, u, d = ((lo + hi) // 2 for lo, hi in box)
    if any((hi - lo) % 2 for lo, hi in box):
        raise ArithmeticError("inexact box midpoint")
    ra = (ah - al) // 2
    ru = exact_product(ah, (uh - ul) // 2)
    rd = exact_product(ah, (dh - dl) // 2)
    jets = {}
    for key in directions:
        k, m, n, q = key
        M = m * UNIT + n * u + q * d
        sn, cs = sincos(exact_product(M, a))
        if k == 2:
            sn, cs = cs, (-sn[1], -sn[0])
        elif k != 0:
            raise ValueError("unexpected phase")
        sine, cosine = sn[0], cs[0]
        err = max(sn[1] - sine, cs[1] - cosine)
        B = (exact_product(M, ra), n * ru, q * rd)
        h = sum(map(abs, B))
        linear = [cosine * b // UNIT for b in B]
        diag = [-sine * b * b // (2 * UNIT**2) for b in B]
        mixed = [-sine * B[i] * B[j] // UNIT**2 for i, j in ((0, 1), (0, 2), (1, 2))]
        trig_error = ceildiv(err * (2 * UNIT**2 + 2 * h * UNIT + h * h), 2 * UNIT**2)
        remainder = 10 + trig_error + ceildiv(h**3, 6 * UNIT**2)
        jets[key] = (sine, *linear, *diag, *mixed, remainder)
    return jets


def endpoint(point, jets):
    result = [0] * 11
    for key, coef in point:
        jet = jets[key]
        for j in range(10):
            result[j] += coef * jet[j]
        result[10] += abs(coef) * jet[10]
    return result


def forward(box, data):
    high, low, directions = data
    jets = angular_jets(box, directions)
    lower = [endpoint(p, jets) for p in low]
    for point in high:
        H = endpoint(point, jets)
        for L in lower:
            margin = H[0] - L[0] - H[10] - L[10]
            margin -= sum(abs(H[i] - L[i]) for i in (1, 2, 3, 7, 8, 9))
            margin += sum(min(0, H[i] - L[i]) for i in (4, 5, 6))
            if margin <= 0:
                return False
    return True


def empty_physical(box):
    (al, ah), (ul, uh), _ = box
    if al < UNIT // 4 or ah > 5 * UNIT // 8:
        return False
    return all(
        al * (N * UNIT + ul) * 113 > 355 * UNIT**2
        or ah * (N * UNIT + uh) * 106 < 333 * UNIT**2
        for N in range(4, 15, 2)
    )


def low_obtuse_angle(box):
    """Certify largest angle gamma in (90 deg, 100 deg), covered by Schwartz's 100 Degree Theorem."""
    (al, _), _, (dl, _) = box
    return 36 * 113 * al * (UNIT + dl) >= 7 * 355 * UNIT**2


def replay(words, trees):
    names = sorted(words)
    catalog = []
    for name in names:
        hi, lo = words[name]
        directions = {key for point in hi + lo for key, v in point}
        catalog.append((hi, lo, directions))
    tally = Counter()
    for j in range(13, 0, -1):
        route = iter(trees[str(j)])

        def visit(box):
            tag = next(route)
            if tag in "xyz":
                axis = "xyz".index(tag)
                lo, hi = box[axis]
                if (hi - lo) % 2:
                    raise ArithmeticError("nonrepresentable split")
                mid = (lo + hi) // 2
                for interval in ((lo, mid), (mid, hi)):
                    visit(box[:axis] + (interval,) + box[axis + 1 :])
                return
            if tag == "X":
                valid = empty_physical(box)
            elif tag == "S":
                valid = low_obtuse_angle(box)
            elif tag in "ABCDEFGH":
                valid = forward(box, catalog[ord(tag) - ord("A")])
            else:
                raise ValueError("unknown cell label")
            if not valid:
                raise ArithmeticError(f"invalid {tag} leaf at scale {j}: {box}")
            tally[tag] += 1

        low = UNIT >> j
        high = 2 * low if j > 1 else 5 * UNIT // 8
        visit(((low, high), (0, 2 * UNIT), (-UNIT // 64, UNIT // 64)))
        if next(route, None) is not None:
            raise ValueError("unconsumed subdivision")
    return tally
