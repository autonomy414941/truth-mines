"""Consistency checks of a Green function table and of the loop weights computed from it.

    python3 checks.py GREEN.json D

1. Every enclosure of G is consistent with G(x) = [x = 0] + (1/2d) sum_e G(x + e) wherever all
   neighbours of x are in the table.
2. For k = 1, ..., 4, (2d - 1) / max w is the bound of Hara, Slade and Sokal (1993), Table 2,
   rows (2~; k), which they print truncated to six decimals.  Both ends of the enclosure of the
   bound must truncate to the printed digits.
It prints OK, or FAILED and the first failure, and then exits with status 1.
"""
import math
import sys
from fractions import Fraction

from flint import arb

from weights import Taboo, load_green, pairs

HSS_TABLE_2 = {  # rows (2~; 1) to (2~; 4)
    3: ["4.539419", "4.552467", "4.557994", "4.560903"],
    4: ["6.737460", "6.738907", "6.739273", "6.739404"],
    5: ["8.827159", "8.827387", "8.827417", "8.827424"],
    6: ["10.873577", "10.873627", "10.873630", "10.873631"],
}


def truncate(x):
    """An exact arb truncated to six decimals, as a string."""
    m, e = x.man_exp()
    t = math.floor(Fraction(int(m)) * Fraction(2) ** int(e) * 10 ** 6)
    return f"{t // 10 ** 6}.{t % 10 ** 6:06d}"


def fail(reason):
    print(f"FAILED: {reason}")
    sys.exit(1)


def main():
    path, d = sys.argv[1], int(sys.argv[2])
    green = load_green(path)
    tb = Taboo(green, d)
    key = lambda x: tuple(sorted(map(abs, x), reverse=True))
    checked = 0
    for x in green:
        around = [key(tuple(a + b for a, b in zip(x, e))) for e in tb.units]
        if all(y in green for y in around):
            rhs = sum((green[y] for y in around), arb(0)) / (2 * d) + (1 if not any(x) else 0)
            if not (green[x] - rhs).contains(0):
                fail(f"G{x} is not the mean of its neighbours")
            checked += 1
    print(f"harmonic at all {checked} sites with all neighbours in the table")
    for k in range(1, 5):
        ws = [tb.loop_weight(list(p[:-1]), p[-1]) for p in pairs(d, k)]
        lo, hi = max(w.lower() for w in ws), max(w.upper() for w in ws)  # max w lies in [lo, hi]
        b = (2 * d - 1) / lo.union(hi)
        digits = {truncate(b.lower()), truncate(b.upper())}
        print(f"k = {k}: (2d - 1) / max w = {b.str(10)}, HSS Table 2 prints {HSS_TABLE_2[d][k - 1]}")
        if digits != {HSS_TABLE_2[d][k - 1]}:
            fail(f"k = {k} disagrees with HSS Table 2")
    print("OK")


if __name__ == "__main__":
    main()
