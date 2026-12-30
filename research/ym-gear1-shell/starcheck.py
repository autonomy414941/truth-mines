"""Replay the four-shell bound without a floating point solver."""

import json
import lzma
from pathlib import Path
from fractions import Fraction
from starproof import require, check
from boxstar import Program, boxes


def run():
    require([len(P) for P, N in boxes(4)] == [1, 25, 169, 625, 1681], "support")

    # pi < 355/113, proved by Machin and alternating series.
    def partial(d, m):
        return sum(Fraction((-1) ** i, (2 * i + 1) * d ** (2 * i + 1)) for i in range(m))

    require(16 * partial(5, 7) - 4 * partial(239, 2) < Fraction(355, 113), "pi")
    bound = 12 * Fraction(355, 113) ** 2 / 11
    last = 120
    for lo, hi in [(120, 125), (125, 140), (140, 200)]:
        require(last == lo and hi > lo, "continuity")
        last = hi
        data = json.loads(lzma.decompress(Path(__file__).with_name(f"star{lo}.xz").read_bytes()))
        pr = Program().setup(lo, hi, 4).package()
        ans = check(pr, data)
        print(lo, hi, ans, ans.numerator * 10**10 // ans.denominator, flush=True)
        require(ans >= Fraction(1076875, 100000) > bound, "threshold")
    require(last == 200, "endpoint")
    print("PASS, all three intervals")


if __name__ == "__main__":
    run()
