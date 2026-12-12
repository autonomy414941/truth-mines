"""Cross-check the certificate by joining two independently coloured halves."""

from collections import defaultdict
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, product
import unittest

import verify_columns as check


def half_assignments(counts):
    # Assign symbols directly to ten labelled rows. Index them by the
    # numbers of each symbol on the 1-side of each of the other bits.
    rows = [p for p, n in enumerate(counts) for _ in range(n)]
    by_signature = defaultdict(set)
    for word in product(range(3), repeat=10):
        if sorted(word.count(i) for i in range(3)) != [3, 3, 4]:
            continue
        blocks = [[0] * 8 for _ in range(3)]
        for p, symbol in zip(rows, word):
            blocks[symbol][p] += 1
        signature = tuple(sum(b[p] for p in range(8) if p & bit)
                          for bit in (1, 2, 4) for b in blocks)
        by_signature[signature].add(tuple(map(tuple, blocks)))
    return by_signature


def join_halves(counts):
    left = half_assignments(counts[:8])
    right = half_assignments(counts[8:])
    results = set()
    for majorities in product(range(3), repeat=3):
        goal = tuple(3 + int(a == b) for a in majorities for b in range(3))
        for sig, options in left.items():
            complement = tuple(a - b for a, b in zip(goal, sig))
            for x, y in product(options, right.get(complement, ())):
                blocks = [a + b for a, b in zip(x, y)]
                if all(3 <= sum(b) - goal[k] <= 4 for k, b in enumerate(blocks * 3)):
                    results.add(tuple(sorted(blocks)))
    return results


class ColumnTests(unittest.TestCase):
    def test_binary_margins(self):
        tables = check.binary_tables()
        self.assertEqual(len(tables), 96)
        for counts in tables:
            for i, j in combinations(range(4), 2):
                cells = [0] * 4
                for p, n in enumerate(counts):
                    cells[2 * ((p >> i) & 1) + ((p >> j) & 1)] += n
                self.assertEqual(cells, [5] * 4)

    def test_all_columns(self):
        for counts in (check.MIXED, check.EVEN, check.TRIPLE):
            expected = join_halves(counts)
            self.assertCountEqual((tuple(sorted(c)) for c in check.columns(counts)), expected)

    def test_damaged_certificate(self):
        original = check.SINGLE[15, 15]
        try:
            check.SINGLE[15, 15] = 100
            with redirect_stdout(StringIO()), self.assertRaisesRegex(
                ValueError, "no integer contradiction"
            ):
                check.verify()
        finally:
            check.SINGLE[15, 15] = original


if __name__ == "__main__":
    unittest.main()
