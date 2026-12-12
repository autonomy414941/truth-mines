"""Small independent checks on the pricing and symmetry reductions."""

from fractions import Fraction
from itertools import combinations
import unittest

import verify_support_prices as verifier


class SupportPricesTest(unittest.TestCase):
    def test_bad_duals_are_rejected(self):
        for scale, prices in [(0, [1]), (1, [-1]), (1, []), (1, [1.0]), (4, [1])]:
            with self.subTest(scale=scale, prices=prices), self.assertRaises(ValueError):
                verifier.check_prices([[3, 1, 7]], 1, scale, prices)

    def test_omitted_light_and_heavy_surplus(self):
        # 3x + y <= 7, x >= 1, 0 <= y <= 1. The optimum is (2,1).
        self.assertEqual(verifier.check_prices([[3, 1, 7]], 1, 3, [1]), 3)
        # 3x + 2y <= 5, both heavy. Counting only the first unit of x is exact.
        self.assertEqual(verifier.check_prices([[3, 2, 5]], 2, 2, [1]), 2)
        self.assertEqual(verifier.upper_bound((127,)), Fraction(15, 4))
        self.assertEqual(verifier.upper_bound((127, 1927)), Fraction(13, 2))

    def test_extensions_against_all_subsets(self):
        rows = (127, 911, 3251, 5588)

        def signature(labels):
            return sorted(tuple(bool(s & (1 << i)) for s in rows) for i in labels)

        for d in (6, 7, 8):
            full = {tuple(signature(labels)) for labels in combinations(range(13), d)}
            reduced = verifier.extensions(rows, d)
            actual = {tuple(signature(i for i in range(13) if m & (1 << i))) for m in reduced}
            self.assertEqual(full, actual)
            self.assertEqual(len(reduced), len(actual))

    def test_row_and_column_relabeling(self):
        rows = (127, 911, 3251, 5588)
        seen = set()
        self.assertTrue(verifier.new_orbit(rows, seen))
        reflected = tuple(int(f"{s:013b}"[::-1], 2) for s in reversed(rows))
        self.assertFalse(verifier.new_orbit(reflected, seen))
        self.assertTrue(verifier.new_orbit((127, 911, 3505, 3794), seen))

    def test_all_eligible_lights(self):
        heavy = (127, 911, 3505, 3794, 5988)
        sets = [{i for i in range(13) if (s >> i) & 1} for s in heavy]
        eligible = set()
        for d in range(6, 14):
            for labels in combinations(range(13), d):
                t = set(labels)
                if (t not in sets and all(len(t & s) >= 3 for s in sets)
                        and all(t & s & u for s, u in combinations(sets, 2))):
                    eligible.add(sum(1 << i for i in t))
        self.assertEqual(eligible, set(verifier.compatible(heavy, verifier.SUPPORTS)))
        self.assertGreater(verifier.upper_bound(heavy), 15)
        self.assertEqual(verifier.check_with_lights(heavy), 2933)

    def test_affine_witnesses(self):
        for k, extra in [(37, set()), (38, {0, 1}), (39, {0, 1, 2, 4})]:
            v = 2*k - 3
            self.assertGreater(12*v, 23*k)
            self.assertLessEqual(13*v, 25*k)
            fibres = [x for x in range(8) for _ in range(9 + (x in extra))][:v]
            self.assertEqual(len(fibres), v)
            blocks = set()
            for f in range(1, 8):
                for b in (0, 1):
                    plane = {i for i, x in enumerate(fibres) if (f & x).bit_count() % 2 == b}
                    self.assertLessEqual(len(plane), k)
                    plane.update(sorted(set(range(v)) - plane)[:k-len(plane)])
                    blocks.add(frozenset(plane))
            self.assertEqual(len(blocks), 14)
            self.assertTrue(all(len(block) == k for block in blocks))
            supports = [sum(1 << j for j, block in enumerate(blocks) if i in block)
                        for i in range(v)]
            self.assertTrue(all(x & y & z for x, y, z in combinations(supports, 3)))


if __name__ == "__main__":
    unittest.main()
