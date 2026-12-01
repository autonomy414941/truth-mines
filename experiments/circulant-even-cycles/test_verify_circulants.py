"""Unit tests for verify_circulants.py."""
from __future__ import annotations

import sys
import unittest
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_circulants as vc


class TestVerifyCirculants(unittest.TestCase):
    def test_small_odd_circulants_exhaustive(self) -> None:
        total, inv_cnt, max_supp = vc.verify_all_odd_circulants(55)
        self.assertGreater(total, 2000)
        self.assertGreater(inv_cnt, 1000)
        self.assertLessEqual(max_supp, 8)

    def test_all_branches_of_invertible_and_torus(self) -> None:
        # Cover every invertible and twisted-torus branch:
        #   invertible: rect_coloring k=1 (7,1,2), rect_coloring k=2 with s=2 (9,1,2),
        #               rect_coloring k=2 with 2t>n (17,1,4), rect_coloring k=2 swapped (13,1,4),
        #               rect_coloring k=2 with s odd and 2t<n (11,1,3),
        #               two_quads_coloring with 3u<n (43,1,5) and 3u>n (13,1,5).
        #   twisted torus: unit-predecessor twist (9,1,3), width-five twist (15,2,3),
        #                  coprime shift (21,2,3), coprime half-shift (27,3,4),
        #                  coprime unit-shift (33,3,4), untwisted grid (15,3,5),
        #                  composite twist (45,3,5) and (45,5,9).
        samples = [
            (7, 1, 2),
            (9, 1, 2),
            (17, 1, 4),
            (13, 1, 4),
            (11, 1, 3),
            (43, 1, 5),
            (13, 1, 5),
            (9, 1, 3),
            (15, 2, 3),
            (21, 2, 3),
            (27, 3, 4),
            (33, 3, 4),
            (15, 3, 5),
            (45, 3, 5),
            (45, 5, 9),
        ]
        for n, a, b in samples:
            self.assertEqual(gcd(n, gcd(a, b)), 1)
            f_a, f_b = vc.solve_circulant_four(n, a, b)
            ok, supp3, msg = vc.verify_circulant_four_coloring(n, a, b, f_a, f_b)
            self.assertTrue(ok, msg)
            if gcd(a, n) == 1 and gcd(b, n) == 1:
                self.assertLessEqual(supp3, 8)

    def test_k5_has_no_even_cycle_decomposition(self) -> None:
        no_ecd, num_cycles = vc.verify_k5_has_no_ecd()
        self.assertTrue(no_ecd)
        self.assertEqual(num_cycles, 15)

    def test_rotation_merging_samples(self) -> None:
        count = vc.verify_rotation_merging_samples()
        self.assertGreaterEqual(count, 5)


if __name__ == "__main__":
    unittest.main()
