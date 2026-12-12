#!/usr/bin/env python3
"""Unit and adversarial negative-control tests for verify_affine_cap_set_bounds.py."""
from __future__ import annotations

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_affine_cap_set_bounds as verifier  # noqa: E402


class TestAffineCapSetBounds(unittest.TestCase):
    def test_positive_end_to_end_records(self) -> None:
        records = verifier.run_all_verifications()
        self.assertEqual(records[13], 27200)
        self.assertEqual(records[14], 59904)
        self.assertEqual(records[15], 129088)
        self.assertEqual(records[16], 294400)
        self.assertEqual(records[17], 664832)
        self.assertEqual(records[18], 1490944)
        self.assertEqual(records[19], 3137024)
        self.assertEqual(records[20], 6905856)
        self.assertEqual(records[21], 15051776)
        self.assertEqual(records[22], 34068736)

    def test_negative_control_collinear_injection_rejected(self) -> None:
        ing = verifier.build_hill_ingredients()
        h_cap = list(ing["H"])
        corrupted = h_cap + [(0, 0, 0, 0, 0, 0)]
        self.assertFalse(verifier.is_cap_set(corrupted, 6))

    def test_negative_control_corrupted_pairwise_triple_rejected(self) -> None:
        ing = verifier.build_hill_ingredients()
        p_set = list(ing["P"])
        q_pos = list(ing["Q_pos"])
        q_neg = list(ing["Q_neg"])
        bad_p = p_set + [q_neg[0]]
        bad_qneg = q_neg[1:]
        self.assertFalse(verifier.is_pairwise_cap_triple(bad_p, q_pos, bad_qneg, 6))

    def test_negative_control_axis_central_section_fails_karapetyan_ag15(self) -> None:
        ing = verifier.build_hill_ingredients()
        b0, b1, b2 = verifier.build_ovoid_partition_pg3()
        c1216 = (
            [a + b for a in ing["H"] for b in b1]
            + [a + b for a in ing["H_comp"] for b in b2]
            + [a + b for a in ing["E6"] for b in b0]
        )
        c2432 = sorted({v for v in c1216} | {tuple((-x) % 3 for x in v) for v in c1216})
        axis_central_sec = sum(1 for v in c2432 if v[0] == 0)
        self.assertEqual(axis_central_sec, 960)
        self.assertEqual(32 * 2432 + 48 * axis_central_sec, 123904)
        self.assertLess(32 * 2432 + 48 * axis_central_sec, 124928)

    def test_negative_control_shifted_non_zero_centroid_rejected(self) -> None:
        ing = verifier.build_hill_ingredients()
        shifted = [((x[0] + 1) % 3,) + x[1:] for x in ing["H"]]
        with self.assertRaises(ValueError):
            verifier.check_affine_centroid_obstruction(shifted, 6)


if __name__ == "__main__":
    unittest.main()
