#!/usr/bin/env python3
"""Behavior tests for experiments/perm-root-parity/verify_valuations.py."""
from __future__ import annotations

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_valuations as vv


class VerifyValuationsTest(unittest.TestCase):
    def test_recurrence_matches_direct_permutation_enumeration(self) -> None:
        for k in (1, 2, 3, 4, 6, 12, 15, 20):
            table = vv.signed_root_count_table(k, 7)
            for c in range(0, 8):
                self.assertEqual(
                    table[c],
                    vv.signed_root_count_direct(k, c),
                    msg=f"Mismatch at k={k}, c={c}",
                )

    def test_exact_padic_valuation_grid(self) -> None:
        summary = vv.verify_valuation_grid(
            ks=[1, 2, 3, 4, 6, 8, 9, 12, 18, 24, 30, 36, 56, 72, 90, 110, 168],
            primes=[2, 3, 5, 7, 11, 13],
            max_c=45,
        )
        self.assertGreater(summary["checked_below_q"], 0)
        self.assertGreater(summary["checked_01"], 1000)
        self.assertGreater(summary["checked_general"], 1000)

    def test_two_three_smooth_table_and_non_sufficiency_witnesses(self) -> None:
        expected_c9 = {
            2: 28,
            4: 6832,
            8: -38528,
            6: -1764,
            12: 5040,
            24: -40320,
            18: 38556,
            36: 45360,
            72: 0,
        }
        for k, expected in expected_c9.items():
            self.assertEqual(vv.signed_root_count_table(k, 9)[9], expected)
        self.assertEqual(vv.signed_root_count_table(56, 8)[8], 2688)
        self.assertEqual(vv.signed_root_count_table(110, 11)[11], 613800)
        self.assertEqual(vv.sufficiency_zeros_up_to(80), [2, 3, 4, 5, 6, 7, 9, 10])

    def test_unrepresentability_matches_all_zeros_up_to_20(self) -> None:
        checked, accidental = vv.check_unrepresentability_up_to(20)
        self.assertGreater(checked, 100)
        self.assertEqual(accidental, [])


if __name__ == "__main__":
    unittest.main()
