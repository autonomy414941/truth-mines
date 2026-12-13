#!/usr/bin/env python3
"""Unit tests for `verify_cyclic_abelian_powers.py`."""
from __future__ import annotations

import unittest

import verify_cyclic_abelian_powers as v


class TestCyclicAbelianPowersVerifier(unittest.TestCase):
    def test_abelian_power_detection_positive_and_negative(self) -> None:
        # Constant word `000000` has a cyclic abelian 6-power of period 1 (`1 < 6`).
        self.assertFalse(v.avoids_abelian_powers_cyclically(6, [0, 0, 0, 0, 0, 0]))
        # `0101` has period-1 blocks `0, 1, 0, 1` (not abelian-equivalent) and period-2 blocks
        # `01, 01, 01, 01` (`2 < 4`), so it fails abelian 4-power avoidance cyclically.
        self.assertFalse(v.avoids_abelian_powers_cyclically(4, [0, 1, 0, 1], full_periods=True))
        # `001` avoids abelian 4-powers cyclically: period 1 has `0, 0, 1`; period 2 reflects to 1.
        self.assertTrue(v.avoids_abelian_powers_cyclically(4, [0, 0, 1], full_periods=True))

    def test_period_reflection_agreement(self) -> None:
        base = v.tau_iter(5, (0,))
        for n in range(1, 25):
            cand = v.build_g(base, n, v.SMALL_SHIFTS_1_TO_279[n - 1])
            self.assertEqual(
                v.avoids_abelian_powers_cyclically(6, cand, full_periods=False),
                v.avoids_abelian_powers_cyclically(6, cand, full_periods=True),
            )

    def test_even_length_odd_zero_count_invariant(self) -> None:
        base = v.tau_iter(6, (0,))
        for n in range(280, 310, 2):
            for s in range(6):
                cand = v.build_g(base, n, s)
                self.assertEqual(len(cand), n)
                zeros = sum(1 for bit in cand if bit == 0)
                self.assertEqual(zeros % 2, 1)

    def test_full_verifier_passes(self) -> None:
        self.assertEqual(v.main(), 0)


if __name__ == "__main__":
    unittest.main()
