#!/usr/bin/env python3
"""Behavior tests for experiments/parity-separated-partitions/verify_conjectures.py."""
from __future__ import annotations

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_conjectures as vc


class VerifyConjecturesTest(unittest.TestCase):
    def test_dp_matches_direct_enumeration_up_to_22(self) -> None:
        tables = vc.compute_tables(22)
        for n in range(1, 23):
            direct = vc.count_direct(n)
            for key, expected in direct.items():
                self.assertEqual(
                    tables[key][n],
                    expected,
                    msg=f"Mismatch for {key} at n={n}",
                )

    def test_sharp_boundary_cases_and_conjectures_up_to_120(self) -> None:
        tables = vc.compute_tables(120)
        # Conjecture 10.1 (first part): sharp failure at n = 6, strict inequality for even n >= 8.
        self.assertEqual(tables["q_od_eu_bw"][6], 3)
        self.assertEqual(tables["q_ed_ou_bw"][6], 3)
        for n in range(8, 121, 2):
            self.assertGreater(tables["q_od_eu_bw"][n], tables["q_ed_ou_bw"][n])
        for n in range(1, 121):
            self.assertLessEqual(tables["q_ed_ou_bw"][n], tables["p"][n // 2])

        # Conjecture 10.1 (second part): fails at odd n = 9, 11, 15; holds for odd n >= 17.
        self.assertEqual(tables["q_ed_ou_a"][15], 7)
        self.assertEqual(tables["q_od_eu_a"][15], 8)
        for n in (9, 11, 15):
            self.assertLessEqual(tables["q_ed_ou_a"][n], tables["q_od_eu_a"][n])
        for n in range(17, 120, 2):
            self.assertGreater(tables["q_ed_ou_a"][n], tables["q_od_eu_a"][n])

        # Conjecture 10.3 (first part): holds for all even n >= 2 via p(m) > 4 * q_od_eu_a(2m).
        for m in range(1, 61):
            self.assertGreater(tables["p"][m], 4 * tables["q_od_eu_a"][2 * m])
            self.assertGreater(tables["q_eu_od"][2 * m], 5 * tables["q_od_eu_a"][2 * m])

        # Conjecture 10.3 (second part): holds at n = 23, fails at n = 24, holds for all n >= 25.
        self.assertGreater(tables["p_ou_ed_bw"][23], 2 * tables["p_ed_ou_bw"][23])
        self.assertEqual(tables["p_ou_ed_bw"][24], 320)
        self.assertEqual(tables["p_ed_ou_bw"][24], 161)
        self.assertLessEqual(tables["p_ou_ed_bw"][24], 2 * tables["p_ed_ou_bw"][24])
        for n in range(25, 121):
            self.assertGreater(tables["p_ou_ed_bw"][n], 2 * tables["p_ed_ou_bw"][n])

        # Open follow-ups noted in Remarks 10.2 and 10.6.
        for n in range(1, 60, 2):
            self.assertLessEqual(tables["q_eu_od"][n], 5 * tables["q_od_eu_a"][n])
        for n in range(61, 120, 2):
            self.assertGreater(tables["q_eu_od"][n], 5 * tables["q_od_eu_a"][n])
        for n in range(2, 121, 2):
            self.assertGreater(tables["q_ed_ou_a"][n], tables["q_od_eu_a"][n])

    def test_structural_identities(self) -> None:
        tables = vc.compute_tables(121)
        vc.verify_gauss_triangular_identity(121)
        vc.verify_p_ou_ed_bijection(121, tables)
        vc.verify_conjugate_identities(60, tables)


if __name__ == "__main__":
    unittest.main()
