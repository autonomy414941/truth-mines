"""Unit tests (positive + negative tamper tests) for verify_certificate.py."""
from __future__ import annotations

import copy
import json
import unittest
from pathlib import Path

from verify_certificate import verify_certificate_dict


class TestHypercubeC6Certificate(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cert_path = Path(__file__).resolve().parent / "certificate_data.json"
        cls.cert = json.loads(cert_path.read_text(encoding="utf-8"))

    def test_valid_certificate_passes_full_check(self) -> None:
        summary = verify_certificate_dict(self.cert, check_full_bnb=True)
        self.assertEqual(summary["surviving_roots"], 12)
        self.assertLessEqual(summary["max_observed"], summary["target_num"])
        self.assertLess(summary["target_num"] * 500, 179 * summary["denom"])

    def test_tampered_target_fails(self) -> None:
        bad = copy.deepcopy(self.cert)
        bad["target_num"] = bad["exact_max_num"] - 1
        with self.assertRaises(ValueError):
            verify_certificate_dict(bad, check_full_bnb=True)

    def test_tampered_u2_fails(self) -> None:
        bad = copy.deepcopy(self.cert)
        bad["u2"][1][0] -= 10000
        with self.assertRaises(ValueError):
            verify_certificate_dict(bad, check_full_bnb=False)

    def test_tampered_f2_breaks_stab_invariance(self) -> None:
        bad = copy.deepcopy(self.cert)
        bad["F2"][1][0][0] += 7
        with self.assertRaises(ValueError):
            verify_certificate_dict(bad, check_full_bnb=False)

    def test_tampered_d2_bound_fails(self) -> None:
        bad = copy.deepcopy(self.cert)
        bad["D2_int"] = 100
        with self.assertRaises(ValueError):
            verify_certificate_dict(bad, check_full_bnb=False)

    def test_negative_target_q_fails(self) -> None:
        bad = copy.deepcopy(self.cert)
        bad["target_q"] = -500
        with self.assertRaises(ValueError):
            verify_certificate_dict(bad, check_full_bnb=False)

    def test_inflated_target_bound_fails(self) -> None:
        bad = copy.deepcopy(self.cert)
        bad["target_p"] = 180
        bad["target_num"] = 36100000
        with self.assertRaises(ValueError):
            verify_certificate_dict(bad, check_full_bnb=False)

    def test_float_in_f1_fails(self) -> None:
        bad = copy.deepcopy(self.cert)
        bad["F1"][0] = [row + [0.125] for row in bad["F1"][0]]
        bad["D1_int"] += 1
        with self.assertRaises(ValueError):
            verify_certificate_dict(bad, check_full_bnb=False)

    def test_ragged_f1_row_fails(self) -> None:
        bad = copy.deepcopy(self.cert)
        bad["F1"][0][0] = bad["F1"][0][0] + [0]
        with self.assertRaises(ValueError):
            verify_certificate_dict(bad, check_full_bnb=False)

    def test_float_in_u2_fails(self) -> None:
        bad = copy.deepcopy(self.cert)
        bad["u2"][0][0] = float(bad["u2"][0][0])
        with self.assertRaises(ValueError):
            verify_certificate_dict(bad, check_full_bnb=False)


if __name__ == "__main__":
    unittest.main()
