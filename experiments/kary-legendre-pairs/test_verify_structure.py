"""Behavioral tests for experiments/kary-legendre-pairs/verify_structure.py."""

from __future__ import annotations

import importlib.util
from pathlib import Path
import unittest

SCRIPT_PATH = Path(__file__).resolve().parent / "verify_structure.py"
spec = importlib.util.spec_from_file_location("verify_structure", SCRIPT_PATH)
assert spec is not None and spec.loader is not None
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


class StructureVerificationTest(unittest.TestCase):
    def test_classification_matches_small_k_and_prime_powers(self) -> None:
        for k in range(2, 14):
            self.assertTrue(
                mod.is_odd_prime_power(k) or mod.neg_one_in_two_subgroup(mod.odd_part(k)),
                f"Expected k={k} to be covered",
            )
        # 49 = 7^2 is an odd prime power even though -1 is not in <2> (mod 49).
        self.assertTrue(mod.is_odd_prime_power(49))
        self.assertFalse(mod.neg_one_in_two_subgroup(49))
        # 14 and 15 sit at the exact boundary of both criteria.
        for boundary_k in (14, 15):
            self.assertFalse(mod.is_odd_prime_power(boundary_k))
            self.assertFalse(mod.neg_one_in_two_subgroup(mod.odd_part(boundary_k)))

    def test_nonstandard_norm_two_witnesses_hold(self) -> None:
        mod.verify_nonstandard_norm_two()

    def test_theorem_five_accepts_composite_pairs_and_rejects_tampered_pair(self) -> None:
        H = mod.build_theorem5_matrix(12, [10, 4, 6, 0], [5, 9, 0, 8])
        self.assertEqual(len(H), 10)
        with self.assertRaises(AssertionError):
            mod.build_theorem5_matrix(12, [10, 4, 6, 1], [5, 9, 0, 8])


if __name__ == "__main__":
    unittest.main()
