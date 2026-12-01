"""Unit tests for verify_circulants.py."""
from __future__ import annotations

import sys
import unittest
from math import gcd
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_circulants as vc


class TestVerifyCirculants(unittest.TestCase):
    def test_small_odd_circulants_exhaustive(self) -> None:
        total, inv_cnt, max_supp = vc.verify_all_odd_circulants(55)
        self.assertGreater(total, 2000)
        self.assertGreater(inv_cnt, 1000)
        self.assertLessEqual(max_supp, 8)

    def test_all_branches_of_invertible_and_torus(self) -> None:
        # Each tuple is (n, a, b, expected_constructor_name, check_args_fn).
        # Wrapping every constructor confirms at runtime that all 16 sub-branches execute.
        branch_samples = [
            # Invertible branches:
            (7, 1, 2, "rect_coloring", lambda args: args[3] == 1),
            (9, 1, 2, "rect_coloring", lambda args: args[1] == 4 and args[3] == 2),
            (17, 1, 4, "rect_coloring", lambda args: args[1] == 4 and 2 * args[2] > args[0] and args[3] == 2),
            (11, 1, 4, "rect_coloring", lambda args: args[1] == 3 and args[2] == 4 and args[3] == 2),
            (11, 1, 3, "rect_coloring", lambda args: args[1] == 3 and 2 * args[2] < args[0] and args[3] == 2),
            (23, 1, 9, "two_quads_coloring", lambda args: 3 * (args[0] - args[2]) < args[0]),
            (13, 1, 5, "two_quads_coloring", lambda args: 3 * (args[0] - args[2]) > args[0]),
            # Twisted-torus branches:
            (9, 1, 3, "torus_unit_pred_twist", lambda args: True),
            (15, 2, 3, "torus_width_five_twist", lambda args: True),
            (21, 2, 3, "torus_coprime_shift", lambda args: args[4] == 0),
            (33, 3, 4, "torus_coprime_shift", lambda args: args[4] == 1),
            (39, 3, 5, "torus_coprime_shift", lambda args: args[4] == args[0] // args[2] and args[4] >= 2),
            (27, 3, 4, "torus_coprime_half_shift", lambda args: True),
            (33, 3, 8, "torus_coprime_unit_shift", lambda args: True),
            (15, 3, 5, "torus_untwisted", lambda args: True),
            (45, 3, 5, "torus_composite_twist", lambda args: True),
        ]
        constructors = (
            "rect_coloring",
            "two_quads_coloring",
            "torus_unit_pred_twist",
            "torus_width_five_twist",
            "torus_coprime_shift",
            "torus_coprime_half_shift",
            "torus_coprime_unit_shift",
            "torus_untwisted",
            "torus_composite_twist",
        )
        for n, a, b, expected_ctor, check_args in branch_samples:
            self.assertEqual(gcd(n, gcd(a, b)), 1)
            calls: list[tuple[str, tuple[int, ...]]] = []

            def make_wrapper(name: str, orig):
                def wrapped(*args):
                    calls.append((name, args))
                    return orig(*args)

                return wrapped

            patches = [
                patch.object(vc, name, make_wrapper(name, getattr(vc, name)))
                for name in constructors
            ]
            for p in patches:
                p.start()
            try:
                f_a, f_b = vc.solve_circulant_four(n, a, b)
            finally:
                for p in patches:
                    p.stop()

            self.assertEqual(len(calls), 1, f"C_{n}({a},{b}) made unexpected calls: {calls}")
            called_name, called_args = calls[0]
            self.assertEqual(
                called_name,
                expected_ctor,
                f"C_{n}({a},{b}) called {called_name} instead of {expected_ctor}",
            )
            self.assertTrue(
                check_args(called_args),
                f"C_{n}({a},{b}) called {called_name} with unexpected args {called_args}",
            )
            ok, supp3, msg = vc.verify_circulant_four_coloring(n, a, b, f_a, f_b)
            self.assertTrue(ok, msg)
            if gcd(a, n) == 1 and gcd(b, n) == 1:
                self.assertLessEqual(supp3, 8)

    def test_k5_has_no_even_cycle_decomposition(self) -> None:
        no_ecd, num_cycles = vc.verify_k5_has_no_ecd()
        self.assertTrue(no_ecd)
        self.assertEqual(num_cycles, 15)

    def test_rotation_merging_samples(self) -> None:
        results = vc.verify_rotation_merging_samples()
        self.assertGreaterEqual(len(results), 5)
        for n, gens, ok, msg in results:
            self.assertTrue(ok, f"C_{n}({gens}) failed: {msg}")


if __name__ == "__main__":
    unittest.main()
