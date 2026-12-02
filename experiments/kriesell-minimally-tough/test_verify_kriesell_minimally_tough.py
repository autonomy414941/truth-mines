#!/usr/bin/env python3
"""Unit tests and negative controls for verify_kriesell_minimally_tough.py."""

from __future__ import annotations

import ast
from contextlib import redirect_stdout
from fractions import Fraction
import io
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_kriesell_minimally_tough as km


class StaticHygieneTest(unittest.TestCase):
    def test_zero_asserts_and_zero_floats(self) -> None:
        src = pathlib.Path(__file__).resolve().parent / "verify_kriesell_minimally_tough.py"
        tree = ast.parse(src.read_text(encoding="utf-8"), filename=str(src))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        floats = [n for n in ast.walk(tree) if isinstance(n, ast.Constant) and isinstance(n.value, float)]
        self.assertEqual(asserts, [], "Verifier must contain zero assert statements")
        self.assertEqual(floats, [], "Verifier must contain zero float literals")
        with self.assertRaises(km.VerificationFailure):
            km.require(False, "deliberate failure active under -O")


class SmallGraphControlsTest(unittest.TestCase):
    def test_concrete_graph_controls(self) -> None:
        k2 = (0b10, 0b01)
        self.assertTrue(km.is_one_tough(2, k2))
        self.assertTrue(km.is_minimally_one_tough(2, k2))

        k4 = (0b1110, 0b1101, 0b1011, 0b0111)
        self.assertTrue(km.is_one_tough(4, k4))
        self.assertFalse(km.is_minimally_one_tough(4, k4))

        c4 = (0b1010, 0b0101, 0b1010, 0b0101)
        self.assertTrue(km.is_one_tough(4, c4))
        self.assertTrue(km.is_minimally_one_tough(4, c4))
        self.assertEqual(min(m.bit_count() for m in c4), 2)

        k23 = (0b11100, 0b11100, 0b00011, 0b00011, 0b00011)
        self.assertFalse(km.is_one_tough(5, k23))
        self.assertFalse(km.is_minimally_one_tough(5, k23))
        self.assertFalse(km.is_one_tough(2, (0, 0)))
        with self.assertRaises(TypeError):
            km.is_one_tough(2, (0, 0), ())  # type: ignore[call-arg]

    def test_exhaustive_small_graph_census_counts(self) -> None:
        rows = km.verify_small_graphs(max_n=6)
        self.assertEqual([r.n for r in rows], [1, 2, 3, 4, 5, 6])
        self.assertEqual([r.one_tough_count for r in rows], [1, 1, 1, 10, 218, 10078])
        self.assertEqual([r.minimally_one_tough_count for r in rows], [1, 1, 1, 3, 12, 60])
        self.assertEqual([r.complete_is_minimally_one_tough for r in rows], [True, True, True, False, False, False])

    def test_graph_and_domain_guards(self) -> None:
        with self.assertRaises(ValueError):
            km.validate_graph(2, (0b11, 0b01))  # self-loop
        with self.assertRaises(ValueError):
            km.validate_graph(2, (0b10, 0b00))  # asymmetric
        with self.assertRaises(ValueError):
            km.verify_small_graphs(max_n=0)
        with self.assertRaises(ValueError):
            km.verify_small_graphs(max_n=7)
        with self.assertRaises(ValueError):
            km.require_int(True, "flag")
        with self.assertRaises(ValueError):
            km.require_fraction(0.33, "slope")


class ProofInequalitiesTest(unittest.TestCase):
    def test_all_exact_proof_modules_pass(self) -> None:
        splitting = km.verify_lemma_subcomponent_splitting()
        self.assertEqual((splitting["min_n"], splitting["min_delta"]), (9, 8))
        self.assertEqual(splitting["pair_cut_margin"], Fraction(7, 12))

        small_n = km.verify_lemma_ksv_and_small_n()
        self.assertEqual(small_n["ksv_beta_star"], Fraction(7, 18))
        self.assertEqual(small_n["small_order_margin"], Fraction(1, 300))
        self.assertEqual(small_n["ksv_crossover_n"], 1500)

        mid = km.verify_middle_region()
        self.assertEqual(mid["left_gap_lo"], Fraction(6, 15625))
        self.assertEqual(mid["gap_at_star"], Fraction(22, 1125))
        self.assertEqual(mid["right_gap_hi"], Fraction(13, 125000))

        low_beta = km.verify_corner_dense_component()
        self.assertEqual(low_beta["delta_max"], Fraction(67, 10000))
        self.assertEqual(low_beta["upper_left_excess_max"], Fraction(5232, 1000000))
        self.assertEqual(low_beta["edge_kb_quad"], Fraction(536656, 100000000))
        self.assertEqual(low_beta["max_comp"], 9)
        self.assertEqual(low_beta["margin_at_min_n"], Fraction(3677, 1000))

        high_beta = km.verify_corner_near_bipartite()
        self.assertEqual(high_beta["case_a_empty"], Fraction(97, 500))
        self.assertEqual(high_beta["case_a_nonempty"], Fraction(43, 500))
        self.assertEqual(high_beta["case_b_empty"], Fraction(31, 100))
        self.assertEqual(high_beta["case_b_nonempty"], Fraction(3049, 12500))

    def test_negative_controls_fail(self) -> None:
        with self.assertRaises(km.VerificationFailure):
            km.verify_corner_dense_component(min_n=299)
        with self.assertRaises(km.VerificationFailure):
            km.verify_middle_region(slope=Fraction(1, 4))
        with self.assertRaises(km.VerificationFailure):
            km.verify_middle_region(
                slope=Fraction(1, 4), beta_lo=Fraction(3, 10), beta_hi=Fraction(9, 20)
            )
        with self.assertRaises(km.VerificationFailure):
            km.verify_corner_near_bipartite(lambda_max=Fraction(1, 20))
        q_convex = km.Quadratic(Fraction(1), Fraction(0), Fraction(1))
        with self.assertRaises(km.VerificationFailure):
            q_convex.verify_positive_concave(Fraction(0), Fraction(1), "convex")
        with self.assertRaises(km.VerificationFailure):
            km.Quadratic(Fraction(-1), Fraction(0), Fraction(1)).verify_positive_concave(
                Fraction(1), Fraction(1), "empty"
            )

    def test_cli_main_returns_zero(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = km.main()
        self.assertEqual(code, 0)
        out = buf.getvalue()
        self.assertIn("Kriesell minimally 1-tough census & exact rational bounds: OK", out)
        self.assertIn("strictly below (1/3)*n + 1 for all n > 1500", out)


if __name__ == "__main__":
    unittest.main()
