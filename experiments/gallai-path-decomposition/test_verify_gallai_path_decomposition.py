#!/usr/bin/env python3
"""Unit tests for the exact Gallai path decomposition companion verifier."""

from __future__ import annotations

import ast
from contextlib import redirect_stdout
from fractions import Fraction
import io
from pathlib import Path
import unittest

import verify_gallai_path_decomposition as v


class SpoofedInt(int):
    """Int subclass used to verify strict type(x) is int guards."""


class SpoofedFraction(Fraction):
    """Fraction subclass used to verify strict type(x) is Fraction guards."""


class GallaiPathDecompositionVerifierTests(unittest.TestCase):
    def test_static_ast_hygiene_and_require_active_under_optimize(self) -> None:
        source_path = Path(v.__file__).resolve()
        tree = ast.parse(source_path.read_text(encoding="utf-8"))
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        self.assertEqual(assert_nodes, [], "verifier must contain zero assert statements")

        float_literals = [
            node
            for node in ast.walk(tree)
            if isinstance(node, ast.Constant) and isinstance(node.value, float)
        ]
        self.assertEqual(float_literals, [], "verifier must contain zero float literals")

        float_calls = [
            node
            for node in ast.walk(tree)
            if isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "float"
        ]
        self.assertEqual(float_calls, [], "verifier must not call float()")

        with self.assertRaises(v.VerificationFailure):
            v.require(False, "must fail even under -O")

    def test_strict_exact_type_guards(self) -> None:
        for bad_int in (True, False, 1.0, SpoofedInt(4), "4", Fraction(4, 1)):
            with self.assertRaises(v.VerificationFailure):
                v.ceil_div(bad_int, 2)  # type: ignore[arg-type]
            with self.assertRaises(v.VerificationFailure):
                v.even_vertex_saving(bad_int)  # type: ignore[arg-type]

        for bad_frac in (1, 1.0, SpoofedFraction(1, 1), "1/3456"):
            with self.assertRaises(v.VerificationFailure):
                v.verify_small_even_regular_bounds(bad_frac)  # type: ignore[arg-type]
            with self.assertRaises(v.VerificationFailure):
                v.verify_bounded_ratio_bounds(bad_frac)  # type: ignore[arg-type]

        with self.assertRaises(v.VerificationFailure):
            v.ceil_div(5, 0)
        with self.assertRaises(v.VerificationFailure):
            v.ceil_div(5, -2)

    def test_residue_and_regular_bounds_positive_and_negative_controls(self) -> None:
        res = v.verify_residue_and_saving_inequalities()
        self.assertEqual(res, {"residues_checked": 8, "small_evens_checked": 7, "tight_residue": 2})

        small = v.verify_small_even_regular_bounds()
        self.assertEqual(small["degrees_checked"], 16)
        self.assertEqual(small["slope_six"], Fraction(24, 37))
        self.assertEqual(small["slope_eight"], Fraction(127, 195))
        self.assertEqual(small["worst_degree"], 34)
        self.assertEqual(small["worst_saving"], Fraction(4, 3471))

        # Tight negative control: demanding >= 4/3471 fails strict inequality at d = 34.
        with self.assertRaises(v.VerificationFailure):
            v.verify_small_even_regular_bounds(Fraction(4, 3471))

        large = v.verify_large_even_regular_expectation()
        self.assertEqual(large["net_delta"], -Fraction(1, 3456))
        self.assertEqual(large["resulting_slope"], Fraction(2303, 3456))

        # Negative controls on large-degree expectation: tighter slope or too-small min_degree fails.
        with self.assertRaises(v.VerificationFailure):
            v.verify_large_even_regular_expectation(
                min_degree=36,
                alpha=Fraction(1, 36),
                target_saving=Fraction(1, 3455),
            )
        with self.assertRaises(v.VerificationFailure):
            v.verify_large_even_regular_expectation(min_degree=20, alpha=Fraction(1, 36))

    def test_bounded_ratio_positive_and_negative_controls(self) -> None:
        for ratio in (Fraction(1), Fraction(5, 4), Fraction(100001, 100000), Fraction(10)):
            out = v.verify_bounded_ratio_bounds(ratio)
            self.assertEqual(out["target_saving"], Fraction(1, 120000) / (ratio * ratio))
            self.assertEqual(out["odd_saving"], out["target_saving"])
            self.assertGreater(out["random_saving"], Fraction(1, 26000) / (ratio * ratio))
            self.assertGreater(out["packing_saving"], Fraction(1, 18000) / (ratio * ratio))

        # Invalid K < 1 must be rejected.
        for bad_k in (Fraction(0), Fraction(-1), Fraction(99, 100)):
            with self.assertRaises(v.VerificationFailure):
                v.verify_bounded_ratio_bounds(bad_k)

        # Invalid stronger target numerator violates the odd-vertex branch.
        with self.assertRaises(v.VerificationFailure):
            v.verify_bounded_ratio_bounds(Fraction(1), Fraction(1, 119999))

    def test_path_decomposition_validator_negative_controls(self) -> None:
        tri_edges = [(0, 1), (1, 2), (0, 2)]
        # A 3-cycle is not a simple path.
        self.assertFalse(v.is_simple_path(tri_edges))
        with self.assertRaises(v.VerificationFailure):
            v.verify_path_decomposition(tri_edges, [tri_edges], max_paths=2)

        # A claw K_{1,3} has a degree-3 vertex and is not a simple path.
        self.assertFalse(v.is_simple_path([(0, 1), (0, 2), (0, 3)]))

        # Disconnected edge union is not a simple path.
        self.assertFalse(v.is_simple_path([(0, 1), (2, 3)]))

        # Duplicate edges across two paths must be rejected.
        with self.assertRaises(v.VerificationFailure):
            v.verify_path_decomposition(
                tri_edges,
                [[(0, 1), (1, 2)], [(1, 2), (0, 2)]],
                max_paths=2,
            )

        # Missing edge must be rejected.
        with self.assertRaises(v.VerificationFailure):
            v.verify_path_decomposition(tri_edges, [[(0, 1), (1, 2)]], max_paths=2)

        # Valid 2-path decomposition of K_3 passes.
        v.verify_path_decomposition(tri_edges, [[(0, 1), (1, 2)], [(0, 2)]], max_paths=2)

    def test_four_cycle_star_suite_and_negative_controls(self) -> None:
        summary = v.verify_four_cycle_star_suite(random_trials_per_order=20)
        self.assertEqual(summary["special_verified"], 5)
        self.assertGreater(summary["random_verified"], 0)
        self.assertGreaterEqual(summary["all_pair_ge_three"], 4)

        # Cycles without a common vertex must be rejected.
        disjoint_cycles = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [9, 10, 11]]
        with self.assertRaises(v.VerificationFailure):
            v.decompose_four_cycle_star(disjoint_cycles)

        # Overlapping edges must be rejected.
        shared_edge_cycles = [[0, 1, 2], [0, 1, 3], [0, 4, 5], [0, 6, 7]]
        with self.assertRaises(v.VerificationFailure):
            v.decompose_four_cycle_star(shared_edge_cycles)

    def test_exhaustive_subset_deletion_and_sharpness_controls(self) -> None:
        exhaustive = v.verify_exhaustive_subset_deletion((4, 5))
        self.assertEqual(exhaustive["graphs_checked"], 64 + 1024)
        self.assertEqual(exhaustive["pairs_checked"], 1024 + 32768)
        self.assertEqual(exhaustive["exact_nonempty_odd_mge_at_five"], 2650)
        self.assertEqual(exhaustive["general_even_multi_hit_at_five"], 9960)

        sharp = v.verify_triangle_union_sharpness((1, 2, 3, 4))
        self.assertEqual(sharp["exact_ratio"], Fraction(2, 3))

        # Sharpness negative control: m*K_3 violates any bound strictly below 2/3.
        with self.assertRaises(v.VerificationFailure):
            v.verify_triangle_union_sharpness((1, 2), max_slope=v.UNIFORM_REGULAR_SLOPE)

    def test_cli_main_exits_zero(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = v.main()
        self.assertEqual(code, 0)
        text = buf.getvalue()
        self.assertIn("2303/3456", text)
        self.assertIn("24/37", text)
        self.assertIn("127/195", text)
        self.assertIn("2650", text)


if __name__ == "__main__":
    unittest.main()
