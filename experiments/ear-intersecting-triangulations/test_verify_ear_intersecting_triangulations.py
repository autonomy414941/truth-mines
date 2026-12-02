#!/usr/bin/env python3
"""Unit tests for the exact Ear-Intersecting Kalai-Meagher verifier."""
from __future__ import annotations

import contextlib
import io
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_ear_intersecting_triangulations as v  # noqa: E402


class TestEarIntersectingTriangulations(unittest.TestCase):
    def test_catalan_and_discrete_weights(self) -> None:
        self.assertEqual([v.catalan(k) for k in range(7)], [1, 1, 2, 5, 14, 42, 132])
        self.assertEqual([v.triangulation_count(m) for m in range(2, 9)], [1, 1, 2, 5, 14, 42, 132])
        self.assertEqual(v.discrete_weight(6, 0), 132)
        self.assertEqual(v.discrete_weight(6, 1), 297)
        # Sharpness of the a + b >= 7 threshold: at (a=5, b=1), w(5,2)/w(5,1) = 207/90 = 23/10 < 7/3.
        self.assertEqual((v.discrete_weight(5, 1), v.discrete_weight(5, 2)), (90, 207))
        self.assertLess(3 * v.discrete_weight(5, 2), 7 * v.discrete_weight(5, 1))
        for bad in (-1, True, 1.5):
            with self.assertRaises(ValueError):
                v.catalan(bad)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                v.discrete_weight(bad, 0)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            v.triangulation_count(1)

    def test_discrete_recurrence_and_negative_controls(self) -> None:
        res = v.verify_discrete_recurrence_and_bounds(30, 30)
        self.assertEqual(res["pairs_checked"], 930)
        self.assertEqual(res["ratio_checked"], 909)

        # Negative control 1: perturbed weight breaks the 3-term recurrence.
        def broken_recurrence(a: int, b: int) -> int:
            return v.discrete_weight(a, b) + (1 if (a, b) == (6, 1) else 0)

        with self.assertRaises(ValueError):
            v.verify_discrete_recurrence_and_bounds(8, 3, weight_fn=broken_recurrence)

        # Negative control 2: zero weight rejected.
        with self.assertRaises(ValueError):
            v.verify_discrete_recurrence_and_bounds(3, 2, weight_fn=lambda a, b: 0)

    def test_range_cover_inequalities_and_threshold(self) -> None:
        self.assertEqual(v.verify_range_cover_inequalities(15, 100), 86)
        # Exact n = 15 boundary values from the proof.
        t14, t13, t12 = v.triangulation_count(14), v.triangulation_count(13), v.triangulation_count(12)
        self.assertEqual((t14, t13, t12), (208012, 58786, 16796))
        self.assertLess(3 * t13 + t12, t14)
        self.assertLess(456 * t13 + 325 * t12, 156 * t14)
        # Negative control: n = 14 violates the Range-Cover inequalities.
        with self.assertRaises(ValueError):
            v.verify_range_cover_inequalities(14, 15)

    def test_small_polygons_uniqueness_and_non_star_exclusion(self) -> None:
        summary = v.verify_small_polygons(8, 7)
        self.assertEqual([summary[n]["triangulations"] for n in range(4, 9)], [2, 5, 14, 42, 132])
        self.assertEqual([summary[n]["max_size"] for n in range(4, 9)], [1, 2, 5, 14, 42])
        self.assertEqual([summary[n]["stars"] for n in range(4, 9)], [2, 5, 6, 7, 8])
        self.assertEqual([summary[n]["maximal_families"] for n in range(4, 8)], [2, 5, 8, 14])

        # Verify every non-star maximal intersecting family at n = 6, 7 is strictly smaller than T_{n-1}.
        for n in (6, 7):
            weights = v.ear_set_weights(n)
            target = v.triangulation_count(n - 1)
            stars = {frozenset(m for m in weights if (m >> i) & 1) for i in range(n)}
            _, bk_best, bk_hits = v.enumerate_maximal_intersecting_families(weights)
            self.assertEqual(bk_best, target)
            self.assertEqual(set(bk_hits), stars)

        # Concrete non-star intersecting family on the 6-gon: {0,2}, {0,4}, {2,4}, {0,2,4} has size 4 < 5 = T_5.
        non_star_6 = [0b000101, 0b010001, 0b010100, 0b010101]
        self.assertEqual(v.check_ear_intersecting_family(6, non_star_6), 4)

    def test_family_validator_negative_controls(self) -> None:
        # Disjoint positive-weight ear-sets on the 6-gon: {0, 3} and {1, 4}.
        with self.assertRaises(ValueError):
            v.check_ear_intersecting_family(6, [0b001001, 0b010010])
        # Crossing (zero-weight) ear-set {0, 1} on the 6-gon.
        with self.assertRaises(ValueError):
            v.check_ear_intersecting_family(6, [0b000011])
        # Single-ear (zero-weight) ear-set {0} on the 6-gon.
        with self.assertRaises(ValueError):
            v.check_ear_intersecting_family(6, [0b000001])

    def test_cross_compression_counterexample_and_step1_identity(self) -> None:
        cx = v.verify_cross_compression_counterexample()
        self.assertEqual(cx, {"total": 244, "h0": 188, "a0": 56, "w_u": 203, "w_v": 71, "borg_rhs": 132 * 297})
        self.assertGreater(cx["w_u"], cx["h0"])
        self.assertGreater(cx["w_v"], cx["a0"])
        self.assertLessEqual(cx["h0"] * cx["a0"], cx["w_u"] * cx["w_v"])
        self.assertLessEqual(cx["w_u"] * cx["w_v"], cx["borg_rhs"])

        step1 = v.verify_step1_weight_identity(6, 10)
        # Count of separated subsets of {4, ..., n-1} is the Fibonacci sequence F_{n-2}.
        self.assertEqual(step1, {6: 3, 7: 5, 8: 8, 9: 13, 10: 21})

    def test_frankl_reflection_and_negative_controls(self) -> None:
        res = v.verify_frankl_reflection(2, 10)
        self.assertEqual(sum(a + b for a, b in res.values()), 1022)
        # Explicit walk examples on d = 4: {2} -> {1}, {2,3} -> {1,3}, {4} -> None.
        self.assertEqual(v.frankl_reflect(0b0010, 4), 0b0001)
        self.assertEqual(v.frankl_reflect(0b0110, 4), 0b0101)
        self.assertIsNone(v.frankl_reflect(0b1000, 4))
        # Negative controls: 1 in A, invalid d, out-of-range mask.
        with self.assertRaises(ValueError):
            v.frankl_reflect(0b0001, 4)
        with self.assertRaises(ValueError):
            v.frankl_reflect(0, 1)
        with self.assertRaises(ValueError):
            v.frankl_reflect(1 << 4, 4)
        # Empty/invalid verification ranges must fail loudly.
        with self.assertRaises(ValueError):
            v.verify_small_polygons(3, 7)
        with self.assertRaises(ValueError):
            v.verify_step1_weight_identity(10, 6)
        with self.assertRaises(ValueError):
            v.verify_frankl_reflection(10, 2)

    def test_cli_main(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = v.main()
        self.assertEqual(rc, 0)
        self.assertIn("ALL CHECKS PASSED", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
