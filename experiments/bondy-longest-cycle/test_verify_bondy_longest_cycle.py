#!/usr/bin/env python3
"""Unit tests for the exact Bondy k = 4 longest-cycle companion verifier."""

from __future__ import annotations

import io
import unittest
from contextlib import redirect_stdout

import verify_bondy_longest_cycle as v


def _bitmask_adj(n: int, edges: list[tuple[int, int]]) -> list[int]:
    adj = [0] * n
    for u, vtx in edges:
        adj[u] |= 1 << vtx
        adj[vtx] |= 1 << u
    return adj


class BondyLongestCycleVerifierTests(unittest.TestCase):
    def test_ceil_div_exact_and_invalid(self) -> None:
        self.assertEqual(v.ceil_div(17, 5), 4)
        self.assertEqual(v.ceil_div(20, 5), 4)
        self.assertEqual(v.ceil_div(28, 5), 6)
        self.assertEqual(v.ceil_div(0, 5), 0)
        self.assertEqual(v.ceil_div(-1, 5), 0)
        for bad_denom in (0, -3):
            with self.assertRaises(ValueError):
                v.ceil_div(10, bad_denom)
        with self.assertRaises(ValueError):
            v.ceil_div(10.0, 5)  # type: ignore[arg-type]

    def test_case24_bounds_and_negative_controls(self) -> None:
        summary = v.verify_case24_bounds(6, 40)
        self.assertEqual(summary, {"checked": 35, "delta6_contradiction": 1})

        for lo, hi in ((5, 10), (10, 9)):
            with self.assertRaises(ValueError):
                v.verify_case24_bounds(lo, hi)

        # At delta = 6, 15 + 4 > 18 has slack 1; at delta = 7, diff is 3.
        with self.assertRaises(ValueError):
            v.verify_case24_bounds(6, 10, target_slack=1)
        with self.assertRaises(ValueError):
            v.verify_case24_bounds(7, 20, target_slack=4)

    def test_integer_bounds_and_negative_controls(self) -> None:
        summary = v.verify_integer_bounds(5, 120)
        self.assertEqual(summary["orders_checked"], 116)
        self.assertEqual(summary["step1_killed"], 11)
        self.assertEqual(summary["step2_killed"], 18)
        self.assertEqual(summary["step3_killed"], 87)
        self.assertEqual(summary["delta8_tight_n"], 28)

        for lo, hi in ((4, 20), (25, 24)):
            with self.assertRaises(ValueError):
                v.verify_integer_bounds(lo, hi)

        # Tight equality 5*(delta - 3) = n - 3 holds at n = 28 (delta = 8).
        with self.assertRaises(ValueError):
            v.verify_integer_bounds(5, 35, step3_slack=1)

    def test_small_two_connected_graphs_exhaustive(self) -> None:
        counts = v.verify_all_small_two_connected_graphs(3, 6)
        self.assertEqual(counts, {3: 1, 4: 10, 5: 238, 6: 11368})
        self.assertEqual(sum(counts.values()), 11617)

        for lo, hi in ((2, 4), (5, 4), (3, 7)):
            with self.assertRaises(ValueError):
                v.verify_all_small_two_connected_graphs(lo, hi)

    def test_tight_graph_perturbations_and_non_2connected_miracle1(self) -> None:
        # K_4 minus edge (2, 3): L(0, 1) = 2 hits exact equality in Fan and Theorem 2.4.
        k4_minus_e = _bitmask_adj(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)])
        self.assertTrue(v.is_two_connected(k4_minus_e))
        v.check_two_connected_graph_bounds(k4_minus_e)
        with self.assertRaises(ValueError):
            v.check_two_connected_graph_bounds(k4_minus_e, fan_slack=1)
        with self.assertRaises(ValueError):
            v.check_two_connected_graph_bounds(k4_minus_e, thm24_slack=1)

        # Non-2-connected star K_{1,3}: Fan holds for (0, 1) (2 >= 2) while Miracle 1 fails (L = 1 < 2).
        k13 = _bitmask_adj(4, [(0, 1), (0, 2), (0, 3)])
        self.assertFalse(v.is_two_connected(k13))
        with self.assertRaisesRegex(ValueError, "not 2-connected"):
            v.check_two_connected_graph_bounds(k13)
        with self.assertRaisesRegex(ValueError, "Miracle 1 failed"):
            v.check_two_connected_graph_bounds(k13, require_two_connected=False)

    def test_case22_contraction_counterexample(self) -> None:
        cex = v.verify_case22_contraction_counterexample()
        self.assertEqual(cex["cycle_len"], 40)
        self.assertEqual(cex["h_order"], 9)
        self.assertEqual(cex["delta_h"], 7)
        self.assertEqual(cex["max_ext_path_len"], 10)
        self.assertEqual(cex["contracted_b0_deg"], 6)
        self.assertEqual(cex["full_deg_sum"], 34)
        self.assertEqual(cex["excluded_deg_sum"], 28)

    def test_main_runs_cleanly(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = v.main()
        self.assertEqual(code, 0)
        output = buf.getvalue()
        self.assertIn("total=11617", output)
        self.assertIn("unique delta=8 tight n=28", output)


if __name__ == "__main__":
    unittest.main()
