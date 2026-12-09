#!/usr/bin/env python3
"""Unit tests for ``verify_krzyz_bound.py`` (safe and active under ``python3 -O -B``)."""

from __future__ import annotations

from fractions import Fraction
import math
import pathlib
import subprocess
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import verify_krzyz_bound as vkb  # noqa: E402


class VerifyKrzyzBoundTests(unittest.TestCase):
    def test_exact_rational_certificate_passes(self) -> None:
        res = vkb.verify_exact_rational_certificate()
        self.assertGreater(res["cos_u_lo"], Fraction(10, 13))
        self.assertLess(res["cos_u_hi"], Fraction(10, 13))
        self.assertLess(res["cert_upper"], Fraction(86587, 100000))

    def test_exact_rational_certificate_rejects_invalid_target(self) -> None:
        with self.assertRaises(AssertionError):
            vkb.verify_exact_rational_certificate(target=Fraction(86586, 100000))

    def test_coupled_multiband_certificate_passes(self) -> None:
        res = vkb.verify_coupled_multiband_certificate()
        self.assertLess(res["t_half_hi"], Fraction(85084, 100000))
        self.assertLess(res["t_one_hi"], Fraction(85084, 100000))
        self.assertLess(res["cert_upper"], Fraction(85084, 100000))

    def test_coupled_multiband_certificate_rejects_invalid_target(self) -> None:
        with self.assertRaises(AssertionError):
            vkb.verify_coupled_multiband_certificate(target=Fraction(85083, 100000))

    def test_single_point_sublevel_edge_case_hits_exact_equality(self) -> None:
        info = vkb.verify_single_point_sublevel_edge_case()
        self.assertEqual(info["slope_at_pi"], 2.0)
        self.assertEqual(info["sublevel_hits"], 1.0)

    def test_require_raises_even_under_optimize_flag(self) -> None:
        script = (
            "import sys; sys.path.insert(0, "
            + repr(str(pathlib.Path(__file__).resolve().parent))
            + "); import verify_krzyz_bound as v; "
            + "v.verify_exact_rational_certificate(target=v.Fraction(86586, 100000))"
        )
        proc = subprocess.run(
            [sys.executable, "-O", "-B", "-c", script],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertNotEqual(proc.returncode, 0, "check must fail under python3 -O -B")
        self.assertIn("AssertionError", proc.stderr)

    def test_cli_succeeds_under_optimize_flag(self) -> None:
        script_path = pathlib.Path(__file__).resolve().parent / "verify_krzyz_bound.py"
        proc = subprocess.run(
            [sys.executable, "-O", "-B", str(script_path)],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("[exact-rational] PASS", proc.stdout)
        self.assertIn("[coupled-multiband-rational] PASS", proc.stdout)
        self.assertIn("[numerical-stress] PASS", proc.stdout)

    def test_atomic_slope_rejects_atom_collision(self) -> None:
        with self.assertRaises(AssertionError):
            vkb.atomic_slope([1.0], [math.pi / 3], math.pi / 3)


if __name__ == "__main__":
    unittest.main()
