#!/usr/bin/env python3
"""Unit tests for the exact tolerant Tverberg lower-bound verifier."""
from __future__ import annotations

import contextlib
import io
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_tolerant_tverberg as verifier  # noqa: E402


class TestTolerantTverbergVerifier(unittest.TestCase):
    def test_pentagon_multiset_certification(self) -> None:
        res = verifier.verify_pentagon_multiset()
        self.assertEqual(
            res,
            {
                "total": 7776,
                "empty_deletion": 2301,
                "face_killed": 5445,
                "chord_triple": 30,
                "rotations_certified": 5,
            },
        )

    def test_planar_eleven_witness_and_negative_controls(self) -> None:
        res = verifier.verify_planar_eleven_witness()
        self.assertEqual(res["points"], 11)
        self.assertEqual(res["triples_checked"], 165)
        self.assertEqual(res["total_partitions"], 28501)
        self.assertEqual(res["empty_deletion"] + res["two_way"] + res["three_way"], 28501)

        # Negative control 1: collinear triple fails strict general position.
        with self.assertRaises(ValueError):
            verifier.verify_general_position_planar([(0, 0), (1, 1), (2, 2), (0, 3)])

        # Negative control 2: duplicate points or too few points fail.
        with self.assertRaises(ValueError):
            verifier.verify_general_position_planar([(0, 0), (0, 0), (1, 2)])
        with self.assertRaises(ValueError):
            verifier.verify_planar_eleven_witness([(0, 0), (1, 0), (0, 1)])

        # Negative control 3: a 12-point strict-GP set admitting a 1-tolerant 3-partition fails.
        twelve_tolerant = [
            (1000, 0), (-500, 866), (-501, -865), (0, 0),
            (1001, 2), (-499, 868), (-502, -864), (1, 1),
            (1002, -3), (-501, 863), (-498, -867), (-1, 2),
        ]
        self.assertEqual(verifier.verify_general_position_planar(twelve_tolerant), 220)
        with self.assertRaises(ValueError):
            verifier.verify_planar_eleven_witness(twelve_tolerant)

    def test_farkas_certificate_negative_controls(self) -> None:
        pts = [(0, 0), (10, 0), (0, 10), (10, 10)]
        # Valid 2-way separation between {0, 2} (x=0) and {1, 3} (x=10).
        margin = verifier.verify_farkas_triple(pts, ([0, 2], [1, 3], [0, 3]), ((-1, 0), (1, 0), (0, 0)))
        self.assertEqual(margin, 10)
        # Non-zero-sum weights rejected.
        with self.assertRaises(ValueError):
            verifier.verify_farkas_triple(pts, ([0, 2], [1, 3], [0, 3]), ((-1, 0), (2, 0), (0, 0)))
        # Reversed (negative-margin) weights rejected.
        with self.assertRaises(ValueError):
            verifier.verify_farkas_triple(pts, ([0, 2], [1, 3], [0, 3]), ((1, 0), (-1, 0), (0, 0)))
        # Empty part, wrong part/weight arity, or mismatched weight dimension rejected.
        with self.assertRaises(ValueError):
            verifier.verify_farkas_triple(pts, ([], [1, 3], [0, 3]), ((-1, 0), (1, 0), (0, 0)))
        with self.assertRaises(ValueError):
            verifier.verify_farkas_triple(pts, ([0], [1], [2]), ((-1, 0, 0), (1, 0, 0), (0, 0, 0)))
        # Extra fourth weight must not be silently dropped by zip (shared midpoint (10, 0) fails).
        shared_mid_pts = [(11, 0), (9, 0), (10, 1), (10, -1), (11, 1), (9, -1)]
        with self.assertRaises(ValueError):
            verifier.verify_farkas_triple(
                shared_mid_pts,
                ([0, 1], [2, 3], [4, 5]),
                ((1, 0), (0, 0), (0, 0), (-1, 0)),  # type: ignore[arg-type]
            )
        with self.assertRaises(ValueError):
            verifier.verify_farkas_triple(pts, ([0, 2], [1, 3], [0, 3]), ((-1, 0), (1, 0)))  # type: ignore[arg-type]

    def test_bounds_and_parabola_capacity(self) -> None:
        self.assertEqual(verifier.universal_lower_bound(2, 3, 1), 12)
        self.assertEqual(verifier.universal_lower_bound(3, 3, 1), 14)
        self.assertEqual(verifier.universal_lower_bound(2, 4, 1), 16)
        self.assertEqual(verifier.universal_lower_bound(2, 3, 2), 15)
        self.assertEqual(verifier.bereg_haghpanah_planar_bound(3, 1), 10)
        self.assertEqual(verifier.bereg_haghpanah_planar_bound(4, 1), 13)
        self.assertEqual(verifier.bereg_haghpanah_planar_bound(3, 2), 13)
        self.assertEqual(verifier.mulzer_stein_lifted_bound(3, 3, 1), 12)

        res = verifier.verify_bounds_and_parabola_capacity(10, 25, 25)
        self.assertEqual(res["triples_compared"], 9 * 23 * 25)
        self.assertEqual(res["capacity_pairs_passing"], 23 * 25 - 1)
        self.assertEqual(res["capacity_exceptions"], 1)
        self.assertEqual(res["parabola_faces_certified"], 24)

        # Invalid domain and empty-range negative controls.
        for bad in ((1, 3, 1), (2, 2, 1), (2, 3, 0), (True, 3, 1)):
            with self.assertRaises(ValueError):
                verifier.universal_lower_bound(*bad)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            verifier.verify_bounds_and_parabola_capacity(1, 25, 25)
        with self.assertRaises(ValueError):
            verifier.verify_bounds_and_parabola_capacity(10, 2, 25)
        with self.assertRaises(ValueError):
            verifier.verify_bounds_and_parabola_capacity(10, 25, 0)

    def test_spatial_witness_lifting_and_cli(self) -> None:
        res = verifier.verify_spatial_lifting_and_witness()
        self.assertEqual(res["spatial_witness_quadruples"], 715)
        self.assertEqual(res["lifted_partitions_certified"], 20)
        self.assertEqual(res["perturbed_lifted_quadruples"], 715)

        # Coplanar quadruple fails 3D general position.
        with self.assertRaises(ValueError):
            verifier.verify_general_position_spatial([(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0)])

        # Missing apex-free part or non-positive apex z fails lifting.
        pts3 = [(0, 0, 0), (10, 0, 0), (0, 10, 0), (1, 1, 10), (2, 2, 0)]
        with self.assertRaises(ValueError):
            verifier.lift_planar_farkas_to_spatial(pts3, ([0], [1], [2]), ([3], [3], [3]), ((-1, 0), (1, 0), (0, 0)))
        with self.assertRaises(ValueError):
            verifier.lift_planar_farkas_to_spatial(pts3, ([0], [1], [2]), ([], [4], []), ((-1, 0), (1, 0), (0, 0)))

        # CLI main returns 0 cleanly.
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = verifier.main()
        self.assertEqual(code, 0)
        self.assertIn("28501 3-partitions certified", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
