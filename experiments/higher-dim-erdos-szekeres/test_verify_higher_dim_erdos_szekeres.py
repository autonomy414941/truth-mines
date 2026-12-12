#!/usr/bin/env python3
"""Unit tests for the exact spatial and higher-dimensional Erdos-Szekeres verifier."""
from __future__ import annotations

import contextlib
import io
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_higher_dim_erdos_szekeres as verifier  # noqa: E402


class TestHigherDimErdosSzekeresVerifier(unittest.TestCase):
    def test_all_six_witnesses(self) -> None:
        for fn, pts, n_pts, dim, k, simplices, min_det, certs, subsets, cover_size in (
            (verifier.verify_five_dim_nine_gon_witness, verifier.FIVE_DIM_TWELVE_POINTS, 12, 5, 9, 924, 462936000, 156, 220, 41),
            (verifier.verify_four_dim_eight_gon_witness, verifier.FOUR_DIM_TWELVE_POINTS, 12, 4, 8, 792, 822703309656664389, 251, 495, 64),
            (verifier.verify_spatial_seven_gon_witness, verifier.SPATIAL_TWELVE_POINTS, 12, 3, 7, 495, 120, 248, 792, 84),
            (verifier.verify_spatial_eight_gon_witness, verifier.SPATIAL_SIXTEEN_POINTS, 16, 3, 8, 1820, 624087, 1148, 12870, 263),
            (verifier.verify_spatial_nine_gon_witness, verifier.SPATIAL_NINETEEN_POINTS, 19, 3, 9, 3876, 33888, 3331, 92378, 385),
            (verifier.verify_spatial_ten_gon_witness, verifier.SPATIAL_TWENTY_POINTS, 20, 3, 10, 4845, 33888, 3331, 184756, 385),
        ):
            res = fn()
            self.assertEqual(res["points"], n_pts)
            self.assertEqual(res["dim"], dim)
            self.assertEqual(res["subset_size"], k)
            self.assertEqual(res["simplices_checked"], simplices)
            self.assertEqual(res["min_abs_det"], min_det)
            self.assertEqual(res["certificates_verified"], certs)
            self.assertEqual(res["subsets_checked"], subsets)
            self.assertEqual(res["greedy_cover_size"], cover_size)
            check_pts = pts[:19] if n_pts == 20 else pts
            for cert in res["greedy_cover"]:  # type: ignore[attr-defined]
                self.assertGreater(verifier.verify_barycentric_certificate(check_pts, dim, cert), 0)

    def test_exact_determinant_positive_and_negative_controls(self) -> None:
        self.assertEqual(verifier.exact_determinant([[7]]), 7)
        self.assertEqual(verifier.exact_determinant([[0, 2, 1], [3, 0, 4], [1, 5, 0]]), 23)
        self.assertEqual(verifier.exact_determinant([[1, 2, 3], [2, 4, 6], [7, 8, 9]]), 0)
        for bad_matrix in ([], [[1, 2]], [[1, 2], [3]], [[1.0, 0], [0, 1]], [[True, 0], [0, 1]]):
            with self.assertRaises(ValueError):
                verifier.exact_determinant(bad_matrix)  # type: ignore[arg-type]

    def test_barycentric_certificate_checker_and_negative_controls(self) -> None:
        square_with_center = ((0, 0), (6, 0), (0, 6), (2, 2))
        valid = verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=(1, 1, 1))
        self.assertEqual(verifier.verify_barycentric_certificate(square_with_center, 2, valid), 3)

        bad_certs = (
            verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=(0, 1, 1)),
            verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=(-1, 2, 2)),
            verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=(1, 1)),
            verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=(1, 1, 1, 1)),
            verifier.BarycentricCertificate(simplex=(0, 1), interior=3, weights=(1, 1, 1)),
            verifier.BarycentricCertificate(simplex=(0, 0, 2), interior=3, weights=(1, 1, 1)),
            verifier.BarycentricCertificate(simplex=(0, 1, 3), interior=3, weights=(1, 1, 1)),
            verifier.BarycentricCertificate(simplex=(0, 1, 9), interior=3, weights=(1, 1, 1)),
            verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=-1, weights=(1, 1, 1)),
            verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=(2, 1, 1)),
            verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=(1.0, 1, 1)),  # type: ignore[arg-type]
            verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=(True, 1, 1)),  # type: ignore[arg-type]
        )
        for bad in bad_certs:
            with self.assertRaises(ValueError):
                verifier.verify_barycentric_certificate(square_with_center, 2, bad)

        class SpoofedInt(int):
            def __mul__(self, other: object) -> float:
                return 2.0

        class LyingTuple(tuple[int, ...]):
            def __len__(self) -> int:
                return 3

        with self.assertRaises(ValueError):
            verifier.exact_determinant([[SpoofedInt(1)]])
        with self.assertRaises(ValueError):
            verifier.verify_barycentric_certificate(
                ((0, 0), (2, 0), (0, 2), (2, 2)),
                2,
                verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=(SpoofedInt(1), 1, 1)),
            )
        with self.assertRaises(ValueError):
            verifier.verify_barycentric_certificate(
                ((0, 0), (2, 0), (0, 2), (1, 0)),
                2,
                verifier.BarycentricCertificate(simplex=(0, 1, 2), interior=3, weights=LyingTuple((1, 1))),
            )

    def test_general_position_and_convex_moment_curve_negative_controls(self) -> None:
        coplanar_3d = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1))
        with self.assertRaises(ValueError):
            verifier.verify_general_position(coplanar_3d, 3)

        moment_5d = tuple((t, t**2, t**3, t**4, t**5) for t in range(1, 13))
        dets_5d, _ = verifier.verify_general_position(moment_5d, 5)
        self.assertEqual(len(dets_5d), 924)
        with self.assertRaises(ValueError):
            verifier.verify_five_dim_nine_gon_witness(moment_5d)

        moment_4d = tuple((t, t**2, t**3, t**4) for t in range(1, 13))
        dets_4d, _ = verifier.verify_general_position(moment_4d, 4)
        self.assertEqual(len(dets_4d), 792)
        with self.assertRaises(ValueError):
            verifier.verify_four_dim_eight_gon_witness(moment_4d)

        moment_3d_16 = tuple((t, t**2, t**3) for t in range(1, 17))
        dets_3d_16, _ = verifier.verify_general_position(moment_3d_16, 3)
        self.assertEqual(len(dets_3d_16), 1820)
        with self.assertRaises(ValueError):
            verifier.verify_spatial_eight_gon_witness(moment_3d_16)

        with self.assertRaises(ValueError):
            verifier.verify_five_dim_nine_gon_witness(verifier.FIVE_DIM_TWELVE_POINTS[:11])
        with self.assertRaises(ValueError):
            verifier.verify_four_dim_eight_gon_witness(verifier.FOUR_DIM_TWELVE_POINTS[:11])
        with self.assertRaises(ValueError):
            verifier.verify_spatial_seven_gon_witness(verifier.SPATIAL_TWELVE_POINTS[:11])
        with self.assertRaises(ValueError):
            verifier.verify_spatial_eight_gon_witness(verifier.SPATIAL_SIXTEEN_POINTS[:15])
        with self.assertRaises(ValueError):
            verifier.verify_spatial_nine_gon_witness(verifier.SPATIAL_NINETEEN_POINTS[:18])
        with self.assertRaises(ValueError):
            verifier.verify_spatial_ten_gon_witness(verifier.SPATIAL_TWENTY_POINTS[:19])
        with self.assertRaises(ValueError):
            verifier.verify_no_convex_k_gon(verifier.FIVE_DIM_TWELVE_POINTS, dim=5, subset_size=6)
        with self.assertRaises(ValueError):
            verifier.verify_general_position(((0, 0), (0, 0), (1, 0)), 2)
        with self.assertRaises(ValueError):
            verifier.verify_general_position(((0.0, 0), (1, 0), (0, 1)), 2)  # type: ignore[arg-type]

    def test_cli_main(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            code = verifier.main()
        self.assertEqual(code, 0)
        output = buf.getvalue()
        self.assertIn("924/924 simplices nonzero", output)
        self.assertIn("792/792 simplices nonzero", output)
        self.assertIn("495/495 simplices nonzero", output)
        self.assertIn("1820/1820 simplices nonzero", output)
        self.assertIn("3876/3876 simplices nonzero", output)
        self.assertIn("4845/4845 simplices nonzero", output)


if __name__ == "__main__":
    unittest.main()
