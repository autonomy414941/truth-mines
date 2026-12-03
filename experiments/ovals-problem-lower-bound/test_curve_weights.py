#!/usr/bin/env python3
"""Tests for curve_weights.py.  They need numpy and are skipped without it."""

import random
import unittest
from math import cos, pi

try:
    import numpy as np

    import curve_weights as cw
except ImportError:
    np = None


def trapezoid(values, step):
    return float(np.sum((values[1:] + values[:-1]) / 2) * step)


@unittest.skipIf(np is None, "numpy is not installed")
class CurveWeightTests(unittest.TestCase):
    def test_circle_has_eigenvalue_one_and_both_weights_equal_one(self):
        circle = cw.Curve(lambda theta: np.ones_like(theta))
        self.assertAlmostEqual(cw.lowest_eigenvalue(circle, points=400), 1.0, places=9)
        self.assertAlmostEqual(cw.two_arc_weight_minimum(circle, directions=12, nodes=2000), 1.0, places=6)
        self.assertAlmostEqual(float(np.abs(cw.half_angle_excess(circle, points=12, nodes=2000)).max()), 0.0, places=6)

    def test_centrally_symmetric_curve_has_both_weights_equal_one(self):
        ellipse_like = cw.Curve(cw.trigonometric({2: (0.4, 0.1), 4: (0.1, 0)}))
        self.assertAlmostEqual(cw.two_arc_weight_minimum(ellipse_like, directions=24, nodes=2000), 1.0, places=5)
        excess = cw.half_angle_excess(ellipse_like, points=24, nodes=2000)
        self.assertAlmostEqual(float(np.abs(excess).max()), 0.0, places=5)

    def test_weights_of_a_three_lobed_curve_match_the_table_and_stay_below_the_eigenvalue(self):
        curve = cw.Curve(cw.trigonometric({3: (0.5, 0)}))
        eigenvalue = cw.lowest_eigenvalue(curve)
        two_arc = cw.two_arc_weight_minimum(curve)
        half_angle = 1 + float(cw.half_angle_excess(curve).min())
        self.assertAlmostEqual(eigenvalue, 1.08253, places=4)
        self.assertAlmostEqual(two_arc, 0.98049, places=4)
        self.assertAlmostEqual(half_angle, 1.02476, places=4)
        self.assertLess(two_arc, half_angle)
        self.assertLess(half_angle, eigenvalue)

    def test_projective_parameter_raises_the_half_angle_weight_of_an_elongated_curve(self):
        curve = cw.Curve(cw.trigonometric({2: (0.3, 0), 3: (0.05, 0)}))
        in_arc_length = float(cw.half_angle_excess(curve).min())
        in_frame = float(cw.half_angle_excess(curve, frame=(0.367, pi / 2)).min())
        self.assertLess(in_arc_length, 0.0)
        self.assertGreater(in_frame, 0.0)

    def test_half_angle_hardy_inequality_holds_with_equality_for_the_ground_state(self):
        rng = random.Random(7)
        for length in (1.0, 3.0, 4.5, 6.0):
            a = np.linspace(0.0, length, 200001)
            step = a[1] - a[0]
            h = np.sin(a / 2) * np.sin((length - a) / 2)
            h_prime = (np.cos(a / 2) * np.sin((length - a) / 2) - np.sin(a / 2) * np.cos((length - a) / 2)) / 2
            for trial in range(4):
                c1, c2 = (0.0, 0.0) if trial == 0 else (rng.uniform(-1, 1), rng.uniform(-1, 1))
                factor = 1 + c1 * a + c2 * a * a
                f = h * factor
                f_prime = h_prime * factor + h * (c1 + 2 * c2 * a)
                energy = trapezoid(f_prime**2 - f**2, step)
                weighted = cos(length / 2) * trapezoid(h * factor**2 / 2, step)  # f^2 / (2h)
                self.assertGreaterEqual(energy, weighted - 1e-7)
                if trial == 0:
                    self.assertAlmostEqual(energy, weighted, places=7)

    def test_projective_parameter_has_length_two_pi_and_solves_the_pinney_equation(self):
        parameter, eta_squared = cw._projective_parameter((0.7, 0.3))
        self.assertAlmostEqual(float(parameter(2 * pi) - parameter(0.0)), 2 * pi, places=9)
        s = np.linspace(0.0, 2 * pi, 20001)
        step = s[1] - s[0]
        eta = np.sqrt(eta_squared(s))
        second = (eta[2:] - 2 * eta[1:-1] + eta[:-2]) / step**2
        residual = second + eta[1:-1] - eta[1:-1] ** -3
        self.assertLess(float(np.abs(residual).max()), 1e-5)

    def test_projective_parameter_with_a_very_large_coefficient_stays_finite(self):
        curve = cw.Curve(cw.trigonometric({3: (0.3, 0)}))
        excess = cw.half_angle_excess(curve, frame=(1e8, 0.0), points=12, nodes=500)
        self.assertTrue(bool(np.isfinite(excess).all()))

    def test_vertex_limit_of_the_half_angle_weight_is_negative_for_one_edge_of_a_scalene_triangle(self):
        triangle = [(4, 0), (1, 1), (-5, -1)]
        self.assertAlmostEqual(cw.vertex_pole_coefficient(triangle, 0), -0.0076733802, places=9)
        self.assertGreater(cw.vertex_pole_coefficient(triangle, 1), 0.0)
        self.assertGreater(cw.vertex_pole_coefficient(triangle, 2), 0.0)
        equilateral = [(1, 0), (-0.5, 3**0.5 / 2), (-0.5, -(3**0.5) / 2)]
        self.assertAlmostEqual(cw.vertex_pole_coefficient(equilateral, 0), 3 / (4 * pi), places=9)

    def test_half_angle_weight_is_negative_just_after_the_smoothed_vertex_of_that_triangle(self):
        curve = cw.Curve(cw.smoothed_polygon([(4, 0), (1, 1), (-5, -1)], 20000), samples=1000000)
        vertex = float(curve.arc_length(2 * pi - 1.472))
        excess = cw.half_angle_excess(curve, nodes=200000, positions=vertex + np.array([3e-3, 1e-3]))
        self.assertAlmostEqual(1 + float(excess[0]), -0.74, places=2)
        self.assertAlmostEqual(1 + float(excess[1]), -4.13, places=2)

    def test_curves_that_do_not_close_or_are_not_convex_are_rejected(self):
        with self.assertRaises(ValueError):
            cw.trigonometric({1: (0.2, 0)})
        with self.assertRaises(ValueError):
            cw.Curve(lambda theta: 1 + 0.2 * np.cos(theta))
        with self.assertRaises(ValueError):
            cw.Curve(lambda theta: 1 + 1.5 * np.cos(2 * theta))


if __name__ == "__main__":
    unittest.main()
