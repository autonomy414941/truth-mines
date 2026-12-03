#!/usr/bin/env python3
"""Tests for certify_pointwise_weight.py.  Run with `python3 -B -m unittest` in this directory."""

import math
import random
import unittest
from fractions import Fraction

import certify_pointwise_weight as cert

T1 = float(cert.BASE_ANGLE)
T2 = float(cert.CAP_ANGLE)


def sin_squared_integral(v):
    return v / 2 - math.sin(2 * v) / 4


def simpson(f, a, b, n=20000):
    h = (b - a) / n
    total = f(a) + f(b)
    for i in range(1, n):
        total += (4 if i % 2 else 2) * f(a + i * h)
    return total * h / 3


def profile_parts():
    """Floating-point r, C and value of the profile of primal_upper_bound(), from the closed formulas."""
    r = math.sin(T1) ** (1 / 3)
    middle = simpson(lambda t: math.sin(t) ** (4 / 3), T1, T2)
    closure = r * (1 - math.cos(T1)) + middle + 2 * r * math.cos(T2)
    energy = sin_squared_integral(T1) / r**2 + middle + (math.pi / 4 - sin_squared_integral(T2)) / (4 * r**2)
    return r, math.pi / closure, 4 * energy * closure**2 / math.pi


def polygon_weight(directions, lengths, beta):
    """W = 2 pi int_0^pi sin(t)^2 / l(beta - t)^2 dt for a polygon given by its edges.

    l(alpha) is the total length of the edges whose direction lies in [alpha, alpha + pi).
    """
    two_pi = 2 * math.pi
    breaks = {0.0, math.pi}
    for theta in directions:
        for shift in (0.0, math.pi):
            t = (beta - theta + shift) % two_pi
            if 0 < t < math.pi:
                breaks.add(t)
    breaks = sorted(breaks)
    total = 0.0
    for a, b in zip(breaks, breaks[1:]):
        alpha = beta - (a + b) / 2
        length = sum(m for theta, m in zip(directions, lengths) if (theta - alpha) % two_pi < math.pi)
        total += (sin_squared_integral(b) - sin_squared_integral(a)) / length**2
    return two_pi * total


def random_polygon(rng, edges):
    """Edge directions and lengths of a random convex polygon of perimeter 2 pi."""
    vectors = [(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(edges - 1)]
    vectors.append((-sum(v[0] for v in vectors), -sum(v[1] for v in vectors)))
    lengths = [math.hypot(*v) for v in vectors]
    scale = 2 * math.pi / sum(lengths)
    return [math.atan2(v[1], v[0]) for v in vectors], [m * scale for m in lengths]


def near_extremal_polygon(pieces=4000):
    """Polygon that approximates the profile of primal_upper_bound(); its apex direction is 0."""
    r = math.sin(T1) ** (1 / 3)
    middle = simpson(lambda t: math.sin(t) ** (4 / 3), T1, T2)
    c = math.pi / (r * (1 - math.cos(T1)) + middle + 2 * r * math.cos(T2))
    directions, lengths = [], []
    for j in range(pieces):
        u0 = T1 + (T2 - T1) * j / pieces
        u1 = T1 + (T2 - T1) * (j + 1) / pieces
        directions.append((u0 + u1) / 2)
        lengths.append(c * (math.sin(u1) ** (1 / 3) - math.sin(u0) ** (1 / 3)))
    directions.append(T2)
    lengths.append(2 * c * r - c * math.sin(T2) ** (1 / 3))
    leg = list(zip(directions, lengths))
    base = 2 * sum(m * math.cos(u) for u, m in leg)  # closes the polygon
    edges = [(u, m) for u, m in leg] + [(-u, m) for u, m in leg] + [(math.pi, base)]
    scale = 2 * math.pi / sum(m for _, m in edges)
    return [u for u, _ in edges], [m * scale for _, m in edges]


def band_function(t1, t2, u):
    """G(u) = int_0^u p + cos(u) for the weight p of the certificate, in closed form."""
    s1, s2 = math.sin(t1), math.sin(t2)
    q_t1 = sin_squared_integral(t1) / s1
    q_t2 = q_t1 + math.cos(t1) - math.cos(t2)
    q_mirror_t2 = q_t2 + (sin_squared_integral(math.pi - t2) - sin_squared_integral(t2)) / s2
    q_mirror_t1 = q_mirror_t2 + math.cos(math.pi - t2) - math.cos(math.pi - t1)
    if u <= t1:
        q = sin_squared_integral(u) / s1
    elif u <= t2:
        q = q_t1 + math.cos(t1) - math.cos(u)
    elif u <= math.pi - t2:
        q = q_t2 + (sin_squared_integral(u) - sin_squared_integral(t2)) / s2
    elif u <= math.pi - t1:
        q = q_mirror_t2 + math.cos(math.pi - t2) - math.cos(u)
    else:
        q = q_mirror_t1 + (sin_squared_integral(u) - sin_squared_integral(math.pi - t1)) / s1
    return q + math.cos(u)


class EnclosureTests(unittest.TestCase):
    def test_elementary_enclosures_contain_the_float_values(self):
        for x in (Fraction(1, 7), Fraction(619, 5000), Fraction(3, 2), Fraction(282969, 100000)):
            for enclosure, reference in ((cert.sin_enclosure, math.sin), (cert.cos_enclosure, math.cos)):
                interval = enclosure(x)
                self.assertLessEqual(float(interval.lo), reference(float(x)) + 1e-15)
                self.assertGreaterEqual(float(interval.hi), reference(float(x)) - 1e-15)
                self.assertLess(interval.hi - interval.lo, Fraction(1, 10**28))
        pi = cert.pi_enclosure()
        self.assertTrue(pi.lo < Fraction(314159265358979323846264338328, 10**29) < pi.hi)
        self.assertLess(pi.hi - pi.lo, Fraction(1, 10**27))

    def test_cube_root_enclosure_brackets_the_root(self):
        for value in (Fraction(2), Fraction(1, 8), Fraction(123456789, 10**9)):
            root = cert.cube_root(cert.Interval(value))
            self.assertLessEqual(root.lo**3, value)
            self.assertGreaterEqual(root.hi**3, value)
            self.assertLess(root.hi - root.lo, Fraction(1, 10**28))

    def test_integral_enclosure_contains_a_simpson_value(self):
        for a, b in ((Fraction(1, 10), Fraction(1, 2)), (Fraction(2, 5), Fraction(7, 10)), (T1, T2)):
            a, b = Fraction(a).limit_denominator(10**6), Fraction(b).limit_denominator(10**6)
            interval = cert.integral_sin_four_thirds(a, b)
            reference = simpson(lambda t: math.sin(t) ** (4 / 3), float(a), float(b))
            self.assertLess(float(interval.lo), reference + 1e-12)
            self.assertGreater(float(interval.hi), reference - 1e-12)
            self.assertLess(float(interval.hi - interval.lo), 2e-7)

    def test_hoelder_enclosure_contains_the_gamma_function_value(self):
        hoelder = cert.hoelder_constant()
        closed_form = math.sqrt(math.pi) / 2 * (math.gamma(7 / 6) / math.gamma(5 / 3)) ** 3
        self.assertAlmostEqual(closed_form, 0.9618316523, places=9)
        self.assertLess(float(hoelder.lo), closed_form)
        self.assertGreater(float(hoelder.hi), closed_form)


class CertificateTests(unittest.TestCase):
    def test_certified_bounds_bracket_the_value_of_the_explicit_profile(self):
        lower = cert.dual_lower_bound()
        upper = cert.primal_upper_bound()
        self.assertGreater(lower, Fraction(9622182, 10**7))
        self.assertLess(upper, Fraction(9622185, 10**7))
        self.assertGreater(lower, cert.hoelder_constant().hi)
        _, _, value = profile_parts()
        self.assertAlmostEqual(value, 0.9622183981, places=9)
        self.assertTrue(0 < value - float(lower) < 2.5e-7)
        self.assertTrue(0 < float(upper) - value < 2.5e-7)

    def test_explicit_profile_has_the_lengths_stated_in_the_readme(self):
        r, c, _ = profile_parts()
        leg = c * r
        self.assertAlmostEqual(leg, 1.7175, places=4)
        self.assertAlmostEqual(2 * math.pi - 2 * leg, 2.8482, places=4)
        self.assertLess(leg, 2 * math.pi / 3)
        self.assertAlmostEqual((2 * c * r - c * math.sin(T2) ** (1 / 3)) * 1e6, 9.08, places=2)

    def test_certificate_with_short_plateaus_stays_just_below_the_hoelder_constant(self):
        weak = cert.dual_lower_bound(Fraction(1, 1000), Fraction(3, 2))
        self.assertLess(weak, cert.hoelder_constant().hi)
        self.assertGreater(weak, Fraction(9615, 10**4))

    def test_printed_decimals_round_in_the_requested_direction(self):
        self.assertEqual(cert.decimal(Fraction(1, 3), 4, False), "0.3333")
        self.assertEqual(cert.decimal(Fraction(1, 3), 4, True), "0.3334")
        self.assertEqual(cert.decimal(Fraction(-1, 3), 4, False), "-0.3334")
        self.assertEqual(cert.decimal(Fraction(5, 2), 2, True), "2.50")

    def test_arguments_outside_the_supported_range_are_rejected(self):
        with self.assertRaises(ValueError):
            cert.Interval(2) ** -1
        with self.assertRaises(ValueError):
            cert.dual_lower_bound(Fraction(1, 10**31), Fraction(1))
        with self.assertRaises(ValueError):
            cert.primal_upper_bound(Fraction(149, 100), Fraction(3, 2))

    def test_band_constant_is_the_maximum_of_the_band_function(self):
        for t1, t2 in ((T1, T2), (0.1238, 1.40), (0.1238, 1.43), (0.05, 1.2), (0.3, 1.5)):
            k, m = cert.certificate_parts(Fraction(t1).limit_denominator(10**6), Fraction(t2).limit_denominator(10**6))
            grid = [math.pi * i / 20000 for i in range(20001)] + [t1, t2, math.pi - t2, math.pi - t1]
            values = [band_function(t1, t2, u) for u in grid]
            band = max(1.0, float(m.hi))
            total = band_function(t1, t2, math.pi) + 1.0  # int_0^pi p
            self.assertAlmostEqual(max(values), band, places=6)
            self.assertAlmostEqual(min(values), total - band, places=6)
            x = 2 * float(k.lo)
            self.assertAlmostEqual(
                x,
                simpson(lambda t: (math.sin(t) * self._weight(t1, t2, t)) ** (2 / 3), 1e-12, math.pi - 1e-12),
                places=6,
            )

    @staticmethod
    def _weight(t1, t2, t):
        t = min(t, math.pi - t)
        if t <= t1:
            return math.sin(t) ** 2 / math.sin(t1)
        if t <= t2:
            return math.sin(t)
        return math.sin(t) ** 2 / math.sin(t2)

    def test_profile_that_is_not_monotone_is_rejected(self):
        with self.assertRaises(ValueError):
            cert.primal_upper_bound(Fraction(1, 10), Fraction(3, 2))


class PolygonTests(unittest.TestCase):
    def test_regular_polygons_with_an_even_number_of_edges_have_weight_one(self):
        for edges in (4, 6, 10):
            directions = [2 * math.pi * i / edges for i in range(edges)]
            lengths = [2 * math.pi / edges] * edges
            for beta in (0.1, 1.0, 2.5):
                self.assertAlmostEqual(polygon_weight(directions, lengths, beta), 1.0, places=12)

    def test_random_convex_polygons_respect_the_certified_lower_bound(self):
        rng = random.Random(20261203)
        lower = float(cert.dual_lower_bound())
        smallest = math.inf
        for _ in range(300):
            directions, lengths = random_polygon(rng, rng.randint(3, 9))
            for _ in range(40):
                smallest = min(smallest, polygon_weight(directions, lengths, rng.uniform(0, 2 * math.pi)))
        self.assertGreaterEqual(smallest, lower)
        self.assertLess(smallest, 1.0)

    def test_near_extremal_polygon_shows_the_bound_cannot_reach_0_9623(self):
        directions, lengths = near_extremal_polygon()
        closure_x = sum(m * math.cos(u) for u, m in zip(directions, lengths))
        closure_y = sum(m * math.sin(u) for u, m in zip(directions, lengths))
        self.assertAlmostEqual(closure_x, 0.0, places=9)
        self.assertAlmostEqual(closure_y, 0.0, places=9)
        self.assertAlmostEqual(sum(lengths), 2 * math.pi, places=9)
        weight = polygon_weight(directions, lengths, 0.0)
        self.assertGreaterEqual(weight, float(cert.dual_lower_bound()))
        self.assertLess(weight, 0.9623)


if __name__ == "__main__":
    unittest.main()
