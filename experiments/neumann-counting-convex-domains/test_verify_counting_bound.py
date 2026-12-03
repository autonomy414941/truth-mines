"""Unit tests for verify_counting_bound.py. Run from the repository root:

    python3 -O -B -m unittest discover -s experiments/neumann-counting-convex-domains -v
"""
import contextlib
import io
import math
import sys
import unittest
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import verify_counting_bound as v  # noqa: E402


class ConstantTests(unittest.TestCase):
    def test_first_zero_in_dimension_three_is_pi(self):
        self.assertAlmostEqual(v.first_zero(3), math.pi, places=12)

    def test_first_zero_in_dimension_two_is_the_zero_of_j0(self):
        self.assertAlmostEqual(v.first_zero(2), 2.404825557695773, places=12)

    def test_first_zero_refuses_dimensions_where_floats_lose_the_zero(self):
        self.assertAlmostEqual(v.first_zero(40), 24.3382496, places=6)
        with self.assertRaises(ValueError):
            v.first_zero(100)

    def test_exact_sign_changes_at_the_first_zero(self):
        width = Fraction(1, 10 ** 9)
        for dimension in (2, 3, 7, 40):
            zero = Fraction(v.first_zero(dimension))
            self.assertEqual(v.profile_sign(dimension, zero - width), 1)
            self.assertEqual(v.profile_sign(dimension, zero + width), -1)

    def test_exact_sign_is_positive_below_two_sqrt_of_the_order_plus_one(self):
        self.assertEqual(v.profile_sign(100, Fraction(14)), 1)
        self.assertEqual(v.profile_sign(3, Fraction(22, 7)), -1)

    def test_profile_is_positive_at_the_bound_from_the_cube_in_high_dimensions(self):
        for dimension in (100, 200):
            point = Fraction(math.ceil(math.pi * math.sqrt(dimension) / 2 * 10 ** 6), 10 ** 6)
            self.assertEqual(v.profile_sign(dimension, point), 1)

    def test_first_zero_is_at_least_the_bound_from_the_cube(self):
        for dimension in (2, 3, 10, 40):
            self.assertGreaterEqual(v.first_zero(dimension), math.pi * math.sqrt(dimension) / 2)

    def test_gain_in_dimension_three_is_one_over_287(self):
        self.assertAlmostEqual(v.gain(3), 1 / 287, places=15)
        self.assertAlmostEqual((1 + v.gain(3)) * 2 / 5, 0.4 * 288 / 287, places=15)

    def test_margin_for_one_eigenvalue_is_two_in_the_plane(self):
        self.assertAlmostEqual(math.exp(v.log_single_eigenvalue_margin(2)), 2.0, places=12)
        self.assertAlmostEqual(math.exp(v.log_single_eigenvalue_margin(4)), 16 / 3, places=12)


class SpectrumTests(unittest.TestCase):
    def test_unit_cube_starts_with_the_known_values(self):
        cube = v.box((1, 1, 1), Fraction(4))
        self.assertEqual(list(cube.spectrum), [0, 1, 1, 1, 2, 2, 2, 3, 4, 4, 4])

    def test_box_counts_each_lattice_point_once(self):
        thin = v.box((1, Fraction(1, 2)), Fraction(5))
        self.assertEqual(list(thin.spectrum), [0, 1, 4, 4, 5])

    def test_right_isosceles_triangle_has_one_eigenvalue_for_each_pair(self):
        triangle = v.right_isosceles_prism(1, None, Fraction(9))
        self.assertEqual(list(triangle.spectrum), [0, 1, 2, 4, 5, 8, 9])
        self.assertEqual(triangle.volume, 0.5)

    def test_prism_adds_the_modes_of_the_height(self):
        prism = v.right_isosceles_prism(1, Fraction(1, 2), Fraction(5))
        self.assertEqual(list(prism.spectrum), [0, 1, 2, 4, 4, 5, 5])

    def test_unit_ball_has_a_triple_second_eigenvalue(self):
        ball = v.unit_ball(4.0)
        root = 2.0815759778181
        self.assertEqual(ball.spectrum[0], 0.0)
        for value in ball.spectrum[1:4]:
            self.assertAlmostEqual(value, root ** 2 / math.pi ** 2, places=9)
        self.assertAlmostEqual(ball.spectrum[4], 3.3420936578747 ** 2 / math.pi ** 2, places=9)

    def test_disjoint_copies_repeat_every_eigenvalue(self):
        copies = v.disjoint_copies(v.box((1, 1), Fraction(2)), 3)
        self.assertEqual(list(copies.spectrum), [0] * 3 + [1] * 6 + [2] * 3)


class ProofStepTests(unittest.TestCase):
    def setUp(self):
        self.needle = v.box((1, Fraction(1, 9), Fraction(1, 10)), Fraction(600))
        self.cube = v.box((1, 1, 1), Fraction(40))

    def test_riesz_inequality_holds_on_a_cube(self):
        self.assertEqual(v.riesz_violations(self.cube), [])

    def test_riesz_check_reports_a_spectrum_with_too_few_eigenvalues(self):
        sparse = v.Domain("one eigenvalue only", 3, 1.0, (Fraction(0),), 50.0)
        self.assertEqual(v.riesz_violations(sparse), [50.0])

    def test_doubling_holds_with_144_and_fails_with_4_on_a_needle(self):
        self.assertEqual(v.doubling_violations(self.needle, 144), [])
        self.assertIn(2, v.doubling_violations(self.needle, 4))

    def test_growth_lemma_holds_on_convex_domains(self):
        for domain in (self.needle, self.cube, v.unit_ball(9.0)):
            self.assertEqual(v.growth_violations(domain, v.ratio_for(domain)), [])

    def test_growth_lemma_fails_on_disjoint_cubes(self):
        copies = v.disjoint_copies(self.cube, 5)
        self.assertTrue(v.growth_violations(copies, v.ratio_for(copies)))

    def test_distribution_bounds_hold_on_convex_domains(self):
        for domain in (self.needle, self.cube, v.unit_ball(9.0)):
            self.assertEqual(v.distribution_violations(domain), [])

    def test_distribution_bounds_fail_on_disjoint_cubes(self):
        self.assertIn((2, 6), v.distribution_violations(v.disjoint_copies(self.cube, 5)))

    def test_lower_distribution_bound_fails_on_many_equal_eigenvalues(self):
        equal = v.Domain("made-up list", 3, 1.0, (0.0,) + (1.0,) * 800, 1.0)
        bad = v.distribution_violations(equal)
        self.assertIn((2, 801), bad)
        self.assertNotIn((2, 700), bad)

    def test_least_count_ratio_of_the_unit_interval_squared(self):
        square = v.box((1, 1), Fraction(1))
        self.assertAlmostEqual(v.least_count_ratio(square), 1 / (math.pi / 4), places=12)

    def test_packing_and_partition_counts_agree_with_the_spectrum_of_boxes(self):
        for domain in (self.needle, self.cube, v.box((3, 2), Fraction(60))):
            self.assertEqual(v.packing_violations(domain), [])
            self.assertEqual(v.partition_violations(domain), [])

    def test_partition_check_reports_a_spectrum_with_too_many_eigenvalues(self):
        crowded = v.disjoint_copies(v.box((1, 1), Fraction(30)), 40)
        crowded = v.Domain(crowded.name, 2, 1.0, crowded.spectrum, crowded.bound, (Fraction(1), Fraction(1)))
        self.assertTrue(v.partition_violations(crowded))


class GeometricStepTests(unittest.TestCase):
    def test_doubled_points_of_a_triangle_are_separated(self):
        corners = [(0.0, 0.0), (3.0, 0.0), (1.5, 3.0 * math.sqrt(3) / 2)]
        doubled = v.doubled_points(corners, 1.0)
        self.assertEqual(len(doubled), 6)
        self.assertTrue(v.is_separated(doubled, 1.0))

    def test_two_points_closer_than_three_gaps_give_a_close_pair(self):
        doubled = v.doubled_points([(0.0, 0.0), (2.5, 0.0)], 1.0)
        self.assertFalse(v.is_separated(doubled, 1.0))

    def test_random_trials_produce_points(self):
        used, made = v.geometric_step_trials(seed=7, trials=20)
        self.assertGreater(used, 0)
        self.assertGreaterEqual(made, 4 * used)


class SlabTests(unittest.TestCase):
    def test_whole_ball_and_half_ball_have_quotient_one(self):
        self.assertAlmostEqual(v.slab_quotient(2.0, 2.0), 1.0, places=6)
        self.assertAlmostEqual(v.slab_quotient(0.0, 2.0), 1.0, places=6)

    def test_slab_through_the_centre_has_quotient_below_one(self):
        self.assertLess(v.slab_quotient(0.3, 2.0), 0.9)
        self.assertLess(v.slab_quotient(0.05, 0.05), 0.6)

    def test_half_space_that_misses_the_centre_has_quotient_above_one(self):
        self.assertGreater(v.slab_quotient(-0.2, 2.0), 1.3)

    def test_slab_that_misses_the_centre_can_have_quotient_below_one(self):
        self.assertAlmostEqual(v.slab_quotient(-1 / 6, 1 / 3), 0.75622, places=4)


class ScriptTests(unittest.TestCase):
    def test_main_passes(self):
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            self.assertEqual(v.main(), 0)
        self.assertIn("all checks passed", output.getvalue())


if __name__ == "__main__":
    unittest.main()
