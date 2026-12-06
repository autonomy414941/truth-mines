import contextlib
import io
import unittest
from fractions import Fraction

import orbit_algebra
import verify_orbit_characters as characters
import verify_orbit_height_law as heights


def quiet(function, *arguments):
    with contextlib.redirect_stdout(io.StringIO()):
        return function(*arguments)


class OrbitAlgebraTest(unittest.TestCase):
    def test_rank_counts_independent_rows(self):
        self.assertEqual(orbit_algebra.rank([[1, 2], [2, 4], [0, 1]]), 2)
        self.assertEqual(orbit_algebra.rank([[1, 2], [2, 4]]), 1)
        self.assertEqual(orbit_algebra.rank([[0, 0], [0, 0]]), 0)
        thirds = [[Fraction(1, 3), Fraction(2, 3)], [Fraction(1, 2), Fraction(1)]]
        self.assertEqual(orbit_algebra.rank(thirds), 1)

    def test_closure_generates_the_six_permutations_of_three_letters(self):
        def compose(a, b):
            return tuple(a[b[i]] for i in range(3))

        elements = orbit_algebra.closure([(1, 0, 2), (0, 2, 1)], compose, lambda a: a)
        self.assertEqual(len(elements), 6)
        self.assertEqual(len(set(elements)), 6)

    def test_gram_matrix_uses_the_inverse_of_the_row_element(self):
        values = {0: 5, 1: 7, 2: -1}
        gram = orbit_algebra.gram_of_class_function(
            [0, 1, 2], lambda a, b: (a + b) % 3, lambda a: -a % 3, lambda a: values[a])
        self.assertEqual([gram[i][i] for i in range(3)], [5, 5, 5])
        self.assertEqual(gram[0][1], 7)
        self.assertEqual(gram[1][0], -1)


class HyperellipticCharacterTest(unittest.TestCase):
    def setUp(self):
        self.curve = characters.CURVES[0]
        self.f = self.curve["f"]
        self.group = characters.hyperelliptic_group(
            self.f, self.curve["genus"], self.curve["generators"])
        self.involution = characters.normalise(characters.m2(1, 0, 0, 1), Fraction(-1), 2)
        self.flip = characters.normalise(characters.m2(-1, 0, 0, 1), Fraction(1), 2)
        self.inversion = characters.normalise(characters.m2(0, 1, 1, 0), Fraction(1), 2)

    def test_the_curve_of_garcia_fritz_and_pasten_has_eight_automorphisms_in_the_group(self):
        self.assertEqual(len(self.group), 8)

    def test_the_hyperelliptic_involution_fixes_the_six_branch_points(self):
        self.assertEqual(characters.fixed_points(self.involution, self.f, 2), 6)
        self.assertEqual(characters.trace_on_differentials(self.involution, 2), -2)

    def test_the_map_x_to_minus_x_fixes_the_two_points_above_zero(self):
        self.assertEqual(characters.fixed_points(self.flip, self.f, 2), 2)
        self.assertEqual(characters.trace_on_differentials(self.flip, 2), 0)

    def test_the_map_x_to_one_over_x_fixes_the_two_points_above_one(self):
        self.assertEqual(characters.fixed_points(self.inversion, self.f, 2), 2)

    def test_the_map_x_to_minus_x_with_the_other_sign_fixes_the_two_points_at_infinity(self):
        other = characters.compose(self.flip, self.involution, 2)
        self.assertEqual(characters.fixed_points(other, self.f, 2), 2)

    def test_the_element_of_order_four_fixes_two_branch_points(self):
        quarter = characters.compose(self.flip, self.inversion, 2)
        self.assertNotEqual(characters.compose(quarter, quarter, 2), characters.IDENTITY)
        self.assertEqual(characters.fixed_points(quarter, self.f, 2), 2)

    def test_the_map_x_to_one_over_x_fixes_two_points_of_a_quintic_model(self):
        quintic = characters.poly(0, 1, 0, 0, 0, 1)
        self.assertTrue(characters.is_automorphism(self.inversion, quintic, 2))
        self.assertEqual(characters.fixed_points(self.inversion, quintic, 2), 2)

    def test_branch_points_at_zero_and_at_infinity_are_counted_once_each(self):
        quintic = characters.poly(0, 1, 0, 0, 0, 1)
        self.assertEqual(characters.fixed_points(self.flip, quintic, 2), 2)

    def test_a_branch_point_at_zero_is_counted_once_on_a_sextic(self):
        self.assertEqual(characters.fixed_points(self.flip, characters.poly(0, 1, 0, 0, 0, 0, 1), 2), 1)
        self.assertTrue(characters.check_branch_point_control())

    def test_the_identity_has_no_fixed_point_count(self):
        with self.assertRaises(ValueError):
            characters.fixed_points((characters.m2(2, 0, 0, 2), Fraction(8)), self.f, 2)

    def test_a_map_that_does_not_preserve_the_equation_is_refused(self):
        with self.assertRaises(ValueError):
            characters.hyperelliptic_group(self.f, 2, [(characters.m2(2, 0, 0, 1), 1)])

    def test_a_singular_matrix_is_not_an_automorphism(self):
        collapse = (characters.m2(1, 0, 0, 0), Fraction(1))
        self.assertFalse(characters.is_automorphism(collapse, characters.poly(0, 0, 0, 0, 0, 0, 1), 2))

    def test_a_map_with_factor_zero_is_not_an_automorphism(self):
        self.assertFalse(characters.is_automorphism((characters.m2(1, 0, 0, 1), Fraction(0)), self.f, 2))

    def test_an_equation_of_too_large_degree_or_zero_has_no_automorphism(self):
        identity = (characters.m2(1, 0, 0, 1), Fraction(1))
        self.assertFalse(characters.is_automorphism(identity, characters.poly(0, 0, 0, 0, 0, 0, 0, 0, 1), 2))
        self.assertFalse(characters.is_automorphism(identity, characters.poly(), 2))
        self.assertFalse(characters.is_automorphism(identity, [Fraction(0)], 2))

    def test_the_matrix_of_the_character_has_rank_four_and_eigenvalue_two(self):
        passed, summary = quiet(characters.check_hyperelliptic, self.curve)
        self.assertTrue(passed)
        self.assertEqual(summary["rank"], 4)
        self.assertEqual(summary["eigenvalues"], [(Fraction(2), 4)])
        self.assertEqual(summary["sum_chi"], 0)
        self.assertEqual(summary["constituents"], 1)
        self.assertTrue(summary["positive_semidefinite"])

    def test_constituents_with_another_spectrum_are_reported_as_a_failure(self):
        wrong = dict(self.curve, constituents=[(1, 2), (1, 2)])
        passed, _ = quiet(characters.check_hyperelliptic, wrong)
        self.assertFalse(passed)

    def test_four_characters_with_the_same_spectrum_are_reported_as_a_failure(self):
        split = [(1, 1)] * 4
        self.assertEqual(characters.predicted_spectrum(8, 2, split),
                         characters.predicted_spectrum(8, 2, self.curve["constituents"]))
        passed, _ = quiet(characters.check_hyperelliptic, dict(self.curve, constituents=split))
        self.assertFalse(passed)

    def test_the_number_of_constituents_of_characters_of_the_cyclic_group_of_order_three(self):
        def count(chi):
            return characters.number_of_constituents(
                [0, 1, 2], lambda a, b: (a + b) % 3, lambda a: -a % 3, chi)

        self.assertEqual(count(lambda a: 3 if a == 0 else 0), 3)
        self.assertEqual(count(lambda a: 2 if a == 0 else -1), 2)
        self.assertEqual(count(lambda a: 2), 1)

    def test_a_multiplicity_zero_is_refused(self):
        with self.assertRaises(ValueError):
            characters.predicted_spectrum(8, 2, [(2, 0)])

    def test_the_spectrum_predicted_from_two_characters_of_degree_one(self):
        self.assertEqual(characters.predicted_spectrum(4, 2, [(1, 2), (1, 2)]),
                         [(Fraction(2), 2)])

    def test_the_curve_of_prakash_has_four_automorphisms_and_rank_two(self):
        passed, summary = quiet(characters.check_hyperelliptic, characters.CURVES[4])
        self.assertTrue(passed)
        self.assertEqual(summary["n"], 4)
        self.assertEqual(summary["eigenvalues"], [(Fraction(2), 2)])
        swap = characters.normalise(characters.m2(8, -21, 3, -8), Fraction(1), 2)
        self.assertEqual(characters.fixed_points(swap, characters.CURVES[4]["f"], 2), 2)

    def test_a_sextic_with_a_double_root_is_reported_as_a_failure(self):
        singular = dict(self.curve, f=characters.poly(1, 0, -1, 0, -1, 0, 1), name="singular")
        self.assertEqual(characters.degree(singular["f"]), 6)
        passed, summary = quiet(characters.check_hyperelliptic, singular)
        self.assertFalse(passed)
        self.assertIsNone(summary)

    def test_an_equation_of_the_wrong_degree_is_reported_as_a_failure(self):
        quartic = dict(self.curve, f=characters.poly(1, 0, 0, 0, 1), name="degree four")
        passed, summary = quiet(characters.check_hyperelliptic, quartic)
        self.assertFalse(passed)
        self.assertIsNone(summary)

    def test_a_division_with_remainder_is_refused(self):
        with self.assertRaises(ValueError):
            characters.poly_div_exact(characters.poly(1, 0, 1), characters.poly(1, 1))


class SphericalCodeTest(unittest.TestCase):
    def test_tau_for_rank_two_matches_the_octagon(self):
        self.assertAlmostEqual(characters.tau_rank_two(2, 8), 2 ** -0.5 - 0.5)

    def test_the_words_at_distance_four_give_a_gram_matrix_of_rank_six(self):
        clebsch = characters.seidel_matrix(characters.at_distance_four)
        self.assertTrue(characters.is_gram_of_rank_six(clebsch))
        self.assertFalse(characters.is_gram_of_rank_six(clebsch, sign=-1))

    def test_a_diagonal_matrix_with_the_same_eigenvalues_is_not_such_a_matrix(self):
        diagonal = [[(5 if i < 6 else -3) if i == j else 0 for j in range(16)] for i in range(16)]
        self.assertFalse(characters.is_gram_of_rank_six(diagonal))

    def test_a_matrix_with_one_more_column_is_not_such_a_matrix(self):
        wide = [list(row) + [0] for row in characters.seidel_matrix(characters.at_distance_four)]
        self.assertFalse(characters.is_gram_of_rank_six(wide))

    def test_a_matrix_with_integer_entries_is_handled_exactly(self):
        clebsch = [[int(entry) for entry in row]
                   for row in characters.seidel_matrix(characters.at_distance_four)]
        self.assertTrue(characters.is_gram_of_rank_six(clebsch))

    def test_the_words_with_equal_first_letter_give_no_such_matrix(self):
        other = characters.seidel_matrix(characters.with_equal_first_letter)
        self.assertFalse(characters.is_gram_of_rank_six(other))
        self.assertFalse(characters.is_gram_of_rank_six(other, sign=-1))


class PlaneQuarticTest(unittest.TestCase):
    def test_the_cube_has_twenty_four_different_rotations_that_preserve_the_quartic(self):
        rotations = characters.rotations_of_the_cube()
        self.assertEqual(len(rotations), 24)
        self.assertEqual(len(set(rotations)), 24)
        for matrix in rotations:
            product = [[sum(matrix[i][k] * matrix[j][k] for k in range(3)) for j in range(3)]
                       for i in range(3)]
            self.assertEqual(product, [[1, 0, 0], [0, 1, 0], [0, 0, 1]])
            (a, b, c), (d, e, f), (g, h, i) = matrix
            self.assertEqual(a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g), 1)
            self.assertTrue(characters.quartic_is_invariant(matrix, 3))

    def test_a_stretched_coordinate_does_not_preserve_the_quartic(self):
        self.assertFalse(characters.quartic_is_invariant(((2, 0, 0), (0, 1, 0), (0, 0, 1)), 3))

    def test_the_quartic_is_smooth_modulo_13_and_singular_modulo_5(self):
        self.assertTrue(characters.quartic_is_smooth(3, 13))
        self.assertFalse(characters.quartic_is_smooth(3, 5))
        self.assertFalse(characters.quartic_is_smooth(2, 13))
        self.assertFalse(characters.quartic_is_smooth(-1, 13))

    def test_the_search_finds_a_singular_point_in_each_singular_case(self):
        self.assertTrue(characters.quartic_has_singular_point(3, 5))
        self.assertTrue(characters.quartic_has_singular_point(2, 13))
        self.assertTrue(characters.quartic_has_singular_point(-1, 13))
        self.assertTrue(characters.quartic_has_singular_point(-2, 13))
        self.assertFalse(characters.quartic_has_singular_point(3, 13))

    def test_the_matrix_of_the_character_has_rank_nine(self):
        summary = characters.cube_summary()
        self.assertEqual(summary["rank"], 9)
        self.assertTrue(summary["positive_semidefinite"])
        self.assertEqual(summary["eigenvalues"], [(Fraction(8, 3), 9)])

    def test_fixed_points_modulo_13_match_the_character(self):
        self.assertEqual(characters.check_quartic(3, (13,)), 0)

    def test_the_reflection_that_exchanges_x_and_y_has_four_fixed_points_modulo_13(self):
        self.assertTrue(characters.quartic_is_invariant(characters.REFLECTION, 3))
        self.assertEqual(characters.fixed_points_on_quartic(characters.REFLECTION, 3, 13), 4)
        self.assertTrue(characters.check_reflection_control(3, (13,)))

    def test_a_third_turn_fixes_two_points_and_three_on_the_singular_quartic_modulo_13(self):
        third_turn = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
        self.assertEqual(characters.fixed_points_on_quartic(third_turn, 3, 13), 2)
        self.assertEqual(characters.fixed_points_on_quartic(third_turn, -1, 13), 3)

    def test_a_line_of_fixed_points_that_touches_the_curve_gives_no_count(self):
        half_turn = ((0, 1, 0), (1, 0, 0), (0, 0, -1))
        self.assertEqual(characters.fixed_points_on_quartic(half_turn, 3, 13), 4)
        self.assertIsNone(characters.fixed_points_on_quartic(half_turn, -1, 13))

    def test_a_line_through_a_point_of_the_curve_meets_it_in_four_points(self):
        on_curve = (1, 1, 5)
        self.assertEqual(characters.quartic(on_curve, 3, 13), 0)
        self.assertEqual(characters.roots_of_binary_quartic((1, 0, 0), on_curve, 3, 13), 4)
        self.assertEqual(characters.roots_of_binary_quartic(on_curve, (1, 0, 0), 3, 13), 4)

    def test_a_quarter_turn_has_no_fixed_point_and_a_half_turn_has_four_modulo_13(self):
        quarter_turn = ((0, -1, 0), (1, 0, 0), (0, 0, 1))
        self.assertEqual(characters.fixed_points_on_quartic(quarter_turn, 3, 13), 0)
        half_turn = ((-1, 0, 0), (0, -1, 0), (0, 0, 1))
        self.assertEqual(characters.fixed_points_on_quartic(half_turn, 3, 13), 4)

    def test_a_quarter_turn_has_no_count_when_its_eigenvalues_are_not_in_the_field(self):
        quarter_turn = ((0, -1, 0), (1, 0, 0), (0, 0, 1))
        self.assertIsNone(characters.fixed_points_on_quartic(quarter_turn, 3, 7))
        with self.assertRaises(ValueError):
            characters.check_quartic(3, (7,))

    def test_a_scalar_matrix_is_refused(self):
        with self.assertRaises(ValueError):
            characters.fixed_points_on_quartic(((1, 0, 0), (0, 1, 0), (0, 0, 1)), 3, 13)

    def test_a_matrix_that_is_scalar_modulo_13_is_refused(self):
        with self.assertRaises(ValueError):
            characters.fixed_points_on_quartic(((1, 13, 0), (0, 1, 0), (0, 0, 1)), 3, 13)

    def test_the_zero_matrix_has_no_count(self):
        self.assertIsNone(characters.fixed_points_on_quartic(((0, 0, 0),) * 3, 3, 13))


class HeightLawTest(unittest.TestCase):
    def test_doubling_the_points_with_w_zero_and_w_four(self):
        self.assertEqual(Fraction(*heights.double(0, 1, 1)), Fraction(-3, 4))
        self.assertEqual(heights.double(4, 1, 1), (189, 340))

    def test_a_point_of_order_two_has_height_zero(self):
        self.assertEqual(heights.canonical_height(Fraction(-1), 1), 0.0)

    def test_the_height_of_twice_a_point_is_four_times_the_height(self):
        point = Fraction(4)
        twice = Fraction(*heights.double(4, 1, 1))
        height = heights.canonical_height(point, 1)
        self.assertGreater(height, 1.0)
        self.assertAlmostEqual(heights.canonical_height(twice, 1), 4 * height, delta=1e-2)

    def test_two_fixed_points_give_coefficient_zero(self):
        self.assertEqual(heights.predicted_coefficient(2), 0)
        self.assertEqual(heights.predicted_coefficient(4), -0.5)

    def test_the_pairings_stay_small_while_the_height_is_large(self):
        data = heights.orbit_data(Fraction(1009, 997), 1)
        self.assertGreater(data["h"], 50)
        self.assertLess(abs(data["pair_t"]), 1)
        self.assertLess(abs(data["pair_u"]), 3)
        self.assertLess(abs(data["defect"]), heights.DEFECT)

    def test_an_integer_abscissa_gives_the_same_heights_as_the_fraction(self):
        self.assertEqual(heights.heights(2, 1), heights.heights(Fraction(2), 1))

    def test_a_wrong_second_map_breaks_the_parallelogram_law(self):
        data = heights.orbit_data(Fraction(3, 2), 1, exponent=1)
        self.assertGreater(abs(data["defect"]), 1.0)

    def test_parameters_with_a_repeated_root_are_refused(self):
        self.assertFalse(heights.sextic_is_smooth(3))
        self.assertFalse(heights.sextic_is_smooth(-1))
        self.assertTrue(heights.sextic_is_smooth(1))
        self.assertFalse(quiet(heights.check_curve, 3))


if __name__ == "__main__":
    unittest.main()
