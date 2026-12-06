import math
import unittest
from fractions import Fraction

import lattice_points
import verify_explicit_bounds
import verify_height_determinant
import verify_injectivity


class LatticePointsTest(unittest.TestCase):
    def test_region_lists_the_points_of_v(self):
        points = lattice_points.region(2, 2, (0, 1), 8)
        self.assertEqual(len(points), 90)
        self.assertTrue(all(0 <= 4 * x + y[1] < 8 and sum(y) <= 8 for x, y in points))

    def test_doubled_region_is_the_union_of_v_and_its_shift_by_one(self):
        region = set(lattice_points.region(2, 2, (0, 1), 8))
        shifted = {(x + 1, y) for x, y in region}
        self.assertTrue(region - shifted)
        self.assertTrue(shifted - region)
        self.assertEqual(set(lattice_points.doubled_region(2, 2, (0, 1), 8)), region | shifted)

    def test_weighted_exponents_have_weighted_degree_below_the_bound(self):
        exponents = list(lattice_points.weighted_exponents(2, 2, 6))
        self.assertEqual(len(exponents), 34)
        self.assertTrue(all(2 * r + sum(nu) < 6 for r, nu in exponents))

    def test_exact_determinant_matches_a_known_value(self):
        self.assertEqual(lattice_points.exact_determinant([[2, 0, 1], [1, 3, 2], [1, 1, 1]]), 0)
        self.assertEqual(lattice_points.exact_determinant([[0, 2], [3, 4]]), -6)

    def test_rational_kernel_vector_solves_the_system(self):
        rows = [[1, 2, 3], [2, 4, 6]]
        vector = lattice_points.rational_kernel_vector(rows, 3)
        self.assertTrue(any(vector))
        self.assertTrue(all(sum(a * b for a, b in zip(row, vector)) == 0 for row in rows))
        self.assertIsNone(lattice_points.rational_kernel_vector([[1, 0], [0, 1]], 2))

    def test_primitive_coordinates_are_coprime_integers(self):
        self.assertEqual(lattice_points.primitive_coordinates([Fraction(1, 2), Fraction(3, 4)]), [2, 3])


class InjectivityTest(unittest.TestCase):
    def test_evaluation_is_injective_for_residues_i_mod_m(self):
        self.assertTrue(verify_injectivity.is_injective(2, 2, (0, 1)))

    def test_vanishing_polynomial_exists_when_all_v_are_zero(self):
        polynomial = verify_injectivity.vanishing_polynomial(2, 2, (0, 0), 8)
        self.assertTrue(polynomial)
        self.assertTrue(all(coefficient != 0 for coefficient in polynomial.values()))

    def test_no_polynomial_vanishes_under_the_hypotheses_of_the_lemma(self):
        self.assertIsNone(verify_injectivity.vanishing_polynomial(2, 2, (0, 1), 8))

    def test_a_polynomial_vanishes_just_below_the_least_injective_bound(self):
        self.assertTrue(verify_injectivity.vanishing_polynomial(2, 2, (0, 1), 6))

    def test_least_injective_bound_is_below_the_bound_of_the_lemma(self):
        self.assertEqual(verify_injectivity.least_injective_bound(2, 2, (0, 1)), 7)


class HeightDeterminantTest(unittest.TestCase):
    DATA = (2, 2, (0, 1), 9, Fraction(-32, 49), (Fraction(1), Fraction(2, 7)), 8, (8, 1))

    def test_valid_data_break_no_hypothesis(self):
        self.assertEqual(verify_height_determinant.hypothesis_violations(*self.DATA), [])

    def test_wrong_correction_factor_is_reported(self):
        data = self.DATA[:-1] + ((8, 2),)
        self.assertEqual(verify_height_determinant.hypothesis_violations(*data), ["rho_i w_i = rho_* mod Q"])

    def test_minor_is_divisible_by_the_power_of_the_modulus(self):
        result = verify_height_determinant.examine(*self.DATA)
        self.assertTrue(result["independent"])
        self.assertEqual(result["needed"], 28)
        self.assertGreaterEqual(result["found"], 28)
        self.assertTrue(result["hadamard_holds"])

    def test_wrong_correction_factor_loses_the_divisibility(self):
        data = self.DATA[:-1] + ((8, 2),)
        self.assertFalse(verify_height_determinant.examine(*data)["divisible"])

    def test_congruence_modulo_q_alone_loses_the_divisibility(self):
        data = (2, 2, (0, 1), 3, Fraction(4), (Fraction(1), Fraction(2)), 1, (1, 2))
        self.assertEqual(verify_height_determinant.hypothesis_violations(*data), ["z = 1 mod Q^q"])
        result = verify_height_determinant.examine(*data)
        self.assertEqual((result["needed"], result["found"]), (28, 27))

    def test_each_control_names_the_hypothesis_it_breaks(self):
        for _, *data, expected in verify_height_determinant.CONTROLS:
            self.assertEqual(verify_height_determinant.hypothesis_violations(*data), [expected])


class ExplicitBoundsTest(unittest.TestCase):
    def test_row_counts_match_the_matrix(self):
        for q, modulus, z in ((2, 3, Fraction(-8)), (3, 6, Fraction(-215))):
            w = (Fraction(1), Fraction(2)) if q == 2 else (Fraction(1), Fraction(5, 7))
            rho = (1, 2) if q == 2 else (1, 5)
            data = lattice_points.height_rows(2, q, (0, 1), z, w, 1, rho)
            built = (len(data["polynomial_rows"]), len(data["character_rows"]))
            self.assertEqual(verify_explicit_bounds.row_counts(2, q), built)

    def test_second_moment_counts_the_fibres_of_multiplication(self):
        self.assertEqual(verify_explicit_bounds.second_moment(6, [0, 1, 2, 3], 1), 6 * 4)
        self.assertEqual(verify_explicit_bounds.second_moment(6, [0, 1, 2, 3], 3), 6 * (2 * 2 + 2 * 2))

    def test_bad_multipliers_of_a_subgroup_follow_the_gcd_formula(self):
        residues = list(range(0, 600, 200))
        found = [r for r in range(1, 601) if verify_explicit_bounds.is_bad_multiplier(600, residues, r, 7, 20)]
        self.assertEqual(found, verify_explicit_bounds.subgroup_bad_multipliers(200, 3, range(1, 601), 7, 20))
        self.assertEqual(len(found), 200)

    def test_fejer_length_for_the_radius_used_in_the_proof(self):
        self.assertEqual(verify_explicit_bounds.fejer_length(1, 8), 32)

    def test_multiplier_zero_is_bad_and_a_full_set_is_good(self):
        self.assertTrue(verify_explicit_bounds.is_bad_multiplier(12, range(12), 0, 1, 8))
        self.assertFalse(verify_explicit_bounds.is_bad_multiplier(12, range(12), 1, 1, 8))

    def test_sieve_counts_primes(self):
        self.assertEqual(sum(verify_explicit_bounds.primes_up_to(100)), 25)

    def test_theorem_two_bound_grows_with_the_number_of_primes(self):
        low = verify_explicit_bounds.theorem_two_bound(23, 23, 100.0, 200.0, 0)
        high = verify_explicit_bounds.theorem_two_bound(23, 23, 100.0, 200.0, 10)
        self.assertAlmostEqual(high - low, 10 * math.log(23), places=2)


if __name__ == "__main__":
    unittest.main()
