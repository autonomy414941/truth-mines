import unittest
from fractions import Fraction
from math import acos, pi, sqrt

import modular_symbols
import verify_degree_divisibility
import verify_multiplicity_kernel


class ModularSymbolsTest(unittest.TestCase):
    def test_level_11_has_one_cusp_form_with_a_2_equal_to_minus_2(self):
        symbols = modular_symbols.CuspidalSymbols(11)
        self.assertEqual(symbols.rank, 2)
        self.assertEqual(symbols.cusp_count, 2)
        self.assertEqual(symbols.hecke(2), [[-2, 0], [0, -2]])
        self.assertEqual(symbols.hecke(3), [[-1, 0], [0, -1]])

    def test_rank_is_twice_the_genus_given_by_the_formula(self):
        for level in (11, 23, 30, 37, 49):
            genus, cusps = modular_symbols.genus_formula(level)
            symbols = modular_symbols.CuspidalSymbols(level)
            self.assertEqual((symbols.rank, symbols.cusp_count), (2 * genus, cusps))

    def test_fricke_involution_acts_as_minus_one_on_level_11(self):
        symbols = modular_symbols.CuspidalSymbols(11)
        self.assertEqual(symbols.atkin_lehner(11), [[-1, 0], [0, -1]])

    def test_atkin_lehner_operators_commute_with_hecke_operators_on_level_30(self):
        symbols = modular_symbols.CuspidalSymbols(30)
        hecke = symbols.hecke(7)
        for q in (2, 3, 5):
            involution = symbols.atkin_lehner(q)
            self.assertEqual(modular_symbols.multiply(involution, hecke), modular_symbols.multiply(hecke, involution))

    def test_hecke_operator_is_refused_for_a_prime_dividing_the_level(self):
        with self.assertRaises(ValueError):
            modular_symbols.CuspidalSymbols(14).hecke(7)

    def test_integer_kernel_returns_vectors_killed_by_the_rows(self):
        kernel = modular_symbols.integer_kernel([[1, 2, 3]], 3)
        self.assertEqual(len(kernel), 2)
        self.assertTrue(all(v[0] + 2 * v[1] + 3 * v[2] == 0 for v in kernel))

    def test_determinant_and_inverse_are_exact(self):
        matrix = [[2, 1], [5, 3]]
        self.assertEqual(modular_symbols.determinant(matrix), 1)
        self.assertEqual(modular_symbols.inverse(matrix), [[3, -1], [-5, 2]])

    def test_path_from_zero_lists_one_symbol_per_continued_fraction_step(self):
        self.assertEqual(modular_symbols.path_from_zero(1, 0), [(0, 1)])
        self.assertEqual(modular_symbols.path_from_zero(0, 1), [(0, 1), (-1, 0)])
        self.assertEqual(len(modular_symbols.path_from_zero(3, 7)), 4)


class DegreeDivisibilityTest(unittest.TestCase):
    def test_level_37_has_two_curves_of_degree_2_with_different_fixing_groups(self):
        curves = verify_degree_divisibility.analyse(37)
        self.assertEqual([c["degree"] for c in curves], [2, 2])
        self.assertEqual(sorted(c["order"] for c in curves), [1, 2])

    def test_level_37_degrees_equal_the_order_of_the_whole_group_for_the_sign_variant(self):
        for curve in verify_degree_divisibility.analyse(37):
            self.assertEqual((curve["full_order"], curve["sign_genus"], curve["sign_first"]), (2, 1, 1))
            self.assertEqual(curve["full_order"] * curve["sign_first"], curve["degree"])

    def test_level_26_needs_the_group_order_in_the_divisibility(self):
        for curve in verify_degree_divisibility.analyse(26):
            self.assertEqual((curve["degree"], curve["order"], curve["refined"]), (2, 2, 1))
            self.assertEqual(curve["order"] * curve["first"] % curve["degree"], 0)
            self.assertNotEqual(curve["first"] % curve["degree"], 0)

    def test_level_66_gives_a_product_far_below_the_unrefined_one(self):
        curves = {c["degree"]: c for c in verify_degree_divisibility.analyse(66)}
        self.assertEqual(curves[20]["order"] * curves[20]["refined"], 20)
        self.assertEqual(curves[20]["full"], 20000)
        self.assertEqual(curves[20]["quotient_genus"], 2)

    def test_point_count_gives_the_trace_of_frobenius(self):
        equation = verify_degree_divisibility.weierstrass([0, -1, 1, 0, 0])
        self.assertEqual(2 + 1 - verify_degree_divisibility.count_points(equation, 2), -2)

    def test_table_has_one_row_for_each_class_with_five_coefficients_and_a_degree(self):
        table = verify_degree_divisibility.read_table(verify_degree_divisibility.TABLE)
        self.assertEqual(len(table), 137)
        self.assertEqual(table[0], (11, "a", [0, -1, 1, -10, -20], 1))

    def test_table_curves_of_level_37_match_the_two_systems_with_degree_2(self):
        curves = verify_degree_divisibility.analyse(37)
        table = [row for row in verify_degree_divisibility.read_table(verify_degree_divisibility.TABLE) if row[0] == 37]
        pairs, shifted_matches = verify_degree_divisibility.compare_with_table(curves, table)
        self.assertEqual([(degree, len(found), found[0]["degree"]) for _, _, degree, found in pairs], [(2, 1, 2), (2, 1, 2)])
        self.assertEqual(shifted_matches, 0)

    def test_no_involution_is_trivial_on_homology_at_level_37_and_one_is_at_level_14(self):
        self.assertEqual({c["trivial_elements"] for c in verify_degree_divisibility.analyse(37)}, {0})
        self.assertGreaterEqual(verify_degree_divisibility.analyse(14)[0]["trivial_elements"], 1)


class MultiplicityKernelTest(unittest.TestCase):
    def test_kernel_expansion_matches_the_closed_form(self):
        for theta, theta_0 in ((0.3, 1.1), (2.0, 2.0), (0.0, pi)):
            expansion = verify_multiplicity_kernel.kernel_from_expansion(5, theta, theta_0)
            closed = verify_multiplicity_kernel.fejer(5, theta - theta_0) + verify_multiplicity_kernel.fejer(5, theta + theta_0)
            self.assertAlmostEqual(expansion, closed, places=9)

    def test_kernel_is_at_least_its_degree_on_the_diagonal(self):
        self.assertGreaterEqual(verify_multiplicity_kernel.kernel_from_expansion(6, 0.7, 0.7), 6 - 1e-9)

    def test_hecke_powers_follow_the_recursion_on_level_11(self):
        symbols = modular_symbols.CuspidalSymbols(11)
        powers = verify_multiplicity_kernel.hecke_powers(symbols.hecke(2), 2, 4)
        self.assertEqual([verify_multiplicity_kernel.trace(m) // 2 for m in powers], [1, -2, 2, 0])

    def test_trace_sum_bounds_the_multiplicity_on_level_11(self):
        symbols = modular_symbols.CuspidalSymbols(11)
        powers = {2: verify_multiplicity_kernel.hecke_powers(symbols.hecke(2), 2, 4)}
        angle = acos(-2 / (2 * sqrt(2)))
        total = verify_multiplicity_kernel.trace_sum(powers, [2], [angle], 4)
        self.assertGreaterEqual(total, 4 - 1e-9)

    def test_product_form_of_the_trace_sum_equals_the_term_by_term_sum_on_level_11(self):
        symbols = modular_symbols.CuspidalSymbols(11)
        powers = {p: verify_multiplicity_kernel.hecke_powers(symbols.hecke(p), p, 4) for p in (2, 3)}
        angles = [acos(-2 / (2 * sqrt(2))), acos(-1 / (2 * sqrt(3)))]
        expanded = verify_multiplicity_kernel.trace_sum(powers, [2, 3], angles, 4)
        product = verify_multiplicity_kernel.factored_trace_sum(powers, [2, 3], angles, 4)
        self.assertAlmostEqual(product, expanded, places=9)
        self.assertGreaterEqual(product, 16 - 1e-9)

    def test_psi_and_fourth_free_prime(self):
        self.assertEqual(verify_multiplicity_kernel.psi(12), Fraction(24))
        self.assertEqual(verify_multiplicity_kernel.fourth_free_prime(30), 17)


if __name__ == "__main__":
    unittest.main()
