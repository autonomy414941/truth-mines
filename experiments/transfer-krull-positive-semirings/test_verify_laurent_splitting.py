#!/usr/bin/env python3
"""Behavior and boundary-validation unit tests for verify_laurent_splitting.py."""

from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_laurent_splitting as vls


class LaurentPolyAlgebraTest(unittest.TestCase):
    def test_canonicalization_and_ring_identities(self) -> None:
        x = vls.LaurentPoly.variable(0, 2)
        y = vls.LaurentPoly.variable(1, 2)
        one = vls.LaurentPoly.constant(1, 2)
        zero = vls.LaurentPoly.zero(2)

        self.assertTrue(zero.is_zero())
        self.assertEqual(x - x, zero)
        self.assertEqual(
            vls.LaurentPoly(2, {(1, 0): 0, (0, -1): 3}),
            vls.LaurentPoly.monomial((0, -1), 3),
        )

        left = x + y ** (-1) + one
        right = x ** (-2) - vls.LaurentPoly.constant(2, 2) * y
        extra = x * y + one
        self.assertEqual(left * right, right * left)
        self.assertEqual((left + right) * extra, left * extra + right * extra)

        unit = vls.LaurentPoly.monomial((2, -3), -1)
        self.assertTrue(unit.is_unit())
        self.assertEqual((unit ** (-3)) * (unit**3), one)
        self.assertEqual(unit ** (-2), vls.LaurentPoly.monomial((-4, 6), 1))
        self.assertEqual(unit ** (-3), vls.LaurentPoly.monomial((-6, 9), -1))

    def test_exact_div_laurent_divisible_and_indivisible_cases(self) -> None:
        y_first = vls.LaurentPoly.variable(0, 2)
        y_second = vls.LaurentPoly.variable(1, 2)
        one = vls.LaurentPoly.constant(1, 2)
        two = vls.LaurentPoly.constant(2, 2)
        three = vls.LaurentPoly.constant(3, 2)

        divisor = one + two * y_first ** (-1)
        quotient_expected = three * (y_first**2) - y_second + two * y_first * (y_second ** (-1))
        dividend = divisor * quotient_expected

        actual_quotient = vls.exact_div_laurent(dividend, divisor)
        self.assertEqual(actual_quotient, quotient_expected)
        self.assertEqual(
            vls.exact_div_laurent(vls.LaurentPoly.zero(2), divisor),
            vls.LaurentPoly.zero(2),
        )

        # Indivisible over Z even though divisible over Q.
        self.assertIsNone(vls.exact_div_laurent(divisor, two * divisor))
        # Indivisible with nonzero remainder.
        self.assertIsNone(vls.exact_div_laurent(dividend + one, divisor))

    def test_embed_slice_evaluate_and_monomial_omega(self) -> None:
        poly_one_var = vls.LaurentPoly(1, {(-1,): 2, (0,): 1, (2,): -3})
        embedded = poly_one_var.embed(3)
        self.assertEqual(embedded.num_vars, 3)
        self.assertEqual(embedded.degree_in(0), (-1, 2))
        self.assertEqual(embedded.degree_in(2), (0, 0))
        self.assertEqual(
            embedded.evaluate_rational((Fraction(2, 3), Fraction(5, 7), Fraction(11, 13))),
            poly_one_var.evaluate_rational((Fraction(2, 3),)),
        )

        mixed = (
            vls.LaurentPoly.monomial((1, -2), 5)
            + vls.LaurentPoly.monomial((0, -2), 3)
            + vls.LaurentPoly.monomial((-1, 1), -4)
        )
        slices = mixed.slice_by_last_var()
        self.assertEqual(
            slices,
            {
                -2: vls.LaurentPoly(1, {(1,): 5, (0,): 3}),
                1: vls.LaurentPoly(1, {(-1,): -4}),
            },
        )

        self.assertEqual(vls.monomial_omega(vls.LaurentPoly.monomial((3, -1), 1)), 0)
        self.assertEqual(vls.monomial_omega(vls.LaurentPoly.monomial((3, -1), -1)), 0)
        self.assertEqual(vls.monomial_omega(vls.LaurentPoly.monomial((1, 0), 2)), 1)
        self.assertEqual(vls.monomial_omega(vls.LaurentPoly.monomial((-2, 4), 12)), 3)


class SparseRationalBasisSolverTest(unittest.TestCase):
    def test_distinguishes_independent_and_dependent_families(self) -> None:
        one = vls.LaurentPoly.constant(1, 1)
        x = vls.LaurentPoly.variable(0, 1)
        independent_basis = [one + x, one - x, x**2]
        solver = vls.SparseRationalBasisSolver(independent_basis)
        self.assertTrue(solver.is_independent)

        # Target in N_0-span: 3*(1+x) + 2*(1-x) + 5*x^2 = 5 + x + 5*x^2.
        target_pos = vls.LaurentPoly(1, {(0,): 5, (1,): 1, (2,): 5})
        self.assertEqual(solver.solve_nonnegative_integers(target_pos), {0: 3, 1: 2, 2: 5})

        # Target in Z-span with negative coordinate: 1*(1+x) - 1*(1-x) = 2*x.
        target_neg = vls.LaurentPoly(1, {(1,): 2})
        self.assertEqual(solver.solve(target_neg), [Fraction(1, 1), Fraction(-1, 1), Fraction(0, 1)])
        self.assertIsNone(solver.solve_nonnegative_integers(target_neg))

        # Target in Q-span with non-integer coordinate: 1 = 1/2*(1+x) + 1/2*(1-x).
        self.assertEqual(solver.solve(one), [Fraction(1, 2), Fraction(1, 2), Fraction(0, 1)])
        self.assertIsNone(solver.solve_nonnegative_integers(one))

        # Target outside Q-span: x^3.
        self.assertIsNone(solver.solve(x**3))
        self.assertIsNone(solver.solve_nonnegative_integers(x**3))

        # Linearly dependent family must report is_independent=False and reject solve().
        dependent_solver = vls.SparseRationalBasisSolver([one + x, vls.LaurentPoly(1, {(0,): 2, (1,): 2})])
        self.assertFalse(dependent_solver.is_independent)
        with self.assertRaises(ValueError):
            dependent_solver.solve(one + x)


class GradedLaurentSplittingTowerTest(unittest.TestCase):
    def test_closure_identity_passes_and_detects_tampering(self) -> None:
        tower = vls.build_primary_splitting_tower()
        for step in tower.steps:
            self.assertEqual(step.verify_closure_identity(degree_bound=4), 81)

        tampered = vls.SplittingStep(
            label="tampered_four",
            product=vls.LaurentPoly.constant(5, 0),
            left_factor=vls.LaurentPoly.constant(2, 0),
            right_factor=vls.LaurentPoly.constant(2, 0),
        )
        with self.assertRaises(ValueError):
            tampered.verify_closure_identity(degree_bound=2)

    def test_primary_tower_witnesses_and_unit_exclusion(self) -> None:
        tower = vls.build_primary_splitting_tower()
        summary = tower.verify_truncated_window(window_bound=1, unit_bound=2)
        self.assertEqual(summary["window_basis_size"], 27)
        self.assertEqual(summary["ambient_basis_size"], 125)
        self.assertEqual(summary["pairwise_products_checked"], 729)
        self.assertEqual(summary["nontrivial_units_excluded"], 249)

        left_four, right_four = tower.split_witness_pair(0)
        self.assertEqual(left_four, vls.LaurentPoly.monomial((1, 0, 0), 2))
        self.assertEqual(right_four, vls.LaurentPoly.monomial((-1, 0, 0), 2))
        self.assertEqual(left_four * right_four, vls.LaurentPoly.constant(4, 3))
        self.assertFalse(left_four.is_constant())
        self.assertEqual(vls.monomial_omega(left_four), 1)
        self.assertEqual(vls.monomial_omega(right_four), 1)

        left_six, right_six = tower.split_witness_pair(1)
        self.assertEqual(left_six * right_six, vls.LaurentPoly.constant(6, 3))
        self.assertEqual(vls.monomial_omega(left_six), 1)
        self.assertEqual(vls.monomial_omega(right_six), 1)

        left_nine, right_nine = tower.split_witness_pair(2)
        self.assertEqual(left_nine * right_nine, vls.LaurentPoly.constant(9, 3))
        self.assertEqual(vls.monomial_omega(left_nine), 1)
        self.assertEqual(vls.monomial_omega(right_nine), 1)

        # +1 lies in S_3, whereas -1 and nontrivial Laurent units do not.
        self.assertEqual(
            tower.decompose_nonnegative(vls.LaurentPoly.constant(1, 3)),
            {(0, 0, 0): 1},
        )
        self.assertIsNone(tower.decompose_nonnegative(vls.LaurentPoly.constant(-1, 3)))
        self.assertIsNone(tower.decompose_nonnegative(vls.LaurentPoly.monomial((1, 0, 0), 1)))
        self.assertIsNone(tower.decompose_nonnegative(vls.LaurentPoly.monomial((0, -1, 1), -1)))

    def test_dependent_and_nonmonomial_towers(self) -> None:
        dependent = vls.build_dependent_four_step_tower()
        self.assertEqual(dependent.steps[-1].verify_closure_identity(degree_bound=4), 81)
        dep_left, dep_right = dependent.split_witness_pair(3)
        self.assertEqual(dep_left * dep_right, vls.LaurentPoly.monomial((2, 0, 0, 0), 4))
        self.assertEqual(vls.monomial_omega(dep_left), 1)
        self.assertEqual(vls.monomial_omega(dep_right), 1)

        nonmonomial = vls.build_nonmonomial_splitting_tower()
        nonmon_summary = nonmonomial.verify_truncated_window(window_bound=2, unit_bound=2)
        self.assertEqual(nonmon_summary["window_basis_size"], 25)
        self.assertEqual(nonmon_summary["pairwise_products_checked"], 625)
        self.assertEqual(nonmon_summary["nontrivial_units_excluded"], 49)

        # Product of b_(1, 2) and b_(-1, -1) expands into 20*b_(0,1) + 4*b_(1,1) + 4*b_(-1,1).
        prod = nonmonomial.basis_element((1, 2)) * nonmonomial.basis_element((-1, -1))
        self.assertEqual(
            nonmonomial.decompose_nonnegative(prod),
            {(0, 1): 20, (1, 1): 4, (-1, 1): 4},
        )

    def test_add_step_rejects_invalid_splittings(self) -> None:
        tower = vls.SplittingTower()
        # Unit factors must be rejected.
        with self.assertRaises(ValueError):
            tower.add_step(vls.LaurentPoly.constant(1, 0), vls.LaurentPoly.constant(2, 0), "unit_left")
        with self.assertRaises(ValueError):
            tower.add_step(vls.LaurentPoly.constant(2, 0), vls.LaurentPoly.constant(-1, 0), "unit_right")
        # Zero factor must be rejected.
        with self.assertRaises(ValueError):
            tower.add_step(vls.LaurentPoly.zero(0), vls.LaurentPoly.constant(2, 0), "zero_left")
        # Negative product (-4) is not in S_0 = N_0.
        with self.assertRaises(ValueError):
            tower.add_step(vls.LaurentPoly.constant(-2, 0), vls.LaurentPoly.constant(2, 0), "neg_prod")
        # Positive product with negative factors (4 = (-2)*(-2)) must be rejected.
        with self.assertRaises(ValueError):
            tower.add_step(vls.LaurentPoly.constant(-2, 0), vls.LaurentPoly.constant(-2, 0), "neg_both")

        tower.add_step(vls.LaurentPoly.constant(2, 0), vls.LaurentPoly.constant(2, 0), "split_four")
        # Wrong variable count must be rejected.
        with self.assertRaises(ValueError):
            tower.add_step(vls.LaurentPoly.constant(2, 0), vls.LaurentPoly.constant(3, 0), "wrong_arity")
        # Unit y_0 in D_1 must be rejected as a factor.
        with self.assertRaises(ValueError):
            tower.add_step(vls.LaurentPoly.variable(0, 1, 1), vls.LaurentPoly.constant(2, 1), "laurent_unit")
        # Product (1 + y_0)^2 = 1 + 2*y_0 + y_0^2 is not in S_1 (coefficient of y_0^2 is 1, not a multiple of 4).
        one_plus_y = vls.LaurentPoly(1, {(0,): 1, (1,): 1})
        with self.assertRaises(ValueError):
            tower.add_step(one_plus_y, one_plus_y, "outside_semiring")


class KainrathAndSqrtTwoTest(unittest.TestCase):
    def test_monic_quartic_irreducibility_proves_both_irreducible_and_reducible(self) -> None:
        k_report = vls.analyze_monic_quartic_irreducibility_over_z(vls.kainrath_polynomial(1))
        self.assertTrue(k_report["is_irreducible"])
        self.assertEqual(k_report["rational_roots"], [])
        self.assertEqual(k_report["quadratic_factorizations"], [])

        cyclotomic_report = vls.analyze_monic_quartic_irreducibility_over_z(
            vls.LaurentPoly(1, {(4,): 1, (0,): 1})
        )
        self.assertTrue(cyclotomic_report["is_irreducible"])

        # Reducible with a rational root: (x - 1)(x^3 + 2) = x^4 - x^3 + 2x - 2.
        linear_reducible = (
            vls.LaurentPoly(1, {(1,): 1, (0,): -1})
            * vls.LaurentPoly(1, {(3,): 1, (0,): 2})
        )
        linear_report = vls.analyze_monic_quartic_irreducibility_over_z(linear_reducible)
        self.assertFalse(linear_report["is_irreducible"])
        self.assertEqual(linear_report["rational_roots"], [1])

        # Reducible into two irreducibles with no rational roots: (x^2 + x + 1)(x^2 - x + 2).
        quad_reducible = (
            vls.LaurentPoly(1, {(2,): 1, (1,): 1, (0,): 1})
            * vls.LaurentPoly(1, {(2,): 1, (1,): -1, (0,): 2})
        )
        quad_report = vls.analyze_monic_quartic_irreducibility_over_z(quad_reducible)
        self.assertFalse(quad_report["is_irreducible"])
        self.assertEqual(quad_report["rational_roots"], [])
        self.assertGreater(len(quad_report["quadratic_factorizations"]), 0)

    def test_kainrath_full_verification(self) -> None:
        summary = vls.verify_kainrath_identities_and_evasion()
        self.assertEqual(summary["rational_root_candidates"], 4)
        self.assertEqual(summary["closure_pairs_checked"], 81)
        self.assertEqual(summary["window_products_checked"], 225)
        self.assertEqual(summary["units_excluded"], 17)

    def test_sqrt_two_atoms_nonatoms_and_identities(self) -> None:
        self.assertFalse(vls.is_atom_sqrt_two(vls.ZSqrtTwo(1, 0)))
        self.assertTrue(vls.is_atom_sqrt_two(vls.ZSqrtTwo(0, 1)))
        self.assertFalse(vls.is_atom_sqrt_two(vls.ZSqrtTwo(2, 0)))
        self.assertTrue(vls.is_atom_sqrt_two(vls.ZSqrtTwo(1, 1)))
        self.assertTrue(vls.is_atom_sqrt_two(vls.ZSqrtTwo(1, 2)))
        self.assertTrue(vls.is_atom_sqrt_two(vls.ZSqrtTwo(19, 3)))
        self.assertFalse(vls.is_atom_sqrt_two(vls.ZSqrtTwo(25, 22)))

        summary = vls.verify_sqrt_two_example()
        self.assertEqual(summary["target_norm"], -343)
        self.assertEqual(summary["target_ordered_two_factorizations"], 4)


class InputValidationTest(unittest.TestCase):
    def test_rejects_malformed_laurent_polynomials(self) -> None:
        # Bad num_vars.
        for bad_num_vars in (-1, True, False, 1.0, "2", None):
            with self.assertRaises(ValueError):
                vls.LaurentPoly(bad_num_vars, {})  # type: ignore[arg-type]

        # Non-mapping terms.
        with self.assertRaises(ValueError):
            vls.LaurentPoly(1, [((0,), 1)])  # type: ignore[arg-type]

        # Non-tuple key or wrong tuple arity.
        with self.assertRaises(ValueError):
            vls.LaurentPoly(1, {0: 1})  # type: ignore[dict-item]
        with self.assertRaises(ValueError):
            vls.LaurentPoly(2, {(1,): 1})

        # Non-integer exponents (bool, float, Fraction, str).
        for bad_exp in (True, 1.5, Fraction(1, 2), "1"):
            with self.assertRaises(ValueError):
                vls.LaurentPoly(1, {(bad_exp,): 1})  # type: ignore[dict-item]

        # Non-integer coefficients (bool, float, Fraction, str).
        for bad_coeff in (True, False, 2.0, Fraction(3, 2), "3", None):
            with self.assertRaises(ValueError):
                vls.LaurentPoly(1, {(0,): bad_coeff})  # type: ignore[dict-item]

        # Unhashable exponent inside monomial() and non-LaurentPoly entry in solver must raise ValueError.
        with self.assertRaises(ValueError):
            vls.LaurentPoly.monomial(([1],))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            vls.SparseRationalBasisSolver([None])  # type: ignore[list-item]
        with self.assertRaises(ValueError):
            vls.SparseRationalBasisSolver(1)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            vls.SparseRationalBasisSolver("abc")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            vls.SparseRationalBasisSolver(
                memoryview(b"abc").cast("B", (1, 3))
            )  # type: ignore[arg-type]

        class UniterableList(list):
            __iter__ = None  # type: ignore[assignment]

        with self.assertRaises(ValueError):
            vls.SparseRationalBasisSolver(UniterableList([None]))  # type: ignore[arg-type]

    def test_rejects_invalid_operations_and_degrees(self) -> None:
        x_one = vls.LaurentPoly.variable(0, 1)
        x_two = vls.LaurentPoly.variable(0, 2)

        # Variable count mismatches.
        with self.assertRaises(ValueError):
            _ = x_one + x_two
        with self.assertRaises(ValueError):
            _ = x_one - x_two
        with self.assertRaises(ValueError):
            _ = x_one * x_two
        with self.assertRaises(ValueError):
            vls.exact_div_laurent(x_one, x_two)

        # Division by zero.
        with self.assertRaises(ValueError):
            vls.exact_div_laurent(x_one, vls.LaurentPoly.zero(1))

        # Bad exponents on __pow__.
        with self.assertRaises(ValueError):
            _ = x_one ** True
        with self.assertRaises(ValueError):
            _ = x_one ** 2.0  # type: ignore[operator]
        with self.assertRaises(ValueError):
            _ = (x_one + vls.LaurentPoly.constant(1, 1)) ** (-1)
        with self.assertRaises(ValueError):
            _ = vls.LaurentPoly.monomial((1,), 2) ** (-1)

        # Out-of-range variable index, invalid embed, zero degree_in.
        with self.assertRaises(ValueError):
            vls.LaurentPoly.variable(-1, 2)
        with self.assertRaises(ValueError):
            vls.LaurentPoly.variable(2, 2)
        with self.assertRaises(ValueError):
            x_two.embed(1)
        with self.assertRaises(ValueError):
            vls.LaurentPoly.zero(1).degree_in(0)

        # Bad rational evaluations.
        with self.assertRaises(ValueError):
            x_one.evaluate_rational((Fraction(1, 1), Fraction(2, 1)))
        with self.assertRaises(ValueError):
            x_one.evaluate_rational((1.5,))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            x_one.evaluate_rational((True,))
        with self.assertRaises(ValueError):
            (x_one ** (-1)).evaluate_rational((Fraction(0, 1),))

        # Bad Omega / quartic / ZSqrtTwo inputs.
        with self.assertRaises(ValueError):
            vls.integer_prime_factor_count(0)
        with self.assertRaises(ValueError):
            vls.integer_prime_factor_count(True)
        with self.assertRaises(ValueError):
            vls.monomial_omega(vls.LaurentPoly.zero(1))
        with self.assertRaises(ValueError):
            vls.monomial_omega(x_one + vls.LaurentPoly.constant(1, 1))
        with self.assertRaises(ValueError):
            vls.analyze_monic_quartic_irreducibility_over_z(x_one**3)
        with self.assertRaises(ValueError):
            vls.ZSqrtTwo(1.5, 0)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            vls.ZSqrtTwo(True, 0)
        with self.assertRaises(ValueError):
            _ = vls.ZSqrtTwo(1, 1) ** (-1)
        with self.assertRaises(ValueError):
            vls.is_atom_sqrt_two(vls.ZSqrtTwo(0, 0))
        with self.assertRaises(ValueError):
            vls.is_atom_sqrt_two(vls.ZSqrtTwo(-1, 2))

    def test_end_to_end_verification_suite(self) -> None:
        report = vls.run_all_verifications()
        self.assertIn("towers", report)
        self.assertIn("kainrath", report)
        self.assertIn("sqrt_two", report)


if __name__ == "__main__":
    unittest.main()
