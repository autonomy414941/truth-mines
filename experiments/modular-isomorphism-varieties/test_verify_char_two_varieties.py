#!/usr/bin/env python3
"""Behavior, tampering, and adversarial-input unit tests for verify_char_two_varieties.py."""

from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_char_two_varieties as vct


class UniterableList(list):
    """Sequence subclass whose iteration raises TypeError."""

    __iter__ = None  # type: ignore[assignment]


class BrokenIndexSequence(list):
    """Sequence subclass whose iteration raises NotImplementedError."""

    def __iter__(self):
        raise NotImplementedError("iteration intentionally disabled")


class FiniteFieldAlgebraTest(unittest.TestCase):
    def test_field_axioms_for_two_four_and_eight(self) -> None:
        for field in (vct.FIELD_TWO, vct.FIELD_FOUR, vct.FIELD_EIGHT):
            elems = field.elements()
            self.assertEqual(len(elems), 1 << field.degree)
            self.assertEqual(field.zero, 0)
            self.assertEqual(field.one, 1)

            for elem_a in elems:
                self.assertEqual(field.add(elem_a, field.zero), elem_a)
                self.assertEqual(field.add(elem_a, elem_a), field.zero)
                self.assertEqual(field.mul(elem_a, field.zero), field.zero)
                self.assertEqual(field.mul(elem_a, field.one), elem_a)
                self.assertEqual(field.square(elem_a), field.mul(elem_a, elem_a))
                self.assertEqual(field.power(elem_a, 0), field.one)
                self.assertEqual(field.power(elem_a, 1), elem_a)
                self.assertEqual(field.power(elem_a, 2), field.square(elem_a))
                if elem_a != field.zero:
                    inv_a = field.inv(elem_a)
                    self.assertEqual(field.mul(elem_a, inv_a), field.one)
                    self.assertEqual(field.div(elem_a, elem_a), field.one)
                    self.assertEqual(field.power(elem_a, field.order - 1), field.one)

                for elem_b in elems:
                    self.assertEqual(field.add(elem_a, elem_b), field.add(elem_b, elem_a))
                    self.assertEqual(field.mul(elem_a, elem_b), field.mul(elem_b, elem_a))
                    # Characteristic-2 Frobenius linearity: (a + b)^2 = a^2 + b^2.
                    self.assertEqual(
                        field.square(field.add(elem_a, elem_b)),
                        field.add(field.square(elem_a), field.square(elem_b)),
                    )
                    for elem_c in elems:
                        self.assertEqual(
                            field.mul(elem_a, field.add(elem_b, elem_c)),
                            field.add(field.mul(elem_a, elem_b), field.mul(elem_a, elem_c)),
                        )
                        self.assertEqual(
                            field.mul(field.mul(elem_a, elem_b), elem_c),
                            field.mul(elem_a, field.mul(elem_b, elem_c)),
                        )

    def test_generator_minimal_polynomials_and_reducible_modulus_rejection(self) -> None:
        alpha = vct.FIELD_FOUR.generator
        self.assertEqual(
            vct.FIELD_FOUR.add(
                vct.FIELD_FOUR.add(vct.FIELD_FOUR.square(alpha), alpha),
                vct.FIELD_FOUR.one,
            ),
            vct.FIELD_FOUR.zero,
        )

        beta = vct.FIELD_EIGHT.generator
        beta_cubed = vct.FIELD_EIGHT.power(beta, 3)
        self.assertEqual(
            vct.FIELD_EIGHT.add(vct.FIELD_EIGHT.add(beta_cubed, beta), vct.FIELD_EIGHT.one),
            vct.FIELD_EIGHT.zero,
        )

        # Reducible polynomials over F_2: x^2 + 1 (0b101), x^2 + x (0b110), x^3 + 1 (0b1001).
        for deg, bad_mod in ((2, 0b100), (2, 0b101), (2, 0b110), (3, 0b1001), (3, 0b1111)):
            with self.assertRaises(ValueError):
                vct.BinaryExtensionField(name="bad", degree=deg, modulus=bad_mod)


class PolynomialAndRationalFuncAlgebraTest(unittest.TestCase):
    def test_univariate_poly_ring_arithmetic_divmod_and_gcd(self) -> None:
        ring = vct.POLY_RING_FOUR
        alpha = vct.FIELD_FOUR.generator
        alpha_sq = vct.FIELD_FOUR.square(alpha)

        # Canonical trailing-zero stripping.
        trimmed = ring.from_coeffs((1, alpha, 0, 0))
        self.assertEqual(trimmed, ring.from_coeffs((1, alpha)))
        self.assertEqual(trimmed.degree, 1)
        self.assertTrue(ring.from_coeffs((0, 0, 0)).is_zero())
        self.assertEqual(ring.zero.degree, -1)

        poly_left = ring.from_coeffs((alpha, 1, alpha_sq, 1))
        poly_right = ring.from_coeffs((1, alpha, 1))
        poly_extra = ring.from_coeffs((alpha_sq, 0, 1))

        self.assertEqual(ring.add(poly_left, poly_left), ring.zero)
        self.assertEqual(ring.mul(poly_left, poly_right), ring.mul(poly_right, poly_left))
        self.assertEqual(
            ring.mul(ring.add(poly_left, poly_right), poly_extra),
            ring.add(ring.mul(poly_left, poly_extra), ring.mul(poly_right, poly_extra)),
        )
        self.assertEqual(ring.square(poly_left), ring.mul(poly_left, poly_left))
        self.assertEqual(
            ring.square(ring.add(poly_left, poly_right)),
            ring.add(ring.square(poly_left), ring.square(poly_right)),
        )

        # Euclidean division check: dividend = divisor * quot + rem, deg(rem) < deg(divisor).
        quot, rem = ring.divmod_poly(poly_left, poly_right)
        self.assertLess(rem.degree, poly_right.degree)
        self.assertEqual(ring.add(ring.mul(poly_right, quot), rem), poly_left)

        # Monic GCD check with genuinely coprime cofactors t^2 + 1 and t + alpha^2 (roots 1 vs alpha^2).
        common_factor = ring.from_coeffs((alpha, 1))
        cofactor_a = ring.from_coeffs((1, 0, 1))
        cofactor_b = ring.from_coeffs((alpha_sq, 1))
        self.assertEqual(ring.gcd_poly(cofactor_a, cofactor_b), ring.one)
        mult_a = ring.mul(common_factor, cofactor_a)
        mult_b = ring.mul(common_factor, cofactor_b)
        gcd_val = ring.gcd_poly(mult_a, mult_b)
        self.assertTrue(gcd_val.is_monic())
        self.assertEqual(gcd_val, ring.normalize_monic(common_factor))

        # Evaluation matches direct computation.
        self.assertEqual(
            ring.evaluate(ring.from_coeffs((1, alpha, 1)), alpha),
            vct.FIELD_FOUR.add(
                vct.FIELD_FOUR.one,
                vct.FIELD_FOUR.add(vct.FIELD_FOUR.square(alpha), vct.FIELD_FOUR.square(alpha)),
            ),
        )

    def test_rational_function_field_canonicalization_and_axioms(self) -> None:
        rat_field = vct.RAT_FIELD_FOUR
        poly_ring = vct.POLY_RING_FOUR
        alpha = vct.FIELD_FOUR.generator

        factor = poly_ring.from_coeffs((alpha, 1))
        num_base = poly_ring.from_coeffs((1, alpha))
        den_base = poly_ring.from_coeffs((alpha, 0, 1))

        unreduced = rat_field.from_fraction(
            poly_ring.mul(factor, num_base),
            poly_ring.mul(factor, den_base),
        )
        reduced = rat_field.from_fraction(num_base, den_base)
        self.assertEqual(unreduced, reduced)
        self.assertTrue(unreduced.denominator.is_monic())

        # Zero fraction canonicalizes to 0 / 1 regardless of denominator.
        zero_frac = rat_field.from_fraction(poly_ring.zero, den_base)
        self.assertEqual(zero_frac, rat_field.zero)
        self.assertEqual(zero_frac.denominator, poly_ring.one)

        elem_a = reduced
        elem_b = rat_field.from_fraction(
            poly_ring.from_coeffs((1, 1, 1)),
            poly_ring.from_coeffs((1, 1)),
        )
        self.assertEqual(rat_field.add(elem_a, elem_a), rat_field.zero)
        self.assertEqual(rat_field.mul(elem_a, rat_field.inv(elem_a)), rat_field.one)
        self.assertEqual(rat_field.mul(rat_field.div(elem_a, elem_b), elem_b), elem_a)
        self.assertEqual(rat_field.square(elem_a), rat_field.mul(elem_a, elem_a))
        self.assertEqual(
            rat_field.square(rat_field.add(elem_a, elem_b)),
            rat_field.add(rat_field.square(elem_a), rat_field.square(elem_b)),
        )

        # Prime subfield check on F_4(t).
        self.assertTrue(rat_field.is_prime_subfield_elem(rat_field.zero))
        self.assertTrue(rat_field.is_prime_subfield_elem(rat_field.one))
        self.assertFalse(rat_field.is_prime_subfield_elem(rat_field.constant(alpha)))
        self.assertFalse(rat_field.is_prime_subfield_elem(rat_field.var))
        self.assertFalse(rat_field.is_prime_subfield_elem(elem_a))


class ExactPointCountVerificationTest(unittest.TestCase):
    def test_field_two_zero_counts_and_identically_vanishing_cubic(self) -> None:
        report = vct.verify_field_two_zero_counts()
        self.assertEqual(report["checked_pairs"], 14)
        counts = report["counts"]
        expected_table = {
            (1, 0): 3,
            (1, 1): 1,
            (2, 0): 10,
            (2, 1): 6,
            (2, 2): 10,
            (3, 0): 36,
            (3, 1): 28,
            (3, 2): 36,
            (3, 3): 28,
            (4, 0): 136,
            (4, 1): 120,
            (4, 2): 136,
            (4, 3): 120,
            (4, 4): 136,
        }
        self.assertEqual(counts, expected_table)

    def test_kao_sun_theorem_a_matches_exhaustive_and_stratified_counts(self) -> None:
        report = vct.verify_kao_sun_theorem_a_counts()
        self.assertEqual(report["exhaustive_cases"], 28)
        self.assertEqual(report["extended_stratified_cases"], 9)

        exhaustive = report["exhaustive_counts"]
        self.assertEqual(exhaustive[("F_four", 1, 0)], 7)
        self.assertEqual(exhaustive[("F_four", 1, 1)], 1)
        self.assertEqual(exhaustive[("F_four", 2, 0)], 64)
        self.assertEqual(exhaustive[("F_four", 2, 1)], 16)
        self.assertEqual(exhaustive[("F_four", 2, 2)], 64)
        self.assertEqual(exhaustive[("F_four", 3, 0)], 736)
        self.assertEqual(exhaustive[("F_four", 3, 1)], 352)
        self.assertEqual(exhaustive[("F_four", 3, 2)], 736)
        self.assertEqual(exhaustive[("F_four", 3, 3)], 352)
        self.assertEqual(exhaustive[("F_eight", 1, 0)], 15)
        self.assertEqual(exhaustive[("F_eight", 1, 1)], 1)
        self.assertEqual(exhaustive[("F_eight", 2, 0)], 316)
        self.assertEqual(exhaustive[("F_eight", 2, 1)], 36)
        self.assertEqual(exhaustive[("F_eight", 2, 2)], 316)

        extended = report["extended_stratified_counts"]
        self.assertEqual(extended[("F_four", 4, 0)], 9856)
        self.assertEqual(extended[("F_four", 4, 1)], 6784)
        self.assertEqual(extended[("F_eight", 3, 0)], 9696)
        self.assertEqual(extended[("F_eight", 3, 1)], 2080)

        # Spot-check F_16 at rank 1: |V(xy, h_1)| = 2*16 - 1 = 31, |V(g_1, h_1)| = 1.
        self.assertEqual(vct.kao_sun_theorem_a_count(4, 1, 0), 31)
        self.assertEqual(vct.kao_sun_theorem_a_count(4, 1, 1), 1)


class SubspaceObstructionAndLinearAlgebraTest(unittest.TestCase):
    def test_rref_and_row_span_over_finite_and_transcendental_fields(self) -> None:
        alpha = vct.FIELD_FOUR.generator
        rows = (
            (alpha, 1, 0, alpha),
            (1, vct.FIELD_FOUR.square(alpha), alpha, 1),
            (vct.FIELD_FOUR.add(alpha, 1), vct.FIELD_FOUR.add(1, vct.FIELD_FOUR.square(alpha)), alpha, vct.FIELD_FOUR.add(alpha, 1)),
        )
        rref_rows, pivots = vct.rref_over_field(vct.FIELD_FOUR, rows)
        self.assertEqual(pivots, (0, 2))
        self.assertEqual(len(rref_rows), 2)
        for orig_row in rows:
            self.assertTrue(vct.is_vector_in_row_span(vct.FIELD_FOUR, rref_rows, pivots, orig_row))
        self.assertFalse(
            vct.is_vector_in_row_span(vct.FIELD_FOUR, rref_rows, pivots, (0, 1, 0, 0))
        )

        # Non-RREF rows must be rejected by is_vector_in_row_span.
        with self.assertRaises(ValueError):
            vct.is_vector_in_row_span(
                vct.FIELD_FOUR,
                ((1, 1, 0, 0), (0, 1, 0, 0)),
                (0, 1),
                (1, 0, 0, 0),
            )
        with self.assertRaises(ValueError):
            vct.is_vector_in_row_span(
                vct.FIELD_FOUR,
                ((1, 0, 0, 0), (1, 0, 0, 0)),
                (0, 0),
                (1, 0, 0, 0),
            )

    def test_rref_and_prime_subfield_detection_over_rational_function_field(self) -> None:
        rat_field = vct.RAT_FIELD_FOUR
        poly_ring = vct.POLY_RING_FOUR
        alpha = vct.FIELD_FOUR.generator
        t_rat = rat_field.var
        frac = rat_field.from_fraction(
            poly_ring.from_coeffs((alpha, 1)),
            poly_ring.from_coeffs((1, 1, 1)),
        )
        # Scrambled transcendental basis of span{(1, 0, 1, 0), (0, 1, 0, 1)}.
        scrambled = (
            (t_rat, frac, t_rat, frac),
            (rat_field.one, t_rat, rat_field.one, t_rat),
        )
        self.assertFalse(vct.is_rref_defined_over_prime_subfield(rat_field, scrambled))
        rref_rows, pivots = vct.rref_over_field(rat_field, scrambled)
        self.assertEqual(pivots, (0, 1))
        self.assertTrue(vct.is_rref_defined_over_prime_subfield(rat_field, rref_rows))
        self.assertEqual(
            rref_rows,
            (
                (rat_field.one, rat_field.zero, rat_field.one, rat_field.zero),
                (rat_field.zero, rat_field.one, rat_field.zero, rat_field.one),
            ),
        )
        # Quadratic negative-control subspace L_quad over F_4 is NOT F_2-defined.
        quad_rref, _ = vct.rref_over_field(vct.FIELD_FOUR, ((alpha, 1, 0, 0), (0, 0, 0, 1)))
        self.assertFalse(vct.is_rref_defined_over_prime_subfield(vct.FIELD_FOUR, quad_rref))

    def test_exhaustive_field_four_subspace_obstruction_and_tampering(self) -> None:
        report = vct.verify_field_four_subspace_obstruction()
        self.assertEqual(report["field_four_elliptic_subspace_counts"], {1: 0, 2: 0, 3: 0})
        self.assertEqual(report["field_four_hyperbolic_subspace_counts"], {1: 2, 2: 6, 3: 30})
        self.assertEqual(report["field_two_hyperbolic_subspace_counts"], {1: 2, 2: 6, 3: 30})
        self.assertEqual(report["field_two_elliptic_subspace_counts"], {1: 0, 2: 0, 3: 0})
        self.assertEqual(report["field_four_rank_two_shift_two_count"], 6)

        # Tampering: L_hyp fails g_r = 0 (shift_count = 1).
        hyp_rank_two = vct.hyperbolic_subspace_basis(vct.FIELD_FOUR, 2)
        self.assertEqual(
            vct.verify_subspace_in_variety_exhaustive(vct.FIELD_FOUR, hyp_rank_two, 0),
            16,
        )
        with self.assertRaises(ValueError):
            vct.verify_subspace_in_variety_exhaustive(vct.FIELD_FOUR, hyp_rank_two, 1)

        # Tampering: L_quad lies in V(g_2) but fails h_2 = 0.
        alpha = vct.FIELD_FOUR.generator
        quad_rank_two = ((alpha, 1, 0, 0), (0, 0, 0, 1))
        with self.assertRaises(ValueError):
            vct.verify_subspace_in_variety_exhaustive(vct.FIELD_FOUR, quad_rank_two, 1)

        # Tampering: rank-deficient or zero basis must raise ValueError.
        with self.assertRaises(ValueError):
            vct.verify_subspace_in_variety_exhaustive(
                vct.FIELD_FOUR, ((0, 1, 0, 0), (0, alpha, 0, 0)), 0
            )
        with self.assertRaises(ValueError):
            vct.verify_subspace_in_variety_exhaustive(
                vct.FIELD_FOUR, ((0, 0, 0, 0), (0, 0, 0, 0)), 0
            )


class TranscendentalIdentitiesAndInvolutionTest(unittest.TestCase):
    def test_transcendental_identities_and_frobenius_descent_suite(self) -> None:
        report = vct.verify_transcendental_field_identities()
        self.assertEqual(report["polarization_checks"], 28)
        self.assertEqual(report["cubic_bivariate_checks"], 8)
        self.assertEqual(report["cubic_scalar_checks"], 24)
        self.assertEqual(report["involution_checks"], 12)
        self.assertEqual(report["frobenius_descent_checks"], 6)

    def test_involution_detects_wrong_shift_parity_on_transcendental_vector(self) -> None:
        poly_ring = vct.POLY_RING_FOUR
        alpha = vct.FIELD_FOUR.generator
        vec = (
            poly_ring.from_coeffs((1, alpha)),
            poly_ring.from_coeffs((alpha, 0, 1)),
            poly_ring.from_coeffs((0, 1, 1)),
            poly_ring.from_coeffs((1, 1, alpha)),
        )
        mapped = vct.apply_kao_sun_involution(poly_ring, vec, 0)
        self.assertEqual(vct.apply_kao_sun_involution(poly_ring, mapped, 0), vec)
        self.assertEqual(vct.eval_quad_g(poly_ring, mapped, 0), vct.eval_quad_g(poly_ring, vec, 2))
        self.assertEqual(vct.eval_cubic_h(poly_ring, mapped), vct.eval_cubic_h(poly_ring, vec))
        # Must NOT equal g_{2,1}(vec) (wrong parity).
        self.assertNotEqual(
            vct.eval_quad_g(poly_ring, mapped, 0),
            vct.eval_quad_g(poly_ring, vec, 1),
        )


class AdversarialInputValidationTest(unittest.TestCase):
    def test_rejects_bool_and_float_for_integer_and_field_inputs(self) -> None:
        for bad_int in (True, False, 1.0, 2.5, Fraction(1, 2), "2", None):
            with self.assertRaises(ValueError):
                vct.kao_sun_theorem_a_count(bad_int, 2, 0)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vct.kao_sun_theorem_a_count(2, bad_int, 0)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vct.kao_sun_theorem_a_count(2, 2, bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vct.field_two_expected_count(bad_int, 0)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vct.monic_irreducibles_degree_two(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vct.monic_irreducibles_degree_three(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vct.binom_choose_three(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vct.FIELD_FOUR.add(bad_int, 0)
            with self.assertRaises(ValueError):
                vct.FIELD_FOUR.mul(1, bad_int)
            with self.assertRaises(ValueError):
                vct.FIELD_FOUR.power(1, bad_int)
            with self.assertRaises(ValueError):
                vct.FIELD_FOUR.from_bit(bad_int)

    def test_rejects_out_of_range_parameters_and_zero_division(self) -> None:
        # Out-of-range shift_count k and rank r.
        for bad_rank, bad_shift in ((0, 0), (-1, 0), (2, -1), (2, 3)):
            with self.assertRaises(ValueError):
                vct.kao_sun_theorem_a_count(2, bad_rank, bad_shift)
            with self.assertRaises(ValueError):
                vct.count_variety_points_exhaustive(vct.FIELD_TWO, bad_rank, bad_shift)
            with self.assertRaises(ValueError):
                vct.count_variety_points_by_pair_stratification(vct.FIELD_TWO, bad_rank, bad_shift)
            with self.assertRaises(ValueError):
                vct.enumerate_maximal_subspaces_in_variety(vct.FIELD_TWO, bad_rank, bad_shift)

        # Out-of-range shift_count on vector evaluation and pair_start on involution.
        with self.assertRaises(ValueError):
            vct.eval_quad_g(vct.FIELD_FOUR, (0, 1, 1, 0), 3)
        with self.assertRaises(ValueError):
            vct.eval_quad_g(vct.FIELD_FOUR, (0, 1, 1, 0), -1)
        with self.assertRaises(ValueError):
            vct.apply_kao_sun_involution(vct.FIELD_FOUR, (0, 1), 0)
        with self.assertRaises(ValueError):
            vct.apply_kao_sun_involution(vct.FIELD_FOUR, (0, 1, 1, 0), 1)
        with self.assertRaises(ValueError):
            vct.apply_kao_sun_involution(vct.FIELD_FOUR, (0, 1, 1, 0), -1)

        # Out-of-range finite field elements and division by zero.
        with self.assertRaises(ValueError):
            vct.FIELD_FOUR.add(4, 0)
        with self.assertRaises(ValueError):
            vct.FIELD_FOUR.add(-1, 0)
        with self.assertRaises(ValueError):
            vct.FIELD_FOUR.inv(0)
        with self.assertRaises(ValueError):
            vct.POLY_RING_FOUR.divmod_poly(vct.POLY_RING_FOUR.one, vct.POLY_RING_FOUR.zero)
        with self.assertRaises(ValueError):
            vct.POLY_RING_FOUR.normalize_monic(vct.POLY_RING_FOUR.zero)
        with self.assertRaises(ValueError):
            vct.RAT_FIELD_FOUR.from_fraction(vct.POLY_RING_FOUR.one, vct.POLY_RING_FOUR.zero)
        with self.assertRaises(ValueError):
            vct.RAT_FIELD_FOUR.inv(vct.RAT_FIELD_FOUR.zero)
        # Non-field base ring must reject Euclidean divmod/gcd with ValueError.
        with self.assertRaises(ValueError):
            vct.BIVARIATE_POLY_RING_FOUR.divmod_poly(
                vct.BIVARIATE_POLY_RING_FOUR.one,
                vct.BIVARIATE_POLY_RING_FOUR.var,
            )

    def test_rejects_bad_containers_and_uniterable_sequences_without_leaking_type_errors(self) -> None:
        bad_containers: tuple[object, ...] = (
            123,
            None,
            {0, 1},
            "01",
            b"01",
            bytearray(b"01"),
            memoryview(b"01"),
            memoryview(b"abcd").cast("B", (2, 2)),
            UniterableList([0, 1]),
            BrokenIndexSequence([0, 1]),
        )
        for bad in bad_containers:
            with self.assertRaises(ValueError):
                vct.validate_even_vector(vct.FIELD_TWO, bad)
            with self.assertRaises(ValueError):
                vct.eval_quad_f(vct.FIELD_TWO, bad)
            with self.assertRaises(ValueError):
                vct.eval_cubic_h(vct.FIELD_TWO, bad)
            with self.assertRaises(ValueError):
                vct.eval_symplectic(vct.FIELD_TWO, bad, (0, 1))
            with self.assertRaises(ValueError):
                vct.apply_kao_sun_involution(vct.FIELD_TWO, bad, 0)
            with self.assertRaises(ValueError):
                vct.POLY_RING_TWO.from_coeffs(bad)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vct.rref_over_field(vct.FIELD_TWO, bad)
            with self.assertRaises(ValueError):
                vct.rref_over_field(vct.FIELD_TWO, [bad])
            with self.assertRaises(ValueError):
                vct.is_rref_defined_over_prime_subfield(vct.FIELD_TWO, bad)
            with self.assertRaises(ValueError):
                vct.is_vector_in_row_span(vct.FIELD_TWO, ((1, 0),), (0,), bad)

        # Odd-length, empty, mismatched-length, and cross-ring inputs.
        with self.assertRaises(ValueError):
            vct.eval_quad_f(vct.FIELD_FOUR, ())
        with self.assertRaises(ValueError):
            vct.eval_quad_f(vct.FIELD_FOUR, (0, 1, 2))
        with self.assertRaises(ValueError):
            vct.eval_symplectic(vct.FIELD_FOUR, (0, 1), (0, 1, 2, 3))
        with self.assertRaises(ValueError):
            vct.POLY_RING_FOUR.add(vct.POLY_RING_TWO.one, vct.POLY_RING_FOUR.one)
        with self.assertRaises(ValueError):
            vct.RAT_FIELD_FOUR.add(vct.RAT_FIELD_TWO.one, vct.RAT_FIELD_FOUR.one)
        with self.assertRaises(ValueError):
            vct.eval_quad_f("not_a_ring", (0, 1))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            vct.eval_quad_f(vct.CharTwoRing(), (0, 1))
        with self.assertRaises(ValueError):
            vct.rref_over_field(vct.CharTwoField(), ((0, 1),))

        class EmptyRingSub(vct.CharTwoRing):
            pass

        class EmptyFieldSub(vct.CharTwoField):
            pass

        with self.assertRaises(ValueError):
            vct.eval_quad_f(EmptyRingSub(), (0, 1))
        with self.assertRaises(ValueError):
            vct.rref_over_field(EmptyFieldSub(), ((0, 1),))
        with self.assertRaises(ValueError):
            vct.is_rref_defined_over_prime_subfield(vct.FIELD_FOUR, ((1, 2, None),))
        with self.assertRaises(ValueError):
            vct.is_rref_defined_over_prime_subfield(
                vct.FIELD_FOUR, ((1, 2), UniterableList([0, 1]))
            )

        class BrokenCmpInt(int):
            def __lt__(self, other: object) -> bool:
                raise TypeError("broken comparison")

            def __le__(self, other: object) -> bool:
                raise TypeError("broken comparison")

        with self.assertRaises(ValueError):
            vct.kao_sun_theorem_a_count(BrokenCmpInt(2), 1, 0)
        self.assertFalse(vct.FIELD_FOUR.is_member(BrokenCmpInt(1)))
        with self.assertRaises(ValueError):
            vct.eval_quad_f(vct.FIELD_FOUR, (BrokenCmpInt(1), 0))

    def test_constructor_validation_rejects_bad_ring_and_field_definitions(self) -> None:
        with self.assertRaises(ValueError):
            vct.BinaryExtensionField(name="", degree=2, modulus=0b111)
        with self.assertRaises(ValueError):
            vct.BinaryExtensionField(name="wrong_deg", degree=2, modulus=0b1011)
        with self.assertRaises(ValueError):
            vct.BinaryExtensionField(name="bool_deg", degree=True, modulus=0b10)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            vct.UnivariatePolyRing(vct.FIELD_TWO, indeterminate="")
        with self.assertRaises(ValueError):
            vct.UnivariatePolyRing("not_a_ring", indeterminate="t")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            vct.RationalFuncField(vct.BIVARIATE_POLY_RING_FOUR)
        with self.assertRaises(ValueError):
            vct.RationalFunc(vct.BIVARIATE_POLY_RING_FOUR, vct.BIVARIATE_POLY_RING_FOUR.one)
        with self.assertRaises(ValueError):
            vct.RationalFunc("not_a_poly_ring", vct.POLY_RING_TWO.one)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            vct.POLY_RING_FOUR.zero.leading_coeff()
        with self.assertRaises(ValueError):
            vct.POLY_RING_FOUR.var.constant_value()

    def test_end_to_end_verification_suite(self) -> None:
        report = vct.run_all_verifications()
        self.assertEqual(
            set(report.keys()),
            {
                "field_two_counts",
                "kao_sun_theorem_a",
                "field_four_subspaces",
                "transcendental_identities",
            },
        )


if __name__ == "__main__":
    unittest.main()
