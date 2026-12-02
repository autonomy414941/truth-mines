#!/usr/bin/env python3
"""Unit tests for verify_metacyclic_determinants.py."""

from __future__ import annotations

import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_metacyclic_determinants as vmd


class BrokenOrderInt(int):
    """Int subclass with hostile comparison methods to test strict type checks."""

    def __lt__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")

    def __le__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")

    def __gt__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")

    def __ge__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")


class TypeErrorList(list):
    """List subclass whose iteration raises TypeError."""

    def __iter__(self):
        raise TypeError("iteration refused")


class NotImplementedList(list):
    """List subclass whose iteration raises NotImplementedError."""

    def __iter__(self):
        raise NotImplementedError("iteration unimplemented")


class SubclassDict(dict):
    """Dict subclass to verify exact dict boundary enforcement."""


class CyclotomicRingBehaviorTest(unittest.TestCase):
    def test_cyclotomic_relation_and_arithmetic(self) -> None:
        for prime in (3, 5, 7, 11):
            total = vmd.CyclotomicInt.zero(prime)
            for exp in range(prime):
                total = total + vmd.CyclotomicInt.omega_power(prime, exp)
            self.assertEqual(total, vmd.CyclotomicInt.zero(prime))
            self.assertEqual(
                vmd.CyclotomicInt.omega_power(prime, prime),
                vmd.CyclotomicInt.one(prime),
            )

            alpha = vmd.CyclotomicInt.from_int(prime, 2) + vmd.CyclotomicInt.omega_power(prime, 1)
            beta = (
                vmd.CyclotomicInt.one(prime)
                - vmd.CyclotomicInt.omega_power(prime, 1)
                - vmd.CyclotomicInt.omega_power(prime, 2)
            )
            self.assertEqual(alpha * beta, beta * alpha)
            self.assertEqual((alpha * beta).norm(), alpha.norm() * beta.norm())
            self.assertEqual((alpha + beta).trace(), alpha.trace() + beta.trace())

    def test_pi_valuation_and_exact_division(self) -> None:
        for prime in (3, 5, 7):
            pi_elem = vmd.CyclotomicInt.uniformizer(prime)
            self.assertEqual(pi_elem.norm(), prime)
            self.assertEqual(pi_elem.pi_valuation(), 1)
            self.assertEqual(vmd.CyclotomicInt.from_int(prime, prime).pi_valuation(), prime - 1)

            unit = vmd.CyclotomicInt.cyclotomic_unit(prime, 2)
            elem = pi_elem.power(3) * unit
            self.assertEqual(elem.pi_valuation(), 3)
            self.assertTrue(elem.divisible_by_pi_power(3))
            self.assertFalse(elem.divisible_by_pi_power(4))
            self.assertEqual(elem.exact_div_pi_power(3), unit)

            # Tampering: adding p = unit * pi^(p-1) breaks divisibility by pi^p.
            high_power = pi_elem.power(prime)
            self.assertTrue(high_power.divisible_by_pi_power(prime))
            tampered = high_power + vmd.CyclotomicInt.from_int(prime, prime)
            self.assertFalse(tampered.divisible_by_pi_power(prime))
            self.assertEqual(tampered.pi_valuation(), prime - 1)

    def test_truncated_ring_homomorphism_and_log_additivity(self) -> None:
        for prime in (5, 7, 11):
            exp_poly = vmd.TruncatedPoly.truncated_exp(prime)
            # Phi_p(E(w)) == 0 in F_p[w]/(w^(p-1)).
            power_poly = vmd.TruncatedPoly(prime, (1,) + (0,) * (prime - 2))
            phi_sum = vmd.TruncatedPoly.zero(prime)
            for _ in range(prime):
                phi_sum = phi_sum + power_poly
                power_poly = power_poly * exp_poly
            self.assertEqual(phi_sum, vmd.TruncatedPoly.zero(prime))

            first = vmd.CyclotomicInt.from_int(prime, 2) + vmd.CyclotomicInt.omega_power(prime, 1)
            second = (
                vmd.CyclotomicInt.from_int(prime, 3)
                - vmd.CyclotomicInt.omega_power(prime, 2)
            )
            self.assertEqual(
                vmd.cyclotomic_to_truncated(first * second),
                vmd.cyclotomic_to_truncated(first) * vmd.cyclotomic_to_truncated(second),
            )
            self.assertEqual(
                vmd.ell_top(first * second),
                (vmd.ell_top(first) + vmd.ell_top(second)) % prime,
            )

            # Tampering a unit by subtracting pi^(p-2) shifts ell_{p-2} away from zero.
            unit = vmd.CyclotomicInt.cyclotomic_unit(prime, 2)
            self.assertEqual(vmd.ell_top(unit), 0)
            pi_top = vmd.CyclotomicInt.uniformizer(prime).power(prime - 2)
            tampered_unit = unit - pi_top
            expected_shift = pow(unit.residue_mod_pi(), -1, prime)
            self.assertEqual(vmd.ell_top(tampered_unit), expected_shift)
            self.assertNotEqual(vmd.ell_top(tampered_unit), 0)


class MatrixDeterminantBehaviorTest(unittest.TestCase):
    def test_bareiss_integer_determinant(self) -> None:
        self.assertEqual(vmd.integer_matrix_det_bareiss(((7,),)), 7)
        self.assertEqual(
            vmd.integer_matrix_det_bareiss(((0, 1, 2), (3, 4, 5), (6, 7, 9))),
            -3,
        )
        self.assertEqual(
            vmd.integer_matrix_det_bareiss(((1, 2, 3), (4, 5, 6), (7, 8, 9))),
            0,
        )
        # Tampering one entry changes the determinant deterministically.
        self.assertEqual(
            vmd.integer_matrix_det_bareiss(((1, 2, 3), (4, 5, 6), (7, 8, 10))),
            -3,
        )

    def test_cyclotomic_matrix_determinant_multiplicativity_and_singularity(self) -> None:
        prime = 5
        first_elem = vmd.GroupRingElement(
            prime,
            {(0, 0): 2, (1, 0): -1, (0, 1): 1, (6, 2): 1},
        )
        second_elem = vmd.GroupRingElement(
            prime,
            {(0, 0): 1, (2, 0): 1, (0, 3): -1, (11, 1): 2},
        )
        mat_first = first_elem.representation_matrix()
        mat_second = second_elem.representation_matrix()
        mat_prod = vmd.cyclotomic_matrix_mul(mat_first, mat_second, prime)
        self.assertEqual(
            vmd.cyclotomic_matrix_det(mat_prod, prime),
            vmd.cyclotomic_matrix_det(mat_first, prime)
            * vmd.cyclotomic_matrix_det(mat_second, prime),
        )
        self.assertEqual(mat_prod, (first_elem * second_elem).representation_matrix())

        # Singular element 1 - y has det(I - U) == 0.
        one_elem = vmd.GroupRingElement.from_monomial(prime, 0, 0, 1)
        gen_y = vmd.GroupRingElement.from_monomial(prime, 0, 1, 1)
        self.assertEqual((one_elem - gen_y).delta(), vmd.CyclotomicInt.zero(prime))


class GroupAndVerifierBehaviorTest(unittest.TestCase):
    def test_frobenius_matches_full_matrix_on_custom_group_three_elements(self) -> None:
        samples = (
            vmd.GroupRingElement(3, {(0, 0): 1, (1, 0): 1}),
            vmd.GroupRingElement(3, {(0, 0): 2, (1, 1): -1, (4, 2): 1, (7, 0): 1}),
            vmd.GroupRingElement(3, {(0, 0): 3, (2, 1): 1, (5, 2): -1}),
        )
        for sample in samples:
            self.assertEqual(
                sample.full_group_determinant(),
                sample.frobenius_factorization().group_determinant,
            )

    def test_tampered_orthogonality_and_require_condition_under_optimize(self) -> None:
        prime = 5
        poly = vmd.AbelianRingElement(prime, {(0, 0): 2, (1, 0): -1, (0, 1): 1, (2, 1): 1})
        lhs = (prime * prime) * poly.theta()
        rhs = (poly.augmentation() ** prime) + sum(
            poly.eval_at_line(line).power(prime).trace()
            for line in poly.projective_lines()
        )
        self.assertEqual(lhs, rhs)
        # Tampering theta by 1 violates the exact identity.
        self.assertNotEqual((prime * prime) * (poly.theta() + 1), rhs)

        # VerificationFailure is raised even under python3 -O (no assert dependency).
        with self.assertRaises(vmd.VerificationFailure):
            vmd._require_condition(False, "tampered check")

    def test_full_verification_suite_passes_with_expected_values(self) -> None:
        report = vmd.run_all_verifications()
        self.assertEqual(report.small_prime_witnesses.three_sharp_det, 3 ** 9)
        self.assertEqual(
            report.small_prime_witnesses.three_residue_dets,
            tuple((3 ** 9) * idx for idx in range(5)),
        )
        self.assertEqual(report.small_prime_witnesses.three_coprime_dets, (24470992, 62))
        self.assertEqual(report.small_prime_witnesses.five_family_dets[1], 5 ** 14)
        self.assertEqual(report.small_prime_witnesses.five_coprime_det, 57)
        self.assertEqual(report.small_prime_witnesses.five_sharp_valuation, 13)
        self.assertEqual(report.small_prime_witnesses.seven_sharp_valuation, 17)
        self.assertEqual(report.delta_congruences.primes_checked, (5, 7))
        self.assertEqual(report.wolstenholme_and_trace.prime_three_remainder_mod_cube, 18)
        self.assertEqual(report.wolstenholme_and_trace.prime_three_pi_sixth_trace, -54)
        self.assertEqual(len(report.wolstenholme_and_trace.wolstenholme_primes), 13)
        self.assertEqual(report.unit_vanishing.primes_checked, (5, 7, 11, 13))
        self.assertEqual(report.orthogonality_and_obstruction.primes_checked, (3, 5, 7))
        self.assertEqual(
            report.orthogonality_and_obstruction.boundary_obstruction_primes,
            (5, 7),
        )


class AdversarialBoundaryValidationTest(unittest.TestCase):
    def test_rejects_bool_int_subclass_and_float(self) -> None:
        evil_prime = BrokenOrderInt(5)
        evil_coeff = BrokenOrderInt(1)
        for bad_int in (True, False, evil_prime, 5.0, "5", None):
            with self.assertRaises(ValueError):
                vmd.require_strict_int(bad_int, "val")
            with self.assertRaises(ValueError):
                vmd.is_prime_int(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vmd.CyclotomicInt.zero(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vmd.MetacyclicGroup(bad_int)  # type: ignore[arg-type]

        for bad_coeff in (True, False, evil_coeff, 1.0, "1", None):
            with self.assertRaises(ValueError):
                vmd.CyclotomicInt(5, (1, 0, 0, bad_coeff))
            with self.assertRaises(ValueError):
                vmd.TruncatedPoly(5, (1, 0, 0, bad_coeff))
            with self.assertRaises(ValueError):
                vmd.exact_p_adic_valuation(bad_coeff, 5)  # type: ignore[arg-type]

        # Even prime and composite odd numbers are rejected by require_odd_prime.
        for non_odd_prime in (-5, 0, 1, 2, 4, 9, 15, 25):
            with self.assertRaises(ValueError):
                vmd.require_odd_prime(non_odd_prime)

    def test_rejects_strings_bytes_memoryview_and_uniterable_containers(self) -> None:
        bad_containers = (
            "1234",
            b"1234",
            bytearray(b"1234"),
            memoryview(b"1234"),
            {0: 1, 1: 2, 2: 3, 3: 4},
            {1, 2, 3, 4},
            frozenset((1, 2, 3, 4)),
            TypeErrorList([1, 2, 3, 4]),
            NotImplementedList([1, 2, 3, 4]),
            42,
            None,
        )
        for container in bad_containers:
            with self.assertRaises(ValueError):
                vmd.CyclotomicInt(5, container)
            with self.assertRaises(ValueError):
                vmd.TruncatedPoly(5, container)
            with self.assertRaises(ValueError):
                vmd.integer_matrix_det_bareiss(container)

        # Uniterable inner row in matrix also raises ValueError.
        with self.assertRaises(ValueError):
            vmd.integer_matrix_det_bareiss(([1, 0], TypeErrorList([0, 1])))
        with self.assertRaises(ValueError):
            vmd.integer_matrix_det_bareiss(([1, 0], NotImplementedList([0, 1])))

        # Non-exact dict subclasses rejected in ring constructors.
        with self.assertRaises(ValueError):
            vmd.GroupRingElement(3, SubclassDict({(0, 0): 1}))
        with self.assertRaises(ValueError):
            vmd.AbelianRingElement(3, SubclassDict({(0, 0): 1}))

    def test_validates_all_trailing_items_without_short_circuiting(self) -> None:
        # Trailing bad element in sequence longer than expected_length.
        with self.assertRaises(ValueError):
            vmd.require_int_sequence((1, 2, 3, True), "seq", expected_length=2)
        with self.assertRaises(ValueError):
            vmd.CyclotomicInt(5, (1, 0, 0, BrokenOrderInt(2)))

        # Zero first row in integer matrix must not short-circuit before validating row two.
        with self.assertRaises(ValueError):
            vmd.integer_matrix_det_bareiss(((0, 0), (1, True)))
        with self.assertRaises(ValueError):
            vmd.integer_matrix_det_bareiss(((0, 0), (1, BrokenOrderInt(2))))

        # Zero exponent in cyclotomic_matrix_power must still validate every matrix entry.
        one_five = vmd.CyclotomicInt.one(5)
        with self.assertRaises(ValueError):
            vmd.cyclotomic_matrix_power(((one_five, one_five), (one_five, "bad")), 0, 5)

        # Zero CyclotomicInt must still validate exponent before returning True.
        zero_five = vmd.CyclotomicInt.zero(5)
        with self.assertRaises(ValueError):
            zero_five.divisible_by_pi_power(True)
        with self.assertRaises(ValueError):
            zero_five.divisible_by_pi_power(-1)

        # Zero leading coefficient in dict must not prevent validating trailing malformed entry.
        with self.assertRaises(ValueError):
            vmd.GroupRingElement(3, {(0, 0): 0, (1, 0): True})
        with self.assertRaises(ValueError):
            vmd.GroupRingElement(3, {(0, 0): 0, (1, 0): BrokenOrderInt(1)})
        with self.assertRaises(ValueError):
            vmd.AbelianRingElement(3, {(0, 0): 0, (1, 0): 2.0})

    def test_prime_mismatch_and_domain_errors(self) -> None:
        elem_five = vmd.CyclotomicInt.one(5)
        elem_seven = vmd.CyclotomicInt.one(7)
        with self.assertRaises(ValueError):
            _ = elem_five + elem_seven
        with self.assertRaises(ValueError):
            _ = elem_five * elem_seven
        with self.assertRaises(ValueError):
            vmd.ell_top(vmd.CyclotomicInt.uniformizer(5))
        with self.assertRaises(ValueError):
            vmd.trace_homomorphism_psi(vmd.CyclotomicInt.one(3))
        with self.assertRaises(ValueError):
            vmd.CyclotomicInt.zero(5).pi_valuation()
        with self.assertRaises(ValueError):
            vmd.MetacyclicGroup(3).verify_axioms(check_all_triples=1)  # type: ignore[arg-type]

        # Reject UserDict as sequence/matrix container.
        from collections import UserDict

        with self.assertRaises(ValueError):
            vmd.require_strict_sequence(UserDict({(1, 0): 1}), "seq")
        with self.assertRaises(ValueError):
            vmd.integer_matrix_det_bareiss(UserDict({(1, 0): 1, (0, 1): 1}))

        # Reject mutated CyclotomicInt with float coefficients in scale and 0-th power.
        tampered = vmd.CyclotomicInt.one(5)
        tampered.coeffs = (1.5, 0, 0, 0)  # type: ignore[assignment]
        one_five = vmd.CyclotomicInt.one(5)
        with self.assertRaises(ValueError):
            vmd.cyclotomic_matrix_scale(((one_five,),), tampered, 5)
        with self.assertRaises(ValueError):
            vmd.cyclotomic_matrix_power(((tampered,),), 0, 5)

        # Reject duplicate normalized keys in GroupRingElement and AbelianRingElement.
        class HashablePair:
            def __init__(self, first: int, second: int) -> None:
                self._items = (first, second)

            def __iter__(self):
                return iter(self._items)

            def __hash__(self) -> int:
                return hash(("HashablePair", self._items))

            def __eq__(self, other: object) -> bool:
                return isinstance(other, HashablePair) and self._items == other._items

        with self.assertRaises(ValueError):
            vmd.GroupRingElement(3, {(1, 0): 1, HashablePair(1, 0): 2})
        with self.assertRaises(ValueError):
            vmd.AbelianRingElement(3, {(1, 0): 1, HashablePair(1, 0): 2})

        # Reject malformed report dataclasses (including bypassing __post_init__ in main).
        from dataclasses import replace

        valid_report = vmd.run_all_verifications()
        with self.assertRaises(ValueError):
            replace(
                valid_report.small_prime_witnesses,
                three_sharp_det=True,  # type: ignore[arg-type]
            )
        with self.assertRaises(ValueError):
            replace(
                valid_report.delta_congruences,
                primes_checked="malformed",  # type: ignore[arg-type]
            )
        forged_small = object.__new__(vmd.SmallPrimeVerificationResult)
        for field_name in valid_report.small_prime_witnesses.__dataclass_fields__:
            object.__setattr__(
                forged_small,
                field_name,
                getattr(valid_report.small_prime_witnesses, field_name),
            )
        object.__setattr__(forged_small, "three_sharp_det", True)
        forged_report = object.__new__(vmd.FullVerificationReport)
        object.__setattr__(forged_report, "small_prime_witnesses", forged_small)
        object.__setattr__(forged_report, "delta_congruences", valid_report.delta_congruences)
        object.__setattr__(forged_report, "wolstenholme_and_trace", valid_report.wolstenholme_and_trace)
        object.__setattr__(forged_report, "unit_vanishing", valid_report.unit_vanishing)
        object.__setattr__(
            forged_report,
            "orthogonality_and_obstruction",
            valid_report.orthogonality_and_obstruction,
        )
        with self.assertRaises(ValueError):
            vmd._validate_full_verification_report(forged_report)

        # Reject instance-level __post_init__ shadowing, wrong witness values,
        # float prime arguments, and mutated left-hand operands in addition.
        object.__setattr__(forged_small, "__post_init__", lambda: None)
        with self.assertRaises(ValueError):
            vmd._validate_full_verification_report(forged_report)
        with self.assertRaises(ValueError):
            replace(valid_report.small_prime_witnesses, three_sharp_det=0)
        with self.assertRaises(ValueError):
            replace(valid_report.small_prime_witnesses, five_family_dets={0: 0})
        with self.assertRaises(ValueError):
            vmd._require_cyclotomic_int(one_five, 5.0, "elem")  # type: ignore[arg-type]
        trunc_five = vmd.TruncatedPoly(5, (1, 0, 0, 0))
        with self.assertRaises(ValueError):
            vmd._require_truncated_poly(trunc_five, 5.0, "poly")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            _ = tampered + one_five
        tampered_trunc = vmd.TruncatedPoly(5, (1, 0, 0, 0))
        tampered_trunc.coeffs = (0.5, 0, 0, 0)  # type: ignore[assignment]
        with self.assertRaises(ValueError):
            _ = tampered_trunc + trunc_five


if __name__ == "__main__":
    unittest.main()
