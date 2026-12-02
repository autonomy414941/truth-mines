#!/usr/bin/env python3
"""Unit and adversarial validation tests for verify_generalized_commutator.py."""

from __future__ import annotations

from collections import UserDict
from dataclasses import replace
from enum import IntEnum
import io
import pathlib
import sys
import unittest
from contextlib import redirect_stdout

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_generalized_commutator as vgc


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


class SampleIntEnum(IntEnum):
    TWO = 2
    THREE = 3


class EvilStr(str):
    """Str subclass to test exact str key enforcement in report dicts."""


class SubclassDict(dict):
    """Dict subclass to verify exact dict boundary enforcement."""


class TypeErrorList(list):
    """List subclass whose iteration raises TypeError."""

    def __iter__(self):
        raise TypeError("iteration refused")


class NotImplementedList(list):
    """List subclass whose iteration raises NotImplementedError."""

    def __iter__(self):
        raise NotImplementedError("iteration unimplemented")


class LinearAlgebraBehaviorTest(unittest.TestCase):
    def test_determinant_inverse_and_commutator_primitives(self) -> None:
        # Multiplicativity of determinants and exact inverses across small primes.
        mat_a = ((1, 2, 0), (0, 1, 3), (2, 1, 2))
        mat_b = ((2, 1, 4), (1, 0, 2), (3, 2, 1))
        prime = 5
        det_a = vgc.mat_det_mod_p(mat_a, prime)
        det_b = vgc.mat_det_mod_p(mat_b, prime)
        prod_ab = vgc.mat_mul(mat_a, mat_b, prime)
        self.assertEqual(vgc.mat_det_mod_p(prod_ab, prime), (det_a * det_b) % prime)
        self.assertEqual(det_a, 1)
        inv_a = vgc.mat_inv_mod_p(mat_a, prime)
        self.assertIsNotNone(inv_a)
        self.assertEqual(vgc.mat_mul(mat_a, inv_a, prime), vgc.mat_eye(3))
        self.assertEqual(vgc.mat_mul(inv_a, mat_a, prime), vgc.mat_eye(3))

        # Singular matrices return det 0, None inverse, and exact ranks mod 5.
        singular_rank1 = ((1, 2, 3), (2, 4, 1), (0, 0, 0))
        self.assertEqual(vgc.mat_det_mod_p(singular_rank1, prime), 0)
        self.assertIsNone(vgc.mat_inv_mod_p(singular_rank1, prime))
        self.assertEqual(vgc.mat_rank_mod_p(singular_rank1, prime), 1)
        singular_rank2 = ((1, 2, 3), (2, 4, 2), (0, 0, 0))
        self.assertEqual(vgc.mat_det_mod_p(singular_rank2, prime), 0)
        self.assertIsNone(vgc.mat_inv_mod_p(singular_rank2, prime))
        self.assertEqual(vgc.mat_rank_mod_p(singular_rank2, prime), 2)

        # Dimension 1 arithmetic and trace.
        self.assertEqual(vgc.mat_det_mod_p(((4,),), 5), 4)
        self.assertEqual(vgc.mat_inv_mod_p(((4,),), 5), ((4,),))
        self.assertEqual(vgc.mat_det_mod_p(((0,),), 5), 0)
        self.assertIsNone(vgc.mat_inv_mod_p(((0,),), 5))
        self.assertEqual(vgc.mat_trace(mat_a, prime), 4)

        # Generalized commutator matches A X Y - B Y X explicitly.
        mat_x = ((1, 0, 2), (3, 1, 0), (0, 4, 1))
        mat_y = ((0, 1, 1), (2, 3, 4), (1, 0, 2))
        lhs = vgc.generalized_commutator(mat_a, mat_b, mat_x, mat_y, prime)
        rhs = vgc.mat_sub(
            vgc.mat_mul(vgc.mat_mul(mat_a, mat_x, prime), mat_y, prime),
            vgc.mat_mul(vgc.mat_mul(mat_b, mat_y, prime), mat_x, prime),
            prime,
        )
        self.assertEqual(lhs, rhs)


class CommutatorAndEqualCaseTest(unittest.TestCase):
    def test_krylov_permutation_block_shift_scalar_and_special_matrices(self) -> None:
        # Scalar trace-zero matrices c I_n whenever p | n (including char 2 and char 3, 5).
        for dim, prime in ((2, 2), (3, 3), (4, 2), (5, 5), (6, 2), (6, 3)):
            for scalar in range(prime):
                scalar_mat = tuple(
                    tuple(scalar if i == j else 0 for j in range(dim))
                    for i in range(dim)
                )
                mat_x, mat_y = vgc.construct_commutator_factors(scalar_mat, prime)
                comm = vgc.mat_sub(
                    vgc.mat_mul(mat_x, mat_y, prime),
                    vgc.mat_mul(mat_y, mat_x, prime),
                    prime,
                )
                self.assertEqual(comm, scalar_mat)

        # Dimension 1 trace-zero matrix.
        x1, y1 = vgc.construct_commutator_factors(((0,),), 2)
        self.assertEqual(vgc.generalized_commutator(((1,),), ((1,),), x1, y1, 2), ((0,),))

        # Irreducible companion matrix over F_2 (x^3 + x + 1, trace 0).
        irred_f2 = ((0, 0, 1), (1, 0, 1), (0, 1, 0))
        mat_x, mat_y = vgc.construct_commutator_factors(irred_f2, 2)
        self.assertEqual(
            vgc.mat_sub(vgc.mat_mul(mat_x, mat_y, 2), vgc.mat_mul(mat_y, mat_x, 2), 2),
            irred_f2,
        )

        # Multiple Krylov blocks with nonzero individual block traces summing to 0.
        multi_block = (
            (0, 1, 0, 0),
            (1, 1, 1, 0),
            (0, 0, 1, 1),
            (0, 0, 0, 0),
        )
        mat_x, mat_y = vgc.construct_commutator_factors(multi_block, 2)
        self.assertEqual(
            vgc.mat_sub(vgc.mat_mul(mat_x, mat_y, 2), vgc.mat_mul(mat_y, mat_x, 2), 2),
            multi_block,
        )

    def test_brute_force_ground_truth_equal_cases_on_m2_f2(self) -> None:
        all_mats = [
            ((a00, a01), (a10, a11))
            for a00 in range(2)
            for a01 in range(2)
            for a10 in range(2)
            for a11 in range(2)
        ]

        # Invertible A = B: exact brute-force image equals {Z : tr(A^{-1} Z) = 0}.
        inv_a = ((1, 1), (1, 0))
        inv_a_inv = vgc.mat_inv_mod_p(inv_a, 2)
        self.assertIsNotNone(inv_a_inv)
        brute_image_inv = {
            vgc.generalized_commutator(inv_a, inv_a, mat_x, mat_y, 2)
            for mat_x in all_mats
            for mat_y in all_mats
        }
        expected_inv = {
            mat_z
            for mat_z in all_mats
            if vgc.mat_trace(vgc.mat_mul(inv_a_inv, mat_z, 2), 2) == 0
        }
        self.assertEqual(len(brute_image_inv), 8)
        self.assertEqual(brute_image_inv, expected_inv)
        for mat_z in expected_inv:
            target_m = vgc.mat_mul(inv_a_inv, mat_z, 2)
            mat_x, mat_y = vgc.construct_commutator_factors(target_m, 2)
            self.assertEqual(vgc.generalized_commutator(inv_a, inv_a, mat_x, mat_y, 2), mat_z)

        # Singular rank-1 A = B: exact brute-force image equals A M_2(F_2) (size 4).
        sing_a = ((1, 1), (1, 1))
        brute_image_sing = {
            vgc.generalized_commutator(sing_a, sing_a, mat_x, mat_y, 2)
            for mat_x in all_mats
            for mat_y in all_mats
        }
        expected_sing = {vgc.mat_mul(sing_a, mat_w, 2) for mat_w in all_mats}
        self.assertEqual(len(brute_image_sing), 4)
        self.assertEqual(brute_image_sing, expected_sing)
        for mat_w in all_mats:
            mat_x, mat_y = vgc.construct_equal_singular_witness(sing_a, mat_w, 2)
            self.assertEqual(
                vgc.generalized_commutator(sing_a, sing_a, mat_x, mat_y, 2),
                vgc.mat_mul(sing_a, mat_w, 2),
            )

    def test_singular_kernel_shift_higher_dimension_nonzero_trace_right_factor(self) -> None:
        # Rank-2 singular A in M_3(F_5) with W having tr(W) = 3 != 0.
        mat_a = ((1, 2, 0), (0, 1, 3), (1, 3, 3))
        self.assertEqual(vgc.mat_det_mod_p(mat_a, 5), 0)
        right_w = ((1, 4, 2), (3, 1, 0), (2, 1, 1))
        self.assertEqual(vgc.mat_trace(right_w, 5), 3)
        mat_x, mat_y = vgc.construct_equal_singular_witness(mat_a, right_w, 5)
        self.assertEqual(
            vgc.generalized_commutator(mat_a, mat_a, mat_x, mat_y, 5),
            vgc.mat_mul(mat_a, right_w, 5),
        )


class DistinctPairWitnessTest(unittest.TestCase):
    def test_all_five_structural_subcases_and_tampering_detection(self) -> None:
        cases = (
            # r < n in M_3(F_2)
            (
                "r<n",
                2,
                ((1, 0, 1), (0, 1, 0), (0, 0, 0)),
                ((0, 1, 1), (1, 0, 0), (0, 0, 0)),
            ),
            # A_inv with det(A^{-1} B - I) = 0 in M_3(F_3)
            (
                "A_inv",
                3,
                ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
                ((0, 1, 0), (0, 1, 0), (0, 0, 1)),
            ),
            # B_inv with A singular and det(B^{-1} A - I) = 0 in M_3(F_3)
            (
                "B_inv",
                3,
                ((0, 0, 0), (1, 1, 0), (0, 0, 1)),
                ((1, 0, 0), (0, 1, 0), (0, 0, 1)),
            ),
            # both_sing_d2=0 in M_3(F_2)
            (
                "both_sing_d2=0",
                2,
                ((1, 1, 0), (0, 0, 0), (0, 0, 0)),
                ((0, 0, 0), (1, 0, 1), (0, 1, 0)),
            ),
            # both_sing_d2>0 in M_3(F_2) (rank 2 + rank 2, col sum = F_2^3, d2 = 1)
            (
                "both_sing_d2>0",
                2,
                ((1, 0, 1), (0, 1, 0), (0, 0, 0)),
                ((0, 0, 0), (1, 0, 0), (0, 1, 1)),
            ),
        )
        for expected_subcase, prime, mat_a, mat_b in cases:
            self.assertEqual(vgc.classify_distinct_pair_subcase(mat_a, mat_b, prime), expected_subcase)
            witness_x = vgc.construct_distinct_pair_witness(mat_a, mat_b, prime)
            col_sum_dim, img_rank = vgc.verify_distinct_pair_surjectivity(mat_a, mat_b, witness_x, prime)
            self.assertEqual(img_rank, col_sum_dim * len(mat_a))

        # Tampering: singular witness X_0 must raise VerificationFailure.
        mat_a = ((1, 0), (0, 1))
        mat_b = ((0, 0), (0, 1))
        singular_x = ((1, 0), (0, 0))
        with self.assertRaises(vgc.VerificationFailure):
            vgc.verify_distinct_pair_surjectivity(mat_a, mat_b, singular_x, 2)

        # Tampering: invertible but non-surjective X = I_2 (det(B - I) = 0) must raise VerificationFailure.
        with self.assertRaises(vgc.VerificationFailure):
            vgc.verify_distinct_pair_surjectivity(mat_a, mat_b, ((1, 0), (0, 1)), 2)

        # VerificationFailure works even under python3 -O (no assert dependency).
        with self.assertRaises(vgc.VerificationFailure):
            vgc._require_condition(False, "deliberate failure")

    def test_brute_force_ground_truth_distinct_cases_on_m2_f2(self) -> None:
        all_mats = [
            ((a00, a01), (a10, a11))
            for a00 in range(2)
            for a01 in range(2)
            for a10 in range(2)
            for a11 in range(2)
        ]
        distinct_reps = (
            ("r<n", ((1, 0), (0, 0)), ((0, 1), (0, 0))),
            ("A_inv", ((1, 0), (0, 1)), ((0, 0), (0, 1))),
            ("B_inv", ((1, 1), (0, 0)), ((1, 0), (0, 1))),
            ("both_sing_d2=0", ((1, 0), (0, 0)), ((0, 0), (0, 1))),
        )
        for expected_subcase, mat_a, mat_b in distinct_reps:
            self.assertEqual(vgc.classify_distinct_pair_subcase(mat_a, mat_b, 2), expected_subcase)
            witness_x = vgc.construct_distinct_pair_witness(mat_a, mat_b, 2)
            slice_image = {
                vgc.generalized_commutator(mat_a, mat_b, witness_x, mat_y, 2)
                for mat_y in all_mats
            }
            full_image = {
                vgc.generalized_commutator(mat_a, mat_b, mat_x, mat_y, 2)
                for mat_x in all_mats
                for mat_y in all_mats
            }
            expected_sum = {
                vgc.mat_add(vgc.mat_mul(mat_a, mat_u, 2), vgc.mat_mul(mat_b, mat_v, 2), 2)
                for mat_u in all_mats
                for mat_v in all_mats
            }
            self.assertEqual(slice_image, expected_sum)
            self.assertEqual(full_image, expected_sum)


class FullSuiteIntegrationTest(unittest.TestCase):
    def test_full_verification_suite_and_cli(self) -> None:
        report = vgc.run_all_verifications()
        validated = vgc._validate_full_verification_report(report)
        self.assertIs(validated, report)

        self.assertEqual(report.dimension_one.primes_checked, (2, 3, 5))
        self.assertEqual(report.dimension_one.total_pairs_checked, 38)
        self.assertEqual(report.dimension_one.equal_invertible_pairs, 7)
        self.assertEqual(report.dimension_one.equal_singular_pairs, 3)
        self.assertEqual(report.dimension_one.distinct_pairs, 28)

        self.assertEqual(report.exhaustive_m2_f2.total_pairs, 256)
        self.assertEqual(report.exhaustive_m2_f2.equal_invertible_pairs, 6)
        self.assertEqual(report.exhaustive_m2_f2.equal_singular_pairs, 10)
        self.assertEqual(report.exhaustive_m2_f2.distinct_pairs, 240)
        self.assertEqual(report.exhaustive_m2_f2.equal_invertible_witnesses_verified, 48)
        self.assertEqual(report.exhaustive_m2_f2.equal_singular_basis_verified, 18)
        self.assertEqual(
            report.exhaustive_m2_f2.distinct_subcase_counts,
            {"r<n": 36, "A_inv": 90, "B_inv": 60, "both_sing_d2=0": 54, "both_sing_d2>0": 0},
        )

        self.assertEqual(len(report.stress_suite.entries), 7)
        for entry in report.stress_suite.entries:
            if entry.dimension >= 3:
                for key in vgc.DISTINCT_SUBCASE_KEYS:
                    self.assertGreater(entry.subcase_counts[key], 0)

        buffer = io.StringIO()
        with redirect_stdout(buffer):
            exit_code = vgc.main()
        self.assertEqual(exit_code, 0)
        self.assertIn("Exhaustive M_2(F_2)^2 (all 256 pairs): OK", buffer.getvalue())


class AdversarialBoundaryValidationTest(unittest.TestCase):
    def test_rejects_bool_int_subclass_int_enum_and_non_primes(self) -> None:
        evil_prime = BrokenOrderInt(3)
        evil_dim = BrokenOrderInt(2)
        for bad_int in (True, False, evil_prime, SampleIntEnum.TWO, 2.0, "2", None):
            with self.assertRaises(ValueError):
                vgc.require_strict_int(bad_int, "val")
            with self.assertRaises(ValueError):
                vgc.is_prime_int(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vgc.require_prime(bad_int)
            with self.assertRaises(ValueError):
                vgc.require_dimension(bad_int)
            with self.assertRaises(ValueError):
                vgc.mat_eye(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vgc.mat_zero(bad_int, 2)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                vgc.run_all_verifications(seed=bad_int)  # type: ignore[arg-type]

        for non_prime in (-7, -2, 0, 1, 4, 6, 9, 15, 25):
            with self.assertRaises(ValueError):
                vgc.require_prime(non_prime)
            with self.assertRaises(ValueError):
                vgc.mat_det_mod_p(((0,),), non_prime)

        for bad_dim in (-3, 0, True, False, evil_dim, SampleIntEnum.TWO, 2.0):
            with self.assertRaises(ValueError):
                vgc.require_dimension(bad_dim)

        # Entries outside [0, p - 1] or non-strict-int entries are rejected.
        for bad_entry in (-1, 3, 4, True, False, BrokenOrderInt(1), SampleIntEnum.TWO, 1.0, "1", None):
            with self.assertRaises(ValueError):
                vgc.require_field_entry(bad_entry, 3, "entry")
            with self.assertRaises(ValueError):
                vgc.mat_det_mod_p(((1, 0), (0, bad_entry)), 3)

    def test_rejects_mappings_sets_strings_ragged_and_empty_containers(self) -> None:
        bad_containers = (
            "10",
            b"10",
            bytearray(b"10"),
            memoryview(b"10"),
            {0: (1, 0), 1: (0, 1)},
            UserDict({0: (1, 0), 1: (0, 1)}),
            SubclassDict({0: (1, 0), 1: (0, 1)}),
            {(1, 0), (0, 1)},
            frozenset(((1, 0), (0, 1))),
            TypeErrorList([(1, 0), (0, 1)]),
            NotImplementedList([(1, 0), (0, 1)]),
            42,
            None,
        )
        for container in bad_containers:
            with self.assertRaises(ValueError):
                vgc.require_matrix_mod_p(container, 2)
            with self.assertRaises(ValueError):
                vgc.mat_rank_mod_p(container, 2)

        # Reject Mapping / Set / str / non-iterable for verify_dimension_one_exhaustive primes.
        for bad_primes in ("23", b"23", {2: 1, 3: 1}, UserDict({2: 1}), {2, 3}, frozenset((2, 3)), TypeErrorList([2]), 2):
            with self.assertRaises(ValueError):
                vgc.verify_dimension_one_exhaustive(primes=bad_primes)  # type: ignore[arg-type]

        # Empty matrix, empty row, ragged matrix, non-square matrix.
        for bad_mat in (
            (),
            ((),),
            ((1, 0), ()),
            ((1, 0), (0,)),
            ((1, 0), (0, 1, 0)),
            ((1, 0), TypeErrorList([0, 1])),
            ((1, 0), NotImplementedList([0, 1])),
            ((1, 0), "01"),
            ((1, 0), {0: 0, 1: 1}),
            ((1, 0), {0, 1}),
        ):
            with self.assertRaises(ValueError):
                vgc.require_square_matrix_mod_p(bad_mat, 2)

        # Non-square matrix rejected where square is required.
        with self.assertRaises(ValueError):
            vgc.mat_det_mod_p(((1, 0, 1), (0, 1, 0)), 2)

        # Eager validation of bounds/prime even on empty sequences.
        with self.assertRaises(ValueError):
            vgc.require_matrix_mod_p((), 4)
        with self.assertRaises(ValueError):
            vgc.require_matrix_mod_p((), 2, expected_rows=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            vgc.require_square_matrix_mod_p((), 2, expected_dim=False)  # type: ignore[arg-type]

        # Trailing bad entry validated without short-circuiting.
        with self.assertRaises(ValueError):
            vgc.mat_add(((1, 0), (0, 1)), ((0, 0), (0, 0), (0, True)), 2)
        with self.assertRaises(ValueError):
            vgc.verify_distinct_pair_surjectivity(((1, 0), (0, 1)), ((1, 0), (0, 1)), ((1, 0), (0, True)), 2)
        with self.assertRaises(ValueError):
            vgc.construct_equal_singular_witness(((1, 0), (0, 1)), ((1, 0), (0, BrokenOrderInt(1))), 2)

    def test_domain_error_enforcement(self) -> None:
        # Nonzero trace rejected by construct_commutator_factors.
        with self.assertRaises(ValueError):
            vgc.construct_commutator_factors(((1, 0), (0, 0)), 2)
        with self.assertRaises(ValueError):
            vgc.construct_commutator_factors(((1, 2), (0, 1)), 3)

        # Invertible A rejected by construct_equal_singular_witness.
        with self.assertRaises(ValueError):
            vgc.construct_equal_singular_witness(((1, 0), (0, 1)), ((0, 1), (1, 0)), 2)

        # Equal A == B rejected by distinct-pair functions.
        eye2 = ((1, 0), (0, 1))
        with self.assertRaises(ValueError):
            vgc.construct_distinct_pair_witness(eye2, eye2, 2)
        with self.assertRaises(ValueError):
            vgc.classify_distinct_pair_subcase(eye2, eye2, 2)
        with self.assertRaises(ValueError):
            vgc.verify_distinct_pair_surjectivity(eye2, eye2, eye2, 2)

        # Duplicate primes rejected in verify_dimension_one_exhaustive.
        with self.assertRaises(ValueError):
            vgc.verify_dimension_one_exhaustive((2, 2))

    def test_report_dataclass_validation_forgery_and_post_init_shadowing(self) -> None:
        valid = vgc.run_all_verifications()

        # Direct field corruption via dataclasses.replace is rejected by __post_init__.
        with self.assertRaises(ValueError):
            replace(valid.dimension_one, total_pairs_checked=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            replace(valid.dimension_one, distinct_pairs=999)
        with self.assertRaises(ValueError):
            replace(valid.exhaustive_m2_f2, total_pairs=255)
        with self.assertRaises(ValueError):
            replace(
                valid.exhaustive_m2_f2,
                distinct_subcase_counts={
                    "r<n": 35,
                    "A_inv": 91,
                    "B_inv": 60,
                    "both_sing_d2=0": 54,
                    "both_sing_d2>0": 0,
                },
            )
        with self.assertRaises(ValueError):
            replace(
                valid.exhaustive_m2_f2,
                distinct_subcase_counts={
                    EvilStr("r<n"): 36,
                    "A_inv": 90,
                    "B_inv": 60,
                    "both_sing_d2=0": 54,
                    "both_sing_d2>0": 0,
                },
            )
        with self.assertRaises(ValueError):
            replace(
                valid.exhaustive_m2_f2,
                distinct_subcase_counts=SubclassDict(valid.exhaustive_m2_f2.distinct_subcase_counts),
            )
        with self.assertRaises(ValueError):
            replace(
                valid.equal_case,
                commutator_sweeps=(valid.equal_case.commutator_sweeps[0], valid.equal_case.commutator_sweeps[0]),
            )
        with self.assertRaises(ValueError):
            replace(valid.equal_case, trace_zero_checks_verified=1)
        with self.assertRaises(ValueError):
            replace(valid.stress_suite, total_distinct_pairs=1)
        with self.assertRaises(ValueError):
            replace(
                valid.stress_suite,
                entries=(valid.stress_suite.entries[0], valid.stress_suite.entries[0]),
            )
        with self.assertRaises(ValueError):
            vgc.CommutatorSweepResult(
                dimension=2,
                prime=2,
                exhaustive=True,
                matrices_checked=7,
                scalar_trace_zero_checked=2,
            )
        with self.assertRaises(ValueError):
            vgc.CommutatorSweepResult(
                dimension=2,
                prime=2,
                exhaustive=1,  # type: ignore[arg-type]
                matrices_checked=8,
                scalar_trace_zero_checked=2,
            )

        # Helper to forge a frozen dataclass bypassing __post_init__.
        def _forge(obj: object, field_name: str, bad_value: object, shadow_post_init: bool = False) -> object:
            cls = type(obj)
            forged = object.__new__(cls)
            for fname in cls.__dataclass_fields__:  # type: ignore[attr-defined]
                object.__setattr__(forged, fname, getattr(obj, fname))
            object.__setattr__(forged, field_name, bad_value)
            if shadow_post_init:
                object.__setattr__(forged, "__post_init__", lambda: None)
            return forged

        # Forged top-level report with shadowed __post_init__ on sub-report must STILL fail!
        forged_m2 = _forge(valid.exhaustive_m2_f2, "equal_invertible_pairs", True, shadow_post_init=True)
        forged_full = _forge(valid, "exhaustive_m2_f2", forged_m2, shadow_post_init=True)
        with self.assertRaises(ValueError):
            vgc._validate_full_verification_report(forged_full)

        # Forged nested CommutatorSweepResult with shadowed __post_init__ must STILL fail!
        forged_sweep = _forge(
            valid.equal_case.commutator_sweeps[0],
            "matrices_checked",
            True,
            shadow_post_init=True,
        )
        forged_eq = _forge(
            valid.equal_case,
            "commutator_sweeps",
            (forged_sweep,) + valid.equal_case.commutator_sweeps[1:],
            shadow_post_init=True,
        )
        forged_full_eq = _forge(valid, "equal_case", forged_eq)
        with self.assertRaises(ValueError):
            vgc._validate_full_verification_report(forged_full_eq)

        # Forged nested StressSuiteEntry with shadowed __post_init__ must STILL fail!
        forged_entry = _forge(
            valid.stress_suite.entries[1],
            "distinct_pairs_checked",
            0,
            shadow_post_init=True,
        )
        forged_stress = _forge(
            valid.stress_suite,
            "entries",
            (valid.stress_suite.entries[0], forged_entry) + valid.stress_suite.entries[2:],
            shadow_post_init=True,
        )
        forged_full_stress = _forge(valid, "stress_suite", forged_stress)
        with self.assertRaises(ValueError):
            vgc._validate_full_verification_report(forged_full_stress)

        # Exact scalar count check: sl_3(F_2) has only 1 trace-zero scalar (the zero matrix).
        with self.assertRaises(ValueError):
            vgc.CommutatorSweepResult(
                dimension=3,
                prime=2,
                exhaustive=False,
                matrices_checked=24,
                scalar_trace_zero_checked=2,
            )

        # Subcase count mappings on frozen reports are immutable MappingProxyType instances.
        with self.assertRaises(TypeError):
            valid.exhaustive_m2_f2.distinct_subcase_counts["r<n"] = -1  # type: ignore[index]
        with self.assertRaises(TypeError):
            valid.stress_suite.entries[0].subcase_counts["r<n"] = -1  # type: ignore[index]

        # Even if a mutable dict is forged past __post_init__ and mutated, validator catches it.
        mutated_dict = dict(valid.exhaustive_m2_f2.distinct_subcase_counts)
        mutated_m2 = _forge(valid.exhaustive_m2_f2, "distinct_subcase_counts", mutated_dict)
        mutated_full = _forge(valid, "exhaustive_m2_f2", mutated_m2)
        mutated_dict["r<n"] = True  # type: ignore[assignment]
        with self.assertRaises(ValueError):
            vgc._validate_full_verification_report(mutated_full)

        # Default CLI report validator rejects partial/subset reports (1D, equal, stress).
        partial_dim1 = replace(valid, dimension_one=vgc.verify_dimension_one_exhaustive((2,)))
        with self.assertRaises(ValueError):
            vgc._validate_default_cli_report(partial_dim1)
        partial_eq = replace(
            valid,
            equal_case=vgc.EqualCaseReport(
                commutator_sweeps=(valid.equal_case.commutator_sweeps[0],),
                invertible_pairs_checked=1,
                singular_pairs_checked=1,
                singular_basis_elements_verified=1,
                trace_zero_checks_verified=8,
            ),
        )
        with self.assertRaises(ValueError):
            vgc._validate_default_cli_report(partial_eq)
        partial_stress = replace(
            valid,
            stress_suite=vgc.StressSuiteReport(
                seed=vgc.DEFAULT_STRESS_SEED,
                entries=(valid.stress_suite.entries[0],),
                total_distinct_pairs=valid.stress_suite.entries[0].distinct_pairs_checked,
                total_equal_pairs=(
                    valid.stress_suite.entries[0].equal_invertible_checked
                    + valid.stress_suite.entries[0].equal_singular_checked
                ),
            ),
        )
        with self.assertRaises(ValueError):
            vgc._validate_default_cli_report(partial_stress)
        shrunk_basis = replace(
            valid,
            equal_case=replace(valid.equal_case, singular_basis_elements_verified=1),
        )
        with self.assertRaises(ValueError):
            vgc._validate_default_cli_report(shrunk_basis)
        wrong_seed = replace(
            valid,
            stress_suite=replace(valid.stress_suite, seed=vgc.DEFAULT_STRESS_SEED + 1),
        )
        with self.assertRaises(ValueError):
            vgc._validate_default_cli_report(wrong_seed)

        # Non-report object rejected by top-level validator.
        with self.assertRaises(ValueError):
            vgc._validate_full_verification_report("not a report")


if __name__ == "__main__":
    unittest.main()
