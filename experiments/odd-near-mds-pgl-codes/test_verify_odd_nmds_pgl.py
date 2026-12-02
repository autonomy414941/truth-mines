#!/usr/bin/env python3
"""Unit tests for experiments/odd-near-mds-pgl-codes/verify_odd_nmds_pgl.py."""

from __future__ import annotations

import itertools
import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_odd_nmds_pgl as mod


class UniterableList(list):
    """Sequence subclass whose iteration raises NotImplementedError."""

    def __iter__(self):
        raise NotImplementedError("iteration disabled")


class TypeErrorList(list):
    """Sequence subclass whose iteration raises TypeError."""

    def __iter__(self):
        raise TypeError("iteration blocked")


class UniterableSet(set):
    """Set subclass whose iteration raises NotImplementedError."""

    def __iter__(self):
        raise NotImplementedError("set iteration disabled")


def brute_force_valid_sets(order: int, degree: int, target_dim: int = 6) -> tuple[tuple[int, ...], ...]:
    """Independently check every target_dim-subset of {0, ..., order - 2}."""
    decomp = mod.odd_prime_power_decomposition(order)
    if decomp is None:
        raise ValueError("expected odd prime power")
    prime, _exp = decomp
    modulus = order - 1
    found = []
    for combo in itertools.combinations(range(modulus), target_dim):
        combo_set = set(combo)
        if 0 not in combo_set or degree not in combo_set:
            continue
        ok = True
        for elem in combo:
            if elem != degree and mod.digitwise_leq(degree, elem, prime):
                ok = False
                break
            if ((degree - elem) % modulus) not in combo_set:
                ok = False
                break
            for lower in range(elem):
                if mod.digitwise_leq(lower, elem, prime) and lower not in combo_set:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            found.append(combo)
    return tuple(sorted(found))


class OddNearMdsPglVerifierTest(unittest.TestCase):
    def test_field_nine_axioms_and_arithmetic(self) -> None:
        field = mod.FieldNine()
        field.verify_axioms()

        # i^2 = -1 = 2, i^(-1) = 2i = 6.
        self.assertEqual(field.mul(field.IMAG, field.IMAG), field.TWO)
        self.assertEqual(field.inv(field.IMAG), 6)

        # Primitive root 1 + i has exact powers (1+i)^2 = 2i, (1+i)^4 = 2, (1+i)^8 = 1.
        self.assertEqual(field.power(field.PRIMITIVE, 2), 6)
        self.assertEqual(field.power(field.PRIMITIVE, 4), field.TWO)
        self.assertEqual(field.power(field.PRIMITIVE, 8), field.ONE)
        self.assertEqual(field.power(field.ZERO, 0), field.ONE)
        self.assertEqual(field.power(field.ZERO, 5), field.ZERO)

        # Frobenius (a + b*i)^3 = a + (-b)*i on every element of F_9.
        for elem in range(mod.FIELD_ORDER):
            real_part = elem % 3
            imag_part = elem // 3
            expected_frob = real_part + 3 * ((-imag_part) % 3)
            self.assertEqual(field.frobenius(elem), expected_frob)

        # Exact division checks across all nonzero denominators.
        for num in range(mod.FIELD_ORDER):
            for den in range(1, mod.FIELD_ORDER):
                quot = field.div(num, den)
                self.assertEqual(field.mul(quot, den), num)

        with self.assertRaises(ValueError):
            field.inv(field.ZERO)
        with self.assertRaises(ValueError):
            field.div(field.ONE, field.ZERO)
        with self.assertRaises(ValueError):
            field.power(field.ZERO, -1)

    def test_base_p_digits_and_lucas_equivalence(self) -> None:
        for prime, limit in ((3, 27), (5, 25), (7, 49)):
            for top_val in range(limit):
                digits = mod.base_p_digits(top_val, prime)
                reconstructed = sum(digit * (prime**pos) for pos, digit in enumerate(digits))
                self.assertEqual(reconstructed, top_val)
                for bot_val in range(limit):
                    self.assertEqual(
                        mod.digitwise_leq(bot_val, top_val, prime),
                        mod.lucas_binom_nonzero(top_val, bot_val, prime),
                    )

        # Check downset_base_p matches direct digitwise scan at 3^3 = 27.
        for elem in range(27):
            expected_down = frozenset(
                cand for cand in range(elem + 1) if mod.digitwise_leq(cand, elem, 3)
            )
            self.assertEqual(mod.downset_base_p(elem, 3, 3), expected_down)

    def test_combinatorial_frontier_matches_brute_force_and_obstructions(self) -> None:
        # Cross-check provable frontier DFS against naive C(q-1, 6) brute force.
        for order in (7, 9, 11, 13, 17):
            for degree in range(0, order - 1, 2):
                self.assertEqual(
                    mod.find_valid_exponent_sets(order, degree),
                    brute_force_valid_sets(order, degree),
                    msg=f"Mismatch at q={order}, d={degree}",
                )

        # Unique valid triple at q = 9, d = 4.
        self.assertEqual(mod.find_valid_exponent_sets(9, 4), (mod.CODE_EXPONENTS,))
        self.assertTrue(mod.is_valid_exponent_set(9, 4, mod.CODE_EXPONENTS))
        self.assertFalse(mod.is_valid_exponent_set(9, 4, (0, 1, 2, 3, 4, 5)))
        self.assertFalse(mod.is_valid_exponent_set(9, 2, mod.CODE_EXPONENTS))

        # Check explicit obstruction cases and full [7, 1000] classification.
        obs = mod.verify_obstruction_cases()
        self.assertTrue(obs.prime_seven_two_fails_maximality)
        self.assertTrue(obs.prime_seven_four_fails_maximality)
        self.assertTrue(obs.nine_degree_two_fails_maximality)
        self.assertEqual(obs.twentyfive_degree_six_missing_image, 4)
        self.assertEqual(obs.twentyseven_degree_four_high_fixed_point, 15)
        self.assertEqual(obs.twentyseven_degree_four_high_downset, (0, 3, 6, 9, 12, 15))
        self.assertEqual(obs.twentyseven_degree_four_union_size, 8)

        classification = mod.classify_odd_prime_powers(max_order=1000)
        self.assertEqual(classification.checked_prime_powers, 182)
        self.assertEqual(classification.valid_triples, ((9, 4, mod.CODE_EXPONENTS),))

    def test_rref_duality_and_span_membership(self) -> None:
        code_basis = mod.build_monomial_basis(mod.CODE_EXPONENTS)
        dual_basis = mod.build_monomial_basis(mod.DUAL_EXPONENTS)
        code_rref, code_pivots = mod.rref_field_nine(code_basis)
        dual_rref, dual_pivots = mod.rref_field_nine(dual_basis)

        self.assertEqual(len(code_pivots), 6)
        self.assertEqual(len(dual_pivots), 4)
        for code_vec in code_basis:
            self.assertTrue(mod.vector_in_row_span(code_vec, code_rref, code_pivots))
            for dual_vec in dual_basis:
                self.assertEqual(mod.dot_product_field_nine(code_vec, dual_vec), 0)

        # Excluded monomials m_5 and m_7 lie outside C_9; m_2 and m_6 lie outside C_9^perp.
        for missing_exp in (5, 7):
            self.assertFalse(
                mod.vector_in_row_span(
                    mod.build_monomial_vector(missing_exp), code_rref, code_pivots
                )
            )
        for missing_dual_exp in (2, 6):
            self.assertFalse(
                mod.vector_in_row_span(
                    mod.build_monomial_vector(missing_dual_exp), dual_rref, dual_pivots
                )
            )

        # Non-RREF rows must be rejected by vector_in_row_span.
        bad_rref = (
            (1, 1, 0, 0, 0, 0, 0, 0, 0, 0),
            (0, 1, 0, 0, 0, 0, 0, 0, 0, 0),
        )
        with self.assertRaises(ValueError):
            mod.vector_in_row_span((0,) * 10, bad_rref, (0, 1))

    def test_pgl_invariance_frobenius_and_tampering_detection(self) -> None:
        grp = mod.verify_linear_and_group_structure()
        self.assertEqual(grp.code_dim, 6)
        self.assertEqual(grp.dual_dim, 4)
        self.assertEqual(grp.orthogonal_pairs_checked, 24)
        self.assertEqual(grp.scalar_matrices_checked, 8)
        self.assertEqual(grp.generators_checked, 18)
        self.assertEqual(grp.pgl_group_order, 720)
        self.assertEqual(grp.baer_orbit_size, 30)
        self.assertEqual(grp.nonbaer_orbit_size, 180)
        self.assertTrue(grp.frobenius_preserves_exponents)
        self.assertTrue(grp.frobenius_preserves_codes)

        # Tampering check: replacing exponent 6 by 5 breaks both PGL(2, 9) and Frobenius invariance.
        tampered_exps = (0, 1, 2, 3, 4, 5)
        tampered_basis = mod.build_monomial_basis(tampered_exps)
        tampered_rref, tampered_pivots = mod.rref_field_nine(tampered_basis)
        swap_mat = ((0, 1), (1, 0))
        shift_mat = ((1, 1), (0, 1))
        vec_five = mod.build_monomial_vector(5)
        self.assertFalse(
            mod.vector_in_row_span(
                mod.apply_gl_action(swap_mat, vec_five), tampered_rref, tampered_pivots
            )
        )
        self.assertFalse(
            mod.vector_in_row_span(
                mod.apply_gl_action(shift_mat, vec_five), tampered_rref, tampered_pivots
            )
        )
        self.assertFalse(
            mod.vector_in_row_span(
                mod.apply_frobenius_vector(vec_five), tampered_rref, tampered_pivots
            )
        )

        # Tampering one coordinate of m_6 breaks orthogonality against C_9^perp.
        tampered_vec = list(mod.build_monomial_vector(6))
        tampered_vec[0] = mod.FIELD_NINE.add(tampered_vec[0], mod.FIELD_NINE.ONE)
        dual_const = mod.build_monomial_vector(0)
        self.assertNotEqual(mod.dot_product_field_nine(tampered_vec, dual_const), 0)

    def test_small_subcode_enumeration_matches_direct_scan(self) -> None:
        sub_basis = mod.build_monomial_basis((0, 4))
        report = mod.enumerate_projective_code(sub_basis)
        self.assertEqual(report.dimension, 2)
        self.assertEqual(report.projective_count, 10)

        # Direct brute-force scan of all 80 nonzero codewords in span{m_0, m_4}.
        all_weights: dict[int, int] = {}
        all_supports: dict[int, set[int]] = {}
        vec_zero, vec_four = sub_basis
        for left_c in range(mod.FIELD_ORDER):
            for right_c in range(mod.FIELD_ORDER):
                if left_c == 0 and right_c == 0:
                    continue
                mask = 0
                for pos in range(mod.LINE_LENGTH):
                    val = mod.FIELD_NINE.add(
                        mod.FIELD_NINE.mul(left_c, vec_zero[pos]),
                        mod.FIELD_NINE.mul(right_c, vec_four[pos]),
                    )
                    if val != 0:
                        mask |= 1 << pos
                wt = mask.bit_count()
                all_weights[wt] = all_weights.get(wt, 0) + 1
                all_supports.setdefault(wt, set()).add(mask)
        expected_proj = {wt: cnt // 8 for wt, cnt in all_weights.items()}
        expected_sup = {wt: len(masks) for wt, masks in all_supports.items()}
        self.assertEqual(report.codeword_counts_by_weight, expected_proj)
        self.assertEqual(report.support_counts_by_weight, expected_sup)

    def test_weight_shells_macwilliams_witness_and_design_refutation(self) -> None:
        des = mod.verify_weight_shells_and_designs()
        self.assertTrue(des.is_near_mds)
        self.assertEqual(des.code_report.projective_count, 66430)
        self.assertEqual(des.dual_report.projective_count, 820)
        self.assertEqual(des.code_report.min_distance, 4)
        self.assertEqual(des.dual_report.min_distance, 6)
        self.assertEqual(des.code_report.support_counts_by_weight, mod.EXPECTED_CODE_SHELL_SIZES)
        self.assertEqual(des.dual_report.support_counts_by_weight, mod.EXPECTED_DUAL_SHELL_SIZES)
        self.assertNotIn(7, des.dual_report.support_counts_by_weight)

        # Exact 4-set incidence counts and 3-design parameters.
        self.assertEqual((des.code_weight_four_baer, des.code_weight_four_nonbaer), (1, 0))
        self.assertTrue(des.code_weight_four_is_three_design)
        self.assertEqual(des.code_weight_four_three_design_lambda, 1)

        self.assertEqual((des.code_weight_five_baer, des.code_weight_five_nonbaer), (0, 2))
        self.assertTrue(des.code_weight_five_is_three_design)
        self.assertEqual(des.code_weight_five_three_design_lambda, 6)

        self.assertEqual((des.dual_weight_six_baer, des.dual_weight_six_nonbaer), (3, 2))
        self.assertTrue(des.dual_weight_six_is_three_design)
        self.assertEqual(des.dual_weight_six_three_design_lambda, 5)
        self.assertTrue(des.dual_weight_six_equals_baer_complements)
        self.assertEqual(des.nontrivial_four_design_count, 0)

        # MacWilliams identity passes on true reports, returns False on a
        # consistent non-dual weight distribution, and raises on inconsistent totals
        # or minimum-weight support/codeword count mismatches.
        self.assertTrue(mod.verify_macwilliams_identity(des.code_report, des.dual_report))
        shifted_counts = dict(des.dual_report.codeword_counts_by_weight)
        shifted_counts[8] -= 1
        shifted_counts[9] += 1
        shifted_dual = mod.CodeWeightReport(
            dimension=des.dual_report.dimension,
            projective_count=des.dual_report.projective_count,
            min_distance=des.dual_report.min_distance,
            codeword_counts_by_weight=shifted_counts,
            support_counts_by_weight=des.dual_report.support_counts_by_weight,
            supports_by_weight=des.dual_report.supports_by_weight,
        )
        self.assertFalse(mod.verify_macwilliams_identity(des.code_report, shifted_dual))
        min_wt_mismatch_counts = dict(des.dual_report.codeword_counts_by_weight)
        min_wt_mismatch_counts[6] += 1
        min_wt_mismatch_counts[8] -= 1
        min_wt_mismatch_dual = mod.CodeWeightReport(
            dimension=des.dual_report.dimension,
            projective_count=des.dual_report.projective_count,
            min_distance=des.dual_report.min_distance,
            codeword_counts_by_weight=min_wt_mismatch_counts,
            support_counts_by_weight=des.dual_report.support_counts_by_weight,
            supports_by_weight=des.dual_report.supports_by_weight,
        )
        with self.assertRaises(ValueError):
            mod.verify_macwilliams_identity(des.code_report, min_wt_mismatch_dual)
        inconsistent_counts = dict(des.dual_report.codeword_counts_by_weight)
        inconsistent_counts[6] += 1
        inconsistent_dual = mod.CodeWeightReport(
            dimension=des.dual_report.dimension,
            projective_count=des.dual_report.projective_count,
            min_distance=des.dual_report.min_distance,
            codeword_counts_by_weight=inconsistent_counts,
            support_counts_by_weight=des.dual_report.support_counts_by_weight,
            supports_by_weight=des.dual_report.supports_by_weight,
        )
        with self.assertRaises(ValueError):
            mod.verify_macwilliams_identity(des.code_report, inconsistent_dual)

        # Tampering check: removing one Baer block breaks the 3-(10, 4, 1) design.
        baer_blocks = set(des.code_report.supports_by_weight[4])
        baer_blocks.pop()
        self.assertEqual(mod.check_three_design(frozenset(baer_blocks), 4), (False, -1))

        # Independent recomputation of the explicit weight-5 witness codeword.
        witness = des.weight_five_witness
        basis = mod.build_monomial_basis(witness.exponents)
        recomputed = [0] * mod.LINE_LENGTH
        for coeff, basis_vec in zip(witness.coefficients, basis):
            for pos in range(mod.LINE_LENGTH):
                recomputed[pos] = mod.FIELD_NINE.add(
                    recomputed[pos], mod.FIELD_NINE.mul(coeff, basis_vec[pos])
                )
        self.assertEqual(tuple(recomputed), witness.codeword)
        nonzero_positions = tuple(pos for pos, val in enumerate(witness.codeword) if val != 0)
        self.assertEqual(nonzero_positions, witness.support_indices)
        self.assertEqual(len(nonzero_positions), 5)
        self.assertTrue(set(mod.NONBAER_QUAD).issubset(set(nonzero_positions)))
        self.assertIn("m_6", mod.format_witness_expression(witness))

        # No weight-5 codeword of C_9 contains the Baer quad {0, 1, 2, inf}.
        with self.assertRaises(ValueError):
            mod.find_weight_five_witness(mod.CODE_EXPONENTS, mod.BAER_QUAD)

        # Exactly 2 weight-5 supports of C_9 contain {0, 1, i, inf}, and the witness is one of them.
        nonbaer_mask = mod.subset_to_mask(mod.NONBAER_QUAD)
        matching_supports = sorted(
            mod.mask_to_indices(mask)
            for mask in des.code_report.supports_by_weight[5]
            if (mask & nonbaer_mask) == nonbaer_mask
        )
        self.assertEqual(len(matching_supports), 2)
        self.assertIn(witness.support_indices, matching_supports)

    def test_verify_all_complete_suite(self) -> None:
        summary = mod.verify_all()
        self.assertEqual(summary.classification.valid_triples, ((9, 4, mod.CODE_EXPONENTS),))
        self.assertEqual(summary.group_structure.pgl_group_order, 720)
        self.assertEqual(summary.design_refutation.nontrivial_four_design_count, 0)

    def test_adversarial_input_validation(self) -> None:
        # Reject bool wherever int is expected.
        for bad_int in (True, False, 1.5, "4", None):
            with self.assertRaises(ValueError):
                mod.validate_int(bad_int, "val")
            with self.assertRaises(ValueError):
                mod.is_prime(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                mod.odd_prime_power_decomposition(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                mod.FIELD_NINE.add(bad_int, 1)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                mod.build_monomial_vector(bad_int)  # type: ignore[arg-type]

        # Reject strings, binary buffers, memoryviews, non-sequences, and broken sequence subclasses.
        bad_seqs = (
            "012345",
            b"012345",
            bytearray(b"012345"),
            memoryview(b"012345"),
            {0, 1, 2, 3, 4, 6},
            {0: 1, 1: 2},
            42,
            None,
            (idx for idx in range(6)),
            UniterableList([0, 1, 2, 3, 4, 6]),
            TypeErrorList([0, 1, 2, 3, 4, 6]),
        )
        for bad_seq in bad_seqs:
            with self.assertRaises(ValueError):
                mod.validate_sequence(bad_seq, "seq")
            with self.assertRaises(ValueError):
                mod.is_valid_exponent_set(9, 4, bad_seq)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                mod.build_monomial_basis(bad_seq)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                mod.subset_to_mask(bad_seq)  # type: ignore[arg-type]

        # Reject broken set subclasses and non-sets in support-mask functions.
        for bad_masks in (
            UniterableSet({15}),
            [15],
            "15",
            memoryview(b"\x0f"),
            {True},
            {1024},
        ):
            with self.assertRaises(ValueError):
                mod.count_subset_incidences(bad_masks, mod.BAER_QUAD)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                mod.check_three_design(bad_masks, 4)  # type: ignore[arg-type]

        # Reject prime/order/degree/bounds violations.
        with self.assertRaises(ValueError):
            mod.base_p_digits(5, 4)  # composite prime
        with self.assertRaises(ValueError):
            mod.base_p_digits(10, 3, length=2)  # needs 3 digits
        with self.assertRaises(ValueError):
            mod.digitwise_leq(-1, 5, 3)
        with self.assertRaises(ValueError):
            mod.lucas_binom_nonzero(5, 2, 9)  # non-prime
        with self.assertRaises(ValueError):
            mod.involution_image(1, 4, 15)  # composite non-prime-power
        with self.assertRaises(ValueError):
            mod.involution_image(1, 3, 9)  # odd degree
        with self.assertRaises(ValueError):
            mod.involution_image(8, 4, 9)  # elem out of range
        with self.assertRaises(ValueError):
            mod.find_valid_exponent_sets(8, 2)  # even prime power
        with self.assertRaises(ValueError):
            mod.find_valid_exponent_sets(9, 3)  # odd degree
        with self.assertRaises(ValueError):
            mod.find_valid_exponent_sets(5, 2, target_dim=6)  # target_dim > order - 1
        with self.assertRaises(ValueError):
            mod.verify_all(max_order=8)  # excludes q = 9

        # Reject invalid matrices, vectors, dependent bases, and wrong-weight masks.
        with self.assertRaises(ValueError):
            mod.apply_gl_action(((1, 1), (1, 1)), (0,) * 10)  # singular matrix
        with self.assertRaises(ValueError):
            mod.apply_gl_action(((1, 0), (0, 1)), (0,) * 9)  # wrong length
        with self.assertRaises(ValueError):
            mod.apply_gl_action(((1, 0), (0, 1)), (0,) * 10, degree=3)  # odd degree
        with self.assertRaises(ValueError):
            mod.enumerate_projective_code(((1,) * 10, (2,) * 10))  # linearly dependent
        with self.assertRaises(ValueError):
            mod.subset_to_mask((0, 1, 1, 2))  # duplicate coordinates
        with self.assertRaises(ValueError):
            mod.check_three_design(frozenset({0b1111}), 5)  # mask weight mismatch
        with self.assertRaises(ValueError):
            mod.format_witness_expression("not a witness")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            mod.verify_macwilliams_identity("bad", "bad")  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            mod.validate_int(5, "val", minimum=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            mod.validate_int(5, "val", maximum=False)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            mod.list_odd_prime_powers(10, 5)
        with self.assertRaises(ValueError):
            mod.list_odd_prime_powers(2, 10)
        with self.assertRaises(ValueError):
            mod.odd_prime_power_decomposition(0)
        with self.assertRaises(ValueError):
            mod.downset_base_p(27, 3, 3)
        with self.assertRaises(ValueError):
            mod.classify_odd_prime_powers(max_order=5, min_order=7)
        with self.assertRaises(ValueError):
            mod.FIELD_NINE.mul(-1, 1)
        with self.assertRaises(ValueError):
            mod.FIELD_NINE.format_element(9)
        with self.assertRaises(ValueError):
            mod.rref_field_nine([])
        with self.assertRaises(ValueError):
            mod.rref_field_nine(((1, 2), (1,)))
        with self.assertRaises(ValueError):
            mod.dot_product_field_nine((1, 2), (1,))
        with self.assertRaises(ValueError):
            mod.validate_gl_matrix(((1, 0, 0), (0, 1, 0)))
        with self.assertRaises(ValueError):
            mod.validate_gl_matrix(((1, 0),))
        with self.assertRaises(ValueError):
            mod.apply_frobenius_vector(memoryview(b"\x01"))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            mod.mask_to_indices(1024)
        with self.assertRaises(ValueError):
            mod.mask_to_indices(True)
        with self.assertRaises(ValueError):
            mod.find_weight_five_witness(mod.CODE_EXPONENTS, (0, 1, 2))

        class CustomInt(int):
            pass

        with self.assertRaises(ValueError):
            mod.validate_int(CustomInt(4), "custom")
        with self.assertRaises(ValueError):
            mod.validate_int(4, "val", minimum=CustomInt(0))
        with self.assertRaises(ValueError):
            mod.validate_int(4, "val", maximum=CustomInt(9))
        bad_report = mod.CodeWeightReport(
            dimension=6,
            projective_count=1,
            min_distance=4,
            codeword_counts_by_weight={11: 1},
            support_counts_by_weight={4: 1},
            supports_by_weight={4: frozenset({0b1111})},
        )
        ok_dual = mod.CodeWeightReport(
            dimension=4,
            projective_count=1,
            min_distance=6,
            codeword_counts_by_weight={6: 1},
            support_counts_by_weight={6: 1},
            supports_by_weight={6: frozenset({0b111111})},
        )
        with self.assertRaises(ValueError):
            mod.verify_macwilliams_identity(bad_report, ok_dual)
        bad_witness = mod.WeightFiveWitness(
            exponents=(0, 1),
            coefficients=(1,),
            codeword=(1,) * 10,
            support_indices=(0, 1, 2, 3, 4),
            support_labels=("0", "1", "2", "i", "1+i"),
        )
        with self.assertRaises(ValueError):
            mod.format_witness_expression(bad_witness)

        from dataclasses import replace

        valid_design = mod.verify_weight_shells_and_designs()
        with self.assertRaises(ValueError):
            mod.verify_macwilliams_identity(
                replace(
                    valid_design.code_report,
                    projective_count=True,  # type: ignore[arg-type]
                ),
                valid_design.dual_report,
            )
        with self.assertRaises(ValueError):
            mod.verify_macwilliams_identity(
                replace(
                    valid_design.code_report,
                    min_distance="bad",  # type: ignore[arg-type]
                ),
                valid_design.dual_report,
            )
        with self.assertRaises(ValueError):
            mod.verify_macwilliams_identity(
                replace(
                    valid_design.code_report,
                    supports_by_weight=None,  # type: ignore[arg-type]
                ),
                valid_design.dual_report,
            )
        with self.assertRaises(ValueError):
            mod.format_witness_expression(
                replace(
                    valid_design.weight_five_witness,
                    codeword="bad",  # type: ignore[arg-type]
                )
            )
        with self.assertRaises(ValueError):
            mod.format_witness_expression(
                replace(
                    valid_design.weight_five_witness,
                    support_indices=None,  # type: ignore[arg-type]
                )
            )
        with self.assertRaises(ValueError):
            mod.format_witness_expression(
                replace(
                    valid_design.weight_five_witness,
                    support_labels=b"bad",  # type: ignore[arg-type]
                )
            )
        with self.assertRaises(ValueError):
            mod.validate_int_sequence((1,), "x", exact_length=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            mod.validate_int_sequence((1,), "x", exact_length=CustomInt(1))
        with self.assertRaises(ValueError):
            mod.validate_int_sequence((), "x", minimum=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            mod.validate_int_sequence((), "x", maximum=False)  # type: ignore[arg-type]
        zero_rref, zero_pivots = mod.rref_field_nine(((0, 0, 0), (0, 0, 0)))
        self.assertEqual((zero_rref, zero_pivots), ((), ()))
        self.assertTrue(mod.vector_in_row_span((0, 0, 0), zero_rref, zero_pivots))
        self.assertFalse(mod.vector_in_row_span((1, 0, 0), zero_rref, zero_pivots))
        with self.assertRaises(ValueError):
            mod.vector_in_row_span((), zero_rref, zero_pivots)
        with self.assertRaises(ValueError):
            mod.find_weight_five_witness((0, 0, 1))


if __name__ == "__main__":
    unittest.main()
