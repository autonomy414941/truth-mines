#!/usr/bin/env python3
"""Unit and adversarial hardening tests for verify_lefschetz_matrix_determinant_degree.py."""

from __future__ import annotations

import ast
from contextlib import redirect_stdout
from enum import IntEnum
from fractions import Fraction
import io
import math
import pathlib
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_lefschetz_matrix_determinant_degree as lm


class BrokenOrderInt(int):
    """Int subclass with hostile ordering methods to enforce type-before-value checks."""

    def __lt__(self, other: object) -> bool:
        raise RuntimeError("comparison must never be invoked on int subclasses")

    def __le__(self, other: object) -> bool:
        raise RuntimeError("comparison must never be invoked on int subclasses")

    def __gt__(self, other: object) -> bool:
        raise RuntimeError("comparison must never be invoked on int subclasses")

    def __ge__(self, other: object) -> bool:
        raise RuntimeError("comparison must never be invoked on int subclasses")


class SampleIntEnum(IntEnum):
    ONE = 1
    TWO = 2
    FIVE = 5


class EvilStr(str):
    """Str subclass to test exact str enforcement."""


class EmptyStrSub(str):
    """Empty str subclass to verify strict str checks run before non-empty checks."""


class SpoofedTuple(tuple):
    """Tuple subclass to test exact built-in tuple enforcement."""


class SpoofedList(list):
    """List subclass to test exact built-in list/tuple enforcement."""


class SubFraction(Fraction):
    """Fraction subclass to verify exact Fraction enforcement."""


class FloatNumeratorSpoof:
    """Spoof object exposing a float numerator without being an exact Fraction."""

    numerator = int(3) / int(2)
    denominator = 1


class HostileMeta(type):
    """Metaclass with side-effecting __name__ property to test _safe_type_name."""

    @property
    def __name__(cls) -> str:
        raise RuntimeError("hostile metaclass __name__ must never execute")


class HostileMetaInstance(metaclass=HostileMeta):
    """Instance of a class with a hostile metaclass."""


EvilNamedClass = type(EvilStr("EvilNamed"), (), {})


class PascalSubclass(lm.PascalReductionWitness):
    """Subclass of PascalReductionWitness to verify exact class rejection."""


class DualSubclass(lm.DualLeadingMatrixResult):
    """Subclass of DualLeadingMatrixResult to verify exact class rejection."""


class ExactQSubclass(lm.ExactRationalInterpWitness):
    """Subclass of ExactRationalInterpWitness to verify exact class rejection."""


class CaseSubclass(lm.CaseVerificationResult):
    """Subclass of CaseVerificationResult to verify exact class rejection."""


class ReportSubclass(lm.VerificationReport):
    """Subclass of VerificationReport to verify exact class rejection."""


class EvilEqProbe:
    """Probes objects passed into __eq__ to ensure no dict or mapping proxy is exposed."""

    def __init__(self) -> None:
        self.seen: list[object] = []

    def __eq__(self, other: object) -> bool:
        self.seen.append(other)
        if isinstance(other, dict):
            other.clear()
        return False


def _forge(obj: object, field_name: str, bad_value: object) -> object:
    """Create a shallow forged copy of a frozen slotted dataclass bypassing __post_init__."""
    cls = type(obj)
    forged = object.__new__(cls)
    for fname in cls.__dataclass_fields__:  # type: ignore[attr-defined]
        object.__setattr__(forged, fname, object.__getattribute__(obj, fname))
    object.__setattr__(forged, field_name, bad_value)
    return forged


ALL_DATACLASSES = (
    lm.PascalReductionWitness,
    lm.DualLeadingMatrixResult,
    lm.ExactRationalInterpWitness,
    lm.CaseVerificationResult,
    lm.VerificationReport,
)


class StaticHardeningTest(unittest.TestCase):
    def test_ast_zero_asserts_zero_floats_zero_mapping_proxies_both_files(self) -> None:
        here = pathlib.Path(__file__).resolve().parent
        forbidden_name = "MappingProxy" + "Type"
        for filename in (
            "verify_lefschetz_matrix_determinant_degree.py",
            "test_verify_lefschetz_matrix_determinant_degree.py",
        ):
            path = here / filename
            source = path.read_text(encoding="utf-8")
            tree = ast.parse(source, filename=str(path))

            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_nodes = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and isinstance(n.value, float)
            ]
            proxy_refs: list[str] = []
            for n in ast.walk(tree):
                if isinstance(n, ast.Name) and n.id == forbidden_name:
                    proxy_refs.append(n.id)
                elif isinstance(n, ast.Attribute) and n.attr == forbidden_name:
                    proxy_refs.append(n.attr)
                elif isinstance(n, ast.ImportFrom):
                    for alias in n.names:
                        if alias.name == forbidden_name:
                            proxy_refs.append(alias.name)
                elif isinstance(n, ast.Constant) and isinstance(n.value, str):
                    if forbidden_name in n.value:
                        proxy_refs.append(n.value)

            self.assertEqual(assert_nodes, [], f"{filename} must contain zero assert statements")
            self.assertEqual(float_nodes, [], f"{filename} must contain zero float literals")
            self.assertEqual(proxy_refs, [], f"{filename} must never reference {forbidden_name}")

    def test_all_dataclasses_frozen_slotted_no_dict_fields_and_setstate_blocked(self) -> None:
        for cls in ALL_DATACLASSES:
            params = cls.__dataclass_params__  # type: ignore[attr-defined]
            self.assertTrue(params.frozen, f"{cls.__name__} must be frozen=True")
            self.assertTrue(hasattr(cls, "__slots__"), f"{cls.__name__} must use slots=True")
            for fname, field in cls.__dataclass_fields__.items():  # type: ignore[attr-defined]
                ann = str(field.type)
                self.assertNotIn("Dict", ann, f"{cls.__name__}.{fname} must not be a dict")
                self.assertNotIn("dict", ann, f"{cls.__name__}.{fname} must not be a dict")

        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        dw = lm.analyze_dual_leading_matrix(3, 5, 2, 0)
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        c0, _ = lm.verify_triple_both_parities(3, 5, 2)
        mini_report = lm.VerificationReport(
            suite_name="mini",
            cases=lm.verify_triple_both_parities(3, 5, 2),
            pascal_witnesses=(pw,),
            exact_q_witnesses=(qw,),
            total_triples=1,
            total_cases=2,
            non_tie_cases=0,
            tie_cases=2,
            conjecture_holds_cases=2,
            counterexample_cases=0,
            max_degree_excess=0,
            iff_classification_verified=True,
        )

        for inst in (pw, dw, qw, c0, mini_report):
            self.assertFalse(hasattr(inst, "__dict__"))
            with self.assertRaises(AttributeError):
                object.__setattr__(inst, "__post_init__", lambda: None)
            with self.assertRaises(TypeError):
                inst.__setstate__((None, {"K": 999}))
            probe = EvilEqProbe()
            self.assertFalse(inst == probe)
            for item in probe.seen:
                self.assertNotIsInstance(item, dict)
                self.assertNotEqual(type(item).__name__, "mappingproxy")

        with self.assertRaises(lm.VerificationFailure):
            lm._require_condition(False, "deliberate failure")
        with self.assertRaises(ValueError):
            lm._require_condition(0, "non-bool condition")

    def test_forbid_reinit_blocks_init_on_all_five_dataclasses_without_mutating_slots(self) -> None:
        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        dw = lm.analyze_dual_leading_matrix(3, 5, 2, 0)
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        c0, c1 = lm.verify_triple_both_parities(3, 5, 2)
        mini_report = lm.VerificationReport(
            suite_name="mini",
            cases=(c0, c1),
            pascal_witnesses=(pw,),
            exact_q_witnesses=(qw,),
            total_triples=1,
            total_cases=2,
            non_tie_cases=0,
            tie_cases=2,
            conjecture_holds_cases=2,
            counterexample_cases=0,
            max_degree_excess=0,
            iff_classification_verified=True,
        )

        for inst in (pw, dw, qw, c0, mini_report):
            cls = type(inst)
            slots = tuple(cls.__slots__)  # type: ignore[attr-defined]
            before = {slot: object.__getattribute__(inst, slot) for slot in slots}
            poison_args = tuple(-999 for _ in slots)

            with self.assertRaises(TypeError) as ctx_bound:
                inst.__init__(*poison_args)  # type: ignore[misc]
            self.assertIn("already initialized", str(ctx_bound.exception))
            for slot in slots:
                self.assertIs(object.__getattribute__(inst, slot), before[slot])

            with self.assertRaises(TypeError) as ctx_unbound:
                cls.__init__(inst, *poison_args)  # type: ignore[misc]
            self.assertIn("already initialized", str(ctx_unbound.exception))
            for slot in slots:
                self.assertIs(object.__getattribute__(inst, slot), before[slot])

            # Even a partially-initialized object.__new__(cls) with one slot set cannot be re-initialized.
            partial = object.__new__(cls)
            first_slot = slots[0]
            object.__setattr__(partial, first_slot, before[first_slot])
            with self.assertRaises(TypeError):
                partial.__init__(*poison_args)  # type: ignore[misc]
            self.assertIs(object.__getattribute__(partial, first_slot), before[first_slot])
            for unset_slot in slots[1:]:
                with self.assertRaises(AttributeError):
                    object.__getattribute__(partial, unset_slot)

    def test_direct_post_init_and_reinit_never_mutate_or_replace_any_slot_identity(self) -> None:
        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        dw = lm.analyze_dual_leading_matrix(3, 5, 2, 0)
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        c0, c1 = lm.verify_triple_both_parities(3, 5, 2)
        # Also verify direct public constructor detaches nested dual and sets slots cleanly once.
        c0_direct = lm.CaseVerificationResult(
            K=c0.K,
            L=c0.L,
            a3=c0.a3,
            eps=c0.eps,
            dual=dw,
            prime_1=c0.prime_1,
            prime_2=c0.prime_2,
            eval_point_count=c0.eval_point_count,
            interp_degree_mod_p1=c0.interp_degree_mod_p1,
            interp_degree_mod_p2=c0.interp_degree_mod_p2,
            interp_lead_mod_p1=c0.interp_lead_mod_p1,
            interp_lead_mod_p2=c0.interp_lead_mod_p2,
        )
        self.assertIsNot(c0_direct.dual, dw)
        mini_report = lm.VerificationReport(
            suite_name="mini",
            cases=(c0, c1),
            pascal_witnesses=(pw,),
            exact_q_witnesses=(qw,),
            total_triples=1,
            total_cases=2,
            non_tie_cases=0,
            tie_cases=2,
            conjecture_holds_cases=2,
            counterexample_cases=0,
            max_degree_excess=0,
            iff_classification_verified=True,
        )

        for inst in (pw, dw, qw, c0, c0_direct, mini_report):
            cls = type(inst)
            slots = tuple(cls.__slots__)  # type: ignore[attr-defined]
            before = {slot: object.__getattribute__(inst, slot) for slot in slots}

            with self.assertRaises(TypeError):
                inst.__post_init__()  # type: ignore[attr-defined]
            for slot in slots:
                self.assertIs(object.__getattribute__(inst, slot), before[slot])

            with self.assertRaises(TypeError):
                cls.__post_init__(inst)  # type: ignore[attr-defined]
            for slot in slots:
                self.assertIs(object.__getattribute__(inst, slot), before[slot])

            with self.assertRaises(TypeError):
                inst.__setstate__((None, {"K": 999}))
            for slot in slots:
                self.assertIs(object.__getattribute__(inst, slot), before[slot])

            # Failed direct __init__ on a fresh uninitialized instance leaves ALL slots unset.
            fresh = object.__new__(cls)
            bad_args = tuple(None for _ in slots)
            with self.assertRaises(ValueError):
                fresh.__init__(*bad_args)  # type: ignore[misc]
            for slot in slots:
                with self.assertRaises(AttributeError):
                    object.__getattribute__(fresh, slot)


_SHARED_FULL_REPORT: lm.VerificationReport | None = None


def _get_shared_full_report() -> lm.VerificationReport:
    global _SHARED_FULL_REPORT
    if _SHARED_FULL_REPORT is None:
        _SHARED_FULL_REPORT = lm.run_full_verification()
    return _SHARED_FULL_REPORT


class MathematicalVerificationTest(unittest.TestCase):
    full_report: lm.VerificationReport

    @classmethod
    def setUpClass(cls) -> None:
        cls.full_report = _get_shared_full_report()

    def test_paper_section_2_example_4_7_2(self) -> None:
        by_case = {(c.K, c.L, c.a3, c.eps): c for c in self.full_report.cases}
        by_q = {(w.K, w.L, w.a3, w.eps): w for w in self.full_report.exact_q_witnesses}
        by_p = {(w.K, w.L, w.a3, w.eps): w for w in self.full_report.pascal_witnesses}
        for eps in (0, 1):
            dw = by_case[(4, 7, 2, eps)].dual
            self.assertEqual(dw.delta, 3)
            self.assertEqual(dw.S, 3)
            self.assertTrue(dw.is_tie)
            self.assertEqual(dw.optimal_k, 0)
            self.assertEqual(dw.true_degree, 43)
            self.assertEqual(dw.conjectured_degree, 43)
            self.assertEqual(dw.degree_excess, 0)
            self.assertTrue(dw.conjecture_holds)
            self.assertFalse(dw.is_strictly_block_diagonal)
            self.assertEqual(dw.tie_factor_count, 1)
            self.assertEqual(dw.tie_ratio, (2, 1))

            qw = by_q[(4, 7, 2, eps)]
            self.assertEqual(qw.exact_degree, 43)
            self.assertEqual(qw.leading_coeff, dw.leading_coeff)

            pw = by_p[(4, 7, 2, eps)]
            self.assertEqual(pw.matrix_size, 14)
            self.assertEqual(pw.entries_verified, 196)
            self.assertEqual(pw.det_p_left, 1)
            self.assertEqual(pw.det_p_right, 1)
            self.assertTrue(pw.entrywise_polynomial_identity_holds)

    def test_smallest_counterexample_5_10_5(self) -> None:
        by_case = {(c.K, c.L, c.a3, c.eps): c for c in self.full_report.cases}
        by_q = {(w.K, w.L, w.a3, w.eps): w for w in self.full_report.exact_q_witnesses}
        by_p = {(w.K, w.L, w.a3, w.eps): w for w in self.full_report.pascal_witnesses}
        for eps in (0, 1):
            c = by_case[(5, 10, 5, eps)]
            d = c.dual
            self.assertEqual(d.delta, 5)
            self.assertEqual(d.S, 10)
            self.assertEqual(d.optimal_k, 2)
            self.assertFalse(d.is_tie)
            self.assertEqual(d.true_degree, 83)
            self.assertEqual(d.conjectured_degree, 82)
            self.assertEqual(d.degree_excess, 1)
            self.assertFalse(d.conjecture_holds)
            self.assertTrue(d.is_strictly_block_diagonal)
            self.assertEqual(d.off_diagonal_nonzero_count, 0)
            self.assertEqual(c.interp_degree_mod_p1, 83)
            self.assertEqual(c.interp_degree_mod_p2, 83)
            self.assertEqual(abs(d.leading_coeff[0]), d.block_det_k[0])
            self.assertEqual(d.leading_coeff[1], d.block_det_k[1])

            qw = by_q[(5, 10, 5, eps)]
            self.assertEqual(qw.exact_degree, 83)
            self.assertEqual(qw.leading_coeff, d.leading_coeff)

            pw = by_p[(5, 10, 5, eps)]
            self.assertEqual(pw.matrix_size, 20)
            self.assertEqual(pw.entries_verified, 400)
            self.assertTrue(pw.entrywise_polynomial_identity_holds)

    def test_higher_counterexamples_6_12_6_and_k3_witness_8_16_8(self) -> None:
        by_key = {(c.K, c.L, c.a3, c.eps): c for c in self.full_report.cases}

        for eps in (0, 1):
            c6 = by_key[(6, 12, 6, eps)]
            self.assertEqual(c6.dual.S, 12)
            self.assertEqual(c6.dual.optimal_k, 2)
            self.assertFalse(c6.dual.is_tie)
            self.assertEqual(c6.dual.true_degree, 120)
            self.assertEqual(c6.dual.conjectured_degree, 117)
            self.assertEqual(c6.dual.degree_excess, 3)
            self.assertFalse(c6.dual.conjecture_holds)
            self.assertTrue(c6.dual.is_strictly_block_diagonal)

            c8 = by_key[(8, 16, 8, eps)]
            self.assertEqual(c8.dual.S, 16)
            self.assertEqual(c8.dual.optimal_k, 3)
            self.assertFalse(c8.dual.is_tie)
            self.assertEqual(c8.dual.true_degree, 213)
            self.assertEqual(c8.dual.conjectured_degree, 205)
            self.assertEqual(c8.dual.degree_excess, 8)
            self.assertFalse(c8.dual.conjecture_holds)
            self.assertTrue(c8.dual.is_strictly_block_diagonal)

    def test_tie_points_3_5_2_and_6_11_5_and_9_17_8(self) -> None:
        by_key = {(c.K, c.L, c.a3, c.eps): c for c in self.full_report.cases}
        expected_ties = (
            ((3, 5, 2), 0, 1, (3, 2), 21, 21, True),
            ((6, 11, 5), 1, 2, (35, 18), 102, 102, True),
            ((9, 17, 8), 2, 3, (33, 13), 243, 237, False),
        )
        for (K, L, a3), exp_k, exp_m, exp_ratio, exp_true, exp_conj, exp_holds in expected_ties:
            c0 = by_key[(K, L, a3, 0)]
            c1 = by_key[(K, L, a3, 1)]
            for c in (c0, c1):
                d = c.dual
                self.assertTrue(d.is_tie)
                self.assertFalse(d.is_strictly_block_diagonal)
                self.assertGreater(d.off_diagonal_nonzero_count, 0)
                self.assertEqual(d.optimal_k, exp_k)
                self.assertEqual(d.tie_factor_count, exp_m)
                self.assertEqual(d.tie_ratio, exp_ratio)
                self.assertEqual(d.true_degree, exp_true)
                self.assertEqual(d.conjectured_degree, exp_conj)
                self.assertEqual(d.conjecture_holds, exp_holds)
                self.assertGreater(d.tie_ratio[0], d.tie_ratio[1])

            # The two parities eps=0 and eps=1 realize D_k + D_{k+1} and |D_{k+1} - D_k|.
            dk = lm.pair_to_fraction(c0.dual.block_det_k)
            dk1 = lm.pair_to_fraction(c0.dual.block_det_k_plus_1)
            abs0 = abs(lm.pair_to_fraction(c0.dual.leading_coeff))
            abs1 = abs(lm.pair_to_fraction(c1.dual.leading_coeff))
            self.assertEqual(sorted([abs0, abs1]), sorted([abs(dk1 - dk), dk + dk1]))

        # Negative S = -3 (e.g. (6, 7, 1)) has S % 6 == 3 yet is NOT a tie point (unique maximizer k = 0).
        for eps in (0, 1):
            c_neg = by_key[(6, 7, 1, eps)]
            self.assertEqual(c_neg.dual.S, -3)
            self.assertEqual(c_neg.dual.S % 6, 3)
            self.assertFalse(c_neg.dual.is_tie)
            self.assertEqual(c_neg.dual.optimal_k, 0)
            self.assertTrue(c_neg.dual.is_strictly_block_diagonal)
            self.assertEqual(c_neg.dual.off_diagonal_nonzero_count, 0)
            self.assertTrue(c_neg.dual.conjecture_holds)

    def test_factorial_toeplitz_vandermonde_determinant_identity(self) -> None:
        for size in range(0, 7):
            for shift in range(0, 6):
                mat = lm.factorial_toeplitz_matrix(size, shift)
                det_direct = lm.det_fraction_matrix(mat)
                det_formula = lm.factorial_toeplitz_det_closed_form(size, shift)
                self.assertEqual(det_direct, det_formula)

        # Also directly verify TR_k block determinant formula against exact Gaussian elimination.
        for a3 in range(1, 7):
            for k in range(0, a3 + 1):
                tr_mat = [
                    [
                        Fraction(1, math.factorial(a3 - i - r)) if a3 - i - r >= 0 else Fraction(0)
                        for r in range(k)
                    ]
                    for i in range(1, k + 1)
                ]
                det_tr = abs(lm.det_fraction_matrix(tr_mat))
                expected = Fraction(1)
                for q in range(k):
                    expected *= Fraction(math.factorial(q), math.factorial(a3 - 1 - q))
                self.assertEqual(det_tr, expected)

    def test_full_suite_iff_classification_and_counts(self) -> None:
        rep = self.full_report
        self.assertEqual(rep.total_triples, 86)
        self.assertEqual(rep.total_cases, 172)
        self.assertEqual(rep.non_tie_cases, 152)
        self.assertEqual(rep.tie_cases, 20)
        self.assertEqual(rep.conjecture_holds_cases, 154)
        self.assertEqual(rep.counterexample_cases, 18)
        self.assertEqual(rep.max_degree_excess, 8)
        self.assertTrue(rep.iff_classification_verified)
        for c in rep.cases:
            d = c.dual
            self.assertEqual(d.true_degree == d.conjectured_degree, d.S <= 9)
            self.assertEqual(d.conjecture_holds, d.S <= 9)
            self.assertEqual(c.interp_degree_mod_p1, d.true_degree)
            self.assertEqual(c.interp_degree_mod_p2, d.true_degree)
            self.assertEqual(
                c.interp_lead_mod_p1, lm.fraction_pair_mod(d.leading_coeff, lm.PRIME_1)
            )
            self.assertEqual(
                c.interp_lead_mod_p2, lm.fraction_pair_mod(d.leading_coeff, lm.PRIME_2)
            )


class AdversarialForgeryAndBoundaryTest(unittest.TestCase):
    def test_primitive_boundary_types_and_hostile_metaclass(self) -> None:
        hostile = HostileMetaInstance()
        evil_named = EvilNamedClass()

        self.assertEqual(lm._safe_type_name(hostile), "HostileMetaInstance")
        self.assertEqual(lm._safe_type_name(evil_named), "<untrusted-type>")

        # Strict int rejects None, bool, IntEnum, BrokenOrderInt (without invoking __lt__), hostile metaclass.
        for bad_int in (None, True, False, SampleIntEnum.TWO, BrokenOrderInt(5), hostile, evil_named, "5"):
            with self.assertRaises(ValueError):
                lm.require_strict_int(bad_int, "x")

        # Strict bool rejects int, None, hostile.
        for bad_bool in (None, 0, 1, "True", hostile):
            with self.assertRaises(ValueError):
                lm.require_strict_bool(bad_bool, "b")

        # Strict str & nonempty str check exact str BEFORE checking emptiness.
        with self.assertRaises(ValueError) as ctx_empty_sub:
            lm.require_nonempty_str(EmptyStrSub(""), "label")
        self.assertIn("exact str", str(ctx_empty_sub.exception))

        for bad_str in (None, EvilStr("abc"), EmptyStrSub(""), 123, hostile):
            with self.assertRaises(ValueError):
                lm.require_strict_str(bad_str, "s")

        # Strict tuple rejects SpoofedTuple, list, None, hostile.
        for bad_tup in (None, [1, 2], SpoofedTuple((1, 2)), hostile):
            with self.assertRaises(ValueError):
                lm.require_strict_tuple(bad_tup, "t")

        # Reduced fraction pair rejects non-reduced, den <= 0, bad types, wrong length.
        for bad_pair in (
            None,
            SpoofedTuple((1, 2)),
            (1,),
            (1, 2, 3),
            (2, 4),
            (1, 0),
            (1, -2),
            (True, 1),
            (1, BrokenOrderInt(2)),
        ):
            with self.assertRaises(ValueError):
                lm.require_reduced_fraction_pair(bad_pair, "f")

        # Parameter validators reject BrokenOrderInt BEFORE comparisons.
        with self.assertRaises(ValueError):
            lm.validate_triple_parameters(BrokenOrderInt(4), 7, 2)
        with self.assertRaises(ValueError):
            lm.validate_triple_parameters(4, SampleIntEnum.FIVE, 2)
        with self.assertRaises(ValueError):
            lm.validate_case_parameters(4, 7, 2, True)
        with self.assertRaises(ValueError):
            lm.validate_case_parameters(4, 7, 2, 2)
        with self.assertRaises(ValueError):
            lm.validate_triple_parameters(4, 9, 2)  # L > 2*K
        with self.assertRaises(ValueError):
            lm.validate_triple_parameters(4, 5, 2)  # L < K + a3

    def test_object_new_unset_and_none_fields_rejected_for_every_dataclass(self) -> None:
        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        dw = lm.analyze_dual_leading_matrix(3, 5, 2, 0)
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        c0, c1 = lm.verify_triple_both_parities(3, 5, 2)
        rep = lm.VerificationReport(
            suite_name="mini",
            cases=(c0, c1),
            pascal_witnesses=(pw,),
            exact_q_witnesses=(qw,),
            total_triples=1,
            total_cases=2,
            non_tie_cases=0,
            tie_cases=2,
            conjecture_holds_cases=2,
            counterexample_cases=0,
            max_degree_excess=0,
            iff_classification_verified=True,
        )

        pairs = (
            (pw, lm.validate_pascal_reduction_witness, lm.PascalReductionWitness),
            (dw, lm.validate_dual_leading_matrix_result, lm.DualLeadingMatrixResult),
            (qw, lm.validate_exact_q_interp_witness, lm.ExactRationalInterpWitness),
            (c0, lm.validate_case_result, lm.CaseVerificationResult),
            (rep, lm.validate_verification_report, lm.VerificationReport),
        )
        for valid_obj, validator, cls in pairs:
            # Completely uninitialized object.__new__(cls) must fail with ValueError.
            with self.assertRaises(ValueError):
                validator(object.__new__(cls))
            # Hostile metaclass instance must fail cleanly with ValueError.
            with self.assertRaises(ValueError):
                validator(HostileMetaInstance())
            # Setting ANY single field to None must fail with ValueError (zero None backfilling).
            for fname in cls.__dataclass_fields__:  # type: ignore[attr-defined]
                with self.assertRaises(ValueError):
                    validator(_forge(valid_obj, fname, None))

    def test_dataclass_subclasses_rejected(self) -> None:
        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        dw = lm.analyze_dual_leading_matrix(3, 5, 2, 0)
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        c0, c1 = lm.verify_triple_both_parities(3, 5, 2)
        rep = lm.VerificationReport(
            suite_name="mini",
            cases=(c0, c1),
            pascal_witnesses=(pw,),
            exact_q_witnesses=(qw,),
            total_triples=1,
            total_cases=2,
            non_tie_cases=0,
            tie_cases=2,
            conjecture_holds_cases=2,
            counterexample_cases=0,
            max_degree_excess=0,
            iff_classification_verified=True,
        )

        sub_cases = (
            (PascalSubclass, pw, lm.validate_pascal_reduction_witness),
            (DualSubclass, dw, lm.validate_dual_leading_matrix_result),
            (ExactQSubclass, qw, lm.validate_exact_q_interp_witness),
            (CaseSubclass, c0, lm.validate_case_result),
            (ReportSubclass, rep, lm.validate_verification_report),
        )
        for sub_cls, src, validator in sub_cases:
            sub_inst = object.__new__(sub_cls)
            for fname in type(src).__dataclass_fields__:  # type: ignore[attr-defined]
                object.__setattr__(sub_inst, fname, object.__getattribute__(src, fname))
            with self.assertRaises(ValueError):
                validator(sub_inst)

    def test_forged_mathematical_claims_rejected_on_all_validators(self) -> None:
        # 1. PascalReductionWitness forgeries.
        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        for field, bad_val in (
            ("det_p_left", -1),
            ("det_p_right", 2),
            ("matrix_size", 12),
            ("entries_verified", 99),
            ("entrywise_polynomial_identity_holds", False),
        ):
            with self.assertRaises(ValueError):
                lm.validate_pascal_reduction_witness(_forge(pw, field, bad_val))

        # 2. DualLeadingMatrixResult forgeries on BOTH non-tie (5, 10, 5) and tie (3, 5, 2).
        dw_nt = lm.analyze_dual_leading_matrix(5, 10, 5, 0)
        shifted_ru = tuple(x + 8 for x in dw_nt.row_weights_8)
        shifted_cv = tuple(x - 8 for x in dw_nt.col_weights_8)
        for field, bad_val in (
            ("true_degree", 82),
            ("conjectured_degree", 83),
            ("degree_excess", 0),
            ("conjecture_holds", True),
            ("is_tie", True),
            ("optimal_k", 1),
            ("off_diagonal_nonzero_count", 1),
            ("is_strictly_block_diagonal", False),
            ("leading_coeff", (1, 1)),
            ("block_det_k", (1, 1)),
            ("block_det_k_plus_1", (1, 2)),
            ("tie_ratio", (3, 2)),
            ("tie_factor_count", 1),
            ("row_weights_8", shifted_ru),
            ("col_weights_8", shifted_cv),
            ("row_weights_8", SpoofedTuple(dw_nt.row_weights_8)),
        ):
            with self.assertRaises(ValueError):
                lm.validate_dual_leading_matrix_result(_forge(dw_nt, field, bad_val))

        dw_tie = lm.analyze_dual_leading_matrix(3, 5, 2, 0)
        for field, bad_val in (
            ("is_tie", False),
            ("is_strictly_block_diagonal", True),
            ("off_diagonal_nonzero_count", 0),
            ("tie_ratio", (2, 1)),
            ("tie_factor_count", 2),
            ("block_det_k_plus_1", (1, 1)),
            ("leading_coeff", (-dw_tie.leading_coeff[0], dw_tie.leading_coeff[1])),
        ):
            with self.assertRaises(ValueError):
                lm.validate_dual_leading_matrix_result(_forge(dw_tie, field, bad_val))

        # 3. ExactRationalInterpWitness forgeries.
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        for field, bad_val in (
            ("exact_degree", 20),
            ("eval_point_count", 22),
            ("leading_coeff", (1, 1)),
        ):
            with self.assertRaises(ValueError):
                lm.validate_exact_q_interp_witness(_forge(qw, field, bad_val))

        # 4. CaseVerificationResult forgeries.
        c0, c1 = lm.verify_triple_both_parities(3, 5, 2)
        for field, bad_val in (
            ("eps", 1),
            ("dual", c1.dual),
            ("prime_1", 1000000009),
            ("prime_2", 1000000007),
            ("eval_point_count", 22),
            ("interp_degree_mod_p1", 20),
            ("interp_degree_mod_p2", 22),
            ("interp_lead_mod_p1", (c0.interp_lead_mod_p1 + 1) % lm.PRIME_1),
            ("interp_lead_mod_p2", (c0.interp_lead_mod_p2 + 1) % lm.PRIME_2),
        ):
            with self.assertRaises(ValueError):
                lm.validate_case_result(_forge(c0, field, bad_val))

        # 5. VerificationReport forgeries.
        rep = lm.VerificationReport(
            suite_name="mini",
            cases=(c0, c1),
            pascal_witnesses=(pw,),
            exact_q_witnesses=(qw,),
            total_triples=1,
            total_cases=2,
            non_tie_cases=0,
            tie_cases=2,
            conjecture_holds_cases=2,
            counterexample_cases=0,
            max_degree_excess=0,
            iff_classification_verified=True,
        )
        for field, bad_val in (
            ("suite_name", EmptyStrSub("")),
            ("cases", (c0,)),  # missing eps=1
            ("cases", (c0, c0)),  # duplicate
            ("cases", ()),
            ("pascal_witnesses", ()),
            ("exact_q_witnesses", ()),
            ("total_triples", 2),
            ("total_cases", 3),
            ("tie_cases", 1),
            ("non_tie_cases", 1),
            ("conjecture_holds_cases", 1),
            ("counterexample_cases", 1),
            ("max_degree_excess", 1),
            ("iff_classification_verified", False),
        ):
            with self.assertRaises(ValueError):
                lm.validate_verification_report(_forge(rep, field, bad_val))

        # Detached reconstruction returns distinct instances at every level.
        det_rep = lm.validate_verification_report(rep)
        self.assertIsNot(det_rep, rep)
        self.assertIsNot(det_rep.cases[0], rep.cases[0])
        self.assertIsNot(det_rep.cases[0].dual, rep.cases[0].dual)
        self.assertIsNot(det_rep.pascal_witnesses[0], rep.pascal_witnesses[0])
        self.assertIsNot(det_rep.exact_q_witnesses[0], rep.exact_q_witnesses[0])

    def test_det_fraction_matrix_and_fraction_to_pair_hardening(self) -> None:
        # Forged Fraction instances with bool/float/unreduced slots or uninitialized slots.
        bad_bool_num = object.__new__(Fraction)
        object.__setattr__(bad_bool_num, "_numerator", True)
        object.__setattr__(bad_bool_num, "_denominator", 1)

        bad_bool_den = object.__new__(Fraction)
        object.__setattr__(bad_bool_den, "_numerator", 1)
        object.__setattr__(bad_bool_den, "_denominator", True)

        bad_float_num = object.__new__(Fraction)
        object.__setattr__(bad_float_num, "_numerator", int(3) / int(2))
        object.__setattr__(bad_float_num, "_denominator", 1)

        bad_unreduced = object.__new__(Fraction)
        object.__setattr__(bad_unreduced, "_numerator", 2)
        object.__setattr__(bad_unreduced, "_denominator", 4)

        uninit_frac = object.__new__(Fraction)
        spoof = FloatNumeratorSpoof()
        sub_frac = SubFraction(1, 2)

        for bad_f in (
            bad_bool_num,
            bad_bool_den,
            bad_float_num,
            bad_unreduced,
            uninit_frac,
            spoof,
            sub_frac,
            True,
            1,
            None,
        ):
            with self.assertRaises(ValueError):
                lm.fraction_to_pair(bad_f)  # type: ignore[arg-type]

        # Non-square matrices must be rejected with ValueError.
        for non_sq in (
            [[Fraction(1), Fraction(2)]],
            [[Fraction(1)], [Fraction(2)]],
            [[Fraction(1), Fraction(0)], [Fraction(0)]],
        ):
            with self.assertRaises(ValueError):
                lm.det_fraction_matrix(non_sq)

        # Dict matrices, dict rows, and list/tuple subclasses must be rejected with TypeError.
        for bad_container in (
            [{"a": Fraction(1)}],
            {0: [Fraction(1)]},
            SpoofedList([[Fraction(1)]]),
            [SpoofedList([Fraction(1)])],
            SpoofedTuple(((Fraction(1),),)),
            (SpoofedTuple((Fraction(1),)),),
        ):
            with self.assertRaises(TypeError):
                lm.det_fraction_matrix(bad_container)  # type: ignore[arg-type]

        # Forged/spoof entries inside square matrices must be rejected with ValueError.
        for bad_entry in (spoof, bad_bool_num, bad_bool_den, bad_float_num, sub_frac, uninit_frac):
            with self.assertRaises(ValueError):
                lm.det_fraction_matrix([[bad_entry]])  # type: ignore[list-item]

        # Valid exact Fraction square matrices (list or tuple) continue to work.
        self.assertEqual(lm.det_fraction_matrix([]), Fraction(1))
        self.assertEqual(lm.det_fraction_matrix(()), Fraction(1))
        self.assertEqual(
            lm.det_fraction_matrix(
                ((Fraction(2), Fraction(1)), (Fraction(3), Fraction(5)))
            ),
            Fraction(7),
        )

    def test_compute_modular_interp_pair_guards_and_exact_results(self) -> None:
        # Bool eps and degree_bound=0 below exact_det_degree(1, 2, 1)=3 must be rejected.
        with self.assertRaises(ValueError):
            lm.compute_modular_interp_pair(1, 2, 1, False, 0)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            lm.compute_modular_interp_pair(1, 2, 1, 0, 0)
        with self.assertRaises(ValueError):
            lm.compute_modular_interp_pair(1, 2, 1, 0, 2)
        with self.assertRaises(ValueError):
            lm.compute_modular_interp_pair(1, 2, 1, 0, lm.MAX_INTERP_DEGREE_BOUND + 1)
        with self.assertRaises(ValueError):
            lm.compute_modular_interp_pair(64, 65, 1, 0, 5000)

        # Valid exact degree_bound and valid strictly larger upper bound both recover exact degree 3.
        dual = lm.analyze_dual_leading_matrix(1, 2, 1, 0)
        exp_l1 = lm.fraction_pair_mod(dual.leading_coeff, lm.PRIME_1)
        exp_l2 = lm.fraction_pair_mod(dual.leading_coeff, lm.PRIME_2)
        self.assertEqual(
            lm.compute_modular_interp_pair(1, 2, 1, 0, 3),
            (3, exp_l1, 3, exp_l2, 5),
        )
        self.assertEqual(
            lm.compute_modular_interp_pair(1, 2, 1, 0, 5),
            (3, exp_l1, 3, exp_l2, 7),
        )

    def test_huge_forged_parameters_rejected_before_heavy_work(self) -> None:
        k_huge = 10**100
        l_huge = k_huge + 1
        a3_huge = 1

        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        dw = lm.analyze_dual_leading_matrix(3, 5, 2, 0)
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        c0 = lm.verify_case(3, 5, 2, 0)

        # 1. Forged huge PascalReductionWitness with matrix_size=1 AND with matching 2*L both fail cleanly.
        forged_pw_small_n = _forge(
            _forge(_forge(_forge(pw, "K", k_huge), "L", l_huge), "a3", a3_huge),
            "matrix_size",
            1,
        )
        with self.assertRaises(ValueError):
            lm.validate_pascal_reduction_witness(forged_pw_small_n)

        forged_pw_matching_n = _forge(
            _forge(forged_pw_small_n, "matrix_size", 2 * l_huge),
            "entries_verified",
            (2 * l_huge) * (2 * l_huge),
        )
        with self.assertRaises(ValueError):
            lm.validate_pascal_reduction_witness(forged_pw_matching_n)

        # 2. Forged huge DualLeadingMatrixResult fails cleanly before factorial or matrix allocation.
        forged_dw = _forge(_forge(_forge(dw, "K", k_huge), "L", l_huge), "a3", a3_huge)
        with self.assertRaises(ValueError):
            lm.validate_dual_leading_matrix_result(forged_dw)

        # 3. Forged huge ExactRationalInterpWitness fails cleanly.
        forged_qw = _forge(_forge(_forge(qw, "K", k_huge), "L", l_huge), "a3", a3_huge)
        with self.assertRaises(ValueError):
            lm.validate_exact_rational_interp_witness(forged_qw)

        # 4. Forged huge CaseVerificationResult fails cleanly.
        forged_c0 = _forge(_forge(_forge(c0, "K", k_huge), "L", l_huge), "a3", a3_huge)
        with self.assertRaises(ValueError):
            lm.validate_case_verification_result(forged_c0)

        # 5. Direct builders reject L = MAX_COMPUTATIONAL_L + 1 cleanly with ValueError.
        k_over = lm.MAX_COMPUTATIONAL_L
        l_over = k_over + 1
        with self.assertRaises(ValueError):
            lm.verify_pascal_reduction(k_over, l_over, 1, 0)
        with self.assertRaises(ValueError):
            lm.analyze_dual_leading_matrix(k_over, l_over, 1, 0)
        with self.assertRaises(ValueError):
            lm.verify_exact_q_interpolation(k_over, l_over, 1, 0)
        with self.assertRaises(ValueError):
            lm.verify_case(k_over, l_over, 1, 0)
        with self.assertRaises(ValueError):
            lm.verify_triple_both_parities(k_over, l_over, 1)

    def test_validate_case_verification_result_executes_and_checks_modular_interp(self) -> None:
        c0 = lm.verify_case(3, 5, 2, 0)
        with patch.object(
            lm, "compute_modular_interp_pair", wraps=lm.compute_modular_interp_pair
        ) as spy:
            detached = lm.validate_case_verification_result(c0)
            self.assertEqual(spy.call_count, 1)
            self.assertIsNot(detached, c0)
            self.assertIsNot(detached.dual, c0.dual)

        # If independent modular interpolation disagrees, VerificationFailure is raised.
        with patch.object(
            lm,
            "compute_modular_interp_pair",
            return_value=(c0.interp_degree_mod_p1, 1, c0.interp_degree_mod_p2, 1, c0.eval_point_count),
        ):
            with self.assertRaises(lm.VerificationFailure):
                lm.validate_case_verification_result(c0)

    def test_det_fraction_matrix_two_pass_validation_rejects_before_math_lcm(self) -> None:
        # Pass 1 must validate ALL row container types, lengths, and Fraction entries BEFORE math.lcm.
        with patch("math.lcm", side_effect=AssertionError("math.lcm must not be called")):
            with self.assertRaises(ValueError):
                lm.det_fraction_matrix([[Fraction(1, 2), Fraction(1)], []])
            with self.assertRaises(ValueError):
                lm.det_fraction_matrix(
                    [[Fraction(1, 2), Fraction(1)], [Fraction(1), "not_a_fraction"]]  # type: ignore[list-item]
                )
            with self.assertRaises(TypeError):
                lm.det_fraction_matrix(
                    [[Fraction(1, 2), Fraction(1)], {"a": Fraction(1)}]  # type: ignore[list-item]
                )

        # Valid square non-integer Fraction matrix still computes exact determinant.
        self.assertEqual(
            lm.det_fraction_matrix(
                [[Fraction(1, 2), Fraction(1)], [Fraction(1), Fraction(1, 3)]]
            ),
            Fraction(-5, 6),
        )

    def test_evil_eq_in_dual_k_never_executes_eq_or_mutates_slot(self) -> None:
        class EvilMutatingDualK:
            def __init__(self, target: object, restore_k: int) -> None:
                self.target = target
                self.restore_k = restore_k
                self.calls = 0

            def __eq__(self, other: object) -> bool:
                self.calls += 1
                object.__setattr__(self.target, "K", self.restore_k)
                return True

            def __ne__(self, other: object) -> bool:
                self.calls += 1
                object.__setattr__(self.target, "K", self.restore_k)
                return False

        class EvilRaisingDualK:
            def __init__(self) -> None:
                self.calls = 0

            def __eq__(self, other: object) -> bool:
                self.calls += 1
                raise RuntimeError("evil __eq__ must never execute")

            def __ne__(self, other: object) -> bool:
                self.calls += 1
                raise RuntimeError("evil __ne__ must never execute")

        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        c0, c1 = lm.verify_triple_both_parities(3, 5, 2)
        mini_rep = lm.VerificationReport(
            suite_name="mini",
            cases=(c0, c1),
            pascal_witnesses=(pw,),
            exact_q_witnesses=(qw,),
            total_triples=1,
            total_cases=2,
            non_tie_cases=0,
            tie_cases=2,
            conjecture_holds_cases=2,
            counterexample_cases=0,
            max_degree_excess=0,
            iff_classification_verified=True,
        )

        full_rep = _get_shared_full_report()

        for make_evil in (
            lambda target, k: EvilMutatingDualK(target, k),
            lambda target, k: EvilRaisingDualK(),
        ):
            # 1. Direct CaseVerificationResult validation.
            forged_dual = _forge(c0.dual, "K", None)
            evil = make_evil(forged_dual, c0.K)
            object.__setattr__(forged_dual, "K", evil)
            forged_case = _forge(c0, "dual", forged_dual)
            with patch.object(
                lm, "compute_modular_interp_pair", wraps=lm.compute_modular_interp_pair
            ) as spy:
                with self.assertRaises(ValueError):
                    lm.validate_case_verification_result(forged_case)
                self.assertEqual(spy.call_count, 0)
            self.assertEqual(evil.calls, 0)
            self.assertIs(object.__getattribute__(forged_dual, "K"), evil)

            # 2. Generic VerificationReport validation.
            bad_mini = _forge(mini_rep, "cases", (forged_case, c1))
            with patch.object(
                lm, "compute_modular_interp_pair", wraps=lm.compute_modular_interp_pair
            ) as spy:
                with self.assertRaises(ValueError):
                    lm.validate_verification_report(bad_mini)
                self.assertEqual(spy.call_count, 0)
            self.assertEqual(evil.calls, 0)
            self.assertIs(object.__getattribute__(forged_dual, "K"), evil)

            # 3. Default CLI report validation with evil dual.K in the trailing case.
            last_case = full_rep.cases[-1]
            forged_last_dual = _forge(last_case.dual, "K", None)
            evil_last = make_evil(forged_last_dual, last_case.K)
            object.__setattr__(forged_last_dual, "K", evil_last)
            forged_last_case = _forge(last_case, "dual", forged_last_dual)
            bad_cli = _forge(
                full_rep, "cases", full_rep.cases[:-1] + (forged_last_case,)
            )
            with patch.object(
                lm, "compute_modular_interp_pair", wraps=lm.compute_modular_interp_pair
            ) as spy:
                with self.assertRaises(ValueError):
                    lm._validate_default_cli_report(bad_cli)
                self.assertEqual(spy.call_count, 0)
            self.assertEqual(evil_last.calls, 0)
            self.assertIs(object.__getattribute__(forged_last_dual, "K"), evil_last)


class DefaultCliAndMainTest(unittest.TestCase):
    full_report: lm.VerificationReport

    @classmethod
    def setUpClass(cls) -> None:
        cls.full_report = _get_shared_full_report()

    def test_validate_default_cli_report_rejects_swapped_tampered_and_huge_forged(self) -> None:
        rep = self.full_report
        k_huge = 10**100
        l_huge = k_huge + 1

        forged_huge_pw = _forge(
            _forge(_forge(_forge(rep.pascal_witnesses[0], "K", k_huge), "L", l_huge), "a3", 1),
            "matrix_size",
            1,
        )
        forged_huge_case = _forge(
            _forge(_forge(rep.cases[0], "K", k_huge), "L", l_huge), "a3", 1
        )
        forged_huge_qw = _forge(
            _forge(_forge(rep.exact_q_witnesses[0], "K", k_huge), "L", l_huge), "a3", 1
        )

        # Every malformed/swapped/huge report must fail cheap suite checks BEFORE any modular interpolation.
        bad_reports = (
            _forge(rep, "cases", (rep.cases[1], rep.cases[0]) + rep.cases[2:]),
            _forge(
                rep,
                "pascal_witnesses",
                (rep.pascal_witnesses[1], rep.pascal_witnesses[0]) + rep.pascal_witnesses[2:],
            ),
            _forge(
                rep,
                "exact_q_witnesses",
                (rep.exact_q_witnesses[1], rep.exact_q_witnesses[0]) + rep.exact_q_witnesses[2:],
            ),
            _forge(rep, "suite_name", "wrong_suite"),
            _forge(rep, "counterexample_cases", 0),
            _forge(rep, "cases", (forged_huge_case,) + rep.cases[1:]),
            _forge(rep, "pascal_witnesses", (forged_huge_pw,) + rep.pascal_witnesses[1:]),
            _forge(rep, "exact_q_witnesses", (forged_huge_qw,) + rep.exact_q_witnesses[1:]),
        )
        with patch.object(
            lm, "compute_modular_interp_pair", wraps=lm.compute_modular_interp_pair
        ) as spy:
            for bad_rep in bad_reports:
                with self.assertRaises(ValueError):
                    lm._validate_default_cli_report(bad_rep)
            self.assertEqual(spy.call_count, 0)

        # Direct format_report validates small reports and rejects forged ones.
        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        c0, c1 = lm.verify_triple_both_parities(3, 5, 2)
        mini_rep = lm.VerificationReport(
            suite_name="mini",
            cases=(c0, c1),
            pascal_witnesses=(pw,),
            exact_q_witnesses=(qw,),
            total_triples=1,
            total_cases=2,
            non_tie_cases=0,
            tie_cases=2,
            conjecture_holds_cases=2,
            counterexample_cases=0,
            max_degree_excess=0,
            iff_classification_verified=True,
        )
        formatted = lm.format_report(mini_rep)
        self.assertIn("1 triples, 2 cases", formatted)
        with self.assertRaises(ValueError):
            lm.format_report(_forge(mini_rep, "tie_cases", 0))

    def test_main_synthesized_prebuilt_report_executes_172_modular_interps_and_detaches(self) -> None:
        rep = self.full_report

        # Synthesize a prebuilt VerificationReport purely from dual.true_degree and dual.leading_coeff
        # without ever invoking compute_modular_interp_pair during report construction.
        synth_cases: list[lm.CaseVerificationResult] = []
        for src in rep.cases:
            d = src.dual
            synth_c = object.__new__(lm.CaseVerificationResult)
            object.__setattr__(synth_c, "K", d.K)
            object.__setattr__(synth_c, "L", d.L)
            object.__setattr__(synth_c, "a3", d.a3)
            object.__setattr__(synth_c, "eps", d.eps)
            object.__setattr__(synth_c, "dual", d)
            object.__setattr__(synth_c, "prime_1", lm.PRIME_1)
            object.__setattr__(synth_c, "prime_2", lm.PRIME_2)
            object.__setattr__(synth_c, "eval_point_count", d.true_degree + 2)
            object.__setattr__(synth_c, "interp_degree_mod_p1", d.true_degree)
            object.__setattr__(synth_c, "interp_degree_mod_p2", d.true_degree)
            object.__setattr__(
                synth_c, "interp_lead_mod_p1", lm.fraction_pair_mod(d.leading_coeff, lm.PRIME_1)
            )
            object.__setattr__(
                synth_c, "interp_lead_mod_p2", lm.fraction_pair_mod(d.leading_coeff, lm.PRIME_2)
            )
            synth_cases.append(synth_c)

        prebuilt_rep = _forge(rep, "cases", tuple(synth_cases))

        seen_by_cli_validator: list[object] = []
        seen_by_formatter: list[object] = []
        orig_cli_val = lm._validate_default_cli_report
        orig_fmt = lm._format_validated_report

        def spy_cli_val(obj: object) -> lm.VerificationReport:
            seen_by_cli_validator.append(obj)
            return orig_cli_val(obj)

        def spy_fmt(obj: lm.VerificationReport) -> str:
            seen_by_formatter.append(obj)
            return orig_fmt(obj)

        buf = io.StringIO()
        with (
            patch.object(lm, "run_full_verification", return_value=prebuilt_rep),
            patch.object(
                lm, "compute_modular_interp_pair", wraps=lm.compute_modular_interp_pair
            ) as interp_spy,
            patch.object(lm, "_validate_default_cli_report", side_effect=spy_cli_val),
            patch.object(lm, "_format_validated_report", side_effect=spy_fmt),
            redirect_stdout(buf),
        ):
            rc = lm.main()

        self.assertEqual(rc, 0)
        self.assertEqual(interp_spy.call_count, 172)
        self.assertEqual(len(seen_by_cli_validator), 1)
        self.assertEqual(len(seen_by_formatter), 1)
        self.assertIsNot(seen_by_formatter[0], prebuilt_rep)
        self.assertIsNot(seen_by_formatter[0].cases[0], prebuilt_rep.cases[0])
        out = buf.getvalue()
        self.assertIn("86 triples, 172 cases", out)
        self.assertIn("(K=5, L=10, a3=5)", out)
        self.assertIn("COUNTEREXAMPLE (+1)", out)
        self.assertIn("D_{k+1}/D_k=33/13", out)

        # Tampered run_full_verification must fail inside main().
        tampered = _forge(rep, "counterexample_cases", 0)
        with patch.object(lm, "run_full_verification", return_value=tampered):
            with self.assertRaises(ValueError):
                lm.main()

    def test_full_report_cheap_precheck_runs_before_any_heavy_verification(self) -> None:
        rep = self.full_report

        # 1. Trailing case with empty dual.row_weights_8 in default report must reject with 0 heavy calls.
        last_case = rep.cases[-1]
        forged_last_dual = _forge(last_case.dual, "row_weights_8", ())
        forged_last_case = _forge(last_case, "dual", forged_last_dual)
        bad_default_rep = _forge(rep, "cases", rep.cases[:-1] + (forged_last_case,))

        with (
            patch.object(
                lm, "compute_modular_interp_pair", wraps=lm.compute_modular_interp_pair
            ) as interp_spy,
            patch.object(
                lm, "verify_dual_certificate", wraps=lm.verify_dual_certificate
            ) as dual_spy,
            patch.object(
                lm,
                "_verify_pascal_reduction_exact",
                wraps=lm._verify_pascal_reduction_exact,
            ) as pascal_spy,
            patch.object(
                lm, "compute_exact_q_interp", wraps=lm.compute_exact_q_interp
            ) as exact_q_spy,
        ):
            with self.assertRaises(ValueError):
                lm._validate_default_cli_report(bad_default_rep)
            with self.assertRaises(ValueError):
                lm.validate_verification_report(bad_default_rep)
            self.assertEqual(interp_spy.call_count, 0)
            self.assertEqual(dual_spy.call_count, 0)
            self.assertEqual(pascal_spy.call_count, 0)
            self.assertEqual(exact_q_spy.call_count, 0)

        # 2. Generic report with K = 10**100, L = K + 1 in a Pascal witness must reject with 0 heavy calls.
        pw = lm.verify_pascal_reduction(3, 5, 2, 0)
        qw = lm.verify_exact_q_interpolation(3, 5, 2, 0)
        c0, c1 = lm.verify_triple_both_parities(3, 5, 2)
        mini_rep = lm.VerificationReport(
            suite_name="mini",
            cases=(c0, c1),
            pascal_witnesses=(pw,),
            exact_q_witnesses=(qw,),
            total_triples=1,
            total_cases=2,
            non_tie_cases=0,
            tie_cases=2,
            conjecture_holds_cases=2,
            counterexample_cases=0,
            max_degree_excess=0,
            iff_classification_verified=True,
        )

        k_huge = 10**100
        l_huge = k_huge + 1
        forged_huge_pw = _forge(
            _forge(_forge(pw, "K", k_huge), "L", l_huge), "a3", 1
        )
        forged_huge_pw_matching_n = _forge(
            _forge(forged_huge_pw, "matrix_size", 2 * l_huge),
            "entries_verified",
            (2 * l_huge) * (2 * l_huge),
        )
        forged_huge_qw = _forge(
            _forge(_forge(qw, "K", k_huge), "L", l_huge), "a3", 1
        )

        bad_generic_reports = (
            _forge(mini_rep, "pascal_witnesses", (forged_huge_pw,)),
            _forge(mini_rep, "pascal_witnesses", (forged_huge_pw_matching_n,)),
            _forge(mini_rep, "exact_q_witnesses", (forged_huge_qw,)),
        )
        with (
            patch.object(
                lm, "compute_modular_interp_pair", wraps=lm.compute_modular_interp_pair
            ) as interp_spy,
            patch.object(
                lm, "verify_dual_certificate", wraps=lm.verify_dual_certificate
            ) as dual_spy,
            patch.object(
                lm,
                "_verify_pascal_reduction_exact",
                wraps=lm._verify_pascal_reduction_exact,
            ) as pascal_spy,
            patch.object(
                lm, "compute_exact_q_interp", wraps=lm.compute_exact_q_interp
            ) as exact_q_spy,
        ):
            for bad_rep in bad_generic_reports:
                with self.assertRaises(ValueError):
                    lm.validate_verification_report(bad_rep)
            self.assertEqual(interp_spy.call_count, 0)
            self.assertEqual(dual_spy.call_count, 0)
            self.assertEqual(pascal_spy.call_count, 0)
            self.assertEqual(exact_q_spy.call_count, 0)


if __name__ == "__main__":
    unittest.main()
