#!/usr/bin/env python3
"""Unit and adversarial validation tests for verify_quadratic_permutation_equivalence.py."""

from __future__ import annotations

import ast
from collections import UserDict
from collections.abc import Iterator, Mapping
from contextlib import redirect_stdout
from dataclasses import is_dataclass
from enum import IntEnum
import io
import pathlib
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_quadratic_permutation_equivalence as qpe


class BrokenOrderInt(int):
    """Int subclass with hostile comparison methods to test exact int enforcement."""

    def __lt__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")

    def __le__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")

    def __gt__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")

    def __ge__(self, other: object) -> bool:
        raise RuntimeError("comparison should never be invoked on int subclasses")


class SampleIntEnum(IntEnum):
    ZERO = 0
    ONE = 1
    TWO = 2
    THREE = 3


class EvilStr(str):
    """Nonempty str subclass to test exact str enforcement."""


class EmptyStrSub(str):
    """Empty str subclass with hostile length/equality/truthiness hooks."""

    def __len__(self) -> int:
        raise RuntimeError("__len__ should never be invoked on str subclasses")

    def __bool__(self) -> bool:
        raise RuntimeError("__bool__ should never be invoked on str subclasses")

    def __eq__(self, other: object) -> bool:
        raise RuntimeError("__eq__ should never be invoked on str subclasses")

    def __ne__(self, other: object) -> bool:
        raise RuntimeError("__ne__ should never be invoked on str subclasses")


class SpoofedTuple(tuple):
    """Tuple subclass to test exact built-in tuple enforcement."""


class CustomMapping(Mapping):
    """Minimal collections.abc.Mapping subclass to test non-tuple mapping rejection."""

    def __init__(self, data: dict[int, int]) -> None:
        self._data = dict(data)

    def __getitem__(self, key: int) -> int:
        return self._data[key]

    def __iter__(self) -> Iterator[int]:
        return iter(self._data)

    def __len__(self) -> int:
        return len(self._data)


class HostileNameMeta(type):
    """Metaclass whose __name__ property records side effects and raises."""

    triggered: bool = False

    @property
    def __name__(cls) -> str:
        HostileNameMeta.triggered = True
        raise RuntimeError("metaclass __name__ property must never be invoked")


class HostileNameObject(metaclass=HostileNameMeta):
    """Instance of a class with a hostile metaclass __name__ property."""


class FiniteFieldSubclass(qpe.FiniteField):
    """Subclass of FiniteField to test exact class checks."""


class QuotientAlgebraSubclass(qpe.QuotientAlgebra):
    """Subclass of QuotientAlgebra to test exact class checks."""


class FieldAxiomResultSubclass(qpe.FieldAxiomVerificationResult):
    """Subclass of FieldAxiomVerificationResult to test exact class checks."""


class CounterexampleResultSubclass(qpe.NonSquareCounterexampleResult):
    """Subclass of NonSquareCounterexampleResult to test exact class checks."""


class ShearMatrixResultSubclass(qpe.ShearMatrixClassificationResult):
    """Subclass of ShearMatrixClassificationResult to test exact class checks."""


class ExhaustiveShearResultSubclass(qpe.ExhaustiveShearClassificationResult):
    """Subclass of ExhaustiveShearClassificationResult to test exact class checks."""


class FullReportSubclass(qpe.FullVerificationReport):
    """Subclass of FullVerificationReport to test exact class checks."""


class EvilEqProbe:
    """Probes objects passed into __eq__ to ensure no mutable dict is ever exposed."""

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


def _forge_many(obj: object, updates: dict[str, object]) -> object:
    """Create a forged copy of a frozen slotted dataclass with multiple mutated fields."""
    cls = type(obj)
    forged = object.__new__(cls)
    for fname in cls.__dataclass_fields__:  # type: ignore[attr-defined]
        object.__setattr__(forged, fname, object.__getattribute__(obj, fname))
    for fname, bad_value in updates.items():
        object.__setattr__(forged, fname, bad_value)
    return forged


class StaticAuditTest(unittest.TestCase):
    def test_zero_assert_zero_float_zero_mappingproxy_and_all_dataclasses_slotted(
        self,
    ) -> None:
        source_path = pathlib.Path(qpe.__file__).resolve()
        source_text = source_path.read_text(encoding="utf-8")
        tree = ast.parse(source_text)

        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        float_nodes = [
            n
            for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and type(n.value) is float
        ]
        forbidden_proxy_name = "MappingProxy" + "Type"
        for audited_path in (source_path, pathlib.Path(__file__).resolve()):
            audited_tree = ast.parse(audited_path.read_text(encoding="utf-8"))
            mapping_proxy_refs = [
                n
                for n in ast.walk(audited_tree)
                if (isinstance(n, ast.Name) and n.id == forbidden_proxy_name)
                or (
                    isinstance(n, ast.ImportFrom)
                    and any(alias.name == forbidden_proxy_name for alias in n.names)
                )
            ]
            self.assertEqual(
                mapping_proxy_refs,
                [],
                f"{audited_path.name} must not import or use {forbidden_proxy_name}",
            )

        self.assertEqual(assert_nodes, [], "Verifier must contain zero assert statements")
        self.assertEqual(float_nodes, [], "Verifier must contain zero float literals")

        dataclass_classes = [
            obj
            for obj in vars(qpe).values()
            if isinstance(obj, type) and is_dataclass(obj)
        ]
        self.assertEqual(len(dataclass_classes), 7)
        for cls in dataclass_classes:
            self.assertTrue(
                hasattr(cls, "__slots__"), f"{cls.__name__} must use slots=True"
            )
            self.assertTrue(
                cls.__dataclass_params__.frozen,  # type: ignore[attr-defined]
                f"{cls.__name__} must use frozen=True",
            )
            for fname, fobj in cls.__dataclass_fields__.items():  # type: ignore[attr-defined]
                ann = str(fobj.type)
                self.assertNotIn("dict", ann.lower(), f"{cls.__name__}.{fname} uses dict")
                self.assertNotIn(
                    "mappingproxy", ann.lower(), f"{cls.__name__}.{fname} uses MappingProxy"
                )

        f3 = qpe.make_prime_field(3)
        self.assertFalse(hasattr(f3, "__dict__"))
        with self.assertRaises(AttributeError):
            object.__setattr__(f3, "__post_init__", lambda: None)

        # _require_condition must remain active even under python3 -O.
        with self.assertRaises(qpe.VerificationFailure):
            qpe._require_condition(False, "deliberate failure")


class FiniteFieldAndQuotientTest(unittest.TestCase):
    def test_all_default_finite_fields_and_square_partitions(self) -> None:
        fields = qpe.default_finite_fields()
        self.assertEqual(len(fields), 8)
        expected = [
            ("F_2", 2, 2, 1, 2, 0),
            ("F_3", 3, 3, 1, 2, 1),
            ("F_4", 4, 2, 2, 4, 0),
            ("F_5", 5, 5, 1, 3, 2),
            ("F_7", 7, 7, 1, 4, 3),
            ("F_9", 9, 3, 2, 5, 4),
            ("F_11", 11, 11, 1, 6, 5),
            ("F_13", 13, 13, 1, 7, 6),
        ]
        for (field, ext_mod), (name, q, char, deg, sq_cnt, nsq_cnt) in zip(
            fields, expected, strict=True
        ):
            res = qpe.verify_finite_field_axioms(field, ext_mod)
            self.assertEqual(res.field_name, name)
            self.assertEqual(res.q, q)
            self.assertEqual(res.characteristic, char)
            self.assertEqual(res.degree, deg)
            self.assertEqual(res.square_count, sq_cnt)
            self.assertEqual(res.non_square_count, nsq_cnt)
            self.assertTrue(res.axioms_verified)

    def test_f9_and_f4_explicit_extension_arithmetic(self) -> None:
        f9 = qpe.make_quadratic_extension_field(3, 0, 1, "F_9")
        # u is index 3; u^2 = -1 = 2 in F_3[u]/(u^2 + 1).
        self.assertEqual(f9.element_labels[3], "u")
        self.assertEqual(f9.mul(3, 3), 2)
        self.assertEqual(f9.add(f9.mul(3, 3), 1), 0)
        self.assertEqual(f9.squares(), (0, 1, 2, 3, 6))
        self.assertEqual(f9.non_squares(), (4, 5, 7, 8))
        # (1 + u) * (2 + u) = 2 + 3u + u^2 = 2 - 1 = 1
        self.assertEqual(f9.mul(4, 5), 1)
        self.assertEqual(f9.inv(4), 5)
        self.assertEqual(f9.neg(5), 7)

        f4 = qpe.make_quadratic_extension_field(2, 1, 1, "F_4")
        # u is index 2; u^2 + u + 1 = 0 => u^2 = 1 + u = 3, u^3 = 1, x + x = 0.
        self.assertEqual(f4.element_labels[2], "u")
        self.assertEqual(f4.mul(2, 2), 3)
        self.assertEqual(f4.mul(2, 3), 1)
        for x in range(4):
            self.assertEqual(f4.add(x, x), 0)
        self.assertEqual(f4.squares(), (0, 1, 2, 3))
        self.assertEqual(f4.non_squares(), ())

        with self.assertRaises(ZeroDivisionError):
            f9.inv(0)
        with self.assertRaises(ZeroDivisionError):
            f9.div(1, 0)

    def test_invalid_field_constructions_rejected(self) -> None:
        for bad_p in (-3, 0, 1, 4, 6, 9, 15):
            with self.assertRaises(ValueError):
                qpe.make_prime_field(bad_p)
        # Reducible quadratics: u^2 + 2 = (u-1)(u+1) over F_3, u^2 + 1 = (u-2)(u+2) over F_5,
        # u^2 + u = u(u+1) over F_2.
        with self.assertRaises(ValueError):
            qpe.make_quadratic_extension_field(3, 0, 2)
        with self.assertRaises(ValueError):
            qpe.make_quadratic_extension_field(5, 0, 1)
        with self.assertRaises(ValueError):
            qpe.make_quadratic_extension_field(2, 1, 0)

        # Wrong irreducible modulus for F_9 = F_3[u]/(u^2 + 1) must be rejected by verify_finite_field_axioms.
        f9 = qpe.make_quadratic_extension_field(3, 0, 1, "F_9")
        with self.assertRaises(qpe.VerificationFailure):
            qpe.verify_finite_field_axioms(f9, (2, 1, 1))

    def test_quotient_algebra_arithmetic_and_relations(self) -> None:
        f9 = qpe.make_quadratic_extension_field(3, 0, 1, "F_9")
        # delta = 4 (1+u), -delta^{-1} = 7 (1+2u), Q(t) = t^2 + 7.
        alg = qpe.make_quotient_algebra(f9, (7, 0, 1))
        self.assertTrue(alg.is_modulus_irreducible)
        self.assertEqual(alg.degree, 2)
        t = alg.generator_t()
        self.assertEqual(t, (0, 1))
        # Verify delta * t^2 - 1 == 0 directly in R.
        t_sq = alg.mul(t, t)
        self.assertEqual(alg.scalar_mul(4, t_sq), alg.one())
        self.assertEqual(alg.eval_poly_at_t((2, 0, 4)), alg.zero())

        # Degree-1 quotient R = F_5[t]/(t - 3) = F_5[t]/(t + 2) => t = 3.
        f5 = qpe.make_prime_field(5)
        alg1 = qpe.make_quotient_algebra(f5, (2, 1))
        self.assertTrue(alg1.is_modulus_irreducible)
        self.assertEqual(alg1.generator_t(), (3,))
        self.assertEqual(alg1.mul((3,), (3,)), (4,))


class NonSquareCounterexampleTest(unittest.TestCase):
    def test_all_non_squares_work_and_squares_collide_on_fq3(self) -> None:
        for field in (
            qpe.make_prime_field(3),
            qpe.make_prime_field(5),
            qpe.make_prime_field(7),
            qpe.make_quadratic_extension_field(3, 0, 1, "F_9"),
        ):
            for delta in field.non_squares():
                res = qpe.verify_non_square_counterexample(field, 3, delta=delta)
                self.assertEqual(res.delta, delta)
                self.assertTrue(res.exhaustive_fn_checked)
                self.assertEqual(res.exhaustive_fn_image_size, field.order ** 3)
                self.assertTrue(res.not_tame_equivalent_to_id)

            for sq in field.squares():
                with self.assertRaises(qpe.VerificationFailure):
                    qpe.verify_non_square_counterexample(field, 3, delta=sq)
                if sq != 0:
                    # Find r with r^2 == sq; show F actually collides on F_q^3 at x_1 = r^{-1}!
                    r = next(x for x in range(1, field.order) if field.mul(x, x) == sq)
                    r_inv = field.inv(r)
                    p_a = (r_inv, 1, field.neg(r))
                    p_b = (r_inv, 0, 0)
                    self.assertNotEqual(p_a, p_b)
                    self.assertEqual(
                        qpe.eval_non_square_shear_field(field, sq, p_a),
                        qpe.eval_non_square_shear_field(field, sq, p_b),
                    )

    def test_higher_dimensions_inverse_and_trailing_coordinates(self) -> None:
        f9 = qpe.make_quadratic_extension_field(3, 0, 1, "F_9")
        res4 = qpe.verify_non_square_counterexample(f9, 4)
        self.assertFalse(res4.exhaustive_fn_checked)
        self.assertEqual(res4.exhaustive_fn_points_checked, 0)
        self.assertEqual(res4.inverse_verified_on_f3_count, 729)
        self.assertEqual(len(res4.collision_point_a), 4)
        self.assertEqual(res4.collision_point_a[3], (0, 0))

        # Directly verify bilateral inverse on F_9^4 and F_3^5 with nonzero trailing coords.
        delta = res4.delta
        for pt in ((0, 3, 7, 8), (4, 5, 6, 7), (8, 1, 2, 5)):
            img = qpe.eval_non_square_shear_field(f9, delta, pt)
            self.assertEqual(img[3], pt[3])
            self.assertEqual(qpe.eval_non_square_shear_inverse_field(f9, delta, img), pt)
            pre = qpe.eval_non_square_shear_inverse_field(f9, delta, pt)
            self.assertEqual(qpe.eval_non_square_shear_field(f9, delta, pre), pt)

        f3 = qpe.make_prime_field(3)
        res5 = qpe.verify_non_square_counterexample(f3, 5)
        self.assertTrue(res5.exhaustive_fn_checked)
        self.assertEqual(res5.exhaustive_fn_points_checked, 243)
        self.assertEqual(res5.exhaustive_fn_image_size, 243)

    def test_even_characteristic_and_small_dimension_rejected(self) -> None:
        f2 = qpe.make_prime_field(2)
        f4 = qpe.make_quadratic_extension_field(2, 1, 1, "F_4")
        f3 = qpe.make_prime_field(3)
        with self.assertRaises(ValueError):
            qpe.verify_non_square_counterexample(f2, 3)
        with self.assertRaises(ValueError):
            qpe.verify_non_square_counterexample(f4, 3)
        for bad_n in (-1, 0, 1, 2):
            with self.assertRaises(ValueError):
                qpe.verify_non_square_counterexample(f3, bad_n)


class ShearClassificationTest(unittest.TestCase):
    def test_exhaustive_counts_match_closed_forms_in_odd_and_even_char(self) -> None:
        cases = (
            (qpe.make_prime_field(2), 16, 6, 4, 2),
            (qpe.make_prime_field(3), 81, 27, 9, 18),
            (qpe.make_quadratic_extension_field(2, 1, 1, "F_4"), 256, 88, 16, 72),
            (qpe.make_prime_field(5), 625, 225, 25, 200),
        )
        for field, exp_tot, exp_bij, exp_nilp, exp_ntb in cases:
            res = qpe.verify_exhaustive_shear_classification(field)
            q = field.order
            self.assertEqual(res.total_matrices, exp_tot)
            self.assertEqual(res.total_matrices, q ** 4)
            self.assertEqual(res.bijective_count, exp_bij)
            self.assertEqual(res.nilpotent_count, exp_nilp)
            self.assertEqual(res.nilpotent_count, q * q)
            self.assertEqual(res.non_tame_bijective_count, exp_ntb)
            self.assertEqual(res.non_tame_bijective_count, (q * q * (q - 1) * (q - 1)) // 2)
            self.assertEqual(res.non_bijective_count, exp_tot - exp_bij)
            self.assertEqual(res.linear_obstruction_count, res.non_bijective_count)
            self.assertEqual(res.quadratic_obstruction_count, exp_ntb)
            self.assertTrue(res.bijective_iff_det_nonzero_all_verified)
            self.assertTrue(res.nilpotent_conjugations_all_verified)
            self.assertTrue(res.non_nilpotent_obstructions_all_verified)

    def test_all_four_matrix_regimes_and_scalar_edge_case(self) -> None:
        f3 = qpe.make_prime_field(3)
        # 1. Zero matrix: nilpotent, P = I_2, normal form 0.
        r0 = qpe.classify_shear_matrix(f3, ((0, 0), (0, 0)))
        self.assertTrue(r0.is_nilpotent)
        self.assertTrue(r0.is_bijective_on_f3)
        self.assertTrue(r0.is_tame_equivalent_to_id)
        self.assertEqual(r0.conjugated_normal_form, ((0, 0), (0, 0)))

        # 2. Nonzero nilpotent matrix [[1, 1], [2, 2]] (M^2 = 0 mod 3).
        r_nilp = qpe.classify_shear_matrix(f3, ((1, 1), (2, 2)))
        self.assertTrue(r_nilp.is_nilpotent)
        self.assertTrue(r_nilp.is_tame_equivalent_to_id)
        self.assertEqual(r_nilp.conjugated_normal_form, ((0, 1), (0, 0)))
        self.assertEqual(
            qpe.mat2_mul(
                f3,
                r_nilp.conjugation_matrix_p_inv,
                qpe.mat2_mul(f3, r_nilp.matrix, r_nilp.conjugation_matrix_p),
            ),
            ((0, 1), (0, 0)),
        )

        # 3. Universal counterexample matrix [[0, 1], [2, 0]]: bijective, non-tame, deg-2 obs.
        r_cex = qpe.classify_shear_matrix(f3, ((0, 1), (2, 0)))
        self.assertFalse(r_cex.is_nilpotent)
        self.assertTrue(r_cex.is_bijective_on_f3)
        self.assertFalse(r_cex.is_tame_equivalent_to_id)
        self.assertEqual(r_cex.obstruction_modulus, (1, 0, 1))

        # 4. Scalar matrix -I_2 = [[2, 0], [0, 2]]: exercises I_2 + t*M == 0 fallback!
        r_scalar = qpe.classify_shear_matrix(f3, ((2, 0), (0, 2)))
        self.assertFalse(r_scalar.is_nilpotent)
        self.assertFalse(r_scalar.is_bijective_on_f3)
        self.assertEqual(len(r_scalar.obstruction_modulus), 2)
        self.assertEqual(r_scalar.obstruction_collision_a, ((1,), (1,), (0,)))
        self.assertEqual(r_scalar.obstruction_collision_b, ((1,), (0,), (0,)))

        # Even-characteristic non-tame quadratic permutation over F_2: [[0, 1], [1, 1]].
        f2 = qpe.make_prime_field(2)
        r_f2 = qpe.classify_shear_matrix(f2, ((0, 1), (1, 1)))
        self.assertTrue(r_f2.is_bijective_on_f3)
        self.assertFalse(r_f2.is_nilpotent)
        self.assertFalse(r_f2.is_tame_equivalent_to_id)
        self.assertEqual(r_f2.obstruction_modulus, (1, 1, 1))


class AdversarialValidationTest(unittest.TestCase):
    def setUp(self) -> None:
        self.f3 = qpe.make_prime_field(3)
        self.f5 = qpe.make_prime_field(5)
        self.f4 = qpe.make_quadratic_extension_field(2, 1, 1, "F_4")
        self.alg3 = qpe.make_quotient_algebra(self.f3, (1, 0, 1))
        self.fa_res = qpe.verify_finite_field_axioms(self.f3)
        self.cex_res = qpe.verify_non_square_counterexample(self.f3, 3)
        self.shear_nilp = qpe.classify_shear_matrix(self.f3, ((0, 0), (1, 0)))
        self.shear_ntb = qpe.classify_shear_matrix(self.f3, ((0, 1), (2, 0)))
        self.exh_f3 = qpe.verify_exhaustive_shear_classification(self.f3)

    def test_exact_type_enforcement_including_empty_str_sub(self) -> None:
        for bad_int in (
            True,
            False,
            BrokenOrderInt(3),
            SampleIntEnum.THREE,
            "3",
            None,
            [3],
        ):
            with self.assertRaises(ValueError):
                qpe.require_strict_int(bad_int, "x")

        for bad_bool in (0, 1, SampleIntEnum.ONE, "True", None):
            with self.assertRaises(ValueError):
                qpe.require_strict_bool(bad_bool, "b")

        # EmptyStrSub("") must raise ValueError (NOT RuntimeError from __len__/__eq__!).
        for bad_str in (
            EmptyStrSub(""),
            EvilStr("F_3"),
            "",
            b"F_3",
            123,
            None,
            ["F_3"],
        ):
            with self.assertRaises(ValueError):
                qpe.require_strict_str(bad_str, "s")

        # Even with allow_empty=True, EmptyStrSub("") must still be rejected by type check first.
        with self.assertRaises(ValueError):
            qpe.require_strict_str(EmptyStrSub(""), "s", allow_empty=True)

        for bad_tuple in (
            SpoofedTuple((1, 2)),
            [1, 2],
            {1, 2},
            {0: 1},
            UserDict({0: 1}),
            CustomMapping({0: 1}),
            "12",
            None,
        ):
            with self.assertRaises(ValueError):
                qpe.require_strict_tuple(bad_tuple, "t")

    def test_dataclass_subclasses_rejected_by_all_validators(self) -> None:
        f3_sub = FiniteFieldSubclass(
            self.f3.name,
            self.f3.order,
            self.f3.characteristic,
            self.f3.degree,
            self.f3.extension_modulus,
            self.f3.element_labels,
            self.f3.add_table,
            self.f3.mul_table,
            self.f3.neg_table,
            self.f3.inv_table,
        )
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(f3_sub)

        alg_sub = QuotientAlgebraSubclass(self.f3, (1, 0, 1), True)
        with self.assertRaises(ValueError):
            qpe.validate_quotient_algebra(alg_sub)

        fa_sub = FieldAxiomResultSubclass(*self.fa_res.canonical_spec())
        with self.assertRaises(ValueError):
            qpe.validate_field_axiom_result(fa_sub)

        cex_sub = CounterexampleResultSubclass(*self.cex_res.canonical_spec())
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(cex_sub)

        sm_sub = ShearMatrixResultSubclass(*self.shear_ntb.canonical_spec())
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(sm_sub)

        exh_sub = ExhaustiveShearResultSubclass(
            self.exh_f3.field_name,
            self.exh_f3.q,
            self.exh_f3.characteristic,
            self.exh_f3.degree,
            self.exh_f3.extension_modulus,
            self.exh_f3.total_matrices,
            self.exh_f3.bijective_count,
            self.exh_f3.non_bijective_count,
            self.exh_f3.nilpotent_count,
            self.exh_f3.zero_matrix_count,
            self.exh_f3.nonzero_nilpotent_count,
            self.exh_f3.non_tame_bijective_count,
            self.exh_f3.bijective_iff_det_nonzero_all_verified,
            self.exh_f3.nilpotent_conjugations_all_verified,
            self.exh_f3.non_nilpotent_obstructions_all_verified,
            self.exh_f3.linear_obstruction_count,
            self.exh_f3.quadratic_obstruction_count,
            self.exh_f3.sample_nonzero_nilpotent_witness,
            self.exh_f3.sample_non_tame_bijective_witness,
            self.exh_f3.sample_non_bijective_witness,
        )
        with self.assertRaises(ValueError):
            qpe.validate_exhaustive_shear_classification_result(exh_sub)

        rep = qpe.FullVerificationReport(
            field_axiom_results=(self.fa_res,),
            counterexample_results=(self.cex_res,),
            shear_classification_results=(self.exh_f3,),
            total_fields_verified=1,
            total_counterexamples_verified=1,
            total_matrices_classified=81,
            total_bijective_shears=27,
            total_nilpotent_shears=9,
            total_non_tame_bijective_shears=18,
        )
        rep_sub = FullReportSubclass(
            rep.field_axiom_results,
            rep.counterexample_results,
            rep.shear_classification_results,
            rep.total_fields_verified,
            rep.total_counterexamples_verified,
            rep.total_matrices_classified,
            rep.total_bijective_shears,
            rep.total_nilpotent_shears,
            rep.total_non_tame_bijective_shears,
        )
        with self.assertRaises(ValueError):
            qpe.validate_full_verification_report(rep_sub)

    def test_finite_field_and_quotient_tampering_rejected(self) -> None:
        # Corrupt multiplication table (breaks commutativity / distributivity).
        bad_mul = (
            (0, 0, 0),
            (0, 1, 2),
            (0, 1, 1),
        )
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(_forge(self.f3, "mul_table", bad_mul))

        # Corrupt addition table (breaks associativity / identity).
        bad_add = (
            (0, 1, 2),
            (1, 2, 1),
            (2, 0, 1),
        )
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(_forge(self.f3, "add_table", bad_add))

        # Corrupt inv_table[0] (0 must map to -1).
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(_forge(self.f3, "inv_table", (0, 1, 2)))

        # Corrupt neg_table.
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(_forge(self.f3, "neg_table", (0, 1, 2)))

        # Corrupt name with EmptyStrSub("").
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(_forge(self.f3, "name", EmptyStrSub("")))

        # Corrupt QuotientAlgebra irreducibility flag.
        with self.assertRaises(ValueError):
            qpe.validate_quotient_algebra(_forge(self.alg3, "is_modulus_irreducible", False))

        # Corrupt QuotientAlgebra with non-monic modulus.
        with self.assertRaises(ValueError):
            qpe.validate_quotient_algebra(_forge(self.alg3, "modulus", (1, 0, 2)))

        # Corrupt QuotientAlgebra with forged base_field.
        forged_f3 = _forge(self.f3, "inv_table", (0, 1, 2))
        with self.assertRaises(ValueError):
            qpe.validate_quotient_algebra(_forge(self.alg3, "base_field", forged_f3))

    def test_counterexample_and_shear_forgeries_rejected(self) -> None:
        # Forged prime-field square delta = 4 in F_5!
        cex5 = qpe.verify_non_square_counterexample(self.f5, 3)
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(
                _forge_many(cex5, {"delta": 4, "quotient_modulus": (1, 0, 1)})
            )

        # Forged EmptyStrSub("") in field_name and delta_label.
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(
                _forge(self.cex_res, "field_name", EmptyStrSub(""))
            )
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(
                _forge(self.cex_res, "delta_label", EmptyStrSub(""))
            )

        # Forged identical collision points.
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(
                _forge(self.cex_res, "collision_point_a", self.cex_res.collision_point_b)
            )

        # Forged exhaustive counts mismatch.
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(
                _forge(self.cex_res, "exhaustive_fn_image_size", 26)
            )

        # Forged SpoofedTuple inside nilpotent obstruction sentinel!
        spoofed_empty3 = (SpoofedTuple(), SpoofedTuple(), SpoofedTuple())
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(
                _forge(self.shear_nilp, "obstruction_collision_a", spoofed_empty3)
            )

        # Forged conjugation matrix P that fails P^-1 * M * P == J.
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(
                _forge_many(
                    self.shear_nilp,
                    {
                        "conjugation_matrix_p": ((1, 0), (0, 1)),
                        "conjugation_matrix_p_inv": ((1, 0), (0, 1)),
                    },
                )
            )

        # Forged obstruction modulus that is reducible (t^2 + 2 = (t-1)(t+1) over F_3).
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(
                _forge(self.shear_ntb, "obstruction_modulus", (2, 0, 1))
            )

        # Forged obstruction modulus that is irreducible (t^2 + t + 2) but doesn't divide 1 + t^2.
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(
                _forge(self.shear_ntb, "obstruction_modulus", (2, 1, 1))
            )

        # Forged collision point that does not map to (t, 0, 0).
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(
                _forge(
                    self.shear_ntb,
                    "obstruction_collision_a",
                    ((0, 1), (1, 0), (1, 0)),
                )
            )

        # Forged ExhaustiveShearClassificationResult with wrong nilpotent count.
        with self.assertRaises(ValueError):
            qpe.validate_exhaustive_shear_classification_result(
                _forge_many(
                    self.exh_f3,
                    {"nilpotent_count": 8, "nonzero_nilpotent_count": 7},
                )
            )

        # Forged ExhaustiveShearClassificationResult with zero matrix as nonzero nilpotent witness.
        r0 = qpe.classify_shear_matrix(self.f3, ((0, 0), (0, 0)))
        with self.assertRaises(ValueError):
            qpe.validate_exhaustive_shear_classification_result(
                _forge(self.exh_f3, "sample_nonzero_nilpotent_witness", r0)
            )

    def test_single_pass_detachment_and_evil_eq_probe(self) -> None:
        fresh_f3 = qpe.validate_finite_field(self.f3)
        self.assertIsNot(fresh_f3, self.f3)
        self.assertEqual(fresh_f3, self.f3)

        fresh_alg = qpe.validate_quotient_algebra(self.alg3)
        self.assertIsNot(fresh_alg, self.alg3)
        self.assertIsNot(fresh_alg.base_field, self.alg3.base_field)

        fresh_exh = qpe.validate_exhaustive_shear_classification_result(self.exh_f3)
        self.assertIsNot(fresh_exh, self.exh_f3)
        self.assertIsNot(
            fresh_exh.sample_nonzero_nilpotent_witness,
            self.exh_f3.sample_nonzero_nilpotent_witness,
        )
        self.assertIsNot(
            fresh_exh.sample_non_tame_bijective_witness,
            self.exh_f3.sample_non_tame_bijective_witness,
        )

        # Verify EvilEqProbe never sees a mutable dict on any dataclass comparison.
        probe = EvilEqProbe()
        for obj in (
            self.f3,
            self.alg3,
            self.fa_res,
            self.cex_res,
            self.shear_nilp,
            self.shear_ntb,
            self.exh_f3,
        ):
            self.assertFalse(obj == probe)
            self.assertFalse(probe == obj)
        for seen in probe.seen:
            self.assertFalse(isinstance(seen, dict))

    def test_bypassed_degree_none_rejected_everywhere_including_main(self) -> None:
        # Bypassed FiniteField with degree=None must be rejected, never backfilled.
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(_forge(self.f3, "degree", None))
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(_forge(self.f4, "degree", None))

        # Bypassed FieldAxiomVerificationResult, NonSquareCounterexampleResult,
        # ShearMatrixClassificationResult, ExhaustiveShearClassificationResult with degree=None.
        forged_fa = _forge(self.fa_res, "degree", None)
        forged_cex = _forge(self.cex_res, "degree", None)
        forged_shear = _forge(self.shear_ntb, "degree", None)
        forged_exh = _forge(self.exh_f3, "degree", None)

        with self.assertRaises(ValueError):
            qpe.validate_field_axiom_result(forged_fa)
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(forged_cex)
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(forged_shear)
        with self.assertRaises(ValueError):
            qpe.validate_exhaustive_shear_classification_result(forged_exh)

        # Also rejected inside FullVerificationReport, _validate_default_cli_report, and main().
        real_report = qpe.run_full_verification()
        forged_report_fa = _forge(
            real_report,
            "field_axiom_results",
            (_forge(real_report.field_axiom_results[0], "degree", None),)
            + real_report.field_axiom_results[1:],
        )
        forged_report_exh = _forge(
            real_report,
            "shear_classification_results",
            (_forge(real_report.shear_classification_results[0], "degree", None),)
            + real_report.shear_classification_results[1:],
        )
        forged_report_cex = _forge(
            real_report,
            "counterexample_results",
            (_forge(real_report.counterexample_results[0], "degree", None),)
            + real_report.counterexample_results[1:],
        )
        for forged_rep in (forged_report_fa, forged_report_exh, forged_report_cex):
            with self.assertRaises(ValueError):
                qpe.validate_full_verification_report(forged_rep)
            with self.assertRaises(ValueError):
                qpe._validate_default_cli_report(forged_rep)
            with mock.patch.object(qpe, "run_full_verification", return_value=forged_rep):
                with self.assertRaises(ValueError):
                    qpe.main()

    def test_extension_field_forgeries_f9_square_delta_and_f4_identity_nilpotent(self) -> None:
        # 1. Forged delta=2 (which IS a square in F_9 = F_3[u]/(u^2+1), since u^2 = 2)
        # must be rejected by validate_non_square_counterexample_result and validate_full_verification_report.
        f9 = qpe.make_quadratic_extension_field(3, 0, 1, "F_9")
        cex_f9 = qpe.verify_non_square_counterexample(f9, 3)
        forged_cex_f9 = _forge_many(
            cex_f9,
            {
                "delta": 2,
                "delta_label": "2",
                "quotient_modulus": (1, 0, 1),
            },
        )
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(forged_cex_f9)

        fa_f9 = qpe.verify_finite_field_axioms(f9, (1, 0, 1))
        forged_rep_f9 = _forge(
            qpe.FullVerificationReport(
                field_axiom_results=(fa_f9,),
                counterexample_results=(cex_f9,),
                shear_classification_results=(self.exh_f3,),
                total_fields_verified=1,
                total_counterexamples_verified=1,
                total_matrices_classified=81,
                total_bijective_shears=27,
                total_nilpotent_shears=9,
                total_non_tame_bijective_shears=18,
            ),
            "counterexample_results",
            (forged_cex_f9,),
        )
        with self.assertRaises(ValueError):
            qpe.validate_full_verification_report(forged_rep_f9)

        # 2. Forged I_2 substituted as nilpotent sample in F_4 must be rejected by
        # validate_shear_matrix_classification_result, validate_exhaustive_shear_classification_result,
        # and validate_full_verification_report!
        exh_f4 = qpe.verify_exhaustive_shear_classification(self.f4)
        real_f4_nilp = exh_f4.sample_nonzero_nilpotent_witness
        forged_f4_i2_as_nilp = _forge(real_f4_nilp, "matrix", ((1, 0), (0, 1)))
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(forged_f4_i2_as_nilp)

        forged_exh_f4 = _forge(
            exh_f4,
            "sample_nonzero_nilpotent_witness",
            forged_f4_i2_as_nilp,
        )
        with self.assertRaises(ValueError):
            qpe.validate_exhaustive_shear_classification_result(forged_exh_f4)

        fa_f4 = qpe.verify_finite_field_axioms(self.f4, (1, 1, 1))
        forged_rep_f4 = _forge(
            qpe.FullVerificationReport(
                field_axiom_results=(fa_f4,),
                counterexample_results=(self.cex_res,),
                shear_classification_results=(exh_f4,),
                total_fields_verified=1,
                total_counterexamples_verified=1,
                total_matrices_classified=256,
                total_bijective_shears=88,
                total_nilpotent_shears=16,
                total_non_tame_bijective_shears=72,
            ),
            "shear_classification_results",
            (forged_exh_f4,),
        )
        with self.assertRaises(ValueError):
            qpe.validate_full_verification_report(forged_rep_f4)

        # 3. Also verify forged F_4 obstruction collision is caught.
        f4_ntb = exh_f4.sample_non_tame_bijective_witness
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(
                _forge(f4_ntb, "obstruction_collision_a", ((0, 1), (1, 0), (1, 0)))
            )

    def test_permuted_prime_field_tables_rejected(self) -> None:
        # Permute elements 2 <-> 4 in F_5: preserves ALL abstract field axioms,
        # yet violates canonical prime-field arithmetic and must be rejected.
        perm = (0, 1, 4, 3, 2)
        inv_perm = (0, 1, 4, 3, 2)
        perm_add = tuple(
            tuple(perm[(inv_perm[a] + inv_perm[b]) % 5] for b in range(5))
            for a in range(5)
        )
        perm_mul = tuple(
            tuple(perm[(inv_perm[a] * inv_perm[b]) % 5] for b in range(5))
            for a in range(5)
        )
        perm_neg = tuple(perm[(-inv_perm[a]) % 5] for a in range(5))
        perm_inv = (-1,) + tuple(perm[pow(inv_perm[a], -1, 5)] for a in range(1, 5))

        # Confirm the permuted tables do satisfy abstract field axioms.
        qpe._verify_field_axioms_on_tables(5, 5, perm_add, perm_mul, perm_neg, perm_inv)

        # Yet canonical FiniteField construction and validation MUST reject them.
        with self.assertRaises(ValueError):
            qpe.FiniteField(
                name="F_5_perm",
                order=5,
                characteristic=5,
                degree=1,
                extension_modulus=(),
                element_labels=("0", "1", "2", "3", "4"),
                add_table=perm_add,
                mul_table=perm_mul,
                neg_table=perm_neg,
                inv_table=perm_inv,
            )
        forged_f5 = _forge_many(
            self.f5,
            {
                "add_table": perm_add,
                "mul_table": perm_mul,
                "neg_table": perm_neg,
                "inv_table": perm_inv,
            },
        )
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(forged_f5)

    def test_forged_image_size_mismatched_quotient_modulus_and_skipped_exhaustive_rejected(
        self,
    ) -> None:
        # 1. Forged image_size=1 (actual is 19) for M = -I_2 in F_3 must be rejected.
        neg_i_f3 = qpe.classify_shear_matrix(self.f3, ((2, 0), (0, 2)))
        self.assertEqual(neg_i_f3.exhaustive_f3_image_size, 19)
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(
                _forge(neg_i_f3, "exhaustive_f3_image_size", 1)
            )

        # 2. Mismatched quotient modulus t + 1 = (1, 1) with old collision generator (2,) in F_5:
        # M = diag(1, 2) has det(I_2 + tM) = (1 + t)(1 + 2t), roots t = 4 and t = 2.
        # Classifier picks root t = 2 (modulus t + 3 = (3, 1), generator (2,)).
        # Forging obstruction_modulus to (1, 1) (where generator is (4,)) while keeping
        # collision points at x_1 = (2,) must be rejected!
        diag_f5 = qpe.classify_shear_matrix(self.f5, ((1, 0), (0, 2)))
        self.assertEqual(diag_f5.obstruction_modulus, (3, 1))
        self.assertEqual(diag_f5.obstruction_collision_a[0], (2,))
        with self.assertRaises(ValueError):
            qpe.validate_shear_matrix_classification_result(
                _forge(diag_f5, "obstruction_modulus", (1, 1))
            )

        # 3. Forged exhaustive_fn_checked=False on F_3^3 (27 <= 2401) must be rejected.
        forged_skipped_cex = _forge_many(
            self.cex_res,
            {
                "exhaustive_fn_checked": False,
                "exhaustive_fn_points_checked": 0,
                "exhaustive_fn_image_size": 0,
            },
        )
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(forged_skipped_cex)
        with self.assertRaises(ValueError):
            qpe.verify_non_square_counterexample(self.f3, 3, exhaustive_limit=0)

    def test_setstate_blocked_on_all_seven_dataclasses(self) -> None:
        rep = qpe.FullVerificationReport(
            field_axiom_results=(self.fa_res,),
            counterexample_results=(self.cex_res,),
            shear_classification_results=(self.exh_f3,),
            total_fields_verified=1,
            total_counterexamples_verified=1,
            total_matrices_classified=81,
            total_bijective_shears=27,
            total_nilpotent_shears=9,
            total_non_tame_bijective_shears=18,
        )
        instances = (
            self.f3,
            self.alg3,
            self.fa_res,
            self.cex_res,
            self.shear_nilp,
            self.exh_f3,
            rep,
        )
        self.assertEqual(len(instances), 7)
        for obj in instances:
            before = obj
            with self.assertRaises(TypeError):
                obj.__setstate__(())
            self.assertEqual(obj, before)

    def test_hostile_metaclass_name_property_never_executed(self) -> None:
        HostileNameMeta.triggered = False
        hostile = HostileNameObject()
        checks = (
            lambda: qpe.require_strict_int(hostile, "x"),
            lambda: qpe.require_strict_bool(hostile, "b"),
            lambda: qpe.require_strict_str(hostile, "s"),
            lambda: qpe.require_strict_tuple(hostile, "t"),
            lambda: qpe.validate_finite_field(hostile),
            lambda: qpe.validate_quotient_algebra(hostile),
            lambda: qpe.validate_field_axiom_result(hostile),
            lambda: qpe.validate_non_square_counterexample_result(hostile),
            lambda: qpe.validate_shear_matrix_classification_result(hostile),
            lambda: qpe.validate_exhaustive_shear_classification_result(hostile),
            lambda: qpe.validate_full_verification_report(hostile),
        )
        for check in checks:
            with self.assertRaises(ValueError) as ctx:
                check()
            self.assertIn("HostileNameObject", str(ctx.exception))
        self.assertFalse(HostileNameMeta.triggered)

    def test_reinit_blocked_on_all_seven_dataclasses(self) -> None:
        rep = qpe.FullVerificationReport(
            field_axiom_results=(self.fa_res,),
            counterexample_results=(self.cex_res,),
            shear_classification_results=(self.exh_f3,),
            total_fields_verified=1,
            total_counterexamples_verified=1,
            total_matrices_classified=81,
            total_bijective_shears=27,
            total_nilpotent_shears=9,
            total_non_tame_bijective_shears=18,
        )
        # Re-initializing FiniteField with an invalid all-zero multiplication table
        # must raise TypeError BEFORE mutating any slot, leaving f3.mul(1, 1) == 1 intact.
        zero_mul = ((0, 0, 0), (0, 0, 0), (0, 0, 0))
        f3_before = qpe.validate_finite_field(self.f3)
        with self.assertRaises(TypeError):
            self.f3.__init__(  # type: ignore[misc]
                self.f3.name,
                self.f3.order,
                self.f3.characteristic,
                self.f3.degree,
                self.f3.extension_modulus,
                self.f3.element_labels,
                self.f3.add_table,
                zero_mul,
                self.f3.neg_table,
                self.f3.inv_table,
            )
        self.assertEqual(self.f3.mul(1, 1), 1)
        self.assertEqual(self.f3, f3_before)

        # Re-initializing all other 6 dataclasses with bad arguments must also raise TypeError
        # and leave every existing instance completely untouched.
        reinit_cases = (
            (
                self.alg3,
                qpe.validate_quotient_algebra(self.alg3),
                lambda: self.alg3.__init__(self.f3, (0, 0, 0), False),  # type: ignore[misc]
            ),
            (
                self.fa_res,
                qpe.validate_field_axiom_result(self.fa_res),
                lambda: self.fa_res.__init__(  # type: ignore[misc]
                    "BAD", 0, 0, 0, "prime_field", (), 0, 0, False
                ),
            ),
            (
                self.cex_res,
                qpe.validate_non_square_counterexample_result(self.cex_res),
                lambda: self.cex_res.__init__(  # type: ignore[misc]
                    *(("BAD",) + (0,) * 24)
                ),
            ),
            (
                self.shear_nilp,
                qpe.validate_shear_matrix_classification_result(self.shear_nilp),
                lambda: self.shear_nilp.__init__(  # type: ignore[misc]
                    *(("BAD",) + (0,) * 22)
                ),
            ),
            (
                self.exh_f3,
                qpe.validate_exhaustive_shear_classification_result(self.exh_f3),
                lambda: self.exh_f3.__init__(  # type: ignore[misc]
                    *(("BAD",) + (0,) * 19)
                ),
            ),
            (
                rep,
                qpe.validate_full_verification_report(rep),
                lambda: rep.__init__((), (), (), 0, 0, 0, 0, 0, 0),  # type: ignore[misc]
            ),
        )
        self.assertEqual(len(reinit_cases) + 1, 7)
        for obj, snapshot, reinit_call in reinit_cases:
            with self.assertRaises(TypeError):
                reinit_call()
            self.assertEqual(obj, snapshot)

    def test_huge_forged_dimension_rejected_without_memory_error(self) -> None:
        huge_dim = 1 << 40
        forged_huge = _forge(self.cex_res, "dimension", huge_dim)
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(forged_huge)

        forged_huge_skipped = _forge_many(
            self.cex_res,
            {
                "dimension": huge_dim,
                "exhaustive_fn_checked": False,
                "exhaustive_fn_points_checked": 0,
                "exhaustive_fn_image_size": 0,
            },
        )
        with self.assertRaises(ValueError):
            qpe.validate_non_square_counterexample_result(forged_huge_skipped)

        self.assertFalse(qpe._power_le_limit(3, huge_dim, qpe.EXHAUSTIVE_POINT_LIMIT))
        self.assertTrue(qpe._power_le_limit(7, 4, qpe.EXHAUSTIVE_POINT_LIMIT))
        self.assertFalse(qpe._power_le_limit(7, 5, qpe.EXHAUSTIVE_POINT_LIMIT))
        self.assertTrue(qpe._power_le_limit(3, 7, qpe.EXHAUSTIVE_POINT_LIMIT))
        self.assertFalse(qpe._power_le_limit(3, 8, qpe.EXHAUSTIVE_POINT_LIMIT))

    def test_swapped_element_labels_rejected_by_validate_finite_field(self) -> None:
        # F_3: swap "0" <-> "2" (non-square).
        swapped_f3_labels = ("2", "1", "0")
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(_forge(self.f3, "element_labels", swapped_f3_labels))
        with self.assertRaises(ValueError):
            qpe.FiniteField(
                name=self.f3.name,
                order=self.f3.order,
                characteristic=self.f3.characteristic,
                degree=self.f3.degree,
                extension_modulus=self.f3.extension_modulus,
                element_labels=swapped_f3_labels,
                add_table=self.f3.add_table,
                mul_table=self.f3.mul_table,
                neg_table=self.f3.neg_table,
                inv_table=self.f3.inv_table,
            )

        # F_9: swap "0" (index 0) <-> "1+u" (index 4, a non-square).
        f9 = qpe.make_quadratic_extension_field(3, 0, 1, "F_9")
        f9_labels = list(f9.element_labels)
        f9_labels[0], f9_labels[4] = f9_labels[4], f9_labels[0]
        swapped_f9_labels = tuple(f9_labels)
        with self.assertRaises(ValueError):
            qpe.validate_finite_field(_forge(f9, "element_labels", swapped_f9_labels))
        with self.assertRaises(ValueError):
            qpe.FiniteField(
                name=f9.name,
                order=f9.order,
                characteristic=f9.characteristic,
                degree=f9.degree,
                extension_modulus=f9.extension_modulus,
                element_labels=swapped_f9_labels,
                add_table=f9.add_table,
                mul_table=f9.mul_table,
                neg_table=f9.neg_table,
                inv_table=f9.inv_table,
            )

    def test_global_field_name_consistency_across_all_three_suites(self) -> None:
        f2 = qpe.make_prime_field(2, "F_2")
        f3_k = qpe.make_prime_field(3, "K")
        f5_k = qpe.make_prime_field(5, "K")
        fa_f2 = qpe.verify_finite_field_axioms(f2)
        cex_f3_k = qpe.verify_non_square_counterexample(f3_k, 3)
        cex_f5_k = qpe.verify_non_square_counterexample(f5_k, 4)
        exh_f2 = qpe.verify_exhaustive_shear_classification(f2)
        exh_f5_k = qpe.verify_exhaustive_shear_classification(f5_k)

        # 1. Empty field_axiom_results is rejected up front by the nonempty-suites invariant.
        forged_empty_fields = object.__new__(qpe.FullVerificationReport)
        object.__setattr__(forged_empty_fields, "field_axiom_results", ())
        object.__setattr__(forged_empty_fields, "counterexample_results", (cex_f3_k,))
        object.__setattr__(forged_empty_fields, "shear_classification_results", (exh_f5_k,))
        object.__setattr__(forged_empty_fields, "total_fields_verified", 0)
        object.__setattr__(forged_empty_fields, "total_counterexamples_verified", 1)
        object.__setattr__(forged_empty_fields, "total_matrices_classified", 625)
        object.__setattr__(forged_empty_fields, "total_bijective_shears", 225)
        object.__setattr__(forged_empty_fields, "total_nilpotent_shears", 25)
        object.__setattr__(forged_empty_fields, "total_non_tame_bijective_shears", 200)
        with self.assertRaises(ValueError) as ctx0:
            qpe.validate_full_verification_report(forged_empty_fields)
        self.assertIn("nonempty", str(ctx0.exception))

        # 2. field_axiom_results does NOT contain "K", while counterexample_results has K=F_3
        #    and shear_classification_results has K=F_5 -> must reject name conflict.
        with self.assertRaises(ValueError) as ctx1:
            qpe.FullVerificationReport(
                field_axiom_results=(fa_f2,),
                counterexample_results=(cex_f3_k,),
                shear_classification_results=(exh_f5_k,),
                total_fields_verified=1,
                total_counterexamples_verified=1,
                total_matrices_classified=625,
                total_bijective_shears=225,
                total_nilpotent_shears=25,
                total_non_tame_bijective_shears=200,
            )
        self.assertIn("'K'", str(ctx1.exception))
        self.assertIn("disagrees", str(ctx1.exception))

        forged_cross_suite = _forge_many(
            forged_empty_fields,
            {"field_axiom_results": (fa_f2,), "total_fields_verified": 1},
        )
        with self.assertRaises(ValueError) as ctx2:
            qpe.validate_full_verification_report(forged_cross_suite)
        self.assertIn("'K'", str(ctx2.exception))
        self.assertIn("disagrees", str(ctx2.exception))

        # 3. field_axiom_results does NOT contain "K", while two counterexample_results
        #    both claim name "K" with F_3 (dim=3) vs F_5 (dim=4) -> must reject name conflict.
        with self.assertRaises(ValueError) as ctx3:
            qpe.FullVerificationReport(
                field_axiom_results=(fa_f2,),
                counterexample_results=(cex_f3_k, cex_f5_k),
                shear_classification_results=(exh_f2,),
                total_fields_verified=1,
                total_counterexamples_verified=2,
                total_matrices_classified=16,
                total_bijective_shears=6,
                total_nilpotent_shears=4,
                total_non_tame_bijective_shears=2,
            )
        self.assertIn("'K'", str(ctx3.exception))
        self.assertIn("disagrees", str(ctx3.exception))


class DefaultCliReportAndExecutionTest(unittest.TestCase):
    def test_validate_default_cli_report_accepts_real_and_rejects_substitutions(self) -> None:
        real_report = qpe.run_full_verification()
        validated = qpe._validate_default_cli_report(real_report)
        self.assertIsNot(validated, real_report)
        self.assertEqual(validated.total_fields_verified, 8)
        self.assertEqual(validated.total_counterexamples_verified, 13)
        self.assertEqual(validated.total_matrices_classified, 978)
        self.assertEqual(validated.total_bijective_shears, 346)
        self.assertEqual(validated.total_nilpotent_shears, 54)
        self.assertEqual(validated.total_non_tame_bijective_shears, 292)

        # 1. Reordered field_axiom_results must fail.
        reordered_fields = (real_report.field_axiom_results[1], real_report.field_axiom_results[0]) + (
            real_report.field_axiom_results[2:]
        )
        with self.assertRaises(qpe.VerificationFailure):
            qpe._validate_default_cli_report(
                _forge(real_report, "field_axiom_results", reordered_fields)
            )

        # 2. Substituted counterexample with different valid non-square delta=3 in F_5 must fail.
        f5 = qpe.make_prime_field(5)
        alt_cex_f5_3 = qpe.verify_non_square_counterexample(f5, 3, delta=3)
        swapped_cex = (
            real_report.counterexample_results[:3]
            + (alt_cex_f5_3,)
            + real_report.counterexample_results[4:]
        )
        with self.assertRaises(qpe.VerificationFailure):
            qpe._validate_default_cli_report(
                _forge(real_report, "counterexample_results", swapped_cex)
            )

        # 3. Substituted sample witness inside F_3 shear classification must fail.
        f3 = qpe.make_prime_field(3)
        alt_ntb_f3 = qpe.classify_shear_matrix(f3, ((0, 1), (2, 0)))
        alt_exh_f3 = _forge(
            real_report.shear_classification_results[1],
            "sample_non_tame_bijective_witness",
            alt_ntb_f3,
        )
        swapped_shear = (
            real_report.shear_classification_results[0],
            alt_exh_f3,
            real_report.shear_classification_results[2],
            real_report.shear_classification_results[3],
        )
        with self.assertRaises(qpe.VerificationFailure):
            qpe._validate_default_cli_report(
                _forge(real_report, "shear_classification_results", swapped_shear)
            )

        # 4. Truncated valid report must fail.
        truncated = qpe.FullVerificationReport(
            field_axiom_results=real_report.field_axiom_results[:1],
            counterexample_results=real_report.counterexample_results[:1],
            shear_classification_results=real_report.shear_classification_results[:1],
            total_fields_verified=1,
            total_counterexamples_verified=1,
            total_matrices_classified=16,
            total_bijective_shears=6,
            total_nilpotent_shears=4,
            total_non_tame_bijective_shears=2,
        )
        with self.assertRaises(qpe.VerificationFailure):
            qpe._validate_default_cli_report(truncated)

    def test_cli_main_succeeds_and_rejects_tampered_run_full_verification(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = qpe.main()
        self.assertEqual(rc, 0)
        out = buf.getvalue()
        self.assertIn("Finite Field Axiom Verification (8 fields)", out)
        self.assertIn("Universal Non-Square Quadratic Shear Counterexamples (13 cases)", out)
        self.assertIn("978 matrices total: 346 bijective, 54 nilpotent/tame, 292 non-tame", out)
        self.assertIn("ALL QUADRATIC PERMUTATION EQUIVALENCE CHECKS PASSED.", out)

        f3 = qpe.make_prime_field(3)
        small_report = qpe.FullVerificationReport(
            field_axiom_results=(qpe.verify_finite_field_axioms(f3),),
            counterexample_results=(qpe.verify_non_square_counterexample(f3, 3),),
            shear_classification_results=(qpe.verify_exhaustive_shear_classification(f3),),
            total_fields_verified=1,
            total_counterexamples_verified=1,
            total_matrices_classified=81,
            total_bijective_shears=27,
            total_nilpotent_shears=9,
            total_non_tame_bijective_shears=18,
        )
        with mock.patch.object(qpe, "run_full_verification", return_value=small_report):
            with self.assertRaises(qpe.VerificationFailure):
                qpe.main()

    def test_monkeypatched_prebuilt_default_report_still_runs_full_verification(self) -> None:
        def _raw_dataclass(cls: type, values: tuple[object, ...]) -> object:
            inst = object.__new__(cls)
            for fname, fval in zip(cls.__dataclass_fields__, values, strict=True):  # type: ignore[attr-defined]
                object.__setattr__(inst, fname, fval)
            return inst

        # Build an entire default report directly from DEFAULT_*_EXPECTED_SPECS via object.__new__
        # without executing any verification routines during construction.
        raw_fields = tuple(
            _raw_dataclass(qpe.FieldAxiomVerificationResult, spec)
            for spec in qpe.DEFAULT_FIELD_AXIOM_EXPECTED_SPECS
        )
        raw_cex = tuple(
            _raw_dataclass(qpe.NonSquareCounterexampleResult, spec)
            for spec in qpe.DEFAULT_COUNTEREXAMPLE_EXPECTED_SPECS
        )
        raw_shear = tuple(
            _raw_dataclass(
                qpe.ExhaustiveShearClassificationResult,
                spec[:17]
                + (
                    _raw_dataclass(qpe.ShearMatrixClassificationResult, spec[17]),
                    _raw_dataclass(qpe.ShearMatrixClassificationResult, spec[18]),
                    _raw_dataclass(qpe.ShearMatrixClassificationResult, spec[19]),
                ),
            )
            for spec in qpe.DEFAULT_SHEAR_CLASSIFICATION_EXPECTED_SPECS
        )
        prebuilt_report = _raw_dataclass(
            qpe.FullVerificationReport,
            (raw_fields, raw_cex, raw_shear, 8, 13, 978, 346, 54, 292),
        )

        buf = io.StringIO()
        with (
            mock.patch.object(qpe, "run_full_verification", return_value=prebuilt_report),
            mock.patch.object(
                qpe, "verify_finite_field_axioms", wraps=qpe.verify_finite_field_axioms
            ) as spy_field_axioms,
            mock.patch.object(
                qpe,
                "_verify_field_axioms_on_tables",
                wraps=qpe._verify_field_axioms_on_tables,
            ) as spy_axiom_tables,
            mock.patch.object(
                qpe,
                "verify_exhaustive_shear_classification",
                wraps=qpe.verify_exhaustive_shear_classification,
            ) as spy_exh_shear,
            mock.patch.object(
                qpe,
                "_classify_single_matrix_fast",
                wraps=qpe._classify_single_matrix_fast,
            ) as spy_classify_matrix,
            redirect_stdout(buf),
        ):
            rc = qpe.main()

        self.assertEqual(rc, 0)
        self.assertEqual(spy_field_axioms.call_count, 8)
        # 8 calls from validate_field_axiom_result + 4 calls from verify_exhaustive_shear_classification.
        self.assertEqual(spy_axiom_tables.call_count, 12)
        self.assertEqual(spy_exh_shear.call_count, 4)
        self.assertEqual(spy_classify_matrix.call_count, 978)

        # Tampering with a prebuilt field axiom count or shear count must be caught immediately.
        bad_field_report = _forge(
            prebuilt_report,
            "field_axiom_results",
            (_forge(raw_fields[0], "square_count", 1),) + raw_fields[1:],
        )
        with mock.patch.object(qpe, "run_full_verification", return_value=bad_field_report):
            with self.assertRaises(ValueError):
                qpe.main()

        bad_shear_report = _forge(
            prebuilt_report,
            "shear_classification_results",
            (_forge(raw_shear[0], "non_tame_bijective_count", 3),) + raw_shear[1:],
        )
        with mock.patch.object(qpe, "run_full_verification", return_value=bad_shear_report):
            with self.assertRaises(ValueError):
                qpe.main()


if __name__ == "__main__":
    unittest.main()
