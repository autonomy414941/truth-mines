#!/usr/bin/env python3
"""Unit, mathematical, static-audit, and adversarial tests for verify_stochastic_voting_acyclicity.py."""

from __future__ import annotations

import ast
from collections import UserDict
from collections.abc import Iterator, Mapping
from contextlib import redirect_stdout
from dataclasses import is_dataclass
from enum import IntEnum
from fractions import Fraction
import io
import pathlib
import sys
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_stochastic_voting_acyclicity as sva


class BrokenOrderInt(int):
    """Int subclass with hostile ordering hooks to test exact int enforcement."""

    def __lt__(self, other: object) -> bool:
        raise RuntimeError("comparison must never be invoked on int subclasses")

    def __le__(self, other: object) -> bool:
        raise RuntimeError("comparison must never be invoked on int subclasses")

    def __gt__(self, other: object) -> bool:
        raise RuntimeError("comparison must never be invoked on int subclasses")

    def __ge__(self, other: object) -> bool:
        raise RuntimeError("comparison must never be invoked on int subclasses")


class SampleIntEnum(IntEnum):
    ZERO = 0
    ONE = 1
    TWO = 2
    THREE = 3


class EvilStr(str):
    """Nonempty str subclass to test exact built-in str enforcement."""


class EmptyStrSub(str):
    """Empty str subclass with hostile __len__/__bool__/__eq__/__ne__ hooks."""

    def __len__(self) -> int:
        raise RuntimeError("__len__ must never be invoked on str subclasses")

    def __bool__(self) -> bool:
        raise RuntimeError("__bool__ must never be invoked on str subclasses")

    def __eq__(self, other: object) -> bool:
        raise RuntimeError("__eq__ must never be invoked on str subclasses")

    def __ne__(self, other: object) -> bool:
        raise RuntimeError("__ne__ must never be invoked on str subclasses")


class SpoofedTuple(tuple):
    """Tuple subclass to test exact built-in tuple enforcement."""


class CustomMapping(Mapping):
    """Minimal collections.abc.Mapping subclass to test non-tuple rejection."""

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


class TransitionWitnessSubclass(sva.TransitionWitness):
    """Subclass of TransitionWitness to test exact class enforcement."""


class PopulationResultSubclass(sva.PopulationVerificationResult):
    """Subclass of PopulationVerificationResult to test exact class enforcement."""


class AnalyticBoundsResultSubclass(sva.AnalyticBoundsVerificationResult):
    """Subclass of AnalyticBoundsVerificationResult to test exact class enforcement."""


class NonMajorityCycleResultSubclass(sva.NonMajorityCycleResult):
    """Subclass of NonMajorityCycleResult to test exact class enforcement."""


class FullReportSubclass(sva.FullVerificationReport):
    """Subclass of FullVerificationReport to test exact class enforcement."""


class EvilEqProbe:
    """Probes values passed into __eq__ to ensure no mutable dict is ever exposed."""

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
    def test_zero_assert_zero_float_zero_sqrt_zero_mappingproxy_and_slotted_dataclasses(
        self,
    ) -> None:
        verifier_path = pathlib.Path(sva.__file__).resolve()
        test_path = pathlib.Path(__file__).resolve()
        forbidden_proxy_name = "MappingProxy" + "Type"

        for audited_path in (verifier_path, test_path):
            tree = ast.parse(audited_path.read_text(encoding="utf-8"))
            assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
            float_nodes = [
                n
                for n in ast.walk(tree)
                if isinstance(n, ast.Constant) and type(n.value) is float
            ]
            sqrt_nodes = [
                n
                for n in ast.walk(tree)
                if (isinstance(n, ast.Attribute) and n.attr == "sqrt")
                or (isinstance(n, ast.Name) and n.id == "sqrt")
                or (
                    isinstance(n, ast.ImportFrom)
                    and any(alias.name == "sqrt" for alias in n.names)
                )
            ]
            proxy_nodes = [
                n
                for n in ast.walk(tree)
                if (isinstance(n, ast.Name) and n.id == forbidden_proxy_name)
                or (
                    isinstance(n, ast.ImportFrom)
                    and any(alias.name == forbidden_proxy_name for alias in n.names)
                )
            ]
            self.assertEqual(
                assert_nodes,
                [],
                f"{audited_path.name} must contain zero assert statements",
            )
            self.assertEqual(
                float_nodes,
                [],
                f"{audited_path.name} must contain zero float literals",
            )
            self.assertEqual(
                sqrt_nodes,
                [],
                f"{audited_path.name} must not call or import sqrt",
            )
            self.assertEqual(
                proxy_nodes,
                [],
                f"{audited_path.name} must not import or reference {forbidden_proxy_name}",
            )

        dataclass_classes = [
            obj
            for obj in vars(sva).values()
            if isinstance(obj, type) and is_dataclass(obj)
        ]
        self.assertEqual(len(dataclass_classes), 5)
        for cls in dataclass_classes:
            self.assertTrue(
                hasattr(cls, "__slots__"), f"{cls.__name__} must use slots=True"
            )
            self.assertTrue(
                cls.__dataclass_params__.frozen,  # type: ignore[attr-defined]
                f"{cls.__name__} must use frozen=True",
            )
            for fname, fobj in cls.__dataclass_fields__.items():  # type: ignore[attr-defined]
                ann = str(fobj.type).lower()
                self.assertNotIn("dict", ann, f"{cls.__name__}.{fname} uses dict")
                self.assertNotIn(
                    "mappingproxy", ann, f"{cls.__name__}.{fname} uses MappingProxy"
                )

        # Verify _require_condition remains active even under python3 -O.
        with self.assertRaises(sva.VerificationFailure):
            sva._require_condition(False, "deliberate failure")

        # Verify no __dict__ on instances and no arbitrary attribute attachment.
        witness = sva.build_transition_witness(25, 18, (18, 7, 0), "G2->I")
        self.assertFalse(hasattr(witness, "__dict__"))
        with self.assertRaises(AttributeError):
            object.__setattr__(witness, "__post_init__", lambda: None)


class ExactMathEngineTest(unittest.TestCase):
    def test_binomial_pmf_central_tail_and_pascal_identity(self) -> None:
        self.assertEqual(sva.exact_binomial_pmf(0, 0), Fraction(1, 1))
        self.assertEqual(sva.exact_binomial_pmf(0, 1), Fraction(0, 1))
        self.assertEqual(sva.exact_binomial_pmf(4, 2), Fraction(3, 8))
        self.assertEqual(sva.exact_binomial_pmf(4, -1), Fraction(0, 1))
        self.assertEqual(sva.exact_binomial_pmf(4, 5), Fraction(0, 1))
        self.assertEqual(sva.exact_central_binomial(0), Fraction(1, 1))
        self.assertEqual(sva.exact_central_binomial(1), Fraction(1, 2))
        self.assertEqual(sva.exact_central_binomial(2), Fraction(1, 2))
        self.assertEqual(sva.exact_central_binomial(6), Fraction(5, 16))
        self.assertEqual(sva.exact_binomial_tail(-1, 3), Fraction(1, 1))
        self.assertEqual(sva.exact_binomial_tail(3, 3), Fraction(0, 1))
        self.assertEqual(sva.exact_binomial_tail(1, 3), Fraction(1, 2))

        # Exact Eq. e:vsN identity: 2 * (P(k - 1, l - 1) - P(k, l)) == p(l - 1, k)
        for l_val in range(1, 16):
            for k_val in range(-2, l_val + 2):
                lhs = Fraction(2, 1) * (
                    sva.exact_binomial_tail(k_val - 1, l_val - 1)
                    - sva.exact_binomial_tail(k_val, l_val)
                )
                rhs = sva.exact_binomial_pmf(l_val - 1, k_val)
                self.assertEqual(lhs, rhs)

    def test_fast_integer_digraph_matches_exact_fraction_ecgs_everywhere(self) -> None:
        # Check EVERY state and EVERY legal move on small/medium simple-majority
        # populations AND on the non-majority counterexample (n=25, t=18).
        test_cases = (
            (1, 0),
            (2, 1),
            (3, 1),
            (4, 2),
            (7, 3),
            (10, 5),
            (12, 6),
            (25, 18),
        )
        for n_val, t_val in test_cases:
            comb, tail = sva._build_binomial_tables(n_val + 2)
            states, adj, kind_counts = sva._build_transition_digraph_exact(
                n_val, t_val, comb, tail
            )
            self.assertEqual(len(states), (n_val + 1) * (n_val + 2) // 2)
            recounted = [0, 0, 0, 0, 0, 0]
            for g1, g2 in states:
                ind = n_val - g1 - g2
                from_triple = (g1, g2, ind)
                expected_edges: list[tuple[tuple[int, int], str]] = []
                for idx, kind in enumerate(sva.MOVE_KINDS):
                    legal = (
                        (kind in ("I->G1", "I->G2") and ind >= 1)
                        or (kind in ("G1->I", "G1->G2") and g1 >= 1)
                        or (kind in ("G2->I", "G2->G1") and g2 >= 1)
                    )
                    if not legal:
                        continue
                    w = sva.build_transition_witness(n_val, t_val, from_triple, kind)
                    if w.strictly_beneficial:
                        expected_edges.append(((w.to_state[0], w.to_state[1]), kind))
                        recounted[idx] += 1
                self.assertEqual(set(adj[(g1, g2)]), set(expected_edges))
            self.assertEqual(kind_counts, tuple(recounted))

    def test_paper_n25_simple_majority_and_small_populations(self) -> None:
        res25 = sva.verify_population(25)
        self.assertEqual(res25.population_n, 25)
        self.assertEqual(res25.threshold_t, 12)
        self.assertEqual(res25.state_count, 351)
        self.assertEqual(res25.edge_count, 778)
        self.assertEqual(
            res25.edge_counts_by_kind,
            (
                ("I->G1", 213),
                ("I->G2", 213),
                ("G1->I", 20),
                ("G2->I", 20),
                ("G1->G2", 156),
                ("G2->G1", 156),
            ),
        )
        self.assertEqual(res25.threshold_m, 10)
        self.assertTrue(res25.threshold_monotone_verified)
        self.assertEqual(res25.threshold_m_value_squared, (125, 128))
        self.assertTrue(res25.has_next_threshold_witness)
        self.assertEqual(res25.threshold_next_value_squared, (99, 64))
        self.assertTrue(res25.is_acyclic)
        self.assertTrue(res25.topological_order_verified)
        self.assertEqual(res25.topological_source_count, 6)
        self.assertEqual(res25.equilibrium_count, 3)
        self.assertEqual(res25.longest_path_length, 46)
        self.assertEqual(res25.lemma_a_pairs_checked, 169)
        self.assertEqual(res25.lemma_a_violations, 0)
        self.assertEqual(res25.lemma_b_pairs_checked, 156)
        self.assertEqual(res25.lemma_b_violations, 0)
        self.assertEqual(res25.zone2_enter_small_edges, 0)
        self.assertEqual(res25.lemma_c_pairs_checked, 165)
        self.assertEqual(res25.lemma_c_violations, 0)
        self.assertEqual(res25.zone1_exit_large_edges, 0)

        # Lemma A must include all small = 0 (empty-target) pairs: 0 <= small < large, small + large <= n.
        self.assertEqual(sva.verify_population(1).lemma_a_pairs_checked, 1)
        self.assertEqual(sva.verify_population(2).lemma_a_pairs_checked, 2)
        self.assertEqual(sva.verify_population(3).lemma_a_pairs_checked, 4)
        for large in range(1, 26):
            after_sq = sva.exact_group1_ecg_squared(25, 12, 1, large - 1)
            before_sq = sva.exact_group1_ecg_squared(25, 12, large, 0)
            self.assertFalse(
                sva.rational_pair_lt(before_sq, after_sq),
                f"small=0 transfer violated Lemma A at n=25, large={large}",
            )

        # Boundary populations where M(n) == n // 2 (no M(n)+1 witness) vs first drop at n=8.
        for n_small in (1, 2, 3, 4, 5, 6, 7):
            r = sva.verify_population(n_small)
            self.assertFalse(r.has_next_threshold_witness)
            self.assertEqual(r.threshold_next_value_squared, (0, 1))
        r8 = sva.verify_population(8)
        self.assertEqual(r8.threshold_m, 3)
        self.assertTrue(r8.has_next_threshold_witness)
        self.assertEqual(r8.threshold_next_value_squared, (1, 1))

    def test_analytic_bounds_and_finite_base_cases(self) -> None:
        ab = sva.verify_analytic_bounds()
        self.assertEqual(ab.canonical_spec(), sva.DEFAULT_ANALYTIC_BOUNDS_EXPECTED_SPEC)
        self.assertEqual(len(ab.base_case_triples), 22)
        self.assertEqual(ab.wallis_even_checked, 101)
        self.assertEqual(ab.wallis_all_checked, 201)
        self.assertEqual(ab.mills_pairs_checked, 2550)
        self.assertEqual(ab.ratio_pairs_checked, 2500)
        self.assertEqual(ab.regime1_algebraic_checked, 39030)
        self.assertEqual(ab.pascal_identity_checked, 980)
        self.assertTrue(ab.all_bounds_verified)

    def test_strong_mills_ratio_exact_tight_equality_at_l2_k2(self) -> None:
        # Exact stronger Mill's ratio: (sum_{j=k}^l p(l, j)) * 2 * b(l) <= p(l, k)
        # for 2k > l, matching BinomialBounds.lean:832 and Barriers.lean:1160.
        for l_val in range(0, 16):
            bl = sva.exact_central_binomial(l_val)
            for k_val in range(l_val // 2 + 1, l_val + 1):
                tail_sum = sum(
                    (sva.exact_binomial_pmf(l_val, j) for j in range(k_val, l_val + 1)),
                    Fraction(0, 1),
                )
                lhs = tail_sum * Fraction(2, 1) * bl
                rhs = sva.exact_binomial_pmf(l_val, k_val)
                self.assertLessEqual(lhs, rhs)

        # Exact tight equality at (l, k) = (2, 2): 1/4 == 1/4 (strictly tighter than 2*b(3) = 3/4 -> 3/16).
        tail_2_2 = sva.exact_binomial_pmf(2, 2)
        lhs_2_2 = tail_2_2 * Fraction(2, 1) * sva.exact_central_binomial(2)
        rhs_2_2 = sva.exact_binomial_pmf(2, 2)
        self.assertEqual(lhs_2_2, Fraction(1, 4))
        self.assertEqual(rhs_2_2, Fraction(1, 4))
        self.assertEqual(lhs_2_2, rhs_2_2)
        weaker_lhs_2_2 = tail_2_2 * Fraction(2, 1) * sva.exact_central_binomial(3)
        self.assertEqual(weaker_lhs_2_2, Fraction(3, 16))
        self.assertLess(weaker_lhs_2_2, rhs_2_2)

        # Also verify tight equalities at (l, k) = (1, 1) and (3, 2).
        self.assertEqual(
            sva.exact_binomial_pmf(1, 1) * Fraction(2, 1) * sva.exact_central_binomial(1),
            Fraction(1, 2),
        )
        tail_3_2 = sva.exact_binomial_pmf(3, 2) + sva.exact_binomial_pmf(3, 3)
        self.assertEqual(
            tail_3_2 * Fraction(2, 1) * sva.exact_central_binomial(3),
            Fraction(3, 8),
        )
        self.assertEqual(sva.exact_binomial_pmf(3, 2), Fraction(3, 8))

        # Behavioral regression check: perturbing (l=2, k=2) to comb[2]=(1,2,4), tail[2]=(7,6,5)
        # violates the stronger 2*b(2) inequality (2*5*2 = 20 > 4*4 = 16) while still satisfying
        # the weaker 2*b(3) inequality (2*5*3 = 30 <= 4*8 = 32); _compute_analytic_bounds_tuple must reject it.
        orig_builder = sva._build_binomial_tables

        def _perturbed_tables(max_m: int):
            comb_t, tail_t = orig_builder(max_m)
            comb_list = [list(row) for row in comb_t]
            tail_list = [list(row) for row in tail_t]
            if len(comb_list) > 2:
                comb_list[2] = [1, 2, 4]
                tail_list[2] = [7, 6, 5]
            return tuple(tuple(r) for r in comb_list), tuple(tuple(r) for r in tail_list)

        with mock.patch.object(sva, "_build_binomial_tables", side_effect=_perturbed_tables):
            with self.assertRaises(sva.VerificationFailure):
                sva._compute_analytic_bounds_tuple(
                    2, 2, 1, 1, sva.DEFAULT_BASE_CASE_L_VALUES, 5, 1
                )

    def test_non_majority_cycles_at_t18_and_reflected_t6(self) -> None:
        nm18 = sva.verify_non_majority_cycles(25, 18)
        self.assertEqual(
            nm18.canonical_spec(), sva.DEFAULT_NON_MAJORITY_CYCLE_EXPECTED_SPEC
        )
        self.assertEqual(nm18.reflected_threshold_t, 6)
        self.assertTrue(nm18.reflection_graph_identical)
        self.assertEqual(nm18.cyclic_thresholds, (4, 5, 6, 18, 19, 20))

        # Threshold-reflection symmetry: exact same cycles and squared ECGs at t=6.
        nm6 = sva.verify_non_majority_cycles(25, 6)
        self.assertEqual(nm6.threshold_t, 6)
        self.assertEqual(nm6.reflected_threshold_t, 18)
        self.assertTrue(nm6.reflection_graph_identical)
        self.assertEqual(nm6.edge_count, 880)
        self.assertEqual(nm6.cyclic_thresholds, (4, 5, 6, 18, 19, 20))
        for step18, step6 in zip(nm18.three_cycle, nm6.three_cycle, strict=True):
            self.assertEqual(step18.from_state, step6.from_state)
            self.assertEqual(step18.to_state, step6.to_state)
            self.assertEqual(step18.move_kind, step6.move_kind)
            self.assertEqual(step18.before_ecg_squared, step6.before_ecg_squared)
            self.assertEqual(step18.after_ecg_squared, step6.after_ecg_squared)


class AdversarialHardeningTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.witness = sva.build_transition_witness(25, 18, (18, 7, 0), "G2->I")
        cls.pop5 = sva.verify_population(5)
        cls.pop25 = sva.verify_population(25)
        cls.analytic_small = sva.verify_analytic_bounds(
            max_wallis_r=10,
            max_mills_l=10,
            max_ratio_l=10,
            max_ratio_k=5,
            regime1_algebraic_max_l=10,
            pascal_identity_max_l=8,
        )
        cls.non_maj = sva.verify_non_majority_cycles(25, 18)
        cls.mini_report = sva.FullVerificationReport(
            population_results=(cls.pop5, cls.pop25),
            analytic_bounds_result=cls.analytic_small,
            non_majority_cycle_result=cls.non_maj,
            total_populations_verified=2,
            total_states_verified=cls.pop5.state_count + cls.pop25.state_count,
            total_edges_verified=cls.pop5.edge_count + cls.pop25.edge_count,
            total_lemma_a_pairs_verified=(
                cls.pop5.lemma_a_pairs_checked + cls.pop25.lemma_a_pairs_checked
            ),
            total_lemma_b_pairs_verified=(
                cls.pop5.lemma_b_pairs_checked + cls.pop25.lemma_b_pairs_checked
            ),
            total_lemma_c_pairs_verified=(
                cls.pop5.lemma_c_pairs_checked + cls.pop25.lemma_c_pairs_checked
            ),
            paper_n25_state_count=351,
            paper_n25_edge_count=778,
            all_simple_majority_acyclic=True,
        )

    def test_hostile_metaclass_name_never_executed(self) -> None:
        HostileNameMeta.triggered = False
        hostile = HostileNameObject()
        callables = (
            lambda: sva.require_strict_int(hostile, "x"),
            lambda: sva.require_strict_bool(hostile, "x"),
            lambda: sva.require_strict_str(hostile, "x"),
            lambda: sva.require_strict_tuple(hostile, "x"),
            lambda: sva.fraction_to_rational_pair(hostile),  # type: ignore[arg-type]
            lambda: sva.require_canonical_rational_pair(hostile, "x"),
            lambda: sva.validate_transition_witness(hostile),
            lambda: sva.validate_population_verification_result(hostile),
            lambda: sva.validate_analytic_bounds_result(hostile),
            lambda: sva.validate_non_majority_cycle_result(hostile),
            lambda: sva.validate_full_verification_report(hostile),
        )
        for fn in callables:
            with self.assertRaises(ValueError):
                fn()
        self.assertFalse(HostileNameMeta.triggered)
        self.assertEqual(sva._safe_type_name(hostile), "HostileNameObject")

    def test_exact_type_and_bounded_value_rejections(self) -> None:
        for bad_int in (
            None,
            True,
            False,
            SampleIntEnum.ONE,
            BrokenOrderInt(5),
            "5",
            (5,),
            CustomMapping({1: 2}),
            UserDict({1: 2}),
        ):
            with self.assertRaises(ValueError):
                sva.require_strict_int(bad_int, "x")
            with self.assertRaises(ValueError):
                sva.verify_population(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                sva.exact_binomial_pmf(bad_int, 0)  # type: ignore[arg-type]

        for bad_bool in (None, 0, 1, "True", BrokenOrderInt(1)):
            with self.assertRaises(ValueError):
                sva.require_strict_bool(bad_bool, "b")

        for bad_str in (None, "", EvilStr("I->G1"), EmptyStrSub(""), 1, b"I->G1"):
            with self.assertRaises(ValueError):
                sva.require_strict_str(bad_str, "s")

        for bad_tup in (None, [1, 2], SpoofedTuple((1, 2)), CustomMapping({0: 1}), UserDict()):
            with self.assertRaises(ValueError):
                sva.require_strict_tuple(bad_tup, "t")

        # Huge forged bounds must fail immediately without MemoryError or hangs.
        with self.assertRaises(ValueError):
            sva.verify_population(10**18)
        with self.assertRaises(ValueError):
            sva.verify_population(0)
        with self.assertRaises(ValueError):
            sva.verify_population(-3)
        with self.assertRaises(ValueError):
            sva.exact_binomial_pmf(10**18, 0)
        with self.assertRaises(ValueError):
            sva.exact_binomial_tail(0, 10**18)
        with self.assertRaises(ValueError):
            sva.verify_analytic_bounds(max_wallis_r=10**18)
        with self.assertRaises(ValueError):
            sva.verify_analytic_bounds(max_mills_l=10**18)
        with self.assertRaises(ValueError):
            sva.verify_analytic_bounds(max_ratio_l=10**18)
        with self.assertRaises(ValueError):
            sva.verify_analytic_bounds(max_ratio_k=10**18)
        with self.assertRaises(ValueError):
            sva.verify_analytic_bounds(regime1_algebraic_max_l=10**18)
        with self.assertRaises(ValueError):
            sva.verify_analytic_bounds(pascal_identity_max_l=10**18)

        # Hostile elements inside base_case_l_values must raise ValueError before ==.
        with self.assertRaises(ValueError):
            sva.verify_analytic_bounds(
                base_case_l_values=(0, 1, 2, 3, EmptyStrSub(""))  # type: ignore[arg-type]
            )
        with self.assertRaises(ValueError):
            sva.verify_analytic_bounds(
                base_case_l_values=(False, True, 2, 3, 4)  # type: ignore[arg-type]
            )
        with self.assertRaises(ValueError):
            sva.verify_analytic_bounds(
                base_case_l_values=(0, 1, 2, 3, BrokenOrderInt(4))
            )

    def test_rational_pair_canonicality_enforced(self) -> None:
        for bad_pair in (
            None,
            (1,),
            (1, 2, 3),
            SpoofedTuple((1, 2)),
            (2, 4),
            (0, 2),
            (1, 0),
            (1, -2),
            (True, 1),
            (1, BrokenOrderInt(2)),
        ):
            with self.assertRaises(ValueError):
                sva.require_canonical_rational_pair(bad_pair, "q")
        with self.assertRaises(ValueError):
            sva.require_canonical_rational_pair((-1, 2), "q", allow_negative=False)
        self.assertEqual(
            sva.require_canonical_rational_pair((-1, 2), "q", allow_negative=True),
            (-1, 2),
        )

    def test_reinit_and_setstate_blocked_on_all_dataclasses(self) -> None:
        instances = (
            self.witness,
            self.pop5,
            self.analytic_small,
            self.non_maj,
            self.mini_report,
        )
        for obj in instances:
            with self.assertRaises(TypeError):
                obj.__init__()  # type: ignore[misc]
            with self.assertRaises(TypeError):
                obj.__setstate__({})  # type: ignore[attr-defined]

            # Partially initialized object.__new__ instance must also block __init__.
            cls = type(obj)
            partial = object.__new__(cls)
            slot_names = cls.__slots__  # type: ignore[attr-defined]
            second_slot = slot_names[1]
            object.__setattr__(partial, second_slot, object.__getattribute__(obj, second_slot))
            with self.assertRaises(TypeError):
                partial.__init__()  # type: ignore[misc]
            with self.assertRaises(TypeError):
                partial.__setstate__({})  # type: ignore[attr-defined]

    def test_subclasses_and_uninitialized_instances_rejected(self) -> None:
        pairs = (
            (sva.TransitionWitness, TransitionWitnessSubclass, sva.validate_transition_witness, self.witness),
            (sva.PopulationVerificationResult, PopulationResultSubclass, sva.validate_population_verification_result, self.pop5),
            (sva.AnalyticBoundsVerificationResult, AnalyticBoundsResultSubclass, sva.validate_analytic_bounds_result, self.analytic_small),
            (sva.NonMajorityCycleResult, NonMajorityCycleResultSubclass, sva.validate_non_majority_cycle_result, self.non_maj),
            (sva.FullVerificationReport, FullReportSubclass, sva.validate_full_verification_report, self.mini_report),
        )
        for base_cls, sub_cls, validator, valid_obj in pairs:
            # Uninitialized exact instance rejected.
            uninit = object.__new__(base_cls)
            with self.assertRaises(ValueError):
                validator(uninit)

            # Subclass instance with identical slot values rejected.
            sub_inst = object.__new__(sub_cls)
            for fname in base_cls.__dataclass_fields__:  # type: ignore[attr-defined]
                object.__setattr__(sub_inst, fname, object.__getattribute__(valid_obj, fname))
            with self.assertRaises(ValueError):
                validator(sub_inst)

    def test_forged_transition_witness_rejected(self) -> None:
        for field_name, bad_val, expected_exc in (
            ("population_n", 10**18, ValueError),
            ("threshold_t", 26, ValueError),
            ("from_state", (18, 7, 1), ValueError),
            ("to_state", (18, 7, 0), sva.VerificationFailure),
            ("move_kind", EvilStr("G2->I"), ValueError),
            ("move_kind", "G1->I", sva.VerificationFailure),
            ("before_ecg_squared", (2, 56), ValueError),
            ("before_ecg_squared", (1, 29), sva.VerificationFailure),
            ("after_ecg_squared", (1, 15), sva.VerificationFailure),
            ("strictly_beneficial", False, sva.VerificationFailure),
            ("strictly_beneficial", 1, ValueError),
        ):
            forged = _forge(self.witness, field_name, bad_val)
            with self.assertRaises(expected_exc):
                sva.validate_transition_witness(forged)

    def test_forged_population_result_rejected(self) -> None:
        for field_name, bad_val, expected_exc in (
            ("population_n", 10**18, ValueError),
            ("threshold_t", 0, sva.VerificationFailure),
            ("state_count", 22, sva.VerificationFailure),
            ("edge_count", 31, sva.VerificationFailure),
            (
                "edge_counts_by_kind",
                tuple((k, c + 1) for k, c in self.pop5.edge_counts_by_kind),
                sva.VerificationFailure,
            ),
            (
                "edge_counts_by_kind",
                tuple(reversed(self.pop5.edge_counts_by_kind)),
                ValueError,
            ),
            ("threshold_m", 1, sva.VerificationFailure),
            ("threshold_monotone_verified", False, sva.VerificationFailure),
            ("threshold_m_value_squared", (1, 3), sva.VerificationFailure),
            ("has_next_threshold_witness", True, sva.VerificationFailure),
            ("threshold_next_value_squared", (1, 1), sva.VerificationFailure),
            ("is_acyclic", False, sva.VerificationFailure),
            ("topological_order_verified", False, sva.VerificationFailure),
            ("topological_source_count", 99, sva.VerificationFailure),
            ("equilibrium_count", 2, sva.VerificationFailure),
            ("longest_path_length", 99, sva.VerificationFailure),
            ("lemma_a_pairs_checked", 0, sva.VerificationFailure),
            ("lemma_a_violations", 1, sva.VerificationFailure),
            ("lemma_b_pairs_checked", 0, sva.VerificationFailure),
            ("lemma_b_violations", 1, sva.VerificationFailure),
            ("zone2_enter_small_edges", 1, sva.VerificationFailure),
            ("lemma_c_pairs_checked", 0, sva.VerificationFailure),
            ("lemma_c_violations", 1, sva.VerificationFailure),
            ("zone1_exit_large_edges", 1, sva.VerificationFailure),
        ):
            forged = _forge(self.pop5, field_name, bad_val)
            with self.assertRaises(expected_exc):
                sva.validate_population_verification_result(forged)

    def test_forged_analytic_bounds_result_rejected(self) -> None:
        for field_name, bad_val, expected_exc in (
            ("max_wallis_r", 10**18, ValueError),
            ("wallis_even_checked", 99, sva.VerificationFailure),
            ("wallis_all_checked", 99, sva.VerificationFailure),
            ("mills_pairs_checked", 0, sva.VerificationFailure),
            ("ratio_pairs_checked", 0, sva.VerificationFailure),
            ("base_case_l_values", (0, 1, 2, 3, EmptyStrSub("")), ValueError),
            ("base_case_l_values", (0, 1, 2, 3), ValueError),
            ("base_case_triples", (), sva.VerificationFailure),
            ("regime1_algebraic_checked", 0, sva.VerificationFailure),
            ("pascal_identity_checked", 0, sva.VerificationFailure),
            ("all_bounds_verified", False, sva.VerificationFailure),
        ):
            forged = _forge(self.analytic_small, field_name, bad_val)
            with self.assertRaises(expected_exc):
                sva.validate_analytic_bounds_result(forged)

    def test_forged_non_majority_cycle_result_rejected(self) -> None:
        # Broken chain in 3-cycle.
        broken_three = (
            self.non_maj.three_cycle[0],
            self.non_maj.three_cycle[2],
            self.non_maj.three_cycle[1],
        )
        # Non-beneficial witness inside 3-cycle.
        non_ben = sva.build_transition_witness(25, 18, (18, 7, 0), "G1->I")
        self.assertFalse(non_ben.strictly_beneficial)
        bad_step_three = (non_ben, self.non_maj.three_cycle[1], self.non_maj.three_cycle[2])

        # Subclass step inside 3-cycle.
        sub_step = object.__new__(TransitionWitnessSubclass)
        for fname in sva.TransitionWitness.__dataclass_fields__:  # type: ignore[attr-defined]
            object.__setattr__(
                sub_step,
                fname,
                object.__getattribute__(self.non_maj.three_cycle[0], fname),
            )
        sub_three = (sub_step, self.non_maj.three_cycle[1], self.non_maj.three_cycle[2])

        for field_name, bad_val, expected_exc in (
            ("population_n", 10**18, ValueError),
            ("reflected_threshold_t", 7, sva.VerificationFailure),
            ("reflection_graph_identical", False, sva.VerificationFailure),
            ("state_count", 350, sva.VerificationFailure),
            ("edge_count", 879, sva.VerificationFailure),
            ("three_cycle", broken_three, sva.VerificationFailure),
            ("three_cycle", bad_step_three, sva.VerificationFailure),
            ("three_cycle", sub_three, ValueError),
            ("four_cycle", self.non_maj.three_cycle, ValueError),
            ("all_thresholds_checked", 24, sva.VerificationFailure),
            ("cyclic_thresholds", (6, 18), sva.VerificationFailure),
            ("cycles_verified", False, sva.VerificationFailure),
        ):
            forged = _forge(self.non_maj, field_name, bad_val)
            with self.assertRaises(expected_exc):
                sva.validate_non_majority_cycle_result(forged)

    def test_forged_full_report_rejected(self) -> None:
        for field_name, bad_val, expected_exc in (
            ("population_results", (), ValueError),
            ("population_results", (self.pop25, self.pop5), sva.VerificationFailure),
            ("population_results", (self.pop25, self.pop25), sva.VerificationFailure),
            ("population_results", (self.pop5,), sva.VerificationFailure),
            ("total_populations_verified", 3, sva.VerificationFailure),
            ("total_states_verified", 999, sva.VerificationFailure),
            ("total_edges_verified", 999, sva.VerificationFailure),
            ("total_lemma_a_pairs_verified", 999, sva.VerificationFailure),
            ("total_lemma_b_pairs_verified", 999, sva.VerificationFailure),
            ("total_lemma_c_pairs_verified", 999, sva.VerificationFailure),
            ("paper_n25_state_count", 350, sva.VerificationFailure),
            ("paper_n25_edge_count", 777, sva.VerificationFailure),
            ("all_simple_majority_acyclic", False, sva.VerificationFailure),
        ):
            forged = _forge(self.mini_report, field_name, bad_val)
            with self.assertRaises(expected_exc):
                sva.validate_full_verification_report(forged)

        # Forged child nested inside population_results must also be rejected.
        forged_child = _forge(self.pop5, "edge_count", 999)
        forged_parent = _forge(
            self.mini_report, "population_results", (forged_child, self.pop25)
        )
        with self.assertRaises(sva.VerificationFailure):
            sva.validate_full_verification_report(forged_parent)

    def test_detached_reconstruction_and_no_dict_exposed_to_eq(self) -> None:
        detached = sva.validate_full_verification_report(self.mini_report)
        self.assertIsNot(detached, self.mini_report)
        self.assertIsNot(
            detached.analytic_bounds_result, self.mini_report.analytic_bounds_result
        )
        self.assertIsNot(
            detached.non_majority_cycle_result,
            self.mini_report.non_majority_cycle_result,
        )
        self.assertIsNot(
            detached.population_results[0], self.mini_report.population_results[0]
        )
        self.assertIsNot(
            detached.non_majority_cycle_result.three_cycle[0],
            self.mini_report.non_majority_cycle_result.three_cycle[0],
        )

        probe = EvilEqProbe()
        for obj in (
            self.witness,
            self.pop5,
            self.analytic_small,
            self.non_maj,
            detached,
        ):
            self.assertFalse(obj == probe)
            self.assertFalse(probe == obj)
        for seen in probe.seen:
            self.assertNotIsInstance(seen, dict)


class FullCliAndReverificationTest(unittest.TestCase):
    def test_full_run_cli_and_genuine_reverification_even_when_monkeypatched(self) -> None:
        full_report = sva.run_full_verification()
        self.assertEqual(full_report.total_populations_verified, 50)
        self.assertEqual(full_report.total_states_verified, 30937)
        self.assertEqual(full_report.total_edges_verified, 72240)
        self.assertEqual(full_report.total_lemma_a_pairs_verified, 15103)
        self.assertEqual(full_report.total_lemma_b_pairs_verified, 14398)
        self.assertEqual(full_report.total_lemma_c_pairs_verified, 14487)
        self.assertEqual(full_report.paper_n25_state_count, 351)
        self.assertEqual(full_report.paper_n25_edge_count, 778)
        self.assertTrue(full_report.all_simple_majority_acyclic)

        # Even when run_full_verification is monkeypatched with a prebuilt report,
        # main() MUST genuinely re-run mathematical verification on all 50 populations,
        # analytic bounds, and threshold sweep, and pass the detached report to formatting.
        captured_formatted: list[sva.FullVerificationReport] = []
        orig_format = sva._format_validated_report

        def spy_format(rep: sva.FullVerificationReport) -> str:
            captured_formatted.append(rep)
            return orig_format(rep)

        buf = io.StringIO()
        with (
            mock.patch.object(sva, "run_full_verification", return_value=full_report),
            mock.patch.object(
                sva,
                "_compute_population_verification_tuple",
                wraps=sva._compute_population_verification_tuple,
            ) as spy_pop,
            mock.patch.object(
                sva,
                "_compute_analytic_bounds_tuple",
                wraps=sva._compute_analytic_bounds_tuple,
            ) as spy_ab,
            mock.patch.object(
                sva,
                "_compute_threshold_sweep",
                wraps=sva._compute_threshold_sweep,
            ) as spy_nm,
            mock.patch.object(sva, "_format_validated_report", side_effect=spy_format),
            redirect_stdout(buf),
        ):
            rc = sva.main()

        self.assertEqual(rc, 0)
        self.assertEqual(spy_pop.call_count, 50)
        self.assertEqual(spy_ab.call_count, 1)
        self.assertEqual(spy_nm.call_count, 1)
        self.assertEqual(len(captured_formatted), 1)
        self.assertIsNot(captured_formatted[0], full_report)
        output = buf.getvalue()
        self.assertIn("Lemma A=15103 (0 violations)", output)
        self.assertIn("states=351, edges=778, acyclic=True", output)
        self.assertIn("ALL STOCHASTIC VOTING ACYCLICITY CHECKS PASSED.", output)

        # Monkeypatching run_full_verification with a tampered report must fail in main().
        tampered = _forge(full_report, "paper_n25_edge_count", 777)
        with mock.patch.object(sva, "run_full_verification", return_value=tampered):
            with self.assertRaises(sva.VerificationFailure):
                sva.main()

        # format_report rejects forged reports too.
        with self.assertRaises(sva.VerificationFailure):
            sva.format_report(tampered)  # type: ignore[arg-type]

        # Adversarial DoS regression: forged max_wallis_r=500, all_bounds_verified=False
        # MUST be rejected BEFORE allocating any binomial/Pascal tables!
        forged_dos_analytic = _forge_many(
            full_report.analytic_bounds_result,
            {
                "max_wallis_r": 500,
                "all_bounds_verified": False,
            },
        )
        forged_dos_report = _forge(
            full_report, "analytic_bounds_result", forged_dos_analytic
        )

        # 1. validate_analytic_bounds_result rejects all_bounds_verified=False before table allocation.
        with mock.patch.object(
            sva, "_build_binomial_tables", side_effect=AssertionError("must not allocate tables")
        ):
            with self.assertRaises(sva.VerificationFailure):
                sva.validate_analytic_bounds_result(forged_dos_analytic)

        # 2. _validate_default_cli_report rejects forged default-spec metadata with ValueError
        #    before calling validate_full_verification_report or building any Pascal tables.
        with (
            mock.patch.object(
                sva,
                "_build_binomial_tables",
                side_effect=AssertionError("must not allocate tables"),
            ),
            mock.patch.object(
                sva,
                "validate_full_verification_report",
                side_effect=AssertionError("must fail pre-check before heavy validation"),
            ),
        ):
            with self.assertRaises(ValueError):
                sva._validate_default_cli_report(forged_dos_report)

            # Also reject other forged default-spec parameters with ValueError and zero table allocation.
            forged_variants = (
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "max_wallis_r", 500),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "wallis_all_checked", 401),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "max_mills_l", 200),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "max_ratio_l", 200),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "max_ratio_k", 50),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "pascal_identity_max_l", 100),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "all_bounds_verified", False),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "mills_pairs_checked", -1),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "ratio_pairs_checked", -1),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "pascal_identity_checked", -1),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "base_case_triples", ()),
                ),
                _forge(
                    full_report,
                    "analytic_bounds_result",
                    _forge(full_report.analytic_bounds_result, "regime1_algebraic_checked", -1),
                ),
                _forge(
                    full_report,
                    "non_majority_cycle_result",
                    _forge(full_report.non_majority_cycle_result, "threshold_t", 6),
                ),
                _forge(
                    full_report,
                    "population_results",
                    full_report.population_results[:-1],
                ),
                object.__new__(sva.FullVerificationReport),
            )
            for bad_report in forged_variants:
                with self.assertRaises(ValueError):
                    sva._validate_default_cli_report(bad_report)

        # 2b. Standalone validate_analytic_bounds_result rejects empty base_case_triples with
        #     large max_wallis_r=500 BEFORE building any binomial tables.
        forged_empty_base = _forge(
            _forge(
                _forge(
                    _forge(full_report.analytic_bounds_result, "max_wallis_r", 500),
                    "wallis_even_checked",
                    501,
                ),
                "wallis_all_checked",
                1001,
            ),
            "base_case_triples",
            (),
        )
        with mock.patch.object(
            sva,
            "_build_binomial_tables",
            side_effect=AssertionError("must not build large Pascal tables before base_case check"),
        ):
            with self.assertRaises(sva.VerificationFailure):
                sva.validate_analytic_bounds_result(forged_empty_base)

        # 3. main() with run_full_verification monkeypatched to forged_dos_report rejects with ValueError
        #    without building any large Pascal tables.
        with (
            mock.patch.object(sva, "run_full_verification", return_value=forged_dos_report),
            mock.patch.object(
                sva,
                "_build_binomial_tables",
                side_effect=AssertionError("must not allocate tables"),
            ),
        ):
            with self.assertRaises(ValueError):
                sva.main()


if __name__ == "__main__":
    unittest.main()
