#!/usr/bin/env python3
"""Unit and adversarial validation tests for verify_bi_twisted_conjugacy_upper_bound.py."""

from __future__ import annotations

import ast
from contextlib import redirect_stdout
from dataclasses import replace
from enum import IntEnum
import io
import pathlib
import sys
from types import MappingProxyType
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_bi_twisted_conjugacy_upper_bound as btc


class BrokenOrderInt(int):
    """Int subclass with hostile comparison methods to test strict int enforcement."""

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
    """Str subclass to test exact str enforcement."""


class EmptyStrSub(str):
    """Empty str subclass to verify strict str checks run before empty-string fallback."""


class SpoofedTuple(tuple):
    """Tuple subclass to test exact built-in tuple enforcement."""


class GroupSubclass(btc.FiniteGroup):
    """Subclass of FiniteGroup to verify exact class checks."""


class WitnessSubclass(btc.AlgebraicWitness):
    """Subclass of AlgebraicWitness to verify exact class checks."""


class CyclicWitnessSubclass(btc.CyclicWitnessEndomorphism):
    """Subclass of CyclicWitnessEndomorphism to verify exact class checks."""


class ResultSubclass(btc.GroupBiTwistedResult):
    """Subclass of GroupBiTwistedResult to verify exact class checks."""


class ReportSubclass(btc.BiTwistedSuiteReport):
    """Subclass of BiTwistedSuiteReport to verify exact class checks."""


class EvilEqProbe:
    """Probes what object is passed into __eq__ during equality comparison."""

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
        object.__setattr__(forged, fname, getattr(obj, fname))
    object.__setattr__(forged, field_name, bad_value)
    return forged


class StaticHardeningTest(unittest.TestCase):
    def test_zero_asserts_zero_floats_zero_mappingproxy_and_all_slotted(self) -> None:
        source_path = (
            pathlib.Path(__file__).resolve().parent
            / "verify_bi_twisted_conjugacy_upper_bound.py"
        )
        source_text = source_path.read_text(encoding="utf-8")
        tree = ast.parse(source_text, filename=str(source_path))

        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        float_nodes = [
            node
            for node in ast.walk(tree)
            if isinstance(node, ast.Constant) and isinstance(node.value, float)
        ]
        mapping_proxy_refs: list[str] = []
        for node in ast.walk(tree):
            if isinstance(node, ast.Name) and node.id == "MappingProxyType":
                mapping_proxy_refs.append(node.id)
            elif isinstance(node, ast.Attribute) and node.attr == "MappingProxyType":
                mapping_proxy_refs.append(node.attr)
            elif isinstance(node, ast.ImportFrom):
                for alias in node.names:
                    if alias.name == "MappingProxyType":
                        mapping_proxy_refs.append(alias.name)

        self.assertEqual(assert_nodes, [], "Verifier must contain zero assert statements")
        self.assertEqual(float_nodes, [], "Verifier must contain zero float literals")
        self.assertEqual(
            mapping_proxy_refs,
            [],
            "Verifier must not import or use MappingProxyType",
        )

        # Every verifier dataclass must be slotted (no __dict__, cannot shadow __post_init__).
        for cls in (
            btc.FiniteGroup,
            btc.AlgebraicWitness,
            btc.CyclicWitnessEndomorphism,
            btc.GroupBiTwistedResult,
            btc.BiTwistedSuiteReport,
        ):
            self.assertTrue(hasattr(cls, "__slots__"), f"{cls.__name__} must use slots=True")

        s3 = btc.make_dihedral_group(3, "S_3")
        self.assertFalse(hasattr(s3, "__dict__"))
        with self.assertRaises(AttributeError):
            object.__setattr__(s3, "__post_init__", lambda: None)

        # _require_condition raises VerificationFailure even under python3 -O.
        with self.assertRaises(btc.VerificationFailure):
            btc._require_condition(False, "deliberate verification failure")

    def test_evil_eq_probe_sees_no_mutable_dict_in_reports(self) -> None:
        s3 = btc.make_dihedral_group(3, "S_3")
        res = btc.analyze_finite_group(s3, "nonabelian_non_p3_attaining")
        probe = EvilEqProbe()
        self.assertFalse(res == probe)
        self.assertFalse(s3 == probe)
        for item in probe.seen:
            self.assertNotIsInstance(item, dict)
            self.assertNotIsInstance(item, MappingProxyType)


class MathematicalBehaviorTest(unittest.TestCase):
    def test_prime_order_abelian_boundary_cases_have_exact_rational_bound(self) -> None:
        for prime in (2, 3, 5):
            cp = btc.make_cyclic_group(prime)
            res = btc.analyze_finite_group(cp, "abelian_control")
            self.assertTrue(res.is_abelian)
            self.assertEqual(res.prime_p, prime)
            self.assertEqual(res.prime_q, prime)
            self.assertFalse(res.p_cubed_divides_order)
            self.assertEqual(res.target_bound_num, 2 * prime - 1)
            self.assertEqual(res.target_bound_den, prime)
            self.assertTrue(res.exhaustive_pairs_verified)
            self.assertEqual(res.max_noncentral_diagonal_r, 0)
            self.assertEqual(res.max_nontrivial_pair_r, 1)
            self.assertFalse(res.algebraic_criterion_holds)
            self.assertFalse(res.attains_upper_bound)
            self.assertEqual(res.witness_endomorphism, ())

    def test_q8_example_3_11_and_direct_product_rescue(self) -> None:
        q8 = btc.make_dicyclic_group(2, "Q_8")
        res_q8 = btc.analyze_finite_group(q8, "nonabelian_p3_non_attaining")
        self.assertEqual(res_q8.order, 8)
        self.assertEqual((res_q8.prime_p, res_q8.prime_q), (2, 2))
        self.assertEqual((res_q8.target_bound_num, res_q8.target_bound_den), (6, 1))
        self.assertEqual(res_q8.endomorphism_count, 28)
        self.assertTrue(res_q8.exhaustive_pairs_verified)
        self.assertEqual(res_q8.max_noncentral_diagonal_r, 5)
        self.assertEqual(res_q8.max_nontrivial_pair_r, 5)
        self.assertFalse(res_q8.algebraic_criterion_holds)
        self.assertFalse(res_q8.attains_upper_bound)
        self.assertEqual(res_q8.witness_endomorphism, ())

        # Q_8 x C_2 still has exp(G/G') = 2, so order-4 witnesses still fail.
        q8_c2 = btc.make_direct_product(q8, btc.make_cyclic_group(2), "Q_8 x C_2")
        res_q8_c2 = btc.analyze_finite_group(q8_c2, "nonabelian_p3_non_attaining")
        self.assertEqual(res_q8_c2.abelianization_exponent, 2)
        self.assertFalse(res_q8_c2.attains_upper_bound)
        self.assertEqual(res_q8_c2.max_noncentral_diagonal_r, 10)

        # Q_8 x C_4 raises exp(G/G') to 4, rescuing attainment with order-4 witness!
        q8_c4 = btc.make_direct_product(q8, btc.make_cyclic_group(4), "Q_8 x C_4")
        res_q8_c4 = btc.analyze_finite_group(q8_c4, "nonabelian_p3_attaining")
        self.assertEqual(res_q8_c4.abelianization_exponent, 4)
        self.assertTrue(res_q8_c4.attains_upper_bound)
        self.assertEqual(res_q8_c4.max_noncentral_diagonal_r, 24)
        self.assertEqual(len(res_q8_c4.witness_endomorphism), 1)
        self.assertEqual(res_q8_c4.witness_endomorphism[0].witness_order, 4)
        self.assertEqual(res_q8_c4.witness_endomorphism[0].reidemeister_union_find, 24)

    def test_q16_strict_gap_between_noncentral_diagonal_and_nontrivial_pair_max(self) -> None:
        q16 = btc.make_dicyclic_group(4, "Q_16")
        res = btc.analyze_finite_group(q16, "nonabelian_p3_non_attaining")
        self.assertTrue(res.exhaustive_pairs_verified)
        self.assertEqual(res.max_noncentral_diagonal_r, 7)
        self.assertEqual(res.max_nontrivial_pair_r, 8)
        self.assertLess(res.max_nontrivial_pair_r, res.target_bound_num)
        self.assertFalse(res.attains_upper_bound)

    def test_dic3_higher_prime_power_witness_and_s3_c3_dual_branches(self) -> None:
        dic3 = btc.make_dicyclic_group(3, "Dic_3")
        res_dic3 = btc.analyze_finite_group(dic3, "nonabelian_non_p3_attaining")
        self.assertTrue(res_dic3.attains_upper_bound)
        self.assertEqual(res_dic3.abelianization_exponent, 4)
        self.assertEqual(res_dic3.witness_endomorphism[0].witness_order, 4)
        self.assertEqual(res_dic3.witness_endomorphism[0].reidemeister_union_find, 8)

        # S_3 x C_3 attains via BOTH (p,q) = (2,3) and (q,p) = (3,2) branches!
        s3_c3 = btc.make_direct_product(
            btc.make_dihedral_group(3, "S_3"),
            btc.make_cyclic_group(3, "C_3"),
            "S_3 x C_3",
        )
        pq_w, qp_w = btc.find_algebraic_witnesses(s3_c3)
        self.assertEqual(len(pq_w), 3)
        self.assertEqual(len(qp_w), 6)
        self.assertEqual(pq_w[0].branch_label, "(p,q)")
        self.assertEqual(qp_w[0].branch_label, "(q,p)")
        endo_pq = btc.construct_cyclic_witness_endomorphism(s3_c3, pq_w[0])
        endo_qp = btc.construct_cyclic_witness_endomorphism(s3_c3, qp_w[0])
        self.assertEqual(endo_pq.reidemeister_union_find, 12)
        self.assertEqual(endo_qp.reidemeister_union_find, 12)
        self.assertEqual(endo_pq.witness_order, 2)
        self.assertEqual(endo_qp.witness_order, 3)

    def test_d18_vs_d18_c3_exclusive_qp_branch(self) -> None:
        d18 = btc.make_dihedral_group(9, "D_18")
        res_d18 = btc.analyze_finite_group(d18, "nonabelian_non_p3_non_attaining")
        self.assertFalse(res_d18.attains_upper_bound)
        self.assertEqual((res_d18.pq_witness_count, res_d18.qp_witness_count), (0, 0))
        self.assertEqual(res_d18.max_noncentral_diagonal_r, 10)

        d18_c3 = btc.make_direct_product(d18, btc.make_cyclic_group(3, "C_3"), "D_18 x C_3")
        res_d18_c3 = btc.analyze_finite_group(d18_c3, "nonabelian_non_p3_attaining")
        self.assertTrue(res_d18_c3.attains_upper_bound)
        self.assertEqual((res_d18_c3.pq_witness_count, res_d18_c3.qp_witness_count), (0, 6))
        self.assertEqual(res_d18_c3.max_noncentral_diagonal_r, 36)
        w = res_d18_c3.witness_endomorphism[0]
        self.assertEqual((w.prime_r, w.prime_s), (3, 2))
        self.assertEqual(w.witness_order, 3)
        self.assertEqual(w.reidemeister_union_find, 36)
        self.assertEqual(w.reidemeister_burnside, 36)

    def test_union_find_and_burnside_agreement_and_diagonal_mode(self) -> None:
        d8 = btc.make_dihedral_group(4, "D_8")
        ends = btc.enumerate_endomorphisms(d8)
        self.assertEqual(len(ends), 36)
        # Check an off-diagonal pair directly with both public functions.
        id_map = tuple(range(8))
        triv_map = (0,) * 8
        r_uf = btc.count_bi_twisted_orbits_union_find(d8, id_map, triv_map)
        r_bs = btc.count_bi_twisted_orbits_burnside(d8, id_map, triv_map)
        r_both = btc.verify_bi_twisted_reidemeister_number(d8, id_map, triv_map)
        self.assertEqual(r_uf, 1)
        self.assertEqual(r_bs, 1)
        self.assertEqual(r_both, 1)

        # Diagonal-only mode (exhaustive_pair_limit=0) agrees on attainment.
        res_diag = btc.analyze_finite_group(
            d8, "nonabelian_p3_attaining", exhaustive_pair_limit=0
        )
        self.assertFalse(res_diag.exhaustive_pairs_verified)
        self.assertEqual(res_diag.pairs_checked_count, 36)
        self.assertEqual(res_diag.max_noncentral_diagonal_r, 6)
        self.assertEqual(res_diag.max_nontrivial_pair_r, -1)
        self.assertTrue(res_diag.attains_upper_bound)

    def test_direct_product_handles_comma_colliding_labels(self) -> None:
        g1 = btc.FiniteGroup(
            name="G1",
            elements=("a,b", "a"),
            identity_index=0,
            mul_table=((0, 1), (1, 0)),
        )
        g2 = btc.FiniteGroup(
            name="G2",
            elements=("c", "b,c"),
            identity_index=0,
            mul_table=((0, 1), (1, 0)),
        )
        prod = btc.make_direct_product(g1, g2)
        self.assertEqual(prod.order, 4)
        self.assertEqual(len(set(prod.elements)), 4)
        res = btc.analyze_finite_group(prod, "abelian_control")
        self.assertEqual(res.max_nontrivial_pair_r, 2)


class ValidationAndTamperingTest(unittest.TestCase):
    def test_group_axiom_rejection(self) -> None:
        # Closure violation.
        with self.assertRaises(ValueError):
            btc.FiniteGroup("bad_closure", ("0", "1"), 0, ((0, 1), (1, 2)))
        # Identity violation.
        with self.assertRaises(ValueError):
            btc.FiniteGroup("bad_id", ("0", "1"), 0, ((0, 0), (1, 0)))
        # Missing / non-unique inverse (monoid Z/2Z under multiplication).
        with self.assertRaises(ValueError):
            btc.FiniteGroup("bad_inv", ("0", "1"), 1, ((0, 0), (0, 1)))
        # Non-associative loop of order 5 (identity 0, every row/col a permutation, fails assoc).
        non_assoc_loop = (
            (0, 1, 2, 3, 4),
            (1, 0, 3, 4, 2),
            (2, 4, 0, 1, 3),
            (3, 2, 4, 0, 1),
            (4, 3, 1, 2, 0),
        )
        with self.assertRaises(ValueError):
            btc.FiniteGroup("loop5", ("0", "1", "2", "3", "4"), 0, non_assoc_loop)
        # Duplicate element labels.
        with self.assertRaises(ValueError):
            btc.FiniteGroup("dup", ("e", "e"), 0, ((0, 1), (1, 0)))
        # Non-square table.
        with self.assertRaises(ValueError):
            btc.FiniteGroup("rect", ("0", "1"), 0, ((0, 1),))
        # Empty elements.
        with self.assertRaises(ValueError):
            btc.FiniteGroup("empty", (), 0, ())
        # Order-1 group rejected by classification functions.
        c1 = btc.make_cyclic_group(1, "C_1")
        with self.assertRaises(ValueError):
            btc.analyze_finite_group(c1, "abelian_control")
        with self.assertRaises(ValueError):
            btc.find_algebraic_witnesses(c1)

    def test_rejects_invalid_endomorphisms_and_cross_group_witnesses(self) -> None:
        s3 = btc.make_dihedral_group(3, "S_3")
        d8 = btc.make_dihedral_group(4, "D_8")

        # Fails identity preservation.
        with self.assertRaises(btc.VerificationFailure):
            btc.verify_group_endomorphism(s3, (1, 1, 1, 1, 1, 1))
        # Preserves identity, fails homomorphism law.
        with self.assertRaises(btc.VerificationFailure):
            btc.verify_group_endomorphism(s3, (0, 1, 2, 3, 5, 4))
        with self.assertRaises(btc.VerificationFailure):
            btc.count_bi_twisted_orbits_union_find(s3, (0, 1, 2, 3, 5, 4), (0, 0, 0, 0, 0, 0))
        with self.assertRaises(btc.VerificationFailure):
            btc.count_bi_twisted_orbits_burnside(s3, (0, 0, 0, 0, 0, 0), (0, 1, 2, 3, 5, 4))

        # Cross-group AlgebraicWitness rejected.
        s3_pq, _ = btc.find_algebraic_witnesses(s3)
        with self.assertRaises(btc.VerificationFailure):
            btc.construct_cyclic_witness_endomorphism(d8, s3_pq[0])

        # Valid group, forged witness label mismatch rejected.
        bad_label_w = replace(s3_pq[0], element_label="not_in_s3")
        with self.assertRaises(btc.VerificationFailure):
            btc.construct_cyclic_witness_endomorphism(s3, bad_label_w)

    def test_adversarial_boundary_types_and_detached_copies(self) -> None:
        c2 = btc.make_cyclic_group(2, "C_2")
        # Detached copy returned by validate_finite_group.
        c2_copy = btc.validate_finite_group(c2)
        self.assertIsNot(c2_copy, c2)
        self.assertEqual(c2_copy, c2)

        # Reject subclasses & primitive subclasses.
        sub_g = GroupSubclass("C_2", ("0", "1"), 0, ((0, 1), (1, 0)))
        with self.assertRaises(ValueError):
            btc.validate_finite_group(sub_g)

        for bad_int in (True, False, SampleIntEnum.TWO, BrokenOrderInt(2), "2", 2.0):
            with self.assertRaises(ValueError):
                btc.require_strict_int(bad_int, "x")
            with self.assertRaises(ValueError):
                btc.make_cyclic_group(bad_int)  # type: ignore[arg-type]

        for bad_str in (EvilStr("C_2"), EmptyStrSub(""), "", 123, None):
            with self.assertRaises(ValueError):
                btc.require_nonempty_str(bad_str, "s")

        # Blocker 2 regression: empty str subclass must be rejected BEFORE default-name fallback
        # across EVERY group constructor.
        empty_sub = EmptyStrSub("")
        with self.assertRaises(ValueError):
            btc.make_cyclic_group(4, name=empty_sub)
        with self.assertRaises(ValueError):
            btc.make_dihedral_group(4, name=empty_sub)
        with self.assertRaises(ValueError):
            btc.make_dicyclic_group(2, name=empty_sub)
        with self.assertRaises(ValueError):
            btc.make_semidirect_cyclic(5, 4, 2, name=empty_sub)
        with self.assertRaises(ValueError):
            btc.make_alternating_4(name=empty_sub)
        with self.assertRaises(ValueError):
            btc.make_heisenberg_mod_p(3, name=empty_sub)
        with self.assertRaises(ValueError):
            btc.make_direct_product(c2, c2, name=empty_sub)

        for bad_tup in ([0, 1], SpoofedTuple((0, 1)), {0, 1}, MappingProxyType({0: 1})):
            with self.assertRaises(ValueError):
                btc.require_strict_tuple(bad_tup, "t")
            with self.assertRaises(ValueError):
                btc.verify_group_endomorphism(c2, bad_tup)

        # Reject bad types inside FiniteGroup slots via _forge.
        for field, bad_val in (
            ("name", EvilStr("C_2")),
            ("elements", SpoofedTuple(("0", "1"))),
            ("elements", (EvilStr("0"), "1")),
            ("identity_index", False),
            ("identity_index", BrokenOrderInt(0)),
            ("mul_table", SpoofedTuple(((0, 1), (1, 0)))),
            ("mul_table", ((BrokenOrderInt(0), 1), (1, 0))),
        ):
            forged_g = _forge(c2, field, bad_val)
            with self.assertRaises(ValueError):
                btc.validate_finite_group(forged_g)

        # Reject subclass of AlgebraicWitness in construct_cyclic_witness_endomorphism.
        s3 = btc.make_dihedral_group(3, "S_3")
        s3_w = btc.find_algebraic_witnesses(s3)[0][0]
        sub_w = WitnessSubclass(
            s3_w.element_index,
            s3_w.element_label,
            s3_w.element_order,
            s3_w.prime_r,
            s3_w.prime_s,
            s3_w.centralizer_size,
            s3_w.centralizer_index,
            s3_w.branch_label,
        )
        with self.assertRaises(ValueError):
            btc.construct_cyclic_witness_endomorphism(s3, sub_w)


class ReportForgeryAndCliTest(unittest.TestCase):
    def test_report_invariants_and_default_cli_validation(self) -> None:
        report = btc.run_all_verifications()
        validated = btc._validate_default_cli_report(report)
        self.assertIsNot(validated, report)
        self.assertEqual(validated, report)

        # Exact counts check on the default 28-group suite.
        self.assertEqual(report.groups_verified, 28)
        self.assertEqual(report.exhaustive_pairs_groups, 18)
        self.assertEqual(report.exhaustive_diagonal_groups, 10)
        self.assertEqual(report.attaining_groups, 15)
        self.assertEqual(report.non_attaining_groups, 13)
        self.assertEqual(report.total_endomorphisms_verified, 5265)
        self.assertEqual(report.total_pairs_verified, 28157)
        self.assertEqual(
            report.category_counts,
            (
                ("abelian_control", 4),
                ("nonabelian_p3_attaining", 6),
                ("nonabelian_p3_non_attaining", 6),
                ("nonabelian_non_p3_attaining", 9),
                ("nonabelian_non_p3_non_attaining", 3),
            ),
        )

        # Pick S_3 (attaining) and C_4 (abelian) for targeted forgery checks.
        c4_res = report.results[0]
        d8_res = report.results[4]
        s3_res = next(r for r in report.results if r.group_name == "S_3")
        self.assertEqual(c4_res.group_name, "C_4")
        self.assertEqual(d8_res.group_name, "D_8")

        # 1. Impossible algebraic/mathematical forgeries on GroupBiTwistedResult.
        for forged_res in (
            _forge(s3_res, "prime_q", 5),
            _forge(s3_res, "p_cubed_divides_order", True),
            _forge(s3_res, "target_bound_num", 5),
            _forge(s3_res, "target_bound_den", 2),
            _forge(s3_res, "center_size", 3),  # |G/Z(G)| = 2 (prime, impossible!)
            _forge(s3_res, "abelianization_order", 4),
            _forge(s3_res, "abelianization_exponent", 1),  # Cauchy violation!
            _forge(s3_res, "algebraic_criterion_holds", False),
            _forge(s3_res, "attains_upper_bound", False),
            _forge(s3_res, "max_noncentral_diagonal_r", 3),
            _forge(s3_res, "max_nontrivial_pair_r", 5),
            _forge(s3_res, "pairs_checked_count", 10),
            _forge(s3_res, "central_endomorphism_count", 10),
            _forge(s3_res, "witness_endomorphism", ()),
            _forge(s3_res, "category", "nonabelian_p3_attaining"),
            _forge(c4_res, "max_nontrivial_pair_r", 3),  # abelian must be |G|/p = 2
            _forge(c4_res, "is_abelian", False),  # order p^2 cannot be non-abelian
            _forge(d8_res, "qp_witness_count", 0),  # p==q requires pq == qp
        ):
            with self.assertRaises(ValueError):
                btc._validate_group_result(forged_res)

        # Blocker 1 regressions:
        # (a) Endomorphism count upper bound |End(G)| <= |G|^(bit_length(|G|)-1):
        #     C_4 (order 4) has at most 4**2 = 16 endomorphisms, so 1_000_000 is rejected!
        with self.assertRaises(ValueError):
            replace(
                c4_res,
                endomorphism_count=1_000_000,
                central_endomorphism_count=1_000_000,
                pairs_checked_count=1_000_000 * 1_000_000,
            )
        # (b) Witness branch vs witness count consistency:
        #     S_3 has a (2, 3) = (p, q) witness, so pq_witness_count == 0 must be rejected!
        with self.assertRaises(ValueError):
            replace(s3_res, pq_witness_count=0, qp_witness_count=1)
        #     D_18 x C_3 has a (3, 2) = (q, p) witness, so qp_witness_count == 0 must be rejected!
        d18_c3_res = next(r for r in report.results if r.group_name == "D_18 x C_3")
        with self.assertRaises(ValueError):
            replace(d18_c3_res, pq_witness_count=1, qp_witness_count=0)

        # 2. Forged nested CyclicWitnessEndomorphism inside S_3 result.
        w_s3 = s3_res.witness_endomorphism[0]
        # (c) Blocker 1 regression: non-uniform [4, 2] fiber map onto {0, 3} must be rejected!
        with self.assertRaises(ValueError):
            replace(w_s3, hom_map=(0, 0, 0, 0, 3, 3))
        for forged_w in (
            _forge(w_s3, "reidemeister_burnside", 3),
            _forge(w_s3, "reidemeister_union_find", 3),
            _forge(w_s3, "image_elements", (0, 1)),
            _forge(w_s3, "hom_map", (0, 0, 0, 0, 0, 0)),
            _forge(w_s3, "hom_map", (0, 0, 0, 0, 3, 3)),  # non-uniform [4, 2] fibers
            _forge(w_s3, "witness_order", 3),
        ):
            forged_s3_with_w = _forge(s3_res, "witness_endomorphism", (forged_w,))
            with self.assertRaises(ValueError):
                btc._validate_group_result(forged_s3_with_w)

        # Minor Nit 1 regression: direct constructor calls detach nested dataclass tuples.
        direct_s3 = replace(s3_res, witness_endomorphism=(w_s3,))
        self.assertIsNot(direct_s3.witness_endomorphism[0], w_s3)
        self.assertEqual(direct_s3.witness_endomorphism[0], w_s3)

        # Subclass of GroupBiTwistedResult and CyclicWitnessEndomorphism rejected.
        sub_w = CyclicWitnessSubclass(
            w_s3.witness_index,
            w_s3.witness_order,
            w_s3.prime_r,
            w_s3.prime_s,
            w_s3.image_elements,
            w_s3.hom_map,
            w_s3.reidemeister_union_find,
            w_s3.reidemeister_burnside,
        )
        with self.assertRaises(ValueError):
            btc._validate_group_result(_forge(s3_res, "witness_endomorphism", (sub_w,)))

        # 3. BiTwistedSuiteReport summary tampering rejected.
        for bad_field, bad_val in (
            ("groups_verified", 27),
            ("exhaustive_pairs_groups", 17),
            ("exhaustive_diagonal_groups", 11),
            ("attaining_groups", 14),
            ("non_attaining_groups", 14),
            ("total_endomorphisms_verified", 5264),
            ("total_pairs_verified", 28156),
            ("results", (c4_res, c4_res)),
            ("category_counts", tuple(reversed(report.category_counts))),
        ):
            with self.assertRaises(ValueError):
                btc._validate_suite_report(_forge(report, bad_field, bad_val))

        # 4. Generic-valid shrunken or reordered suite passes _validate_suite_report
        #    but is REJECTED by _validate_default_cli_report!
        shrunk_report = btc.BiTwistedSuiteReport(
            suite_name="bi_twisted_conjugacy_upper_bound_core",
            results=(c4_res,),
            groups_verified=1,
            exhaustive_pairs_groups=1,
            exhaustive_diagonal_groups=0,
            attaining_groups=0,
            non_attaining_groups=1,
            total_endomorphisms_verified=c4_res.endomorphism_count,
            total_pairs_verified=c4_res.pairs_checked_count,
            category_counts=(
                ("abelian_control", 1),
                ("nonabelian_p3_attaining", 0),
                ("nonabelian_p3_non_attaining", 0),
                ("nonabelian_non_p3_attaining", 0),
                ("nonabelian_non_p3_non_attaining", 0),
            ),
        )
        # Direct BiTwistedSuiteReport construction detaches nested GroupBiTwistedResult items.
        self.assertIsNot(shrunk_report.results[0], c4_res)
        self.assertEqual(shrunk_report.results[0], c4_res)
        btc._validate_suite_report(shrunk_report)
        with self.assertRaises(ValueError):
            btc._validate_default_cli_report(shrunk_report)

        # Reordered suite rejected by _validate_default_cli_report.
        reordered = replace(report, results=tuple(reversed(report.results)))
        btc._validate_suite_report(reordered)
        with self.assertRaises(ValueError):
            btc._validate_default_cli_report(reordered)

        # Wrong suite_name rejected by _validate_default_cli_report.
        renamed = replace(report, suite_name="other_suite")
        btc._validate_suite_report(renamed)
        with self.assertRaises(ValueError):
            btc._validate_default_cli_report(renamed)

        # Genuine alternative attaining endomorphism on D_8 (kernel <r> instead of <r^2, s>,
        # same image {1, s} = (0, 4) and R(phi, phi) = 6): passes generic _validate_suite_report,
        # yet is REJECTED by _validate_default_cli_report because it differs from canonical spec!
        d8 = btc.make_dihedral_group(4, "D_8")
        alt_d8_hom = (0, 0, 0, 0, 4, 4, 4, 4)
        btc.verify_group_endomorphism(d8, alt_d8_hom)
        self.assertEqual(btc.verify_bi_twisted_reidemeister_number(d8, alt_d8_hom, alt_d8_hom), 6)
        alt_w_d8 = replace(d8_res.witness_endomorphism[0], hom_map=alt_d8_hom)
        alt_d8_res = replace(d8_res, witness_endomorphism=(alt_w_d8,))
        alt_results = tuple(
            alt_d8_res if r.group_name == "D_8" else r for r in report.results
        )
        alt_report = replace(report, results=alt_results)
        btc._validate_suite_report(alt_report)
        with self.assertRaises(ValueError):
            btc._validate_default_cli_report(alt_report)

        # Non-report and subclass rejected.
        with self.assertRaises(ValueError):
            btc._validate_suite_report("not a report")
        sub_rep = ReportSubclass(
            report.suite_name,
            report.results,
            report.groups_verified,
            report.exhaustive_pairs_groups,
            report.exhaustive_diagonal_groups,
            report.attaining_groups,
            report.non_attaining_groups,
            report.total_endomorphisms_verified,
            report.total_pairs_verified,
            report.category_counts,
        )
        with self.assertRaises(ValueError):
            btc._validate_suite_report(sub_rep)

    def test_cli_main_execution(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = btc.main()
        self.assertEqual(code, 0)
        output = buf.getvalue()
        self.assertIn(
            "Bi-twisted conjugacy sharp upper bound verification "
            "(28 groups, 18 exhaustive-pairs, 10 exhaustive-diagonal): OK",
            output,
        )
        self.assertIn("Summary: attaining=15, non-attaining=13, endomorphisms=5265, pairs_checked=28157", output)
        self.assertIn("Q_8 ", output)
        self.assertIn("D_18 x C_3", output)


if __name__ == "__main__":
    unittest.main()
