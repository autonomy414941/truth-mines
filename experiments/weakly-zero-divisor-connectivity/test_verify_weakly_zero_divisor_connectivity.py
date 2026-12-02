#!/usr/bin/env python3
"""Unit and adversarial validation tests for verify_weakly_zero_divisor_connectivity.py."""

from __future__ import annotations

import ast
from collections import UserDict
from contextlib import redirect_stdout
from dataclasses import replace
from enum import IntEnum
import io
import pathlib
import sys
from types import MappingProxyType
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_weakly_zero_divisor_connectivity as wzd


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


class SubclassDict(dict):
    """Dict subclass to test exact dict boundary enforcement."""


class RingSubclass(wzd.FiniteCommRing):
    """Subclass of FiniteCommRing to verify exact class checks."""


class GraphSubclass(wzd.WeaklyZeroDivisorGraph):
    """Subclass of WeaklyZeroDivisorGraph to verify exact class checks."""


class TypeErrorList(list):
    """List subclass whose iteration raises TypeError."""

    def __iter__(self):
        raise TypeError("iteration refused")


class NotImplementedList(list):
    """List subclass whose iteration raises NotImplementedError."""

    def __iter__(self):
        raise NotImplementedError("iteration unimplemented")


class SpoofedParts(list):
    """List subclass whose __iter__ disagrees with __getitem__."""

    def __iter__(self):
        return iter(((2, 4), (3,)))

    def __getitem__(self, idx):
        return (0,)


class SpoofedTuple(tuple):
    """Tuple subclass to verify exact built-in tuple enforcement."""


class SpoofedItemsDict(dict):
    """Dict subclass whose .items() disagrees with __getitem__."""

    def items(self):
        return [(k, v) for k, v in super().items()]


class ShrinkWhileIteratingDict(dict):
    """Dict subclass that mutates itself during iteration (would raise RuntimeError)."""

    def items(self):
        for k in list(super().keys()):
            self.pop(k, None)
            yield (k, 0)


class EvilEqProbe:
    """Probes what object is passed into __eq__ during equality comparison."""

    def __init__(self) -> None:
        self.seen: list[object] = []

    def __eq__(self, other: object) -> bool:
        self.seen.append(other)
        if isinstance(other, dict):
            other.clear()
        return False


def _forge(
    obj: object,
    field_name: str,
    bad_value: object,
) -> object:
    """Create a shallow forged copy of a frozen slotted dataclass bypassing __post_init__."""
    cls = type(obj)
    forged = object.__new__(cls)
    for fname in cls.__dataclass_fields__:  # type: ignore[attr-defined]
        object.__setattr__(forged, fname, getattr(obj, fname))
    object.__setattr__(forged, field_name, bad_value)
    return forged


class StructuralBehaviorTest(unittest.TestCase):
    def test_integral_domains_and_singleton_zero_divisor_boundary_cases(self) -> None:
        # Finite fields (integral domains) have empty WGamma(R), 1 prime ideal (0) with field localization.
        for prime in (2, 3, 5):
            field_ring = wzd.make_zmod_ring(prime, name=f"F_{prime}")
            res = wzd.analyze_finite_comm_ring(field_ring, category="modular")
            self.assertEqual(res.ring_characteristic, prime)
            self.assertEqual(res.vertex_count, 0)
            self.assertEqual(res.edge_count, 0)
            self.assertEqual(res.part_sizes, ())
            self.assertEqual(res.non_singleton_primes, ())
            self.assertEqual(res.total_prime_ideals, 1)
            self.assertEqual(res.field_localization_primes, 1)
            self.assertEqual(res.minimal_cut_set_count, 0)
            self.assertTrue(res.brute_force_cuts_verified)
            self.assertTrue(res.is_complete_graph)
            self.assertEqual(res.min_degree_delta, 0)
            self.assertEqual(res.vertex_connectivity_kappa, 0)

        # Rings with |Z(R)*| == 1 (K_1): Z/4Z (char 4) and F_2[x]/(x^2) (char 2).
        for ring, cat, expected_char in (
            (wzd.make_zmod_ring(4), "modular", 4),
            (wzd.make_truncated_poly_ring(2, 2), "truncation_power_series", 2),
        ):
            res = wzd.analyze_finite_comm_ring(ring, category=cat)
            self.assertEqual(res.ring_characteristic, expected_char)
            self.assertEqual(res.vertex_count, 1)
            self.assertEqual(res.edge_count, 0)
            self.assertEqual(res.part_sizes, (1,))
            self.assertEqual(res.non_singleton_primes, ())
            self.assertEqual(res.total_prime_ideals, 1)
            self.assertEqual(res.field_localization_primes, 0)
            self.assertTrue(res.is_complete_graph)
            self.assertTrue(res.brute_force_cuts_verified)
            self.assertEqual(res.min_degree_delta, 0)
            self.assertEqual(res.vertex_connectivity_kappa, 0)

    def test_canonical_rings_parts_primes_and_exact_minimal_cut_sets(self) -> None:
        # Z/6Z: WGamma(Z/6Z) = K_{2,1}, parts = {2, 4} and {3}, unique minimal cut {3}.
        z6 = wzd.make_zmod_ring(6)
        g6 = wzd.build_weakly_zero_divisor_graph(z6)
        self.assertEqual(g6.vertices, (2, 3, 4))
        self.assertIs(type(g6.annihilators), tuple)
        self.assertIs(type(g6.adjacency), tuple)
        self.assertEqual(g6.neighbors_of(2), (3,))
        self.assertEqual(g6.neighbors_of(3), (2, 4))
        self.assertEqual(g6.annihilators_of(3), (2, 4))
        with self.assertRaises(ValueError):
            g6.neighbors_of(True)  # type: ignore[arg-type]
        with self.assertRaises(KeyError):
            g6.neighbors_of(0)
        parts6 = wzd.extract_complete_multipartite_parts(g6)
        self.assertEqual(parts6, ((2, 4), (3,)))
        cuts6, kappa6 = wzd.find_minimal_vertex_cut_sets_bruteforce(g6)
        self.assertEqual(cuts6, ((3,),))
        self.assertEqual(kappa6, 1)
        res6 = wzd.analyze_finite_comm_ring(z6, category="modular")
        self.assertEqual(len(res6.non_singleton_primes), 1)
        self.assertEqual(res6.non_singleton_primes[0].part, (2, 4))
        self.assertEqual(res6.non_singleton_primes[0].prime_ideal, (0, 2, 4))
        self.assertEqual(res6.total_prime_ideals, 2)
        self.assertEqual(res6.field_localization_primes, 2)

        # Z/15Z: WGamma(Z/15Z) = K_{4,2} has TWO inclusion-minimal cut sets of DIFFERENT sizes (2 and 4).
        z15 = wzd.make_zmod_ring(15)
        g15 = wzd.build_weakly_zero_divisor_graph(z15)
        parts15 = wzd.extract_complete_multipartite_parts(g15)
        self.assertEqual(parts15, ((3, 6, 9, 12), (5, 10)))
        cuts15, kappa15 = wzd.find_minimal_vertex_cut_sets_bruteforce(g15)
        self.assertEqual(cuts15, ((3, 6, 9, 12), (5, 10)))
        self.assertEqual(kappa15, 2)
        res15 = wzd.analyze_finite_comm_ring(z15, category="modular")
        self.assertEqual(res15.minimal_cut_set_count, 2)
        self.assertEqual(res15.vertex_connectivity_kappa, 2)
        self.assertEqual(res15.min_degree_delta, 2)

        # F_2 x F_5: star graph K_{1,4}, kappa = delta = 1.
        f2 = wzd.make_zmod_ring(2, name="F_2")
        f5 = wzd.make_zmod_ring(5, name="F_5")
        f2_f5 = wzd.make_direct_product_ring((f2, f5), name="F_2 x F_5")
        res_star = wzd.analyze_finite_comm_ring(f2_f5, category="product")
        self.assertEqual(res_star.part_sizes, (4, 1))
        self.assertEqual(res_star.edge_count, 4)
        self.assertEqual(res_star.vertex_connectivity_kappa, 1)
        self.assertEqual(res_star.min_degree_delta, 1)

        # Boolean ring F_2^3: complete graph K_6, 3 field-localization primes each with |H_P| = 1.
        b3 = wzd.make_direct_product_ring((f2, f2, f2), name="F_2^3")
        res_b3 = wzd.analyze_finite_comm_ring(b3, category="boolean")
        self.assertTrue(res_b3.is_complete_graph)
        self.assertEqual(res_b3.part_sizes, (1, 1, 1, 1, 1, 1))
        self.assertEqual(res_b3.total_prime_ideals, 3)
        self.assertEqual(res_b3.field_localization_primes, 3)
        self.assertEqual(res_b3.non_singleton_primes, ())
        self.assertEqual(res_b3.vertex_connectivity_kappa, 5)

        # Mixed Artinian ring F_3 x F_2[x]/(x^2): 2 prime ideals, ONLY 1 has field localization,
        # and H_P (size 2) is strictly smaller than P \ {0} (size 3) because (0, x) is excluded.
        f3 = wzd.make_zmod_ring(3, name="F_3")
        mixed = wzd.make_direct_product_ring(
            (f3, wzd.make_truncated_poly_ring(2, 2)),
            name="F_3 x F_2[x]/(x^2)",
        )
        res_mixed = wzd.analyze_finite_comm_ring(mixed, category="mixed_artinian")
        self.assertEqual(res_mixed.total_prime_ideals, 2)
        self.assertEqual(res_mixed.field_localization_primes, 1)
        self.assertEqual(len(res_mixed.non_singleton_primes), 1)
        rec = res_mixed.non_singleton_primes[0]
        self.assertEqual(len(rec.part), 2)
        self.assertEqual(len(rec.prime_ideal), 4)
        self.assertEqual(res_mixed.vertex_connectivity_kappa, 5)

        # Z/36Z: 2 minimal primes, neither has field localization -> complete graph K_23.
        res36 = wzd.analyze_finite_comm_ring(wzd.make_zmod_ring(36), category="modular")
        self.assertEqual(res36.total_prime_ideals, 2)
        self.assertEqual(res36.field_localization_primes, 0)
        self.assertTrue(res36.is_complete_graph)
        self.assertEqual(res36.vertex_connectivity_kappa, 22)

        # F_3^3: 3 minimal primes, all field localizations, 3 equal max parts of size 4.
        res_f3_3 = wzd.analyze_finite_comm_ring(
            wzd.make_direct_product_ring((f3, f3, f3), name="F_3^3"),
            category="product",
        )
        self.assertEqual(res_f3_3.part_sizes, (4, 4, 4, 1, 1, 1, 1, 1, 1))
        self.assertEqual(res_f3_3.total_prime_ideals, 3)
        self.assertEqual(res_f3_3.field_localization_primes, 3)
        self.assertEqual(len(res_f3_3.non_singleton_primes), 3)
        self.assertEqual(res_f3_3.vertex_connectivity_kappa, 14)

    def test_direct_product_ring_handles_comma_colliding_element_labels(self) -> None:
        # Blocker 4 regression: ("a", "a,b") x ("b,c", "c") collides under naive "(a,b)" formatting
        # because both ("a", "b,c") and ("a,b", "c") produce "(a,b,c)".
        add2 = ((0, 1), (1, 0))
        mul2 = ((0, 0), (0, 1))
        r1 = wzd.FiniteCommRing("R1", ("a", "a,b"), add2, mul2, zero=0, one=1)
        r2 = wzd.FiniteCommRing("R2", ("b,c", "c"), add2, mul2, zero=0, one=1)
        prod = wzd.make_direct_product_ring((r1, r2), name="comma_product")
        self.assertEqual(prod.order, 4)
        self.assertEqual(len(set(prod.elements)), 4)
        res = wzd.analyze_finite_comm_ring(prod, category="product")
        self.assertEqual(res.ring_order, 4)
        self.assertEqual(res.ring_characteristic, 2)
        self.assertEqual(res.vertex_count, 2)
        self.assertEqual(res.part_sizes, (1, 1))
        self.assertEqual(res.vertex_connectivity_kappa, 1)
        self.assertEqual(res.min_degree_delta, 1)

        # 3-factor product with commas, quotes, and parentheses also succeeds cleanly.
        r3 = wzd.FiniteCommRing("R3", ("'x',)", "(y,z)"), add2, mul2, zero=0, one=1)
        prod3 = wzd.make_direct_product_ring((r1, r2, r3), name="comma_product_3")
        self.assertEqual(prod3.order, 8)
        self.assertEqual(len(set(prod3.elements)), 8)
        res3 = wzd.analyze_finite_comm_ring(prod3, category="boolean")
        self.assertEqual(res3.vertex_count, 6)
        self.assertEqual(res3.vertex_connectivity_kappa, 5)


class TamperingAndStaticAuditTest(unittest.TestCase):
    def test_no_assert_no_float_and_no_mappingproxy_in_verifier(self) -> None:
        source_path = pathlib.Path(wzd.__file__).resolve()
        source_text = source_path.read_text(encoding="utf-8")
        tree = ast.parse(source_text)
        assert_nodes = [node for node in ast.walk(tree) if isinstance(node, ast.Assert)]
        float_nodes = [
            node
            for node in ast.walk(tree)
            if isinstance(node, ast.Constant) and type(node.value) is float
        ]
        mapping_proxy_refs = [
            node
            for node in ast.walk(tree)
            if (isinstance(node, ast.Name) and node.id == "MappingProxyType")
            or (
                isinstance(node, ast.ImportFrom)
                and any(alias.name == "MappingProxyType" for alias in node.names)
            )
        ]
        self.assertEqual(assert_nodes, [], "Verifier must contain zero assert statements")
        self.assertEqual(float_nodes, [], "Verifier must contain zero float literals")
        self.assertEqual(
            mapping_proxy_refs,
            [],
            "Verifier must not import or use MappingProxyType",
        )

        # Every verifier dataclass must be slotted (no __dict__, cannot shadow __post_init__).
        for cls in (
            wzd.FiniteCommRing,
            wzd.WeaklyZeroDivisorGraph,
            wzd.NonSingletonPrimeRecord,
            wzd.RingConnectivityResult,
            wzd.FiniteRingSuiteReport,
            wzd.FullVerificationReport,
        ):
            self.assertTrue(hasattr(cls, "__slots__"), f"{cls.__name__} must use slots=True")

        z6 = wzd.make_zmod_ring(6)
        self.assertFalse(hasattr(z6, "__dict__"))
        with self.assertRaises(AttributeError):
            object.__setattr__(z6, "__post_init__", lambda: None)

        # _require_condition raises VerificationFailure even under python3 -O.
        with self.assertRaises(wzd.VerificationFailure):
            wzd._require_condition(False, "deliberate verification failure")

    def test_rejects_non_complete_multipartite_graphs_and_tampered_cuts(self) -> None:
        # Path graph P_4 (1-2-3-4) is NOT complete multipartite: non-adjacency is not transitive.
        path_graph = wzd.WeaklyZeroDivisorGraph(
            ring_name="synthetic_P4",
            ring_order=5,
            vertices=(1, 2, 3, 4),
            annihilators=((1, (1,)), (2, (2,)), (3, (3,)), (4, (4,))),
            adjacency=((1, (2,)), (2, (1, 3)), (3, (2, 4)), (4, (3,))),
        )
        with self.assertRaises(wzd.VerificationFailure):
            wzd.extract_complete_multipartite_parts(path_graph)

        # Brute-force cut finder still works on general graphs like P_4 (cuts {2} and {3}, kappa=1).
        p4_cuts, p4_kappa = wzd.find_minimal_vertex_cut_sets_bruteforce(path_graph)
        self.assertEqual(p4_cuts, ((2,), (3,)))
        self.assertEqual(p4_kappa, 1)

        # 5-cycle C_5 is also NOT complete multipartite.
        cycle_graph = wzd.WeaklyZeroDivisorGraph(
            ring_name="synthetic_C5",
            ring_order=6,
            vertices=(1, 2, 3, 4, 5),
            annihilators=((1, (1,)), (2, (2,)), (3, (3,)), (4, (4,)), (5, (5,))),
            adjacency=(
                (1, (2, 5)),
                (2, (1, 3)),
                (3, (2, 4)),
                (4, (3, 5)),
                (5, (1, 4)),
            ),
        )
        with self.assertRaises(wzd.VerificationFailure):
            wzd.extract_complete_multipartite_parts(cycle_graph)

        # Cut-set tampering on Z/15Z.
        z15 = wzd.make_zmod_ring(15)
        g15 = wzd.build_weakly_zero_divisor_graph(z15)
        # Valid minimal cut sets pass.
        wzd.verify_cut_set_inclusion_minimality(g15, (5, 10))
        wzd.verify_cut_set_inclusion_minimality(g15, (3, 6, 9, 12))
        # Non-disconnecting set fails.
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_cut_set_inclusion_minimality(g15, (5,))
        # Non-minimal superset fails (removing 3 still leaves {5, 10} disconnected).
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_cut_set_inclusion_minimality(g15, (3, 5, 10))
        # Subset leaving < 2 vertices fails.
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_cut_set_inclusion_minimality(g15, (3, 5, 6, 9, 10))

    def test_rejects_tampered_parts_and_mismatched_ring_graph_in_prime_correspondence(self) -> None:
        z6 = wzd.make_zmod_ring(6)
        g6 = wzd.build_weakly_zero_divisor_graph(z6)
        # Merged parts (2, 3) have different P_x.
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z6, g6, ((2, 3), (4,)))
        # Omitted non-singleton part breaks bijection with Spec(Z/6Z).
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z6, g6, ((2,), (3,), (4,)))

        # Shrunken non-singleton part in Z/10Z fails C == H_{P_x}.
        z10 = wzd.make_zmod_ring(10)
        g10 = wzd.build_weakly_zero_divisor_graph(z10)
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z10, g10, ((2, 4), (6,), (8,), (5,)))

        # Merged singletons in Z/8Z fail multiplicative closure of S_x = ann(x)*.
        z8 = wzd.make_zmod_ring(8)
        g8 = wzd.build_weakly_zero_divisor_graph(z8)
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z8, g8, ((2, 4), (6,)))

        # Mismatched ring and graph fail _verify_graph_matches_ring.
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z6, g8, ((2, 4), (3,)))
        with self.assertRaises(wzd.VerificationFailure):
            wzd.compute_hp_set(z6, g8, (0, 2, 4))

        # Blocker 1 regression (a): replacing Z/6Z's K_{1,2} adjacency with K_3 (same vertices
        # and exact same annihilators!) MUST be rejected by verify_prime_ideal_correspondence
        # and compute_hp_set.
        forged_k3_z6 = wzd.WeaklyZeroDivisorGraph(
            ring_name=g6.ring_name,
            ring_order=g6.ring_order,
            vertices=g6.vertices,
            annihilators=g6.annihilators,
            adjacency=((2, (3, 4)), (3, (2, 4)), (4, (2, 3))),
        )
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z6, forged_k3_z6, ((2, 4), (3,)))
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z6, forged_k3_z6, ((2,), (3,), (4,)))
        with self.assertRaises(wzd.VerificationFailure):
            wzd.compute_hp_set(z6, forged_k3_z6, (0, 2, 4))

        # Blocker 1 regression (b): dropping singleton part (3,), duplicating (3,), or replacing
        # (3,) with non-vertex (0,) or (1,) MUST all be rejected.
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z6, g6, ((2, 4),))
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z6, g6, ((2, 4), (3,), (3,)))
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z6, g6, ((2, 4), (0,)))
        with self.assertRaises(wzd.VerificationFailure):
            wzd.verify_prime_ideal_correspondence(z6, g6, ((2, 4), (1,)))

        # Round-2 regression: SpoofedParts(list), plain list, and tuple subclass MUST be rejected.
        with self.assertRaises(ValueError):
            wzd.verify_prime_ideal_correspondence(z6, g6, SpoofedParts([(2, 4), (3,)]))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            wzd.verify_prime_ideal_correspondence(z6, g6, [(2, 4), (3,)])  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            wzd.verify_prime_ideal_correspondence(z6, g6, ([2, 4], (3,)))  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            wzd.verify_prime_ideal_correspondence(z6, g6, SpoofedTuple(((2, 4), (3,))))
        with self.assertRaises(ValueError):
            wzd.compute_hp_set(z6, g6, [0, 2, 4])  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            wzd.is_field_localization_prime(z6, [0, 2, 4])  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            wzd.verify_cut_set_inclusion_minimality(g6, [3])  # type: ignore[arg-type]

        # Valid partition with reordered parts still passes and returns canonical records.
        reordered_recs, total_p6, field_p6 = wzd.verify_prime_ideal_correspondence(
            z6,
            g6,
            ((3,), (2, 4)),
        )
        self.assertEqual(len(reordered_recs), 1)
        self.assertEqual(reordered_recs[0].part, (2, 4))
        self.assertEqual(total_p6, 2)
        self.assertEqual(field_p6, 2)

        # Non-prime ideal passed to is_field_localization_prime raises VerificationFailure.
        with self.assertRaises(wzd.VerificationFailure):
            wzd.is_field_localization_prime(z6, (0,))
        with self.assertRaises(wzd.VerificationFailure):
            wzd.is_field_localization_prime(z6, (0, 1, 2, 3, 4, 5))


class TOCTOUAndRingAxiomValidationTest(unittest.TestCase):
    def test_toctou_fresh_copy_and_forged_ring_rejection(self) -> None:
        z6 = wzd.make_zmod_ring(6)
        copied = wzd.validate_finite_comm_ring(z6)
        self.assertIsNot(copied, z6)
        self.assertEqual(copied, z6)

        # Subclass of FiniteCommRing is rejected.
        sub_ring = object.__new__(RingSubclass)
        for fname in wzd.FiniteCommRing.__dataclass_fields__:
            object.__setattr__(sub_ring, fname, getattr(z6, fname))
        with self.assertRaises(ValueError):
            wzd.validate_finite_comm_ring(sub_ring)

        # Forged FiniteCommRing with mutable list tables is rejected.
        forged_list_add = _forge(
            z6,
            "add_table",
            [list(row) for row in z6.add_table],
        )
        with self.assertRaises(ValueError):
            wzd.validate_finite_comm_ring(forged_list_add)
        with self.assertRaises(ValueError):
            wzd.build_weakly_zero_divisor_graph(forged_list_add)  # type: ignore[arg-type]

        forged_list_row = _forge(
            z6,
            "mul_table",
            (list(z6.mul_table[0]),) + z6.mul_table[1:],
        )
        with self.assertRaises(ValueError):
            wzd.validate_finite_comm_ring(forged_list_row)

        # Forged FiniteCommRing with broken multiplication table is rejected.
        bad_mul = list(list(row) for row in z6.mul_table)
        bad_mul[2][3] = 1  # breaks commutativity and associativity
        forged_bad_mul = _forge(
            z6,
            "mul_table",
            tuple(tuple(row) for row in bad_mul),
        )
        with self.assertRaises(ValueError):
            wzd.validate_finite_comm_ring(forged_bad_mul)

        # Forged WeaklyZeroDivisorGraph with dict, MappingProxyType, or subclass is rejected.
        g6 = wzd.build_weakly_zero_divisor_graph(z6)
        copied_g = wzd.validate_weakly_zero_divisor_graph(g6)
        self.assertIsNot(copied_g, g6)
        for bad_adj in (
            dict(g6.adjacency),
            MappingProxyType(dict(g6.adjacency)),
            MappingProxyType(SpoofedItemsDict(g6.adjacency)),
            MappingProxyType(ShrinkWhileIteratingDict(g6.adjacency)),
            list(g6.adjacency),
        ):
            forged_mut_graph = _forge(g6, "adjacency", bad_adj)
            with self.assertRaises(ValueError):
                wzd.validate_weakly_zero_divisor_graph(forged_mut_graph)
            with self.assertRaises(ValueError):
                wzd.WeaklyZeroDivisorGraph(
                    ring_name=g6.ring_name,
                    ring_order=g6.ring_order,
                    vertices=g6.vertices,
                    annihilators=g6.annihilators,
                    adjacency=bad_adj,  # type: ignore[arg-type]
                )
        sub_graph = object.__new__(GraphSubclass)
        for fname in wzd.WeaklyZeroDivisorGraph.__dataclass_fields__:
            object.__setattr__(sub_graph, fname, getattr(g6, fname))
        with self.assertRaises(ValueError):
            wzd.validate_weakly_zero_divisor_graph(sub_graph)

        # Missing attributes on forged dataclasses raise ValueError (never AttributeError).
        with self.assertRaises(ValueError):
            wzd.validate_finite_comm_ring(object.__new__(wzd.FiniteCommRing))
        with self.assertRaises(ValueError):
            wzd.validate_weakly_zero_divisor_graph(object.__new__(wzd.WeaklyZeroDivisorGraph))
        with self.assertRaises(ValueError):
            wzd._validate_full_verification_report(object.__new__(wzd.FullVerificationReport))

        # Round-2 regression: == EvilEqProbe() on graph.adjacency and graph.annihilators
        # only ever sees pure immutable tuples (never a mutable dict) and cannot mutate anything.
        probe = EvilEqProbe()
        self.assertFalse(copied_g.adjacency == probe)
        self.assertFalse(copied_g.annihilators == probe)
        self.assertEqual(len(probe.seen), 2)
        self.assertIs(type(probe.seen[0]), tuple)
        self.assertIs(type(probe.seen[1]), tuple)
        self.assertEqual(copied_g, g6)

        # Blocker 3 Gap B regression (Ring validation TOCTOU): swapping add_table/mul_table
        # from tuple to list mid-validation MUST NOT leak a mutable table into the returned copy,
        # because validate_finite_comm_ring reads every C slot consecutively via
        # object.__getattribute__ before any type checks and never touches raw again.
        z6_target = wzd.validate_finite_comm_ring(z6)
        orig_verify_axioms = wzd._verify_comm_ring_axioms

        def _mutating_verify_axioms(add_t, mul_t, zero_i, one_i):
            object.__setattr__(z6_target, "add_table", [list(r) for r in add_t])
            object.__setattr__(z6_target, "mul_table", [list(r) for r in mul_t])
            return orig_verify_axioms(add_t, mul_t, zero_i, one_i)

        with mock.patch.object(
            wzd,
            "_verify_comm_ring_axioms",
            side_effect=_mutating_verify_axioms,
        ):
            isolated = wzd.validate_finite_comm_ring(z6_target)

        self.assertIsNot(isolated, z6_target)
        self.assertIs(type(isolated.add_table), tuple)
        self.assertIs(type(isolated.mul_table), tuple)
        self.assertTrue(all(type(row) is tuple for row in isolated.add_table))
        self.assertTrue(all(type(row) is tuple for row in isolated.mul_table))
        self.assertEqual(isolated, z6)
        # And now that z6_target itself holds lists, re-validating z6_target MUST fail.
        with self.assertRaises(ValueError):
            wzd.validate_finite_comm_ring(z6_target)

    def test_ring_axiom_failures_are_rejected(self) -> None:
        # Base valid F_2 tables.
        elems2 = ("0", "1")
        add2 = ((0, 1), (1, 0))
        mul2 = ((0, 0), (0, 1))

        # zero == one rejected.
        with self.assertRaises(ValueError):
            wzd.FiniteCommRing("bad", elems2, add2, mul2, zero=0, one=0)

        # Single-element ring rejected.
        with self.assertRaises(ValueError):
            wzd.FiniteCommRing("tiny", ("0",), ((0,),), ((0,),), zero=0, one=0)

        # Duplicate element labels rejected.
        with self.assertRaises(ValueError):
            wzd.FiniteCommRing("dup", ("0", "0"), add2, mul2, zero=0, one=1)

        # Non-commutative addition rejected.
        elems3 = ("0", "1", "2")
        add3_noncomm = ((0, 1, 2), (1, 2, 0), (2, 1, 0))
        mul3 = ((0, 0, 0), (0, 1, 2), (0, 2, 1))
        with self.assertRaises(ValueError):
            wzd.FiniteCommRing("noncomm_add", elems3, add3_noncomm, mul3, zero=0, one=1)

        # Missing additive inverse (idempotent monoid {0, 1} with 1+1=1) rejected.
        with self.assertRaises(ValueError):
            wzd.FiniteCommRing("no_inv", elems2, ((0, 1), (1, 1)), mul2, zero=0, one=1)

        # Broken multiplicative identity rejected.
        with self.assertRaises(ValueError):
            wzd.FiniteCommRing("no_one", elems2, add2, ((0, 0), (0, 0)), zero=0, one=1)

        # Non-commutative multiplication rejected (left-zero semigroup on {1,2} extended).
        # Build a 4-element table where mul is non-commutative on (2, 3).
        z4 = wzd.make_zmod_ring(4)
        noncomm_mul = [list(row) for row in z4.mul_table]
        noncomm_mul[2][3] = 0
        with self.assertRaises(ValueError):
            wzd.FiniteCommRing(
                "noncomm_mul",
                z4.elements,
                z4.add_table,
                tuple(tuple(r) for r in noncomm_mul),
                zero=0,
                one=1,
            )

        # Broken distributivity (commutative mul with 1*x=x and 0*x=0, but 2*2=1 mod 3 broken -> 2*2=2).
        add3 = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
        mul3_nodist = ((0, 0, 0), (0, 1, 2), (0, 2, 2))
        with self.assertRaises(ValueError):
            wzd.FiniteCommRing("nodist", elems3, add3, mul3_nodist, zero=0, one=1)

        # Non-associative commutative multiplication (0*x=0, 1*x=x, on Z/4Z set 2*2=2, 2*3=2, 3*3=1 -> check (2*2)*3 vs 2*(2*3)).
        # Better: explicit table on 4 elements with add = Z/4Z, mul(0,x)=0, mul(1,x)=x, mul(2,2)=2, mul(2,3)=0, mul(3,3)=2:
        # (2*3)*3 = 0*3 = 0, but 2*(3*3) = 2*2 = 2!
        mul4_nonassoc = (
            (0, 0, 0, 0),
            (0, 1, 2, 3),
            (0, 2, 2, 0),
            (0, 3, 0, 2),
        )
        with self.assertRaises(ValueError):
            wzd.FiniteCommRing("nonassoc_mul", z4.elements, z4.add_table, mul4_nonassoc, zero=0, one=1)

        # Graph axioms: self-loop and asymmetry rejected.
        with self.assertRaises(ValueError):
            wzd.WeaklyZeroDivisorGraph(
                ring_name="self_loop",
                ring_order=4,
                vertices=(2,),
                annihilators=((2, (2,)),),
                adjacency=((2, (2,)),),
            )
        with self.assertRaises(ValueError):
            wzd.WeaklyZeroDivisorGraph(
                ring_name="asym",
                ring_order=6,
                vertices=(2, 3),
                annihilators=((2, (3,)), (3, (2,))),
                adjacency=((2, (3,)), (3, ())),
            )


class AdversarialBoundaryValidationTest(unittest.TestCase):
    def test_rejects_bool_int_subclass_int_enum_and_str_subclass(self) -> None:
        evil_int = BrokenOrderInt(2)
        for bad_int in (True, False, evil_int, SampleIntEnum.TWO, 2.0, "2", None):
            with self.assertRaises(ValueError):
                wzd.require_strict_int(bad_int, "val")
            with self.assertRaises(ValueError):
                wzd.is_prime_int(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                wzd.require_prime(bad_int)
            with self.assertRaises(ValueError):
                wzd.make_zmod_ring(bad_int)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                wzd.make_truncated_poly_ring(bad_int, 2)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                wzd.make_truncated_poly_ring(2, bad_int)  # type: ignore[arg-type]

        for bad_bool in (0, 1, evil_int, "True", None):
            with self.assertRaises(ValueError):
                wzd.require_strict_bool(bad_bool, "flag")

        for bad_str in ("", EvilStr("Z/4Z"), b"Z/4Z", 42, None):
            with self.assertRaises(ValueError):
                wzd.require_strict_str(bad_str, "name")
        for bad_explicit_name in ("", EvilStr("Z/4Z"), b"Z/4Z", 42):
            with self.assertRaises(ValueError):
                wzd.make_zmod_ring(4, name=bad_explicit_name)  # type: ignore[arg-type]
        self.assertEqual(wzd.make_zmod_ring(4, name=None).name, "Z/4Z")

        for non_prime in (-5, 0, 1, 4, 6, 9, 15, 25):
            with self.assertRaises(ValueError):
                wzd.require_prime(non_prime)
            with self.assertRaises(ValueError):
                wzd.make_truncated_poly_ring(non_prime, 2)

        for bad_mod in (-2, 0, 1):
            with self.assertRaises(ValueError):
                wzd.make_zmod_ring(bad_mod)
        for bad_deg in (-1, 0, 1):
            with self.assertRaises(ValueError):
                wzd.make_truncated_poly_ring(2, bad_deg)

    def test_rejects_mappings_sets_strings_ragged_empty_and_bad_downsets(self) -> None:
        f2 = wzd.make_zmod_ring(2, name="F_2")
        bad_containers = (
            "01",
            b"01",
            bytearray(b"01"),
            memoryview(b"01"),
            [(0, 1), (1, 0)],
            SpoofedTuple(((0, 1), (1, 0))),
            SpoofedParts([(0, 1), (1, 0)]),
            {0: (0, 1), 1: (1, 0)},
            MappingProxyType({0: (0, 1), 1: (1, 0)}),
            UserDict({0: (0, 1), 1: (1, 0)}),
            SubclassDict({0: (0, 1), 1: (1, 0)}),
            {(0, 1), (1, 0)},
            frozenset(((0, 1), (1, 0))),
            TypeErrorList([(0, 1), (1, 0)]),
            NotImplementedList([(0, 1), (1, 0)]),
            42,
            None,
        )
        for container in bad_containers:
            with self.assertRaises(ValueError):
                wzd.require_strict_tuple(container, "seq")
            with self.assertRaises(ValueError):
                wzd.FiniteCommRing("bad", ("0", "1"), container, ((0, 0), (0, 1)), 0, 1)  # type: ignore[arg-type]
            with self.assertRaises(ValueError):
                wzd.make_direct_product_ring(container)  # type: ignore[arg-type]

        # Empty, ragged, non-square, out-of-range, and trailing bad entry tables.
        for bad_table in (
            (),
            ((),),
            ((0, 1), ()),
            ((0, 1), (1,)),
            ((0, 1), (1, 0, 0)),
            ((0, 1), (1, 2)),
            ((0, 1), (1, -1)),
            ((0, 1), (1, True)),
            ((0, 1), (1, BrokenOrderInt(0))),
            ((0, 1), (1, 0), (0, 1)),
        ):
            with self.assertRaises(ValueError):
                wzd.FiniteCommRing("bad", ("0", "1"), bad_table, ((0, 0), (0, 1)), 0, 1)  # type: ignore[arg-type]

        # Empty direct product rejected.
        with self.assertRaises(ValueError):
            wzd.make_direct_product_ring(())
        # Set of factors rejected.
        with self.assertRaises(ValueError):
            wzd.make_direct_product_ring({f2})  # type: ignore[arg-type]

        # Invalid monomial ideal downsets rejected.
        with self.assertRaises(ValueError):
            wzd.make_monomial_ideal_quotient_ring(2, (), "empty")
        with self.assertRaises(ValueError):
            wzd.make_monomial_ideal_quotient_ring(2, ((1, 0),), "no_const")
        with self.assertRaises(ValueError):
            wzd.make_monomial_ideal_quotient_ring(2, ((0, 0), (2, 0)), "not_downset")
        with self.assertRaises(ValueError):
            wzd.make_monomial_ideal_quotient_ring(2, ((0, 0), (0, 0)), "dup_exp")
        with self.assertRaises(ValueError):
            wzd.make_monomial_ideal_quotient_ring(2, ((0, 0), (-1, 0)), "neg_exp")
        with self.assertRaises(ValueError):
            wzd.make_monomial_ideal_quotient_ring(2, ((0, 0), (1,)), "ragged_exp")
        with self.assertRaises(ValueError):
            wzd.make_monomial_ideal_quotient_ring(2, ((0, 0), (True, 0)), "bool_exp")  # type: ignore[arg-type]

        # Brute-force cut enumeration rejects graphs exceeding BRUTE_FORCE_CUT_MAX_VERTICES.
        z24_graph = wzd.build_weakly_zero_divisor_graph(wzd.make_zmod_ring(24))
        with self.assertRaises(ValueError):
            wzd.find_minimal_vertex_cut_sets_bruteforce(z24_graph)


class ReportForgeryAndCLIIntegrationTest(unittest.TestCase):
    def test_report_dataclass_validation_forgery_and_round2_regressions(self) -> None:
        valid = wzd.run_all_verifications()
        validated_full = wzd._validate_full_verification_report(valid)
        self.assertIsNot(validated_full, valid)
        self.assertIsNot(validated_full.core_finite_rings, valid.core_finite_rings)
        self.assertEqual(validated_full, valid)

        validated_cli = wzd._validate_default_cli_report(valid)
        self.assertIsNot(validated_cli, valid)
        self.assertEqual(validated_cli, valid)

        # Direct field corruption via dataclasses.replace is rejected.
        z6_res = valid.core_finite_rings.results[1]  # Z/6Z
        self.assertEqual(z6_res.ring_name, "Z/6Z")
        with self.assertRaises(ValueError):
            replace(z6_res, vertex_connectivity_kappa=2)
        with self.assertRaises(ValueError):
            replace(z6_res, min_degree_delta=2)
        with self.assertRaises(ValueError):
            replace(z6_res, edge_count=99)
        with self.assertRaises(ValueError):
            replace(z6_res, part_sizes=(3,))
        with self.assertRaises(ValueError):
            replace(z6_res, brute_force_cuts_verified=False)
        with self.assertRaises(ValueError):
            replace(z6_res, is_complete_graph=True)
        with self.assertRaises(ValueError):
            replace(z6_res, minimal_cut_set_count=0)
        with self.assertRaises(ValueError):
            replace(z6_res, total_prime_ideals=0)
        with self.assertRaises(ValueError):
            replace(z6_res, total_prime_ideals=999)
        with self.assertRaises(ValueError):
            replace(z6_res, field_localization_primes=0)
        with self.assertRaises(ValueError):
            replace(z6_res, field_localization_primes=999)
        with self.assertRaises(ValueError):
            replace(z6_res, vertex_count=999)
        with self.assertRaises(ValueError):
            replace(z6_res, ring_characteristic=1)
        with self.assertRaises(ValueError):
            replace(z6_res, ring_characteristic=2)  # Cauchy: prime 3 | 6 does not divide 2!
        with self.assertRaises(ValueError):
            replace(z6_res, ring_characteristic=3)  # Cauchy: prime 2 | 6 does not divide 3!
        with self.assertRaises(ValueError):
            replace(z6_res, ring_characteristic=5)
        with self.assertRaises(ValueError):
            replace(z6_res, ring_characteristic=12)
        with self.assertRaises(ValueError):
            replace(z6_res, ring_characteristic=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            replace(z6_res, square_zero_count=-1)
        with self.assertRaises(ValueError):
            replace(z6_res, square_zero_count=4)  # exceeds vertex_count=3
        with self.assertRaises(ValueError):
            replace(z6_res, square_zero_count=True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            replace(z6_res, category="unknown_category")
        with self.assertRaises(ValueError):
            replace(z6_res, category=EvilStr("modular"))

        # Blocker 2 & Round-2 regressions: impossible ring reports MUST be rejected.
        # (a) Ring of order 2 (F_2) with vertex_count=1 is impossible (0 and 1 are never in Z(R)*).
        with self.assertRaises(ValueError):
            wzd.RingConnectivityResult(
                ring_name="fake_order2",
                category="modular",
                ring_order=2,
                ring_characteristic=2,
                square_zero_count=0,
                vertex_count=1,
                edge_count=0,
                part_sizes=(1,),
                non_singleton_primes=(),
                total_prime_ideals=1,
                field_localization_primes=0,
                minimal_cut_set_count=0,
                brute_force_cuts_verified=True,
                is_complete_graph=True,
                min_degree_delta=0,
                vertex_connectivity_kappa=0,
            )
        # (b) Ring of prime order 3 (F_3) with vertex_count=1 is impossible.
        with self.assertRaises(ValueError):
            wzd.RingConnectivityResult(
                ring_name="fake_order3",
                category="modular",
                ring_order=3,
                ring_characteristic=3,
                square_zero_count=0,
                vertex_count=1,
                edge_count=0,
                part_sizes=(1,),
                non_singleton_primes=(),
                total_prime_ideals=1,
                field_localization_primes=0,
                minimal_cut_set_count=0,
                brute_force_cuts_verified=True,
                is_complete_graph=True,
                min_degree_delta=0,
                vertex_connectivity_kappa=0,
            )
        # (c) Ring of order 6 with vertex_count=0 is impossible (no finite field of order 6).
        with self.assertRaises(ValueError):
            wzd.RingConnectivityResult(
                ring_name="fake_field6",
                category="modular",
                ring_order=6,
                ring_characteristic=6,
                square_zero_count=0,
                vertex_count=0,
                edge_count=0,
                part_sizes=(),
                non_singleton_primes=(),
                total_prime_ideals=1,
                field_localization_primes=1,
                minimal_cut_set_count=0,
                brute_force_cuts_verified=True,
                is_complete_graph=True,
                min_degree_delta=0,
                vertex_connectivity_kappa=0,
            )
        # (d) Local non-field ring (total_prime_ideals=1, vertex_count=3) cannot have a field localization.
        with self.assertRaises(ValueError):
            wzd.RingConnectivityResult(
                ring_name="fake_local_field",
                category="modular",
                ring_order=8,
                ring_characteristic=8,
                square_zero_count=1,
                vertex_count=3,
                edge_count=3,
                part_sizes=(1, 1, 1),
                non_singleton_primes=(),
                total_prime_ideals=1,
                field_localization_primes=1,
                minimal_cut_set_count=0,
                brute_force_cuts_verified=True,
                is_complete_graph=True,
                min_degree_delta=2,
                vertex_connectivity_kappa=2,
            )
        # (e) Round-2 Cauchy radical regression: (ring_order=6, ring_characteristic=2) and
        #     (ring_order=12, ring_characteristic=4) MUST be rejected!
        with self.assertRaises(ValueError):
            wzd.RingConnectivityResult(
                ring_name="fake_cauchy_6_2",
                category="modular",
                ring_order=6,
                ring_characteristic=2,
                square_zero_count=0,
                vertex_count=3,
                edge_count=3,
                part_sizes=(1, 1, 1),
                non_singleton_primes=(),
                total_prime_ideals=2,
                field_localization_primes=0,
                minimal_cut_set_count=0,
                brute_force_cuts_verified=True,
                is_complete_graph=True,
                min_degree_delta=2,
                vertex_connectivity_kappa=2,
            )
        with self.assertRaises(ValueError):
            wzd.RingConnectivityResult(
                ring_name="fake_cauchy_12_4",
                category="modular",
                ring_order=12,
                ring_characteristic=4,
                square_zero_count=1,
                vertex_count=7,
                edge_count=21,
                part_sizes=(1, 1, 1, 1, 1, 1, 1),
                non_singleton_primes=(),
                total_prime_ideals=2,
                field_localization_primes=0,
                minimal_cut_set_count=0,
                brute_force_cuts_verified=True,
                is_complete_graph=True,
                min_degree_delta=6,
                vertex_connectivity_kappa=6,
            )

        # Blocker 2 regression: forging Z/6Z field_localization_primes=1 (valid generically)
        # MUST be rejected by _validate_default_cli_report.
        tampered_z6_fp = replace(z6_res, field_localization_primes=1)
        tampered_core_fp = replace(
            valid.core_finite_rings,
            results=(valid.core_finite_rings.results[0], tampered_z6_fp)
            + valid.core_finite_rings.results[2:],
        )
        tampered_report_fp = replace(valid, core_finite_rings=tampered_core_fp)
        wzd._validate_full_verification_report(tampered_report_fp)
        with self.assertRaises(ValueError):
            wzd._validate_default_cli_report(tampered_report_fp)

        # Round-2 regression: Z/6Z with forged NonSingletonPrimeRecord(part=(1, 2), prime_ideal=(0, 1, 2))
        # has identical lengths (2, 3, 1), yet MUST be rejected by _validate_default_cli_report!
        forged_prime_rec = wzd.NonSingletonPrimeRecord(
            part=(1, 2),
            prime_ideal=(0, 1, 2),
            annihilator_set_size=1,
            localization_is_field=True,
            is_minimal_prime=True,
            hp_matches_part=True,
        )
        tampered_z6_prime = replace(z6_res, non_singleton_primes=(forged_prime_rec,))
        tampered_core_prime = replace(
            valid.core_finite_rings,
            results=(valid.core_finite_rings.results[0], tampered_z6_prime)
            + valid.core_finite_rings.results[2:],
        )
        tampered_report_prime = replace(valid, core_finite_rings=tampered_core_prime)
        wzd._validate_full_verification_report(tampered_report_prime)
        with self.assertRaises(ValueError):
            wzd._validate_default_cli_report(tampered_report_prime)

        # Blocker 2 regression: renaming F_2[x]/(x^3) (char 2) to "Z/8Z" (char 8) produces a
        # valid generic FullVerificationReport, yet MUST be rejected by _validate_default_cli_report!
        imposter_z8 = wzd.analyze_finite_comm_ring(
            wzd.make_truncated_poly_ring(2, 3, name="Z/8Z"),
            category="modular",
        )
        self.assertEqual(imposter_z8.ring_order, 8)
        self.assertEqual(imposter_z8.ring_characteristic, 2)
        self.assertEqual(valid.core_finite_rings.results[2].ring_name, "Z/8Z")
        self.assertEqual(valid.core_finite_rings.results[2].ring_characteristic, 8)
        swapped_core = replace(
            valid.core_finite_rings,
            results=valid.core_finite_rings.results[:2]
            + (imposter_z8,)
            + valid.core_finite_rings.results[3:],
        )
        swapped_report = replace(valid, core_finite_rings=swapped_core)
        wzd._validate_full_verification_report(swapped_report)
        with self.assertRaises(ValueError):
            wzd._validate_default_cli_report(swapped_report)

        # Round-2 regression: renaming F_2[x]/(x^3) (sq0=1) to "F_2[x,y]/(x^2,xy,y^2)" (sq0=3)
        # has identical order, char, graph, and prime counts, yet MUST be rejected by
        # _validate_default_cli_report via square_zero_count!
        local_idx = 17
        self.assertEqual(valid.core_finite_rings.results[local_idx].ring_name, "F_2[x,y]/(x^2,xy,y^2)")
        self.assertEqual(valid.core_finite_rings.results[local_idx].square_zero_count, 3)
        imposter_local = wzd.analyze_finite_comm_ring(
            wzd.make_truncated_poly_ring(2, 3, name="F_2[x,y]/(x^2,xy,y^2)"),
            category="local_nonreduced",
        )
        self.assertEqual(imposter_local.square_zero_count, 1)
        swapped_local_core = replace(
            valid.core_finite_rings,
            results=valid.core_finite_rings.results[:local_idx]
            + (imposter_local,)
            + valid.core_finite_rings.results[local_idx + 1 :],
        )
        swapped_local_report = replace(valid, core_finite_rings=swapped_local_core)
        wzd._validate_full_verification_report(swapped_local_report)
        with self.assertRaises(ValueError):
            wzd._validate_default_cli_report(swapped_local_report)

        # Forged Z/6Z with total_prime_ideals=999 rejected by both validators.
        forged_z6_primes = _forge(z6_res, "total_prime_ideals", 999)
        forged_core_primes = _forge(
            valid.core_finite_rings,
            "results",
            (valid.core_finite_rings.results[0], forged_z6_primes)
            + valid.core_finite_rings.results[2:],
        )
        forged_report_primes = _forge(
            valid,
            "core_finite_rings",
            forged_core_primes,
        )
        with self.assertRaises(ValueError):
            wzd._validate_full_verification_report(forged_report_primes)
        with self.assertRaises(ValueError):
            wzd._validate_default_cli_report(forged_report_primes)

        # Tampered suite_name rejected by _validate_default_cli_report.
        bad_suite_name_report = replace(
            valid,
            core_finite_rings=replace(valid.core_finite_rings, suite_name="tampered_suite"),
        )
        with self.assertRaises(ValueError):
            wzd._validate_default_cli_report(bad_suite_name_report)

        # NonSingletonPrimeRecord invariants (strictly larger prime_ideal, bool flags).
        rec = z6_res.non_singleton_primes[0]
        with self.assertRaises(ValueError):
            replace(rec, prime_ideal=(2, 4))
        with self.assertRaises(ValueError):
            replace(rec, localization_is_field=False)
        with self.assertRaises(ValueError):
            replace(rec, is_minimal_prime=False)
        with self.assertRaises(ValueError):
            replace(rec, hp_matches_part=False)
        with self.assertRaises(ValueError):
            replace(rec, annihilator_set_size=True)  # type: ignore[arg-type]

        # Round-2 regression: category_counts is a pure canonical nested tuple (no MappingProxyType,
        # no mutable dict backing!), and == EvilEqProbe() cannot mutate anything.
        self.assertIs(type(valid.category_counts), tuple)
        self.assertTrue(
            all(
                type(pair) is tuple and len(pair) == 2 and type(pair[0]) is str and type(pair[1]) is int
                for pair in valid.category_counts
            )
        )
        probe = EvilEqProbe()
        self.assertFalse(validated_full.category_counts == probe)
        self.assertEqual(len(probe.seen), 1)
        self.assertIs(type(probe.seen[0]), tuple)
        self.assertEqual(validated_full.category_counts, valid.category_counts)

        # Passing dict, MappingProxyType, SpoofedItemsDict, ShrinkWhileIteratingDict,
        # list, EvilStr key, or out-of-order pairs for category_counts MUST all be rejected!
        for bad_cats in (
            dict(valid.category_counts),
            MappingProxyType(dict(valid.category_counts)),
            MappingProxyType(SpoofedItemsDict(valid.category_counts)),
            MappingProxyType(ShrinkWhileIteratingDict(valid.category_counts)),
            SubclassDict(valid.category_counts),
            list(valid.category_counts),
            tuple(reversed(valid.category_counts)),
            ((EvilStr("modular"), 13),) + valid.category_counts[1:],
        ):
            with self.assertRaises(ValueError):
                replace(valid, category_counts=bad_cats)  # type: ignore[arg-type]
            forged_bad_cats = _forge(valid, "category_counts", bad_cats)
            with self.assertRaises(ValueError):
                wzd._validate_full_verification_report(forged_bad_cats)

        # Forgery at EVERY nesting depth (bypassing __post_init__ via object.__new__) MUST fail!
        # Depth 4: NonSingletonPrimeRecord -> RingConnectivityResult -> FiniteRingSuiteReport -> FullVerificationReport.
        forged_rec = _forge(rec, "localization_is_field", False)
        forged_z6 = _forge(z6_res, "non_singleton_primes", (forged_rec,))
        forged_core_results = (
            valid.core_finite_rings.results[0],
            forged_z6,
        ) + valid.core_finite_rings.results[2:]
        forged_core = _forge(
            valid.core_finite_rings,
            "results",
            forged_core_results,
        )
        forged_full = _forge(valid, "core_finite_rings", forged_core)
        with self.assertRaises(ValueError):
            wzd._validate_full_verification_report(forged_full)

        # Depth 3: forged kappa != delta on RingConnectivityResult.
        forged_z6_kappa = _forge(z6_res, "vertex_connectivity_kappa", 99)
        forged_core_k = _forge(
            valid.core_finite_rings,
            "results",
            (valid.core_finite_rings.results[0], forged_z6_kappa)
            + valid.core_finite_rings.results[2:],
        )
        forged_full_k = _forge(valid, "core_finite_rings", forged_core_k)
        with self.assertRaises(ValueError):
            wzd._validate_full_verification_report(forged_full_k)

        # Default CLI report validator rejects partial/shrunken suites and reordered suites.
        shrunk_core = wzd.FiniteRingSuiteReport(
            suite_name="core_finite_rings",
            results=(valid.core_finite_rings.results[0],),
            rings_verified=1,
            brute_force_rings_verified=1,
            complete_graphs_count=1,
            non_complete_graphs_count=0,
            total_non_singleton_primes=0,
        )
        shrunk_cats_dict = {cat: 0 for cat in wzd.RING_CATEGORIES}
        shrunk_cats_dict["modular"] = 1
        for res in valid.infinite_family_truncations.results:
            shrunk_cats_dict[res.category] += 1
        shrunk_cats = tuple((cat, shrunk_cats_dict[cat]) for cat in wzd.RING_CATEGORIES)
        partial_core_report = wzd.FullVerificationReport(
            core_finite_rings=shrunk_core,
            infinite_family_truncations=valid.infinite_family_truncations,
            category_counts=shrunk_cats,
        )
        # Valid as a generic FullVerificationReport, but REJECTED by _validate_default_cli_report!
        wzd._validate_full_verification_report(partial_core_report)
        with self.assertRaises(ValueError):
            wzd._validate_default_cli_report(partial_core_report)

        # Reordered core suite rejected by _validate_default_cli_report.
        reordered_core = replace(
            valid.core_finite_rings,
            results=tuple(reversed(valid.core_finite_rings.results)),
        )
        reordered_report = replace(valid, core_finite_rings=reordered_core)
        with self.assertRaises(ValueError):
            wzd._validate_default_cli_report(reordered_report)

        # Partial truncation suite rejected by _validate_default_cli_report.
        shrunk_trunc = wzd.FiniteRingSuiteReport(
            suite_name="infinite_family_truncations",
            results=(valid.infinite_family_truncations.results[0],),
            rings_verified=1,
            brute_force_rings_verified=1,
            complete_graphs_count=0,
            non_complete_graphs_count=1,
            total_non_singleton_primes=1,
        )
        shrunk_trunc_dict = {cat: 0 for cat in wzd.RING_CATEGORIES}
        for res in valid.core_finite_rings.results:
            shrunk_trunc_dict[res.category] += 1
        shrunk_trunc_dict[valid.infinite_family_truncations.results[0].category] += 1
        shrunk_trunc_cats = tuple((cat, shrunk_trunc_dict[cat]) for cat in wzd.RING_CATEGORIES)
        partial_trunc_report = wzd.FullVerificationReport(
            core_finite_rings=valid.core_finite_rings,
            infinite_family_truncations=shrunk_trunc,
            category_counts=shrunk_trunc_cats,
        )
        with self.assertRaises(ValueError):
            wzd._validate_default_cli_report(partial_trunc_report)

        # Non-report rejected by top-level validator.
        with self.assertRaises(ValueError):
            wzd._validate_full_verification_report("not a report")

    def test_full_suite_counts_and_cli_execution(self) -> None:
        report = wzd.run_all_verifications()
        self.assertEqual(report.core_finite_rings.rings_verified, 20)
        self.assertEqual(report.core_finite_rings.brute_force_rings_verified, 15)
        self.assertEqual(report.core_finite_rings.complete_graphs_count, 8)
        self.assertEqual(report.core_finite_rings.non_complete_graphs_count, 12)
        self.assertEqual(report.core_finite_rings.total_non_singleton_primes, 19)

        self.assertEqual(report.infinite_family_truncations.rings_verified, 13)
        self.assertEqual(report.infinite_family_truncations.brute_force_rings_verified, 10)
        self.assertEqual(report.infinite_family_truncations.complete_graphs_count, 8)
        self.assertEqual(report.infinite_family_truncations.non_complete_graphs_count, 5)
        self.assertEqual(report.infinite_family_truncations.total_non_singleton_primes, 6)

        # Blocker 5 check: F_2[x,y]/(x^2,xy,y^3) is categorized as a finite truncation of the
        # infinite embedded-prime ring F_2[x,y]/(x^2,xy), with 1 minimal prime (Artinian dim 0).
        emb_trunc = report.infinite_family_truncations.results[-1]
        self.assertEqual(emb_trunc.ring_name, "F_2[x,y]/(x^2,xy,y^3)")
        self.assertEqual(emb_trunc.category, "truncation_embedded_prime")
        self.assertEqual(emb_trunc.ring_order, 16)
        self.assertEqual(emb_trunc.ring_characteristic, 2)
        self.assertEqual(emb_trunc.total_prime_ideals, 1)
        self.assertEqual(emb_trunc.field_localization_primes, 0)
        self.assertTrue(emb_trunc.is_complete_graph)
        self.assertEqual(emb_trunc.vertex_connectivity_kappa, 6)

        for suite in (report.core_finite_rings, report.infinite_family_truncations):
            for res in suite.results:
                self.assertEqual(res.vertex_connectivity_kappa, res.min_degree_delta)

        buffer = io.StringIO()
        with redirect_stdout(buffer):
            exit_code = wzd.main()
        self.assertEqual(exit_code, 0)
        output = buffer.getvalue()
        self.assertIn("Core finite commutative rings (20 rings, 15 brute-force cut-verified): OK", output)
        self.assertIn("Infinite-ring family finite truncations (13 rings, 10 brute-force cut-verified): OK", output)


if __name__ == "__main__":
    unittest.main()
