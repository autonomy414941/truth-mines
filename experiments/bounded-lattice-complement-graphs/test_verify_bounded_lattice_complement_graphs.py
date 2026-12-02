#!/usr/bin/env python3
"""Unit and adversarial validation tests for verify_bounded_lattice_complement_graphs.py."""

from __future__ import annotations

import ast
from collections import UserDict
from contextlib import redirect_stdout
from dataclasses import is_dataclass
from enum import IntEnum
import io
import pathlib
import sys
from types import MappingProxyType
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import verify_bounded_lattice_complement_graphs as blcg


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


class EvilStr(str):
    """Str subclass to test exact str enforcement."""


class SpoofedTuple(tuple):
    """Tuple subclass to test exact built-in tuple enforcement."""


class TypeErrorList(list):
    """List subclass whose iteration raises TypeError."""

    def __iter__(self):
        raise TypeError("iteration refused")


class NotImplementedList(list):
    """List subclass whose iteration raises NotImplementedError."""

    def __iter__(self):
        raise NotImplementedError("iteration unimplemented")


class SimpleGraphSubclass(blcg.SimpleGraph):
    """Subclass of SimpleGraph to test exact class checks."""


class LatticeSubclass(blcg.FiniteBoundedLattice):
    """Subclass of FiniteBoundedLattice to test exact class checks."""


class ExtractionSubclass(blcg.ComplementGraphExtraction):
    """Subclass of ComplementGraphExtraction to test exact class checks."""


class MacNeilleSubclass(blcg.MacNeilleConstruction):
    """Subclass of MacNeilleConstruction to test exact class checks."""


class RealizationResultSubclass(blcg.RealizationResult):
    """Subclass of RealizationResult to test exact class checks."""


class TriangleFreeResultSubclass(blcg.TriangleFreeObstructionLatticeResult):
    """Subclass of TriangleFreeObstructionLatticeResult to test exact class checks."""


class OrientationResultSubclass(blcg.TransitiveOrientationResult):
    """Subclass of TransitiveOrientationResult to test exact class checks."""


class ReportSubclass(blcg.FullVerificationReport):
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


def _brute_force_has_transitive_orientation(graph: blcg.SimpleGraph) -> bool:
    """Exhaustively check all 2**|E| edge orientations for transitivity (small graphs)."""
    n = graph.order
    edges = [(u, v) for u in range(n) for v in graph.adjacency[u] if u < v]
    m = len(edges)
    for bits in range(1 << m):
        out_masks = [0] * n
        for idx, (u, v) in enumerate(edges):
            if (bits >> idx) & 1:
                out_masks[u] |= 1 << v
            else:
                out_masks[v] |= 1 << u
        transitive = True
        for u in range(n):
            om = out_masks[u]
            for v in range(n):
                if (om >> v) & 1:
                    if (out_masks[v] & om) != out_masks[v]:
                        transitive = False
                        break
            if not transitive:
                break
        if transitive:
            return True
    return False


class StaticAuditTest(unittest.TestCase):
    def test_zero_assert_zero_float_zero_mappingproxy_and_all_dataclasses_slotted(
        self,
    ) -> None:
        source_path = pathlib.Path(blcg.__file__).resolve()
        source_text = source_path.read_text(encoding="utf-8")
        tree = ast.parse(source_text)

        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        float_nodes = [
            n
            for n in ast.walk(tree)
            if isinstance(n, ast.Constant) and type(n.value) is float
        ]
        mapping_proxy_refs = [
            n
            for n in ast.walk(tree)
            if (isinstance(n, ast.Name) and n.id == "MappingProxyType")
            or (
                isinstance(n, ast.ImportFrom)
                and any(alias.name == "MappingProxyType" for alias in n.names)
            )
        ]

        self.assertEqual(assert_nodes, [], "Verifier must contain zero assert statements")
        self.assertEqual(float_nodes, [], "Verifier must contain zero float literals")
        self.assertEqual(
            mapping_proxy_refs,
            [],
            "Verifier must not import or use MappingProxyType",
        )

        # Dynamically discover EVERY dataclass in the module and check slots=True, frozen=True,
        # and zero dict/MappingProxyType field annotations.
        dataclass_classes = [
            obj
            for obj in vars(blcg).values()
            if isinstance(obj, type) and is_dataclass(obj)
        ]
        self.assertEqual(len(dataclass_classes), 8)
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

        b2 = blcg.make_boolean_lattice(2)
        self.assertFalse(hasattr(b2, "__dict__"))
        with self.assertRaises(AttributeError):
            object.__setattr__(b2, "__post_init__", lambda: None)

        # _require_condition must remain active even under python3 -O.
        with self.assertRaises(blcg.VerificationFailure):
            blcg._require_condition(False, "deliberate failure")


class StructuralMathematicsTest(unittest.TestCase):
    def test_c5_three_realizations_including_compact_28_element_lattice(self) -> None:
        c5 = blcg.make_cycle_graph(5, "C_5")

        # 1. Compact non-edge DM lattice: exact 28 elements!
        compact_c = blcg.build_macneille_construction(c5, mode="compact_non_edges")
        self.assertEqual(compact_c.pair_count, 5)
        self.assertEqual(compact_c.poset_order, 17)
        self.assertEqual(compact_c.lattice.order, 28)
        self.assertEqual(
            blcg.verify_master_closure_dichotomy(compact_c), (5, 10, 10, 1)
        )
        ext28 = blcg.extract_complement_graph(compact_c.lattice)
        self.assertEqual(len(ext28.non_extremal_non_isolated_components), 1)
        self.assertEqual(len(ext28.non_extremal_non_isolated_components[0]), 5)
        self.assertEqual(len(ext28.isolated_vertices), 21)
        comp_sub = blcg.induced_subgraph(
            ext28.complement_graph, ext28.non_extremal_non_isolated_components[0]
        )
        self.assertIsNotNone(blcg.find_graph_isomorphism(c5, comp_sub))

        r_compact = blcg.verify_graph_realization(c5, mode="compact_non_edges")
        self.assertEqual(r_compact.lattice_order, 28)
        self.assertEqual(r_compact.isolated_vertex_count, 21)
        self.assertEqual(r_compact.non_extremal_non_isolated_component_sizes, (5,))

        # 2. Unordered all non-adjacent pairs: exact 38 elements.
        r_unord = blcg.verify_graph_realization(c5, mode="unordered_all_non_adj")
        self.assertEqual(r_unord.pair_count, 10)
        self.assertEqual(r_unord.poset_order, 27)
        self.assertEqual(r_unord.lattice_order, 38)
        self.assertEqual(r_unord.isolated_vertex_count, 31)

        # 3. Ordered all non-adjacent pairs (direct Lean match): exact 58 elements.
        r_ord = blcg.verify_graph_realization(c5, mode="ordered_all_non_adj")
        self.assertEqual(r_ord.pair_count, 15)
        self.assertEqual(r_ord.poset_order, 37)
        self.assertEqual(r_ord.lattice_order, 58)
        self.assertEqual(r_ord.isolated_vertex_count, 51)

    def test_universal_vertex_requires_diagonal_witness_when_non_edges_exist(
        self,
    ) -> None:
        # On P_3 (0-1-2), vertex 1 is universal (adjacent to 0 and 2), and (0, 2) is a non-edge.
        # Compact construction includes diagonal (1, 1) -> 2 pairs -> 10-element lattice realizing P_3.
        p3 = blcg.make_path_graph(3, "P_3")
        r_p3 = blcg.verify_graph_realization(p3, mode="compact_non_edges")
        self.assertEqual(r_p3.pair_count, 2)
        self.assertEqual(r_p3.lattice_order, 10)

        # Explicitly build the naive poset omitting (1, 1) (only pair (0, 2)):
        # P = {bot, a02, v0, v1, v2, b02, top} with a02 < v0, v2 < b02 and a02 < b02.
        # Here v1 has NO atom below it and NO coatom above it, so v1 becomes a complement of
        # BOTH a02 and b02 (spurious complement edges outside V!).
        labels = ("bot", "a02", "v0", "v1", "v2", "b02", "top")
        covers = (
            (0, 1),
            (0, 3),
            (1, 2),
            (1, 4),
            (1, 5),
            (2, 5),
            (4, 5),
            (3, 6),
            (5, 6),
        )
        naive_lat = blcg.make_bounded_lattice_from_covers("naive_P3", labels, covers)
        ext = blcg.extract_complement_graph(naive_lat)
        # v1 (index 3) is spuriously complementary to a02 (index 1) AND b02 (index 5)!
        self.assertTrue(naive_lat.is_complement(3, 1))
        self.assertTrue(naive_lat.is_complement(3, 5))
        self.assertEqual(ext.non_extremal_non_isolated_components, ((1, 2, 3, 4, 5),))
        self.assertEqual(ext.isolated_vertices, ())

    def test_disconnected_edgeless_and_complete_graphs_realized_exactly(self) -> None:
        for g, expected_comp_lat_order in (
            (blcg.make_complete_graph(1, "K_1"), 3),
            (blcg.make_complete_graph(2, "K_2"), 4),
            (blcg.make_simple_graph("2K_1", 2, ()), 6),
            (blcg.make_complete_graph(3, "K_3"), 5),
            (blcg.make_simple_graph("K_3 + K_1", 4, ((0, 1), (1, 2), (0, 2))), 12),
            (
                blcg.make_simple_graph(
                    "C_5 + P_2", 7, ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6))
                ),
                54,
            ),
        ):
            res = blcg.verify_graph_realization(g, mode="compact_non_edges")
            self.assertEqual(res.lattice_order, expected_comp_lat_order)
            self.assertTrue(res.master_dichotomy_verified)
            self.assertTrue(res.exact_isomorphism_verified)
            self.assertTrue(res.outside_all_isolated_verified)

    def test_graph_isomorphism_distinguishes_nonisomorphic_regular_graphs(self) -> None:
        # C_6 and 2K_3 are both 2-regular on 6 vertices with 6 edges, yet non-isomorphic.
        c6 = blcg.make_cycle_graph(6, "C_6")
        two_k3 = blcg.make_simple_graph(
            "2K_3", 6, ((0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5))
        )
        self.assertIsNone(blcg.find_graph_isomorphism(c6, two_k3))

        # Relabeled C_5 is isomorphic to C_5.
        c5 = blcg.make_cycle_graph(5, "C_5")
        c5_relabeled = blcg.make_simple_graph(
            "C_5_relabeled", 5, ((0, 2), (2, 4), (4, 1), (1, 3), (3, 0))
        )
        perm = blcg.find_graph_isomorphism(c5, c5_relabeled)
        self.assertIsNotNone(perm)
        assert_perm = perm if perm is not None else ()
        self.assertEqual(len(set(assert_perm)), 5)

    def test_transitive_orientation_matches_exhaustive_brute_force(self) -> None:
        c5 = blcg.make_cycle_graph(5, "C_5")
        c7 = blcg.make_cycle_graph(7, "C_7")
        c4 = blcg.make_cycle_graph(4, "C_4")
        p4 = blcg.make_path_graph(4, "P_4")
        c6 = blcg.make_cycle_graph(6, "C_6")
        comp_c6 = blcg.graph_complement(c6, "overline(C_6)")
        k3 = blcg.make_complete_graph(3, "K_3")

        cases = (
            (c5, False),
            (c7, False),
            (comp_c6, False),
            (c4, True),
            (p4, True),
            (c6, True),
            (k3, True),
        )
        for g, expected in cases:
            bf = _brute_force_has_transitive_orientation(g)
            self.assertEqual(bf, expected, f"Brute force mismatch on {g.name}")
            witness = blcg.find_transitive_orientation(g)
            self.assertEqual(
                witness is not None, expected, f"Backtracker mismatch on {g.name}"
            )

        # Verify obstruction conclusions on C_5, overline(C_7), overline(C_9), and C_4.
        obs_c5 = blcg.verify_target_complement_obstruction(c5)
        self.assertTrue(obs_c5.obstructed_as_full_lattice_complement_graph)
        obs_c7 = blcg.verify_target_complement_obstruction(
            blcg.graph_complement(c7, "overline(C_7)"), "C_7"
        )
        self.assertTrue(obs_c7.obstructed_as_full_lattice_complement_graph)
        obs_c9 = blcg.verify_target_complement_obstruction(
            blcg.graph_complement(blcg.make_cycle_graph(9, "C_9"), "overline(C_9)"),
            "C_9",
        )
        self.assertTrue(obs_c9.obstructed_as_full_lattice_complement_graph)
        ctrl_c4 = blcg.verify_target_complement_obstruction(c4)
        self.assertFalse(ctrl_c4.obstructed_as_full_lattice_complement_graph)
        self.assertTrue(ctrl_c4.complement_admits_transitive_orientation)

    def test_triangle_free_comparability_on_canonical_lattices(self) -> None:
        # Ordinal_L2_L2 realizes C_4 + K_2 with 0 isolated vertices and triangle-free H = 2K_2.
        ord_l2_l2 = blcg.make_bounded_lattice_from_covers(
            "Ordinal_L2_L2",
            ("0", "a1", "a2", "b1", "b2", "1"),
            ((0, 1), (1, 2), (2, 5), (0, 3), (3, 4), (4, 5)),
        )
        ext = blcg.extract_complement_graph(ord_l2_l2)
        self.assertEqual(ext.isolated_vertices, ())
        self.assertEqual(len(ext.non_extremal_non_isolated_components), 1)
        sub_c4 = blcg.induced_subgraph(
            ext.complement_graph, ext.non_extremal_non_isolated_components[0]
        )
        self.assertIsNotNone(
            blcg.find_graph_isomorphism(blcg.make_cycle_graph(4), sub_c4)
        )
        tf_res = blcg.verify_triangle_free_comparability_on_lattice(ord_l2_l2)
        self.assertTrue(tf_res.non_complement_is_triangle_free)
        self.assertTrue(tf_res.non_complement_equals_comparability)

        # B_3 has triangles in H (8 triangles) and Comp strictly smaller than H.
        b3_res = blcg.verify_triangle_free_comparability_on_lattice(
            blcg.make_boolean_lattice(3)
        )
        self.assertFalse(b3_res.non_complement_is_triangle_free)
        self.assertEqual(b3_res.non_complement_triangle_count, 8)
        self.assertFalse(b3_res.non_complement_equals_comparability)

        # 2-element Boolean lattice B_1 (no non-extremal elements).
        b1_res = blcg.verify_triangle_free_comparability_on_lattice(
            blcg.make_boolean_lattice(1)
        )
        self.assertEqual(b1_res.non_extremal_order, 0)
        self.assertTrue(b1_res.non_complement_is_triangle_free)
        self.assertTrue(b1_res.non_complement_equals_comparability)

    def test_product_lattice_handles_pipe_and_comma_colliding_labels(self) -> None:
        # ("a", "a|b") x ("b|c", "c") would collide under naive "(x|y)" formatting.
        le2 = ((1, 1), (0, 1))
        l1 = blcg.make_bounded_lattice_from_le("L1", ("a", "a|b"), le2)
        l2 = blcg.make_bounded_lattice_from_le("L2", ("b|c", "c"), le2)
        prod = blcg.make_product_lattice(l1, l2, name="colliding_prod")
        self.assertEqual(prod.order, 4)
        self.assertEqual(len(set(prod.labels)), 4)


class TamperingDetectionTest(unittest.TestCase):
    def test_rejects_non_lattice_poset_and_corrupted_lattice_tables(self) -> None:
        # 6-element bowtie/crown poset: 0 < a, b < c, d < 1 (no unique join of a, b!).
        bowtie_covers = (
            (0, 1),
            (0, 2),
            (1, 3),
            (1, 4),
            (2, 3),
            (2, 4),
            (3, 5),
            (4, 5),
        )
        with self.assertRaises(blcg.VerificationFailure):
            blcg.make_bounded_lattice_from_covers(
                "bowtie", ("0", "a", "b", "c", "d", "1"), bowtie_covers
            )

        # Poset without unique top (0 < a, 0 < b).
        with self.assertRaises(blcg.VerificationFailure):
            blcg.make_bounded_lattice_from_covers("no_top", ("0", "a", "b"), ((0, 1), (0, 2)))

        b2 = blcg.make_boolean_lattice(2)

        # Non-reflexive le_table.
        bad_refl = ((0, 1, 1, 1), b2.le_table[1], b2.le_table[2], b2.le_table[3])
        with self.assertRaises(blcg.VerificationFailure):
            blcg.FiniteBoundedLattice(
                "bad_refl", b2.labels, bad_refl, b2.join_table, b2.meet_table, 0, 3
            )

        # Non-antisymmetric le_table (1 <= 2 and 2 <= 1).
        bad_anti = (
            b2.le_table[0],
            (0, 1, 1, 1),
            (0, 1, 1, 1),
            b2.le_table[3],
        )
        with self.assertRaises(blcg.VerificationFailure):
            blcg.FiniteBoundedLattice(
                "bad_anti", b2.labels, bad_anti, b2.join_table, b2.meet_table, 0, 3
            )

        # Non-transitive le_table on 3 elements: 0 <= 1 and 1 <= 2, but not 0 <= 2.
        bad_trans_le = ((1, 1, 0), (0, 1, 1), (0, 0, 1))
        with self.assertRaises(blcg.VerificationFailure):
            blcg.make_bounded_lattice_from_le("bad_trans", ("0", "1", "2"), bad_trans_le)

        # Corrupted join_table: join(0, 1) = 3 (common upper bound, NOT least upper bound!).
        bad_join = (
            (0, 3, 2, 3),
            (3, 1, 3, 3),
            b2.join_table[2],
            b2.join_table[3],
        )
        with self.assertRaises(blcg.VerificationFailure):
            blcg.FiniteBoundedLattice(
                "bad_join_not_lub", b2.labels, b2.le_table, bad_join, b2.meet_table, 0, 3
            )

        # Corrupted non-commutative join_table.
        bad_join_nc = (
            (0, 3, 2, 3),
            b2.join_table[1],
            b2.join_table[2],
            b2.join_table[3],
        )
        with self.assertRaises(blcg.VerificationFailure):
            blcg.FiniteBoundedLattice(
                "bad_join_nc", b2.labels, b2.le_table, bad_join_nc, b2.meet_table, 0, 3
            )

        # Corrupted meet_table: meet(1, 3) = 0 (common lower bound, NOT greatest lower bound!).
        bad_meet = (
            b2.meet_table[0],
            (0, 1, 0, 0),
            b2.meet_table[2],
            (0, 0, 2, 3),
        )
        with self.assertRaises(blcg.VerificationFailure):
            blcg.FiniteBoundedLattice(
                "bad_meet_not_glb", b2.labels, b2.le_table, b2.join_table, bad_meet, 0, 3
            )

        # bot_index == top_index rejected.
        with self.assertRaises(ValueError):
            blcg.FiniteBoundedLattice(
                "same_ext", b2.labels, b2.le_table, b2.join_table, b2.meet_table, 0, 0
            )

    def test_rejects_forged_complement_extraction_and_macneille_construction(
        self,
    ) -> None:
        m3 = blcg.make_modular_diamond_lattice(3, "M_3")
        ext = blcg.extract_complement_graph(m3)

        # Forged components.
        forged_ext = _forge(ext, "components", ((0, 1, 2, 3, 4),))
        with self.assertRaises(ValueError):
            blcg.validate_complement_graph_extraction(forged_ext)

        # Forged isolated_vertices.
        forged_iso = _forge(ext, "isolated_vertices", (1,))
        with self.assertRaises(ValueError):
            blcg.validate_complement_graph_extraction(forged_iso)

        # Forged non_extremal_non_isolated_components.
        forged_ne = _forge(ext, "non_extremal_non_isolated_components", ())
        with self.assertRaises(ValueError):
            blcg.validate_complement_graph_extraction(forged_ne)

        # Forged complement_graph where bot is not adjacent to top.
        bad_g = blcg.make_simple_graph("bad_compl", 5, ((1, 2), (2, 3), (1, 3)))
        forged_g = _forge(ext, "complement_graph", bad_g)
        with self.assertRaises(ValueError):
            blcg.validate_complement_graph_extraction(forged_g)

        # Forged MacNeilleConstruction: swap two embedded vertex indices (violates mid(v) bit!).
        c5 = blcg.make_cycle_graph(5, "C_5")
        mc = blcg.build_macneille_construction(c5, mode="compact_non_edges")
        swapped_emb = (mc.embedded_vertex_indices[1], mc.embedded_vertex_indices[0]) + mc.embedded_vertex_indices[2:]
        forged_mc = _forge(mc, "embedded_vertex_indices", swapped_emb)
        with self.assertRaises(ValueError):
            blcg.validate_macneille_construction(forged_mc)

        # Forged lower_layer_mask.
        forged_low = _forge(mc, "lower_layer_mask", mc.lower_layer_mask ^ 2)
        with self.assertRaises(ValueError):
            blcg.validate_macneille_construction(forged_low)

        # Forged element_masks disagreeing with le_table.
        bad_masks = list(mc.element_masks)
        bad_masks[1], bad_masks[2] = bad_masks[2], bad_masks[1]
        forged_masks = _forge(mc, "element_masks", tuple(bad_masks))
        with self.assertRaises(ValueError):
            blcg.validate_macneille_construction(forged_masks)

    def test_rejects_forged_non_cut_diamond_masks_for_compact_k1(self) -> None:
        # Blocker 1 regression: for compact K_1 (poset_order=3: bot < mid(0) < top),
        # the 4-element Boolean diamond B_2 with masks (1, 3, 5, 7) includes the non-cut
        # 5 = {bot, top}. Both validate_macneille_construction and
        # verify_master_closure_dichotomy must reject it.
        k1 = blcg.make_complete_graph(1, "K_1")
        b2 = blcg.make_boolean_lattice(2, "forged_diamond_K1")
        with self.assertRaises(ValueError):
            blcg.MacNeilleConstruction(
                graph_name="K_1",
                target_graph=k1,
                mode="compact_non_edges",
                poset_order=3,
                pair_count=0,
                lattice=b2,
                embedded_vertex_indices=(1,),
                lower_layer_mask=0,
                element_masks=(1, 3, 5, 7),
            )

        # Also bypass __post_init__ via object.__new__ and confirm validators catch it.
        forged = object.__new__(blcg.MacNeilleConstruction)
        object.__setattr__(forged, "graph_name", "K_1")
        object.__setattr__(forged, "target_graph", k1)
        object.__setattr__(forged, "mode", "compact_non_edges")
        object.__setattr__(forged, "poset_order", 3)
        object.__setattr__(forged, "pair_count", 0)
        object.__setattr__(forged, "lattice", b2)
        object.__setattr__(forged, "embedded_vertex_indices", (1,))
        object.__setattr__(forged, "lower_layer_mask", 0)
        object.__setattr__(forged, "element_masks", (1, 3, 5, 7))

        with self.assertRaises(ValueError):
            blcg.validate_macneille_construction(forged)
        with self.assertRaises(ValueError):
            blcg.verify_master_closure_dichotomy(forged)


class AdversarialTypesAndImmutabilityTest(unittest.TestCase):
    def test_strict_type_boundaries_reject_bool_intenum_subclasses_and_containers(
        self,
    ) -> None:
        # Strict int rejections.
        for bad_int in (True, False, SampleIntEnum.ONE, BrokenOrderInt(1), 1.0, "1"):
            with self.assertRaises(ValueError):
                blcg.require_strict_int(bad_int, "x")

        # Strict bool rejections.
        for bad_bool in (0, 1, SampleIntEnum.ONE, "True", None):
            with self.assertRaises(ValueError):
                blcg.require_strict_bool(bad_bool, "b")

        # Strict str rejections.
        for bad_str in ("", EvilStr("ok"), 123, None):
            with self.assertRaises(ValueError):
                blcg.require_strict_str(bad_str, "s")

        # Strict tuple rejections (list, list subclasses, tuple subclass, dict, UserDict, MappingProxyType, set).
        for bad_tup in (
            [0, 1],
            TypeErrorList([0, 1]),
            NotImplementedList([0, 1]),
            SpoofedTuple((0, 1)),
            {0: 1},
            UserDict({0: 1}),
            MappingProxyType({0: 1}),
            {0, 1},
        ):
            with self.assertRaises(ValueError):
                blcg.require_strict_tuple(bad_tup, "t")

        # SimpleGraph rejects hostile types & subclasses.
        with self.assertRaises(ValueError):
            blcg.SimpleGraph(EvilStr("g"), ("a", "b"), ((1,), (0,)))
        with self.assertRaises(ValueError):
            blcg.SimpleGraph("g", SpoofedTuple(("a", "b")), ((1,), (0,)))
        with self.assertRaises(ValueError):
            blcg.SimpleGraph("g", ("a", "b"), ((True,), (0,)))
        with self.assertRaises(ValueError):
            blcg.SimpleGraph("g", ("a", "b"), ((BrokenOrderInt(1),), (0,)))

        g2 = blcg.make_complete_graph(2)
        with self.assertRaises(ValueError):
            g2.neighbors_of(True)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            g2.neighbors_of(BrokenOrderInt(0))
        with self.assertRaises(KeyError):
            g2.neighbors_of(5)

        b2 = blcg.make_boolean_lattice(2)
        with self.assertRaises(ValueError):
            b2.is_complement(True, 2)  # type: ignore[arg-type]
        with self.assertRaises(ValueError):
            b2.is_complement(1, SampleIntEnum.TWO)
        with self.assertRaises(KeyError):
            b2.is_complement(0, 99)

        # Reject dataclass subclasses on every validator.
        g_sub = SimpleGraphSubclass("g", ("a", "b"), ((1,), (0,)))
        with self.assertRaises(ValueError):
            blcg.validate_simple_graph(g_sub)

        lat_sub = LatticeSubclass(
            b2.name, b2.labels, b2.le_table, b2.join_table, b2.meet_table, 0, 3
        )
        with self.assertRaises(ValueError):
            blcg.validate_finite_bounded_lattice(lat_sub)

        ext = blcg.extract_complement_graph(b2)
        ext_sub = ExtractionSubclass(
            ext.lattice_name,
            ext.lattice_order,
            ext.bot_index,
            ext.top_index,
            ext.complement_graph,
            ext.components,
            ext.isolated_vertices,
            ext.non_extremal_non_isolated_components,
        )
        with self.assertRaises(ValueError):
            blcg.validate_complement_graph_extraction(ext_sub)

        mc = blcg.build_macneille_construction(g2, mode="compact_non_edges")
        mc_sub = MacNeilleSubclass(
            mc.graph_name,
            mc.target_graph,
            mc.mode,
            mc.poset_order,
            mc.pair_count,
            mc.lattice,
            mc.embedded_vertex_indices,
            mc.lower_layer_mask,
            mc.element_masks,
        )
        with self.assertRaises(ValueError):
            blcg.validate_macneille_construction(mc_sub)

        rr = blcg.verify_graph_realization(g2, mode="compact_non_edges")
        rr_sub = RealizationResultSubclass(*rr.canonical_spec())
        with self.assertRaises(ValueError):
            blcg.validate_realization_result(rr_sub)

        tf = blcg.verify_triangle_free_comparability_on_lattice(b2)
        tf_sub = TriangleFreeResultSubclass(*tf.canonical_spec())
        with self.assertRaises(ValueError):
            blcg.validate_triangle_free_lattice_result(tf_sub)

        ori = blcg.verify_target_complement_obstruction(blcg.make_cycle_graph(5))
        ori_sub = OrientationResultSubclass(
            ori.target_graph_name,
            ori.complement_graph_name,
            ori.vertex_count,
            ori.target_edge_count,
            ori.complement_edge_count,
            ori.complement_triangle_count,
            ori.complement_is_triangle_free,
            ori.complement_admits_transitive_orientation,
            ori.witness_directed_edges,
            ori.obstructed_as_full_lattice_complement_graph,
        )
        with self.assertRaises(ValueError):
            blcg.validate_transitive_orientation_result(ori_sub)

    def test_single_snapshot_detachment_and_evil_eq_probe(self) -> None:
        g2 = blcg.make_complete_graph(2)
        g2_copy = blcg.validate_simple_graph(g2)
        self.assertIsNot(g2_copy, g2)
        self.assertEqual(g2_copy, g2)

        b2 = blcg.make_boolean_lattice(2)
        b2_copy = blcg.validate_finite_bounded_lattice(b2)
        self.assertIsNot(b2_copy, b2)
        self.assertEqual(b2_copy, b2)

        # Mutate original via object.__setattr__ after detaching: copy remains unaffected!
        object.__setattr__(b2, "name", "TAMPERED")
        self.assertEqual(b2_copy.name, "B_2")

        # EvilEqProbe sees no dicts inside any frozen slotted dataclass.
        probe = EvilEqProbe()
        c5 = blcg.make_cycle_graph(5)
        rr = blcg.verify_graph_realization(c5, mode="compact_non_edges")
        tf = blcg.verify_triangle_free_comparability_on_lattice(
            blcg.make_boolean_lattice(2)
        )
        ori = blcg.verify_target_complement_obstruction(blcg.make_cycle_graph(4))
        for obj in (g2_copy, b2_copy, rr, tf, ori):
            self.assertFalse(obj == probe)
        self.assertFalse(any(isinstance(x, dict) for x in probe.seen))


class ReportForgeryAndDefaultCLITest(unittest.TestCase):
    def test_report_dataclass_invariants_reject_forged_fields(self) -> None:
        c5 = blcg.make_cycle_graph(5)
        rr = blcg.verify_graph_realization(c5, mode="compact_non_edges")

        # Forged dichotomy partition sum.
        with self.assertRaises(ValueError):
            blcg.validate_realization_result(
                _forge(rr, "master_dichotomy_sub_lower_only_count", 9)
            )
        # Blocker 3 regression: master_dichotomy_both_lower_count == 2 rejected
        # (even when sub + sup + both == outside_embedded_isolated_count).
        with self.assertRaises(ValueError):
            blcg.RealizationResult(
                graph_name="C_5",
                mode="compact_non_edges",
                graph_order=5,
                graph_edge_count=5,
                target_edges=((0, 1), (0, 4), (1, 2), (2, 3), (3, 4)),
                graph_component_sizes=(5,),
                pair_count=5,
                poset_order=17,
                lattice_order=28,
                total_component_count=23,
                non_extremal_non_isolated_component_sizes=(5,),
                isolated_vertex_count=21,
                outside_embedded_isolated_count=21,
                master_dichotomy_vertex_count=5,
                master_dichotomy_sub_lower_only_count=9,
                master_dichotomy_sup_lower_only_count=10,
                master_dichotomy_both_lower_count=2,
                master_dichotomy_verified=True,
                exact_isomorphism_verified=True,
                outside_all_isolated_verified=True,
            )
        # Forged verification flag False.
        with self.assertRaises(ValueError):
            blcg.validate_realization_result(
                _forge(rr, "exact_isomorphism_verified", False)
            )
        # Forged pair_count violating ordered_all_non_adj formula.
        rr_ord = blcg.verify_graph_realization(c5, mode="ordered_all_non_adj")
        with self.assertRaises(ValueError):
            blcg.validate_realization_result(_forge(rr_ord, "pair_count", 14))

        # TriangleFreeObstructionLatticeResult impossible triangle count / implication / Mantel violation.
        tf = blcg.verify_triangle_free_comparability_on_lattice(
            blcg.make_modular_diamond_lattice(3)
        )
        with self.assertRaises(ValueError):
            blcg.validate_triangle_free_lattice_result(
                _forge(tf, "non_complement_triangle_count", 1)
            )
        with self.assertRaises(ValueError):
            blcg.validate_triangle_free_lattice_result(
                _forge(tf, "comparability_subset_of_non_complement", False)
            )
        # Blocker 3 regression (Mantel bound): 4 non-extremal vertices, 5 non-complement edges, 0 triangles.
        with self.assertRaises(ValueError):
            blcg.TriangleFreeObstructionLatticeResult(
                lattice_name="mantel_violation_lat",
                lattice_order=6,
                non_extremal_order=4,
                complement_edge_count=1,
                non_complement_edge_count=5,
                comparability_edge_count=5,
                non_complement_triangle_count=0,
                non_complement_is_triangle_free=True,
                comparability_subset_of_non_complement=True,
                non_complement_equals_comparability=True,
                implication_holds=True,
            )

        # Blocker 3 regression (Mantel bound on TransitiveOrientationResult): 4 vertices, 5 edges, 0 triangles.
        with self.assertRaises(ValueError):
            blcg.TransitiveOrientationResult(
                target_graph_name="mantel_violation_ori",
                complement_graph_name="mantel_violation_ori_c",
                vertex_count=4,
                target_edge_count=1,
                complement_edge_count=5,
                complement_triangle_count=0,
                complement_is_triangle_free=True,
                complement_admits_transitive_orientation=False,
                witness_directed_edges=(),
                obstructed_as_full_lattice_complement_graph=True,
            )

        # Blocker 3 regression: K_3 (0 complement edges) claiming non-orientable rejected.
        with self.assertRaises(ValueError):
            blcg.TransitiveOrientationResult(
                target_graph_name="K_3",
                complement_graph_name="overline(K_3)",
                vertex_count=3,
                target_edge_count=3,
                complement_edge_count=0,
                complement_triangle_count=0,
                complement_is_triangle_free=True,
                complement_admits_transitive_orientation=False,
                witness_directed_edges=(),
                obstructed_as_full_lattice_complement_graph=True,
            )

        # Round-2 Blocker 3 regression: 3K_1 (complement K_3, n <= 4) and 5K_1 (complete complement K_5)
        # claiming non-orientable rejected.
        with self.assertRaises(ValueError):
            blcg.TransitiveOrientationResult(
                target_graph_name="3K_1",
                complement_graph_name="K_3",
                vertex_count=3,
                target_edge_count=0,
                complement_edge_count=3,
                complement_triangle_count=1,
                complement_is_triangle_free=False,
                complement_admits_transitive_orientation=False,
                witness_directed_edges=(),
                obstructed_as_full_lattice_complement_graph=False,
            )
        with self.assertRaises(ValueError):
            blcg.TransitiveOrientationResult(
                target_graph_name="5K_1",
                complement_graph_name="K_5",
                vertex_count=5,
                target_edge_count=0,
                complement_edge_count=10,
                complement_triangle_count=10,
                complement_is_triangle_free=False,
                complement_admits_transitive_orientation=False,
                witness_directed_edges=(),
                obstructed_as_full_lattice_complement_graph=False,
            )

        # TransitiveOrientationResult impossible non-orientable triangle-free graph with <= 2 edges.
        with self.assertRaises(ValueError):
            blcg.TransitiveOrientationResult(
                target_graph_name="fake",
                complement_graph_name="fake_c",
                vertex_count=4,
                target_edge_count=4,
                complement_edge_count=2,
                complement_triangle_count=0,
                complement_is_triangle_free=True,
                complement_admits_transitive_orientation=False,
                witness_directed_edges=(),
                obstructed_as_full_lattice_complement_graph=True,
            )

        # Non-transitive witness rejected.
        with self.assertRaises(ValueError):
            blcg.TransitiveOrientationResult(
                target_graph_name="bad_w",
                complement_graph_name="bad_wc",
                vertex_count=3,
                target_edge_count=1,
                complement_edge_count=2,
                complement_triangle_count=0,
                complement_is_triangle_free=True,
                complement_admits_transitive_orientation=True,
                witness_directed_edges=((0, 1), (1, 2)),
                obstructed_as_full_lattice_complement_graph=False,
            )

    def test_validate_default_cli_report_rejects_every_forgery_vector(self) -> None:
        report = blcg.run_full_verification()
        validated = blcg._validate_default_cli_report(report)
        self.assertIsNot(validated, report)
        self.assertEqual(validated.total_realizations_verified, 45)
        self.assertEqual(validated.c5_compact_lattice_order, 28)
        self.assertEqual(validated.c5_unordered_lattice_order, 38)
        self.assertEqual(validated.c5_ordered_lattice_order, 58)

        # 1. Subclass of FullVerificationReport rejected.
        sub_report = ReportSubclass(
            report.ordered_dm_results,
            report.unordered_dm_results,
            report.compact_dm_results,
            report.triangle_free_lattice_results,
            report.orientation_obstruction_results,
            report.total_realizations_verified,
            report.c5_compact_lattice_order,
            report.c5_unordered_lattice_order,
            report.c5_ordered_lattice_order,
            report.triangle_free_lattices_checked,
            report.triangle_free_true_count,
            report.obstructed_targets_count,
            report.orientable_controls_count,
        )
        with self.assertRaises(ValueError):
            blcg._validate_default_cli_report(sub_report)

        # 2. Tamper compact C_5 entry to have lattice_order 29 (updating all dependent fields
        #    so RealizationResult invariants still pass, proving _validate_default_cli_report catches it!).
        comp_list = list(report.compact_dm_results)
        c5_idx = next(i for i, r in enumerate(comp_list) if r.graph_name == "C_5")
        c5_orig = comp_list[c5_idx]
        c5_tampered = blcg.RealizationResult(
            graph_name="C_5",
            mode="compact_non_edges",
            graph_order=5,
            graph_edge_count=5,
            target_edges=((0, 1), (0, 4), (1, 2), (2, 3), (3, 4)),
            graph_component_sizes=(5,),
            pair_count=5,
            poset_order=17,
            lattice_order=29,
            total_component_count=24,
            non_extremal_non_isolated_component_sizes=(5,),
            isolated_vertex_count=22,
            outside_embedded_isolated_count=22,
            master_dichotomy_vertex_count=5,
            master_dichotomy_sub_lower_only_count=11,
            master_dichotomy_sup_lower_only_count=10,
            master_dichotomy_both_lower_count=1,
            master_dichotomy_verified=True,
            exact_isomorphism_verified=True,
            outside_all_isolated_verified=True,
        )
        comp_list[c5_idx] = c5_tampered
        tampered_c5_report = blcg.FullVerificationReport(
            ordered_dm_results=report.ordered_dm_results,
            unordered_dm_results=report.unordered_dm_results,
            compact_dm_results=tuple(comp_list),
            triangle_free_lattice_results=report.triangle_free_lattice_results,
            orientation_obstruction_results=report.orientation_obstruction_results,
            total_realizations_verified=45,
            c5_compact_lattice_order=29,
            c5_unordered_lattice_order=38,
            c5_ordered_lattice_order=58,
            triangle_free_lattices_checked=14,
            triangle_free_true_count=8,
            obstructed_targets_count=3,
            orientable_controls_count=4,
        )
        with self.assertRaises(blcg.VerificationFailure):
            blcg._validate_default_cli_report(tampered_c5_report)
        self.assertEqual(c5_orig.lattice_order, 28)

        # 3. Tamper orientation witness on C_4 (substitute valid 2-edge poset P_3 ((0,1),(0,2))
        #    for the true overline(C_4) = 2K_2 edges ((0,2),(1,3))!).
        ori_list = list(report.orientation_obstruction_results)
        c4_ori_idx = next(i for i, r in enumerate(ori_list) if r.target_graph_name == "C_4")
        fake_c4_ori = blcg.TransitiveOrientationResult(
            target_graph_name="C_4",
            complement_graph_name="overline(C_4)",
            vertex_count=4,
            target_edge_count=4,
            complement_edge_count=2,
            complement_triangle_count=0,
            complement_is_triangle_free=True,
            complement_admits_transitive_orientation=True,
            witness_directed_edges=((0, 1), (0, 2)),
            obstructed_as_full_lattice_complement_graph=False,
        )
        ori_list[c4_ori_idx] = fake_c4_ori
        tampered_ori_report = blcg.FullVerificationReport(
            ordered_dm_results=report.ordered_dm_results,
            unordered_dm_results=report.unordered_dm_results,
            compact_dm_results=report.compact_dm_results,
            triangle_free_lattice_results=report.triangle_free_lattice_results,
            orientation_obstruction_results=tuple(ori_list),
            total_realizations_verified=45,
            c5_compact_lattice_order=28,
            c5_unordered_lattice_order=38,
            c5_ordered_lattice_order=58,
            triangle_free_lattices_checked=14,
            triangle_free_true_count=8,
            obstructed_targets_count=3,
            orientable_controls_count=4,
        )
        with self.assertRaises(blcg.VerificationFailure):
            blcg._validate_default_cli_report(tampered_ori_report)

        # Blocker 2(b) regression: passing empty orientation_targets=() directly OR
        # monkeypatching default_orientation_obstruction_targets to return () MUST NOT
        # bypass witness verification (nor even pass on a valid report!).
        with self.assertRaises(blcg.VerificationFailure):
            blcg._validate_default_cli_report(tampered_ori_report, orientation_targets=())
        with self.assertRaises(blcg.VerificationFailure):
            blcg._validate_default_cli_report(report, orientation_targets=())
        with mock.patch.object(
            blcg, "default_orientation_obstruction_targets", return_value=()
        ):
            with self.assertRaises(blcg.VerificationFailure):
                blcg._validate_default_cli_report(tampered_ori_report)
            with self.assertRaises(blcg.VerificationFailure):
                blcg._validate_default_cli_report(report)

        # Blocker 2(a) regression: swapping C_6 with a non-isomorphic 6-vertex, 6-edge
        # graph (triangle + path of length 3) named "C_6" must be rejected by
        # _validate_default_cli_report (via exact target_edges enforcement).
        imposter_c6 = blcg.make_simple_graph(
            "C_6", 6, ((0, 1), (1, 2), (0, 2), (2, 3), (3, 4), (4, 5))
        )
        swapped_targets = tuple(
            imposter_c6 if g.name == "C_6" else g for g in blcg.default_target_graphs()
        )
        with mock.patch.object(blcg, "default_target_graphs", return_value=swapped_targets):
            swapped_report = blcg.run_full_verification()
        with self.assertRaises(blcg.VerificationFailure):
            blcg._validate_default_cli_report(swapped_report)

        # 4. Dropped entry in triangle_free_lattice_results rejected.
        dropped_tf_report = blcg.FullVerificationReport(
            ordered_dm_results=report.ordered_dm_results,
            unordered_dm_results=report.unordered_dm_results,
            compact_dm_results=report.compact_dm_results,
            triangle_free_lattice_results=report.triangle_free_lattice_results[:-1],
            orientation_obstruction_results=report.orientation_obstruction_results,
            total_realizations_verified=45,
            c5_compact_lattice_order=28,
            c5_unordered_lattice_order=38,
            c5_ordered_lattice_order=58,
            triangle_free_lattices_checked=13,
            triangle_free_true_count=8,
            obstructed_targets_count=3,
            orientable_controls_count=4,
        )
        with self.assertRaises(blcg.VerificationFailure):
            blcg._validate_default_cli_report(dropped_tf_report)

        # 5. Nested object.__new__ forgery inside report caught by validate_full_verification_report.
        forged_inner = _forge(report.ordered_dm_results[0], "lattice_order", 999)
        forged_outer = _forge(
            report,
            "ordered_dm_results",
            (forged_inner,) + report.ordered_dm_results[1:],
        )
        with self.assertRaises(ValueError):
            blcg._validate_default_cli_report(forged_outer)

    def test_cli_main_succeeds_and_rejects_tampered_run(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = blcg.main()
        self.assertEqual(rc, 0)
        out = buf.getvalue()
        self.assertIn("45 total: 15 ordered, 15 unordered, 15 compact", out)
        self.assertIn("compact |L| = 28, unordered |L| = 38, ordered (Lean) |L| = 58", out)
        self.assertIn("OBSTRUCTED", out)
        self.assertIn("ALL BOUNDED LATTICE COMPLEMENT GRAPH CHECKS PASSED.", out)

        # Mocking run_full_verification to return a forged report must fail main().
        real_report = blcg.run_full_verification()
        forged = _forge(real_report, "c5_compact_lattice_order", 99)
        with mock.patch.object(blcg, "run_full_verification", return_value=forged):
            with self.assertRaises(ValueError):
                blcg.main()


if __name__ == "__main__":
    unittest.main()
