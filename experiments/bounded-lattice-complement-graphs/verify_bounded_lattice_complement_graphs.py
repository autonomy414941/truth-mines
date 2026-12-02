#!/usr/bin/env python3
"""Exact finite-lattice verifier for complement graphs of bounded lattices.

Accompanies the Lean 4 formalization in ``TruthMines/BoundedLatticeComplementGraphs/``
resolving the connected-component realization question raised in the Conclusion of
Joel Kuperman and Pedro Sanchez Terraf, *The associative-poset point of view on
right regular bands* (``arXiv:2511.05721``).

Scope of Python vs Lean:
  - The universal theorems for arbitrary simple graphs (finite or infinite,
    universe-polymorphic ``V : Type u``) and arbitrary bounded lattices ``L`` are
    proved in Lean under ``TruthMines/BoundedLatticeComplementGraphs/``.
  - This Python verifier provides an independent, exact computational verification
    on concrete finite graphs and finite bounded lattices:
      1. **Explicit Finite Bounded Lattice Validator**: independently validates
         all bounded-lattice axioms (reflexivity, antisymmetry, transitivity,
         unique ``bot`` and ``top``, exact LUB ``join`` and exact GLB ``meet``
         consistency for every pair ``(x, y)``), additionally requiring
         ``bot != top`` to restrict to nontrivial finite bounded lattices,
         directly from immutable ``tuple`` tables.
      2. **Three Exact 5-Layer Dedekind-MacNeille Realizations** across a 15-graph
         suite (``K_1``, ``K_2``, ``2K_1``, ``K_3``, ``P_3``, ``P_4``, ``C_4``,
         ``C_5``, ``C_6``, ``C_7``, ``K_3 + K_1``, ``Paw``, ``Wheel_5``,
         ``C_5 + P_2``, ``Petersen``):
           - ``ordered_all_non_adj``: ``T = {(u, v) : not adj(u, v)}``, matching
             the Lean ``MacNeilleLattice`` construction directly (58 elements for
             ``C_5``).
           - ``unordered_all_non_adj``: ``T = {{u, v} : u <= v and not adj(u, v)}``
             (38 elements for ``C_5``).
           - ``compact_non_edges``: ``T = {{u, v} : u < v and not adj(u, v)}``
             plus diagonal witnesses only for universal vertices when non-edges
             exist (giving the compact **28-element finite bounded lattice**
             realizing ``C_5`` as a connected component!).
         For every constructed lattice, this script independently verifies:
           - all bounded-lattice axioms from the explicit tables,
           - the **Master Closure Dichotomy** on every non-extremal closed set
             ``X in DM(P(G)) \\ {bot, top}``,
           - BFS connected-component extraction on the complement graph ``(L, C)``,
           - exact graph isomorphism between ``G`` and the non-extremal
             non-isolated component(s) of ``(L, C)``, and
           - that every element outside ``{bot, top} union V(G)`` is isolated.
      3. **Triangle-Free Complement Obstruction Verification**:
           - Verifies across 14 explicit finite bounded lattices (``Chain_3``,
             ``Chain_4``, ``Chain_5``, ``B_2``, ``M_3``, ``M_4``, ``N_5``,
             ``Ordinal_L2_L2``, ``Ordinal_L2_L1_L1``, ``B_3``, ``B_2 x Chain_3``,
             ``L_compact(C_5)``, ``L_unord(C_5)``, ``L_DM_ord(C_5)``) that
             ``Comp(L \\ {0, 1}, <) <= overline{(L \\ {0, 1}, C)}`` always holds
             and equals ``overline{(L \\ {0, 1}, C)}`` whenever the latter is
             triangle-free.
           - Exhaustively verifies via exact backtracking over edge orientations
             that ``overline(C_5) = C_5``, ``C_7``, and ``C_9`` are triangle-free
             yet admit NO transitive orientation, confirming ``C_5 + K_2``,
             ``overline(C_7) + K_2``, and ``overline(C_9) + K_2`` cannot be the
             full complement graph ``(L, C)`` of ANY bounded lattice ``L``
             (contrasted with orientable/control targets ``C_4``, ``P_4``,
             ``overline(C_6)``, ``K_3``, and ``C_6``).

All arithmetic uses exact built-in ``int`` only. No floating-point numbers, no
``MappingProxyType``, no ``dict`` fields on dataclasses, and no ``assert``
statements appear anywhere in this module.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from typing import Dict, List, Optional, Set, Tuple


CONSTRUCTION_MODES: Tuple[str, ...] = (
    "ordered_all_non_adj",
    "unordered_all_non_adj",
    "compact_non_edges",
)

# Exact canonical specification tuple for each RealizationResult:
# (graph_name, mode, graph_order, graph_edge_count, target_edges,
#  graph_component_sizes, pair_count, poset_order, lattice_order,
#  total_component_count, non_extremal_non_isolated_component_sizes,
#  isolated_vertex_count, outside_embedded_isolated_count,
#  master_dichotomy_vertex_count, master_dichotomy_sub_lower_only_count,
#  master_dichotomy_sup_lower_only_count, master_dichotomy_both_lower_count,
#  master_dichotomy_verified, exact_isomorphism_verified,
#  outside_all_isolated_verified)
RealizationCanonicalSpec = Tuple[
    str,
    str,
    int,
    int,
    Tuple[Tuple[int, int], ...],
    Tuple[int, ...],
    int,
    int,
    int,
    int,
    Tuple[int, ...],
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
    bool,
    bool,
]

# Exact canonical specification tuple for each TriangleFreeObstructionLatticeResult:
# (lattice_name, lattice_order, non_extremal_order, complement_edge_count,
#  non_complement_edge_count, comparability_edge_count,
#  non_complement_triangle_count, non_complement_is_triangle_free,
#  comparability_subset_of_non_complement, non_complement_equals_comparability,
#  implication_holds)
TriangleFreeLatticeCanonicalSpec = Tuple[
    str,
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
    bool,
    bool,
    bool,
]

# Exact canonical specification tuple for each TransitiveOrientationResult:
# (target_graph_name, complement_graph_name, vertex_count, target_edge_count,
#  complement_edge_count, complement_triangle_count, complement_is_triangle_free,
#  complement_admits_transitive_orientation,
#  obstructed_as_full_lattice_complement_graph)
OrientationCanonicalSpec = Tuple[
    str,
    str,
    int,
    int,
    int,
    int,
    bool,
    bool,
    bool,
]

_DEFAULT_GRAPH_EDGES_K1: Tuple[Tuple[int, int], ...] = ()
_DEFAULT_GRAPH_EDGES_K2: Tuple[Tuple[int, int], ...] = ((0, 1),)
_DEFAULT_GRAPH_EDGES_2K1: Tuple[Tuple[int, int], ...] = ()
_DEFAULT_GRAPH_EDGES_K3: Tuple[Tuple[int, int], ...] = ((0, 1), (0, 2), (1, 2))
_DEFAULT_GRAPH_EDGES_P3: Tuple[Tuple[int, int], ...] = ((0, 1), (1, 2))
_DEFAULT_GRAPH_EDGES_P4: Tuple[Tuple[int, int], ...] = ((0, 1), (1, 2), (2, 3))
_DEFAULT_GRAPH_EDGES_C4: Tuple[Tuple[int, int], ...] = ((0, 1), (0, 3), (1, 2), (2, 3))
_DEFAULT_GRAPH_EDGES_C5: Tuple[Tuple[int, int], ...] = (
    (0, 1),
    (0, 4),
    (1, 2),
    (2, 3),
    (3, 4),
)
_DEFAULT_GRAPH_EDGES_C6: Tuple[Tuple[int, int], ...] = (
    (0, 1),
    (0, 5),
    (1, 2),
    (2, 3),
    (3, 4),
    (4, 5),
)
_DEFAULT_GRAPH_EDGES_C7: Tuple[Tuple[int, int], ...] = (
    (0, 1),
    (0, 6),
    (1, 2),
    (2, 3),
    (3, 4),
    (4, 5),
    (5, 6),
)
_DEFAULT_GRAPH_EDGES_K3_PLUS_K1: Tuple[Tuple[int, int], ...] = ((0, 1), (0, 2), (1, 2))
_DEFAULT_GRAPH_EDGES_PAW: Tuple[Tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (1, 2),
    (2, 3),
)
_DEFAULT_GRAPH_EDGES_WHEEL5: Tuple[Tuple[int, int], ...] = (
    (0, 1),
    (0, 2),
    (0, 3),
    (0, 4),
    (0, 5),
    (1, 2),
    (1, 5),
    (2, 3),
    (3, 4),
    (4, 5),
)
_DEFAULT_GRAPH_EDGES_C5_PLUS_P2: Tuple[Tuple[int, int], ...] = (
    (0, 1),
    (0, 4),
    (1, 2),
    (2, 3),
    (3, 4),
    (5, 6),
)
_DEFAULT_GRAPH_EDGES_PETERSEN: Tuple[Tuple[int, int], ...] = (
    (0, 1),
    (0, 4),
    (0, 5),
    (1, 2),
    (1, 6),
    (2, 3),
    (2, 7),
    (3, 4),
    (3, 8),
    (4, 9),
    (5, 7),
    (5, 8),
    (6, 8),
    (6, 9),
    (7, 9),
)

DEFAULT_ORDERED_DM_EXPECTED_SPECS: Tuple[RealizationCanonicalSpec, ...] = (
    ("K_1", "ordered_all_non_adj", 1, 0, _DEFAULT_GRAPH_EDGES_K1, (1,), 1, 5, 5, 4, (), 3, 2, 1, 0, 1, 1, True, True, True),
    ("K_2", "ordered_all_non_adj", 2, 1, _DEFAULT_GRAPH_EDGES_K2, (2,), 2, 8, 9, 7, (2,), 5, 5, 2, 2, 2, 1, True, True, True),
    ("2K_1", "ordered_all_non_adj", 2, 0, _DEFAULT_GRAPH_EDGES_2K1, (1, 1), 4, 12, 19, 18, (), 17, 15, 2, 7, 7, 1, True, True, True),
    ("K_3", "ordered_all_non_adj", 3, 3, _DEFAULT_GRAPH_EDGES_K3, (3,), 3, 11, 12, 9, (3,), 7, 7, 3, 3, 3, 1, True, True, True),
    ("P_3", "ordered_all_non_adj", 3, 2, _DEFAULT_GRAPH_EDGES_P3, (3,), 5, 15, 22, 19, (3,), 17, 17, 3, 8, 8, 1, True, True, True),
    ("P_4", "ordered_all_non_adj", 4, 3, _DEFAULT_GRAPH_EDGES_P4, (4,), 10, 26, 41, 37, (4,), 35, 35, 4, 17, 17, 1, True, True, True),
    ("C_4", "ordered_all_non_adj", 4, 4, _DEFAULT_GRAPH_EDGES_C4, (4,), 8, 22, 35, 31, (4,), 29, 29, 4, 14, 14, 1, True, True, True),
    ("C_5", "ordered_all_non_adj", 5, 5, _DEFAULT_GRAPH_EDGES_C5, (5,), 15, 37, 58, 53, (5,), 51, 51, 5, 25, 25, 1, True, True, True),
    ("C_6", "ordered_all_non_adj", 6, 6, _DEFAULT_GRAPH_EDGES_C6, (6,), 24, 56, 87, 81, (6,), 79, 79, 6, 39, 39, 1, True, True, True),
    ("C_7", "ordered_all_non_adj", 7, 7, _DEFAULT_GRAPH_EDGES_C7, (7,), 35, 79, 122, 115, (7,), 113, 113, 7, 56, 56, 1, True, True, True),
    ("K_3 + K_1", "ordered_all_non_adj", 4, 3, _DEFAULT_GRAPH_EDGES_K3_PLUS_K1, (3, 1), 10, 26, 41, 38, (3,), 36, 35, 4, 17, 17, 1, True, True, True),
    ("Paw", "ordered_all_non_adj", 4, 4, _DEFAULT_GRAPH_EDGES_PAW, (4,), 8, 22, 33, 29, (4,), 27, 27, 4, 13, 13, 1, True, True, True),
    ("Wheel_5", "ordered_all_non_adj", 6, 10, _DEFAULT_GRAPH_EDGES_WHEEL5, (6,), 16, 40, 61, 55, (6,), 53, 53, 6, 26, 26, 1, True, True, True),
    ("C_5 + P_2", "ordered_all_non_adj", 7, 6, _DEFAULT_GRAPH_EDGES_C5_PLUS_P2, (5, 2), 37, 83, 128, 122, (5, 2), 119, 119, 7, 59, 59, 1, True, True, True),
    ("Petersen", "ordered_all_non_adj", 10, 15, _DEFAULT_GRAPH_EDGES_PETERSEN, (10,), 70, 152, 233, 223, (10,), 221, 221, 10, 110, 110, 1, True, True, True),
)

DEFAULT_UNORDERED_DM_EXPECTED_SPECS: Tuple[RealizationCanonicalSpec, ...] = (
    ("K_1", "unordered_all_non_adj", 1, 0, _DEFAULT_GRAPH_EDGES_K1, (1,), 1, 5, 5, 4, (), 3, 2, 1, 0, 1, 1, True, True, True),
    ("K_2", "unordered_all_non_adj", 2, 1, _DEFAULT_GRAPH_EDGES_K2, (2,), 2, 8, 9, 7, (2,), 5, 5, 2, 2, 2, 1, True, True, True),
    ("2K_1", "unordered_all_non_adj", 2, 0, _DEFAULT_GRAPH_EDGES_2K1, (1, 1), 3, 10, 15, 14, (), 13, 11, 2, 5, 5, 1, True, True, True),
    ("K_3", "unordered_all_non_adj", 3, 3, _DEFAULT_GRAPH_EDGES_K3, (3,), 3, 11, 12, 9, (3,), 7, 7, 3, 3, 3, 1, True, True, True),
    ("P_3", "unordered_all_non_adj", 3, 2, _DEFAULT_GRAPH_EDGES_P3, (3,), 4, 13, 18, 15, (3,), 13, 13, 3, 6, 6, 1, True, True, True),
    ("P_4", "unordered_all_non_adj", 4, 3, _DEFAULT_GRAPH_EDGES_P4, (4,), 7, 20, 29, 25, (4,), 23, 23, 4, 11, 11, 1, True, True, True),
    ("C_4", "unordered_all_non_adj", 4, 4, _DEFAULT_GRAPH_EDGES_C4, (4,), 6, 18, 27, 23, (4,), 21, 21, 4, 10, 10, 1, True, True, True),
    ("C_5", "unordered_all_non_adj", 5, 5, _DEFAULT_GRAPH_EDGES_C5, (5,), 10, 27, 38, 33, (5,), 31, 31, 5, 15, 15, 1, True, True, True),
    ("C_6", "unordered_all_non_adj", 6, 6, _DEFAULT_GRAPH_EDGES_C6, (6,), 15, 38, 51, 45, (6,), 43, 43, 6, 21, 21, 1, True, True, True),
    ("C_7", "unordered_all_non_adj", 7, 7, _DEFAULT_GRAPH_EDGES_C7, (7,), 21, 51, 66, 59, (7,), 57, 57, 7, 28, 28, 1, True, True, True),
    ("K_3 + K_1", "unordered_all_non_adj", 4, 3, _DEFAULT_GRAPH_EDGES_K3_PLUS_K1, (3, 1), 7, 20, 29, 26, (3,), 24, 23, 4, 11, 11, 1, True, True, True),
    ("Paw", "unordered_all_non_adj", 4, 4, _DEFAULT_GRAPH_EDGES_PAW, (4,), 6, 18, 25, 21, (4,), 19, 19, 4, 9, 9, 1, True, True, True),
    ("Wheel_5", "unordered_all_non_adj", 6, 10, _DEFAULT_GRAPH_EDGES_WHEEL5, (6,), 11, 30, 41, 35, (6,), 33, 33, 6, 16, 16, 1, True, True, True),
    ("C_5 + P_2", "unordered_all_non_adj", 7, 6, _DEFAULT_GRAPH_EDGES_C5_PLUS_P2, (5, 2), 22, 53, 68, 62, (5, 2), 59, 59, 7, 29, 29, 1, True, True, True),
    ("Petersen", "unordered_all_non_adj", 10, 15, _DEFAULT_GRAPH_EDGES_PETERSEN, (10,), 40, 92, 113, 103, (10,), 101, 101, 10, 50, 50, 1, True, True, True),
)

DEFAULT_COMPACT_DM_EXPECTED_SPECS: Tuple[RealizationCanonicalSpec, ...] = (
    ("K_1", "compact_non_edges", 1, 0, _DEFAULT_GRAPH_EDGES_K1, (1,), 0, 3, 3, 2, (), 1, 0, 1, 0, 0, 0, True, True, True),
    ("K_2", "compact_non_edges", 2, 1, _DEFAULT_GRAPH_EDGES_K2, (2,), 0, 4, 4, 2, (2,), 0, 0, 2, 0, 0, 0, True, True, True),
    ("2K_1", "compact_non_edges", 2, 0, _DEFAULT_GRAPH_EDGES_2K1, (1, 1), 1, 6, 6, 5, (), 4, 2, 2, 0, 1, 1, True, True, True),
    ("K_3", "compact_non_edges", 3, 3, _DEFAULT_GRAPH_EDGES_K3, (3,), 0, 5, 5, 2, (3,), 0, 0, 3, 0, 0, 0, True, True, True),
    ("P_3", "compact_non_edges", 3, 2, _DEFAULT_GRAPH_EDGES_P3, (3,), 2, 9, 10, 7, (3,), 5, 5, 3, 2, 2, 1, True, True, True),
    ("P_4", "compact_non_edges", 4, 3, _DEFAULT_GRAPH_EDGES_P4, (4,), 3, 12, 17, 13, (4,), 11, 11, 4, 5, 5, 1, True, True, True),
    ("C_4", "compact_non_edges", 4, 4, _DEFAULT_GRAPH_EDGES_C4, (4,), 2, 10, 11, 7, (4,), 5, 5, 4, 2, 2, 1, True, True, True),
    ("C_5", "compact_non_edges", 5, 5, _DEFAULT_GRAPH_EDGES_C5, (5,), 5, 17, 28, 23, (5,), 21, 21, 5, 10, 10, 1, True, True, True),
    ("C_6", "compact_non_edges", 6, 6, _DEFAULT_GRAPH_EDGES_C6, (6,), 9, 26, 39, 33, (6,), 31, 31, 6, 15, 15, 1, True, True, True),
    ("C_7", "compact_non_edges", 7, 7, _DEFAULT_GRAPH_EDGES_C7, (7,), 14, 37, 52, 45, (7,), 43, 43, 7, 21, 21, 1, True, True, True),
    ("K_3 + K_1", "compact_non_edges", 4, 3, _DEFAULT_GRAPH_EDGES_K3_PLUS_K1, (3, 1), 3, 12, 12, 9, (3,), 7, 6, 4, 3, 3, 0, True, True, True),
    ("Paw", "compact_non_edges", 4, 4, _DEFAULT_GRAPH_EDGES_PAW, (4,), 3, 12, 15, 11, (4,), 9, 9, 4, 4, 4, 1, True, True, True),
    ("Wheel_5", "compact_non_edges", 6, 10, _DEFAULT_GRAPH_EDGES_WHEEL5, (6,), 6, 20, 31, 25, (6,), 23, 23, 6, 11, 11, 1, True, True, True),
    ("C_5 + P_2", "compact_non_edges", 7, 6, _DEFAULT_GRAPH_EDGES_C5_PLUS_P2, (5, 2), 15, 39, 54, 48, (5, 2), 45, 45, 7, 22, 22, 1, True, True, True),
    ("Petersen", "compact_non_edges", 10, 15, _DEFAULT_GRAPH_EDGES_PETERSEN, (10,), 30, 72, 93, 83, (10,), 81, 81, 10, 40, 40, 1, True, True, True),
)

DEFAULT_TRIANGLE_FREE_LATTICE_EXPECTED_SPECS: Tuple[TriangleFreeLatticeCanonicalSpec, ...] = (
    ("Chain_3", 3, 1, 0, 0, 0, 0, True, True, True, True),
    ("Chain_4", 4, 2, 0, 1, 1, 0, True, True, True, True),
    ("Chain_5", 5, 3, 0, 3, 3, 1, False, True, True, True),
    ("B_2", 4, 2, 1, 0, 0, 0, True, True, True, True),
    ("M_3", 5, 3, 3, 0, 0, 0, True, True, True, True),
    ("M_4", 6, 4, 6, 0, 0, 0, True, True, True, True),
    ("N_5", 5, 3, 2, 1, 1, 0, True, True, True, True),
    ("Ordinal_L2_L2", 6, 4, 4, 2, 2, 0, True, True, True, True),
    ("Ordinal_L2_L1_L1", 6, 4, 5, 1, 1, 0, True, True, True, True),
    ("B_3", 8, 6, 3, 12, 6, 8, False, True, False, True),
    ("B_2 x Chain_3", 12, 10, 3, 42, 21, 96, False, True, False, True),
    ("L_compact(C_5)", 28, 26, 5, 320, 170, 2485, False, True, False, True),
    ("L_unord(C_5)", 38, 36, 5, 625, 325, 6975, False, True, False, True),
    ("L_DM_ord(C_5)", 58, 56, 5, 1535, 845, 27455, False, True, False, True),
)

DEFAULT_ORIENTATION_EXPECTED_SPECS: Tuple[OrientationCanonicalSpec, ...] = (
    ("C_5", "overline(C_5)", 5, 5, 5, 0, True, False, True),
    ("overline(C_7)", "C_7", 7, 14, 7, 0, True, False, True),
    ("overline(C_9)", "C_9", 9, 27, 9, 0, True, False, True),
    ("C_4", "overline(C_4)", 4, 4, 2, 0, True, True, False),
    ("P_4", "overline(P_4)", 4, 3, 3, 0, True, True, False),
    ("overline(C_6)", "C_6", 6, 9, 6, 0, True, True, False),
    ("K_3", "overline(K_3)", 3, 3, 0, 0, True, True, False),
    ("C_6", "overline(C_6)", 6, 6, 9, 2, False, False, False),
)

# Exact canonical target-graph signatures for default orientation verification:
# (target_graph_name, complement_graph_name, vertex_count, sorted_target_edges).
DEFAULT_ORIENTATION_TARGET_EDGES: Tuple[
    Tuple[str, str, int, Tuple[Tuple[int, int], ...]], ...
] = (
    ("C_5", "overline(C_5)", 5, _DEFAULT_GRAPH_EDGES_C5),
    (
        "overline(C_7)",
        "C_7",
        7,
        (
            (0, 2),
            (0, 3),
            (0, 4),
            (0, 5),
            (1, 3),
            (1, 4),
            (1, 5),
            (1, 6),
            (2, 4),
            (2, 5),
            (2, 6),
            (3, 5),
            (3, 6),
            (4, 6),
        ),
    ),
    (
        "overline(C_9)",
        "C_9",
        9,
        (
            (0, 2),
            (0, 3),
            (0, 4),
            (0, 5),
            (0, 6),
            (0, 7),
            (1, 3),
            (1, 4),
            (1, 5),
            (1, 6),
            (1, 7),
            (1, 8),
            (2, 4),
            (2, 5),
            (2, 6),
            (2, 7),
            (2, 8),
            (3, 5),
            (3, 6),
            (3, 7),
            (3, 8),
            (4, 6),
            (4, 7),
            (4, 8),
            (5, 7),
            (5, 8),
            (6, 8),
        ),
    ),
    ("C_4", "overline(C_4)", 4, _DEFAULT_GRAPH_EDGES_C4),
    ("P_4", "overline(P_4)", 4, _DEFAULT_GRAPH_EDGES_P4),
    (
        "overline(C_6)",
        "C_6",
        6,
        (
            (0, 2),
            (0, 3),
            (0, 4),
            (1, 3),
            (1, 4),
            (1, 5),
            (2, 4),
            (2, 5),
            (3, 5),
        ),
    ),
    ("K_3", "overline(K_3)", 3, _DEFAULT_GRAPH_EDGES_K3),
    ("C_6", "overline(C_6)", 6, _DEFAULT_GRAPH_EDGES_C6),
)


class VerificationFailure(RuntimeError):
    """Raised when an exact mathematical verification check fails."""


def _require_condition(condition: bool, message: str) -> None:
    """Raise VerificationFailure if condition is False (never disabled by -O)."""
    if not condition:
        raise VerificationFailure(message)


def require_strict_int(value: object, label: str) -> int:
    """Validate that value is an exact built-in int (rejecting bool and subclasses)."""
    if type(value) is not int:
        raise ValueError(f"{label} must be an exact int, got {type(value).__name__}")
    return value


def require_strict_bool(value: object, label: str) -> bool:
    """Validate that value is an exact built-in bool."""
    if type(value) is not bool:
        raise ValueError(f"{label} must be an exact bool, got {type(value).__name__}")
    return value


def require_strict_str(value: object, label: str, allow_empty: bool = False) -> str:
    """Validate that value is an exact built-in str."""
    if type(value) is not str:
        raise ValueError(f"{label} must be an exact str, got {type(value).__name__}")
    if not allow_empty and len(value) == 0:
        raise ValueError(f"{label} must be a nonempty str")
    return value


def require_strict_tuple(raw: object, label: str) -> Tuple[object, ...]:
    """Validate that raw is an exact built-in tuple."""
    if type(raw) is not tuple:
        raise ValueError(f"{label} must be an exact tuple, got {type(raw).__name__}")
    return raw


def _require_construction_mode(raw: object, label: str = "mode") -> str:
    """Validate that mode is an exact str in CONSTRUCTION_MODES."""
    value = require_strict_str(raw, label)
    if value not in CONSTRUCTION_MODES:
        raise ValueError(f"{label} must be one of {CONSTRUCTION_MODES}, got {value!r}")
    return value


def _require_sorted_index_tuple(
    raw: object,
    upper_bound: int,
    label: str,
    allow_empty: bool = True,
) -> Tuple[int, ...]:
    """Validate a strictly increasing tuple of exact ints in [0, upper_bound - 1]."""
    bound = require_strict_int(upper_bound, "upper_bound")
    if bound < 0:
        raise ValueError(f"upper_bound must be non-negative, got {bound}")
    raw_tuple = require_strict_tuple(raw, label)
    if not allow_empty and len(raw_tuple) == 0:
        raise ValueError(f"{label} must be nonempty")
    validated: List[int] = []
    prev = -1
    for idx, item in enumerate(raw_tuple):
        val = require_strict_int(item, f"{label}[{idx}]")
        if not (0 <= val < bound):
            raise ValueError(f"{label}[{idx}] must be in [0, {bound - 1}], got {val}")
        if val <= prev:
            raise ValueError(
                f"{label} must be strictly increasing without duplicates at index {idx}"
            )
        validated.append(val)
        prev = val
    return tuple(validated)


def _require_descending_positive_sizes(
    raw: object,
    label: str,
    allow_empty: bool = True,
) -> Tuple[int, ...]:
    """Validate a non-increasing tuple of positive exact ints."""
    raw_tuple = require_strict_tuple(raw, label)
    if not allow_empty and len(raw_tuple) == 0:
        raise ValueError(f"{label} must be nonempty")
    validated: List[int] = []
    prev: Optional[int] = None
    for idx, item in enumerate(raw_tuple):
        val = require_strict_int(item, f"{label}[{idx}]")
        if val < 1:
            raise ValueError(f"{label}[{idx}] must be >= 1, got {val}")
        if prev is not None and val > prev:
            raise ValueError(f"{label} must be in non-increasing order at index {idx}")
        validated.append(val)
        prev = val
    return tuple(validated)


def _require_unique_labels(raw: object, min_len: int, label: str) -> Tuple[str, ...]:
    """Validate an exact tuple of distinct nonempty exact str labels."""
    raw_tuple = require_strict_tuple(raw, label)
    if len(raw_tuple) < min_len:
        raise ValueError(f"{label} must have length >= {min_len}, got {len(raw_tuple)}")
    validated: List[str] = []
    seen: Set[str] = set()
    for idx, item in enumerate(raw_tuple):
        text = require_strict_str(item, f"{label}[{idx}]")
        if text in seen:
            raise ValueError(f"{label} contains duplicate label {text!r}")
        seen.add(text)
        validated.append(text)
    return tuple(validated)


def _require_canonical_undirected_edges(
    raw: object,
    order: int,
    label: str,
) -> Tuple[Tuple[int, int], ...]:
    """Validate a strictly sorted tuple of undirected edges (u, v) with 0 <= u < v < order."""
    n = require_strict_int(order, "order")
    if n < 1:
        raise ValueError(f"order must be >= 1, got {n}")
    raw_edges = require_strict_tuple(raw, label)
    validated: List[Tuple[int, int]] = []
    prev: Optional[Tuple[int, int]] = None
    for idx, raw_pair in enumerate(raw_edges):
        pair = require_strict_tuple(raw_pair, f"{label}[{idx}]")
        if len(pair) != 2:
            raise ValueError(f"{label}[{idx}] must be a 2-tuple, got length {len(pair)}")
        u = require_strict_int(pair[0], f"{label}[{idx}][0]")
        v = require_strict_int(pair[1], f"{label}[{idx}][1]")
        if not (0 <= u < v < n):
            raise ValueError(
                f"{label}[{idx}] ({u}, {v}) must satisfy 0 <= u < v < {n}"
            )
        edge = (u, v)
        if prev is not None and edge <= prev:
            raise ValueError(
                f"{label} must be strictly sorted without duplicates at index {idx}"
            )
        prev = edge
        validated.append(edge)
    return tuple(validated)


def _require_binary_matrix(
    raw: object,
    size: int,
    label: str,
) -> Tuple[Tuple[int, ...], ...]:
    """Validate an exact size x size tuple-of-tuples with entries in {0, 1}."""
    raw_rows = require_strict_tuple(raw, label)
    if len(raw_rows) != size:
        raise ValueError(f"{label} must have {size} rows, got {len(raw_rows)}")
    rows: List[Tuple[int, ...]] = []
    for r_idx, raw_row in enumerate(raw_rows):
        if type(raw_row) is not tuple:
            raise ValueError(
                f"{label}[{r_idx}] must be an exact tuple, got {type(raw_row).__name__}"
            )
        if len(raw_row) != size:
            raise ValueError(
                f"{label}[{r_idx}] must have length {size}, got {len(raw_row)}"
            )
        for c_idx, entry in enumerate(raw_row):
            if type(entry) is not int:
                raise ValueError(
                    f"{label}[{r_idx}][{c_idx}] must be an exact int, got {type(entry).__name__}"
                )
            if entry != 0 and entry != 1:
                raise ValueError(
                    f"{label}[{r_idx}][{c_idx}] must be 0 or 1, got {entry}"
                )
        rows.append(tuple(raw_row))
    return tuple(rows)


def _require_index_matrix(
    raw: object,
    size: int,
    label: str,
) -> Tuple[Tuple[int, ...], ...]:
    """Validate an exact size x size tuple-of-tuples with entries in [0, size - 1]."""
    raw_rows = require_strict_tuple(raw, label)
    if len(raw_rows) != size:
        raise ValueError(f"{label} must have {size} rows, got {len(raw_rows)}")
    rows: List[Tuple[int, ...]] = []
    for r_idx, raw_row in enumerate(raw_rows):
        if type(raw_row) is not tuple:
            raise ValueError(
                f"{label}[{r_idx}] must be an exact tuple, got {type(raw_row).__name__}"
            )
        if len(raw_row) != size:
            raise ValueError(
                f"{label}[{r_idx}] must have length {size}, got {len(raw_row)}"
            )
        for c_idx, entry in enumerate(raw_row):
            if type(entry) is not int:
                raise ValueError(
                    f"{label}[{r_idx}][{c_idx}] must be an exact int, got {type(entry).__name__}"
                )
            if not (0 <= entry < size):
                raise ValueError(
                    f"{label}[{r_idx}][{c_idx}] must be in [0, {size - 1}], got {entry}"
                )
        rows.append(tuple(raw_row))
    return tuple(rows)


# ---------------------------------------------------------------------------
# SimpleGraph: immutable finite simple undirected graph
# ---------------------------------------------------------------------------


def _validate_and_normalize_simple_graph_fields(
    name: object,
    vertex_labels: object,
    adjacency: object,
    label: str = "graph",
) -> Tuple[str, Tuple[str, ...], Tuple[Tuple[int, ...], ...]]:
    valid_name = require_strict_str(name, f"{label}.name")
    valid_labels = _require_unique_labels(vertex_labels, 1, f"{label}.vertex_labels")
    order = len(valid_labels)
    raw_adj = require_strict_tuple(adjacency, f"{label}.adjacency")
    if len(raw_adj) != order:
        raise ValueError(
            f"{label}.adjacency must have length {order}, got {len(raw_adj)}"
        )
    valid_adj: List[Tuple[int, ...]] = []
    adj_sets: List[Set[int]] = []
    for u in range(order):
        nbrs = _require_sorted_index_tuple(
            raw_adj[u], order, f"{label}.adjacency[{u}]", allow_empty=True
        )
        nbr_set = set(nbrs)
        if u in nbr_set:
            raise ValueError(f"{label}.adjacency[{u}] contains self-loop at {u}")
        valid_adj.append(nbrs)
        adj_sets.append(nbr_set)
    for u in range(order):
        for v in valid_adj[u]:
            if u not in adj_sets[v]:
                raise ValueError(
                    f"{label}.adjacency is not symmetric: ({u}, {v}) present without ({v}, {u})"
                )
    return valid_name, valid_labels, tuple(valid_adj)


@dataclass(frozen=True, slots=True)
class SimpleGraph:
    """Immutable finite simple undirected graph (loopless, symmetric, nonempty)."""

    name: str
    vertex_labels: Tuple[str, ...]
    adjacency: Tuple[Tuple[int, ...], ...]

    def __post_init__(self) -> None:
        raw_name = object.__getattribute__(self, "name")
        raw_vertex_labels = object.__getattribute__(self, "vertex_labels")
        raw_adjacency = object.__getattribute__(self, "adjacency")
        valid_name, valid_labels, valid_adj = _validate_and_normalize_simple_graph_fields(
            raw_name, raw_vertex_labels, raw_adjacency
        )
        object.__setattr__(self, "name", valid_name)
        object.__setattr__(self, "vertex_labels", valid_labels)
        object.__setattr__(self, "adjacency", valid_adj)

    @property
    def order(self) -> int:
        return len(self.vertex_labels)

    @property
    def edge_count(self) -> int:
        return sum(len(nbrs) for nbrs in self.adjacency) // 2

    def neighbors_of(self, vertex: int) -> Tuple[int, ...]:
        idx = require_strict_int(vertex, "vertex")
        if not (0 <= idx < len(self.adjacency)):
            raise KeyError(f"vertex index out of range: {idx}")
        return self.adjacency[idx]


def validate_simple_graph(raw: object, label: str = "graph") -> SimpleGraph:
    """Validate raw as an exact SimpleGraph via consecutive single-pass C-slot snapshot."""
    if type(raw) is not SimpleGraph:
        raise ValueError(
            f"{label} must be an exact SimpleGraph, got {type(raw).__name__}"
        )
    try:
        raw_name = object.__getattribute__(raw, "name")
        raw_vertex_labels = object.__getattribute__(raw, "vertex_labels")
        raw_adjacency = object.__getattribute__(raw, "adjacency")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required SimpleGraph attribute: {exc}"
        ) from exc
    valid_name, valid_labels, valid_adj = _validate_and_normalize_simple_graph_fields(
        raw_name, raw_vertex_labels, raw_adjacency, label=label
    )
    fresh = object.__new__(SimpleGraph)
    object.__setattr__(fresh, "name", valid_name)
    object.__setattr__(fresh, "vertex_labels", valid_labels)
    object.__setattr__(fresh, "adjacency", valid_adj)
    return fresh


def make_simple_graph(
    name: str,
    order: int,
    edges: Tuple[Tuple[int, int], ...],
    vertex_labels: Optional[Tuple[str, ...]] = None,
) -> SimpleGraph:
    """Construct a validated SimpleGraph from exact vertex count and edge 2-tuples."""
    valid_name = require_strict_str(name, "name")
    n = require_strict_int(order, "order")
    if n < 1:
        raise ValueError(f"order must be >= 1, got {n}")
    raw_edges = require_strict_tuple(edges, "edges")
    if vertex_labels is None:
        labels = tuple(f"v{i}" for i in range(n))
    else:
        labels = _require_unique_labels(vertex_labels, n, "vertex_labels")
        if len(labels) != n:
            raise ValueError(
                f"vertex_labels must have length {n}, got {len(labels)}"
            )
    adj_sets: List[Set[int]] = [set() for _ in range(n)]
    seen_edges: Set[Tuple[int, int]] = set()
    for idx, raw_edge in enumerate(raw_edges):
        pair = require_strict_tuple(raw_edge, f"edges[{idx}]")
        if len(pair) != 2:
            raise ValueError(f"edges[{idx}] must be a 2-tuple, got length {len(pair)}")
        u = require_strict_int(pair[0], f"edges[{idx}][0]")
        v = require_strict_int(pair[1], f"edges[{idx}][1]")
        if not (0 <= u < n) or not (0 <= v < n):
            raise ValueError(
                f"edges[{idx}] endpoints ({u}, {v}) out of range [0, {n - 1}]"
            )
        if u == v:
            raise ValueError(f"edges[{idx}] is a self-loop ({u}, {u})")
        canon = (u, v) if u < v else (v, u)
        if canon in seen_edges:
            raise ValueError(f"edges[{idx}] duplicates undirected edge {canon}")
        seen_edges.add(canon)
        adj_sets[u].add(v)
        adj_sets[v].add(u)
    adj_tuple = tuple(tuple(sorted(s)) for s in adj_sets)
    return SimpleGraph(valid_name, labels, adj_tuple)


def graph_complement(graph: SimpleGraph, name: Optional[str] = None) -> SimpleGraph:
    """Return the exact complement simple graph on the same vertex labels."""
    g = validate_simple_graph(graph, "graph")
    out_name = f"overline({g.name})" if name is None else require_strict_str(name, "name")
    n = g.order
    adj_sets = [set(g.adjacency[u]) for u in range(n)]
    comp_adj = tuple(
        tuple(v for v in range(n) if v != u and v not in adj_sets[u])
        for u in range(n)
    )
    return SimpleGraph(out_name, g.vertex_labels, comp_adj)


def extract_connected_components(graph: SimpleGraph) -> Tuple[Tuple[int, ...], ...]:
    """Extract all connected components of graph via BFS in canonical sorted order."""
    g = validate_simple_graph(graph, "graph")
    n = g.order
    visited = [False] * n
    components: List[Tuple[int, ...]] = []
    for start in range(n):
        if visited[start]:
            continue
        visited[start] = True
        queue: deque[int] = deque([start])
        comp: List[int] = []
        while queue:
            u = queue.popleft()
            comp.append(u)
            for v in g.adjacency[u]:
                if not visited[v]:
                    visited[v] = True
                    queue.append(v)
        comp.sort()
        components.append(tuple(comp))
    components.sort(key=lambda c: c[0])
    return tuple(components)


def induced_subgraph(
    graph: SimpleGraph,
    vertices: Tuple[int, ...],
    name: Optional[str] = None,
) -> SimpleGraph:
    """Return the exact induced subgraph of graph on a nonempty sorted vertex tuple."""
    g = validate_simple_graph(graph, "graph")
    verts = _require_sorted_index_tuple(vertices, g.order, "vertices", allow_empty=False)
    out_name = (
        f"{g.name}[{len(verts)}]" if name is None else require_strict_str(name, "name")
    )
    pos_map = {v: i for i, v in enumerate(verts)}
    labels = tuple(g.vertex_labels[v] for v in verts)
    adj = tuple(
        tuple(sorted(pos_map[nbr] for nbr in g.adjacency[v] if nbr in pos_map))
        for v in verts
    )
    return SimpleGraph(out_name, labels, adj)


def count_triangles(graph: SimpleGraph) -> int:
    """Count exact unordered 3-cliques {u, v, w} in graph."""
    g = validate_simple_graph(graph, "graph")
    n = g.order
    masks = [0] * n
    for u in range(n):
        m = 0
        for v in g.adjacency[u]:
            m |= 1 << v
        masks[u] = m
    total = 0
    for u in range(n):
        for v in g.adjacency[u]:
            if v > u:
                common_after_v = (masks[u] & masks[v]) >> (v + 1)
                total += common_after_v.bit_count()
    return total


def find_graph_isomorphism(
    left: SimpleGraph,
    right: SimpleGraph,
) -> Optional[Tuple[int, ...]]:
    """Find an exact graph isomorphism left -> right by backtracking, or None.

    Any returned mapping ``perm`` is independently verified to be a bijection on
    ``0..n-1`` preserving adjacency in both directions for every pair ``(u, v)``.
    """
    g1 = validate_simple_graph(left, "left")
    g2 = validate_simple_graph(right, "right")
    n = g1.order
    if g2.order != n or g1.edge_count != g2.edge_count:
        return None
    deg1 = [len(g1.adjacency[u]) for u in range(n)]
    deg2 = [len(g2.adjacency[v]) for v in range(n)]
    if sorted(deg1) != sorted(deg2):
        return None

    # Neighborhood degree-multiset signature for exact invariant pruning.
    sig1 = [
        (deg1[u], tuple(sorted(deg1[w] for w in g1.adjacency[u])))
        for u in range(n)
    ]
    sig2 = [
        (deg2[v], tuple(sorted(deg2[w] for w in g2.adjacency[v])))
        for v in range(n)
    ]
    if sorted(sig1) != sorted(sig2):
        return None

    adj1_masks = [sum(1 << w for w in g1.adjacency[u]) for u in range(n)]
    adj2_masks = [sum(1 << w for w in g2.adjacency[v]) for v in range(n)]

    candidates: List[Tuple[int, ...]] = [
        tuple(v for v in range(n) if sig2[v] == sig1[u]) for u in range(n)
    ]
    if any(len(c) == 0 for c in candidates):
        return None

    # Order search vertices by smallest candidate list, then highest degree.
    order_seq = sorted(range(n), key=lambda u: (len(candidates[u]), -deg1[u], u))
    mapping = [-1] * n
    used = [False] * n
    placed: List[int] = []

    def backtrack(depth: int) -> bool:
        if depth == n:
            return True
        u = order_seq[depth]
        u_mask = adj1_masks[u]
        for v in candidates[u]:
            if used[v]:
                continue
            v_mask = adj2_masks[v]
            ok = True
            for prev_u in placed:
                prev_v = mapping[prev_u]
                if ((u_mask >> prev_u) & 1) != ((v_mask >> prev_v) & 1):
                    ok = False
                    break
            if not ok:
                continue
            mapping[u] = v
            used[v] = True
            placed.append(u)
            if backtrack(depth + 1):
                return True
            placed.pop()
            used[v] = False
            mapping[u] = -1
        return False

    if not backtrack(0):
        return None

    perm = tuple(mapping)
    # Independent end-to-end verification of the bijection and edge preservation.
    _require_condition(
        len(set(perm)) == n and all(0 <= perm[u] < n for u in range(n)),
        "Isomorphism bijection verification failed",
    )
    for u in range(n):
        for w in range(u + 1, n):
            adj_l = bool((adj1_masks[u] >> w) & 1)
            adj_r = bool((adj2_masks[perm[u]] >> perm[w]) & 1)
            _require_condition(
                adj_l == adj_r,
                f"Isomorphism adjacency mismatch on ({u}, {w}) -> ({perm[u]}, {perm[w]})",
            )
    return perm


# ---------------------------------------------------------------------------
# FiniteBoundedLattice: immutable finite bounded lattice with full axiom checks
# ---------------------------------------------------------------------------


def _verify_bounded_lattice_axioms(
    le_table: Tuple[Tuple[int, ...], ...],
    join_table: Tuple[Tuple[int, ...], ...],
    meet_table: Tuple[Tuple[int, ...], ...],
    bot_index: int,
    top_index: int,
    label: str = "lattice",
) -> None:
    """Independently verify ALL bounded-lattice axioms directly from the tables."""
    n = len(le_table)
    _require_condition(n >= 2, f"{label} must have order >= 2, got {n}")
    _require_condition(
        bot_index != top_index,
        f"{label}.bot_index and top_index must be distinct (got {bot_index})",
    )

    down_masks = [0] * n
    up_masks = [0] * n
    for x in range(n):
        row = le_table[x]
        up_m = 0
        for y in range(n):
            if row[y] == 1:
                up_m |= 1 << y
                down_masks[y] |= 1 << x
        up_masks[x] = up_m

    full_mask = (1 << n) - 1

    # 1. Reflexivity, antisymmetry, transitivity.
    for x in range(n):
        if not ((down_masks[x] >> x) & 1):
            raise VerificationFailure(f"{label} fails reflexivity at element {x}")
        down_x = down_masks[x]
        for y in range(n):
            if (down_masks[y] >> x) & 1:
                if x != y and ((down_x >> y) & 1):
                    raise VerificationFailure(
                        f"{label} fails antisymmetry at ({x}, {y})"
                    )
                if (down_x & down_masks[y]) != down_x:
                    raise VerificationFailure(
                        f"{label} fails transitivity at x={x} <= y={y}"
                    )

    # 2. Unique bot and top.
    if up_masks[bot_index] != full_mask:
        raise VerificationFailure(
            f"{label}.bot_index={bot_index} is not <= all elements"
        )
    if down_masks[top_index] != full_mask:
        raise VerificationFailure(
            f"{label}.top_index={top_index} is not >= all elements"
        )

    # 3. Exact LUB (join) and GLB (meet) for ALL pairs (x, y).
    for x in range(n):
        join_row = join_table[x]
        meet_row = meet_table[x]
        up_x = up_masks[x]
        down_x = down_masks[x]
        for y in range(n):
            j = join_row[y]
            if j != join_table[y][x]:
                raise VerificationFailure(
                    f"{label}.join_table is not commutative at ({x}, {y})"
                )
            ub = up_x & up_masks[y]
            if not ((ub >> j) & 1):
                raise VerificationFailure(
                    f"{label}.join({x}, {y})={j} is not a common upper bound"
                )
            if (ub & up_masks[j]) != ub:
                raise VerificationFailure(
                    f"{label}.join({x}, {y})={j} is not the least upper bound"
                )

            m = meet_row[y]
            if m != meet_table[y][x]:
                raise VerificationFailure(
                    f"{label}.meet_table is not commutative at ({x}, {y})"
                )
            lb = down_x & down_masks[y]
            if not ((lb >> m) & 1):
                raise VerificationFailure(
                    f"{label}.meet({x}, {y})={m} is not a common lower bound"
                )
            if (lb & down_masks[m]) != lb:
                raise VerificationFailure(
                    f"{label}.meet({x}, {y})={m} is not the greatest lower bound"
                )


def _validate_and_normalize_lattice_fields(
    name: object,
    labels: object,
    le_table: object,
    join_table: object,
    meet_table: object,
    bot_index: object,
    top_index: object,
    label: str = "lattice",
) -> Tuple[
    str,
    Tuple[str, ...],
    Tuple[Tuple[int, ...], ...],
    Tuple[Tuple[int, ...], ...],
    Tuple[Tuple[int, ...], ...],
    int,
    int,
]:
    valid_name = require_strict_str(name, f"{label}.name")
    valid_labels = _require_unique_labels(labels, 2, f"{label}.labels")
    order = len(valid_labels)
    valid_bot = require_strict_int(bot_index, f"{label}.bot_index")
    valid_top = require_strict_int(top_index, f"{label}.top_index")
    if not (0 <= valid_bot < order):
        raise ValueError(
            f"{label}.bot_index must be in [0, {order - 1}], got {valid_bot}"
        )
    if not (0 <= valid_top < order):
        raise ValueError(
            f"{label}.top_index must be in [0, {order - 1}], got {valid_top}"
        )
    if valid_bot == valid_top:
        raise ValueError(
            f"{label}.bot_index and top_index must be distinct (got {valid_bot})"
        )
    valid_le = _require_binary_matrix(le_table, order, f"{label}.le_table")
    valid_join = _require_index_matrix(join_table, order, f"{label}.join_table")
    valid_meet = _require_index_matrix(meet_table, order, f"{label}.meet_table")
    _verify_bounded_lattice_axioms(
        valid_le, valid_join, valid_meet, valid_bot, valid_top, label=label
    )
    return (
        valid_name,
        valid_labels,
        valid_le,
        valid_join,
        valid_meet,
        valid_bot,
        valid_top,
    )


@dataclass(frozen=True, slots=True)
class FiniteBoundedLattice:
    """Immutable nontrivial finite bounded lattice represented by exact tuple tables."""

    name: str
    labels: Tuple[str, ...]
    le_table: Tuple[Tuple[int, ...], ...]
    join_table: Tuple[Tuple[int, ...], ...]
    meet_table: Tuple[Tuple[int, ...], ...]
    bot_index: int
    top_index: int

    def __post_init__(self) -> None:
        raw_name = object.__getattribute__(self, "name")
        raw_labels = object.__getattribute__(self, "labels")
        raw_le = object.__getattribute__(self, "le_table")
        raw_join = object.__getattribute__(self, "join_table")
        raw_meet = object.__getattribute__(self, "meet_table")
        raw_bot = object.__getattribute__(self, "bot_index")
        raw_top = object.__getattribute__(self, "top_index")
        (
            valid_name,
            valid_labels,
            valid_le,
            valid_join,
            valid_meet,
            valid_bot,
            valid_top,
        ) = _validate_and_normalize_lattice_fields(
            raw_name,
            raw_labels,
            raw_le,
            raw_join,
            raw_meet,
            raw_bot,
            raw_top,
        )
        object.__setattr__(self, "name", valid_name)
        object.__setattr__(self, "labels", valid_labels)
        object.__setattr__(self, "le_table", valid_le)
        object.__setattr__(self, "join_table", valid_join)
        object.__setattr__(self, "meet_table", valid_meet)
        object.__setattr__(self, "bot_index", valid_bot)
        object.__setattr__(self, "top_index", valid_top)

    @property
    def order(self) -> int:
        return len(self.labels)

    def is_complement(self, left: int, right: int) -> bool:
        x = require_strict_int(left, "left")
        y = require_strict_int(right, "right")
        n = len(self.labels)
        if not (0 <= x < n) or not (0 <= y < n):
            raise KeyError(f"lattice element index out of range: ({x}, {y})")
        return (
            x != y
            and self.meet_table[x][y] == self.bot_index
            and self.join_table[x][y] == self.top_index
        )


def validate_finite_bounded_lattice(
    raw: object,
    label: str = "lattice",
) -> FiniteBoundedLattice:
    """Validate raw as an exact FiniteBoundedLattice via consecutive single-pass C-slot snapshot."""
    if type(raw) is not FiniteBoundedLattice:
        raise ValueError(
            f"{label} must be an exact FiniteBoundedLattice, got {type(raw).__name__}"
        )
    try:
        raw_name = object.__getattribute__(raw, "name")
        raw_labels = object.__getattribute__(raw, "labels")
        raw_le = object.__getattribute__(raw, "le_table")
        raw_join = object.__getattribute__(raw, "join_table")
        raw_meet = object.__getattribute__(raw, "meet_table")
        raw_bot = object.__getattribute__(raw, "bot_index")
        raw_top = object.__getattribute__(raw, "top_index")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required FiniteBoundedLattice attribute: {exc}"
        ) from exc
    (
        valid_name,
        valid_labels,
        valid_le,
        valid_join,
        valid_meet,
        valid_bot,
        valid_top,
    ) = _validate_and_normalize_lattice_fields(
        raw_name,
        raw_labels,
        raw_le,
        raw_join,
        raw_meet,
        raw_bot,
        raw_top,
        label=label,
    )
    fresh = object.__new__(FiniteBoundedLattice)
    object.__setattr__(fresh, "name", valid_name)
    object.__setattr__(fresh, "labels", valid_labels)
    object.__setattr__(fresh, "le_table", valid_le)
    object.__setattr__(fresh, "join_table", valid_join)
    object.__setattr__(fresh, "meet_table", valid_meet)
    object.__setattr__(fresh, "bot_index", valid_bot)
    object.__setattr__(fresh, "top_index", valid_top)
    return fresh


def make_bounded_lattice_from_le(
    name: str,
    labels: Tuple[str, ...],
    le_table: Tuple[Tuple[int, ...], ...],
) -> FiniteBoundedLattice:
    """Construct and validate a FiniteBoundedLattice directly from a 0/1 order table.

    Fails with VerificationFailure if the poset lacks a unique bot/top or if any
    pair lacks a unique LUB (join) or unique GLB (meet).
    """
    valid_name = require_strict_str(name, "name")
    valid_labels = _require_unique_labels(labels, 2, "labels")
    n = len(valid_labels)
    valid_le = _require_binary_matrix(le_table, n, "le_table")

    down_masks = [0] * n
    up_masks = [0] * n
    for x in range(n):
        for y in range(n):
            if valid_le[x][y] == 1:
                up_masks[x] |= 1 << y
                down_masks[y] |= 1 << x

    full_mask = (1 << n) - 1
    for x in range(n):
        _require_condition(
            bool((down_masks[x] >> x) & 1),
            f"{valid_name}: order fails reflexivity at {x}",
        )
        for y in range(n):
            if (down_masks[y] >> x) & 1:
                if x != y:
                    _require_condition(
                        not ((down_masks[x] >> y) & 1),
                        f"{valid_name}: order fails antisymmetry at ({x}, {y})",
                    )
                _require_condition(
                    (down_masks[x] & down_masks[y]) == down_masks[x],
                    f"{valid_name}: order fails transitivity at ({x}, {y})",
                )

    bots = [x for x in range(n) if up_masks[x] == full_mask]
    tops = [x for x in range(n) if down_masks[x] == full_mask]
    _require_condition(
        len(bots) == 1,
        f"{valid_name}: expected unique bot element, found {bots}",
    )
    _require_condition(
        len(tops) == 1,
        f"{valid_name}: expected unique top element, found {tops}",
    )
    bot_index = bots[0]
    top_index = tops[0]

    join_rows: List[Tuple[int, ...]] = []
    meet_rows: List[Tuple[int, ...]] = []
    for x in range(n):
        j_row: List[int] = []
        m_row: List[int] = []
        for y in range(n):
            ub = up_masks[x] & up_masks[y]
            lubs = [u for u in range(n) if ((ub >> u) & 1) and ((ub & up_masks[u]) == ub)]
            _require_condition(
                len(lubs) == 1,
                f"{valid_name}: pair ({x}, {y}) has no unique join (candidates={lubs})",
            )
            j_row.append(lubs[0])

            lb = down_masks[x] & down_masks[y]
            glbs = [w for w in range(n) if ((lb >> w) & 1) and ((lb & down_masks[w]) == lb)]
            _require_condition(
                len(glbs) == 1,
                f"{valid_name}: pair ({x}, {y}) has no unique meet (candidates={glbs})",
            )
            m_row.append(glbs[0])
        join_rows.append(tuple(j_row))
        meet_rows.append(tuple(m_row))

    return FiniteBoundedLattice(
        name=valid_name,
        labels=valid_labels,
        le_table=valid_le,
        join_table=tuple(join_rows),
        meet_table=tuple(meet_rows),
        bot_index=bot_index,
        top_index=top_index,
    )


def make_bounded_lattice_from_covers(
    name: str,
    labels: Tuple[str, ...],
    cover_pairs: Tuple[Tuple[int, int], ...],
) -> FiniteBoundedLattice:
    """Build a FiniteBoundedLattice from reflexive-transitive closure of cover pairs."""
    valid_name = require_strict_str(name, "name")
    valid_labels = _require_unique_labels(labels, 2, "labels")
    n = len(valid_labels)
    raw_pairs = require_strict_tuple(cover_pairs, "cover_pairs")
    reach = [1 << i for i in range(n)]
    for idx, raw_pair in enumerate(raw_pairs):
        pair = require_strict_tuple(raw_pair, f"cover_pairs[{idx}]")
        if len(pair) != 2:
            raise ValueError(f"cover_pairs[{idx}] must be a 2-tuple")
        u = require_strict_int(pair[0], f"cover_pairs[{idx}][0]")
        v = require_strict_int(pair[1], f"cover_pairs[{idx}][1]")
        if not (0 <= u < n) or not (0 <= v < n):
            raise ValueError(
                f"cover_pairs[{idx}] ({u}, {v}) out of range [0, {n - 1}]"
            )
        reach[u] |= 1 << v
    # Warshall transitive closure.
    for k in range(n):
        bit_k = 1 << k
        rk = reach[k]
        for i in range(n):
            if reach[i] & bit_k:
                reach[i] |= rk
    le_table = tuple(
        tuple(1 if ((reach[i] >> j) & 1) else 0 for j in range(n)) for i in range(n)
    )
    return make_bounded_lattice_from_le(valid_name, valid_labels, le_table)


# ---------------------------------------------------------------------------
# ComplementGraphExtraction: exact complement graph & component decomposition
# ---------------------------------------------------------------------------


def _validate_and_normalize_complement_extraction_fields(
    lattice_name: object,
    lattice_order: object,
    bot_index: object,
    top_index: object,
    complement_graph: object,
    components: object,
    isolated_vertices: object,
    non_extremal_non_isolated_components: object,
    label: str = "extraction",
) -> Tuple[
    str,
    int,
    int,
    int,
    SimpleGraph,
    Tuple[Tuple[int, ...], ...],
    Tuple[int, ...],
    Tuple[Tuple[int, ...], ...],
]:
    valid_name = require_strict_str(lattice_name, f"{label}.lattice_name")
    valid_order = require_strict_int(lattice_order, f"{label}.lattice_order")
    if valid_order < 2:
        raise ValueError(f"{label}.lattice_order must be >= 2, got {valid_order}")
    valid_bot = require_strict_int(bot_index, f"{label}.bot_index")
    valid_top = require_strict_int(top_index, f"{label}.top_index")
    if not (0 <= valid_bot < valid_order) or not (0 <= valid_top < valid_order):
        raise ValueError(
            f"{label} extremal indices ({valid_bot}, {valid_top}) out of [0, {valid_order - 1}]"
        )
    if valid_bot == valid_top:
        raise ValueError(f"{label}.bot_index and top_index must be distinct")
    valid_graph = validate_simple_graph(complement_graph, f"{label}.complement_graph")
    if valid_graph.order != valid_order:
        raise ValueError(
            f"{label}.complement_graph.order ({valid_graph.order}) != lattice_order ({valid_order})"
        )
    if valid_graph.neighbors_of(valid_bot) != (valid_top,):
        raise ValueError(
            f"{label}: bot vertex {valid_bot} must have unique neighbor top={valid_top}"
        )
    if valid_graph.neighbors_of(valid_top) != (valid_bot,):
        raise ValueError(
            f"{label}: top vertex {valid_top} must have unique neighbor bot={valid_bot}"
        )

    raw_comps = require_strict_tuple(components, f"{label}.components")
    valid_comps = tuple(
        _require_sorted_index_tuple(
            c, valid_order, f"{label}.components[{idx}]", allow_empty=False
        )
        for idx, c in enumerate(raw_comps)
    )
    expected_comps = extract_connected_components(valid_graph)
    if valid_comps != expected_comps:
        raise ValueError(
            f"{label}.components does not match exact BFS components of complement_graph"
        )

    valid_iso = _require_sorted_index_tuple(
        isolated_vertices, valid_order, f"{label}.isolated_vertices", allow_empty=True
    )
    expected_iso = tuple(
        u for u in range(valid_order) if len(valid_graph.adjacency[u]) == 0
    )
    if valid_iso != expected_iso:
        raise ValueError(
            f"{label}.isolated_vertices does not match degree-0 vertices of complement_graph"
        )

    raw_non_ext = require_strict_tuple(
        non_extremal_non_isolated_components,
        f"{label}.non_extremal_non_isolated_components",
    )
    valid_non_ext = tuple(
        _require_sorted_index_tuple(
            c,
            valid_order,
            f"{label}.non_extremal_non_isolated_components[{idx}]",
            allow_empty=False,
        )
        for idx, c in enumerate(raw_non_ext)
    )
    extremal_comp = (
        (valid_bot, valid_top) if valid_bot < valid_top else (valid_top, valid_bot)
    )
    expected_non_ext = tuple(
        c for c in expected_comps if len(c) >= 2 and c != extremal_comp
    )
    if valid_non_ext != expected_non_ext:
        raise ValueError(
            f"{label}.non_extremal_non_isolated_components does not match "
            "exact non-extremal components of size >= 2"
        )

    return (
        valid_name,
        valid_order,
        valid_bot,
        valid_top,
        valid_graph,
        valid_comps,
        valid_iso,
        valid_non_ext,
    )


@dataclass(frozen=True, slots=True)
class ComplementGraphExtraction:
    """Validated complement graph (L, C) and exact BFS component decomposition."""

    lattice_name: str
    lattice_order: int
    bot_index: int
    top_index: int
    complement_graph: SimpleGraph
    components: Tuple[Tuple[int, ...], ...]
    isolated_vertices: Tuple[int, ...]
    non_extremal_non_isolated_components: Tuple[Tuple[int, ...], ...]

    def __post_init__(self) -> None:
        raw_name = object.__getattribute__(self, "lattice_name")
        raw_order = object.__getattribute__(self, "lattice_order")
        raw_bot = object.__getattribute__(self, "bot_index")
        raw_top = object.__getattribute__(self, "top_index")
        raw_graph = object.__getattribute__(self, "complement_graph")
        raw_comps = object.__getattribute__(self, "components")
        raw_iso = object.__getattribute__(self, "isolated_vertices")
        raw_non_ext = object.__getattribute__(
            self, "non_extremal_non_isolated_components"
        )
        (
            valid_name,
            valid_order,
            valid_bot,
            valid_top,
            valid_graph,
            valid_comps,
            valid_iso,
            valid_non_ext,
        ) = _validate_and_normalize_complement_extraction_fields(
            raw_name,
            raw_order,
            raw_bot,
            raw_top,
            raw_graph,
            raw_comps,
            raw_iso,
            raw_non_ext,
        )
        object.__setattr__(self, "lattice_name", valid_name)
        object.__setattr__(self, "lattice_order", valid_order)
        object.__setattr__(self, "bot_index", valid_bot)
        object.__setattr__(self, "top_index", valid_top)
        object.__setattr__(self, "complement_graph", valid_graph)
        object.__setattr__(self, "components", valid_comps)
        object.__setattr__(self, "isolated_vertices", valid_iso)
        object.__setattr__(
            self, "non_extremal_non_isolated_components", valid_non_ext
        )


def validate_complement_graph_extraction(
    raw: object,
    label: str = "extraction",
) -> ComplementGraphExtraction:
    """Validate raw as an exact ComplementGraphExtraction via consecutive single-pass snapshot."""
    if type(raw) is not ComplementGraphExtraction:
        raise ValueError(
            f"{label} must be an exact ComplementGraphExtraction, got {type(raw).__name__}"
        )
    try:
        raw_name = object.__getattribute__(raw, "lattice_name")
        raw_order = object.__getattribute__(raw, "lattice_order")
        raw_bot = object.__getattribute__(raw, "bot_index")
        raw_top = object.__getattribute__(raw, "top_index")
        raw_graph = object.__getattribute__(raw, "complement_graph")
        raw_comps = object.__getattribute__(raw, "components")
        raw_iso = object.__getattribute__(raw, "isolated_vertices")
        raw_non_ext = object.__getattribute__(
            raw, "non_extremal_non_isolated_components"
        )
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required ComplementGraphExtraction attribute: {exc}"
        ) from exc
    (
        valid_name,
        valid_order,
        valid_bot,
        valid_top,
        valid_graph,
        valid_comps,
        valid_iso,
        valid_non_ext,
    ) = _validate_and_normalize_complement_extraction_fields(
        raw_name,
        raw_order,
        raw_bot,
        raw_top,
        raw_graph,
        raw_comps,
        raw_iso,
        raw_non_ext,
        label=label,
    )
    fresh = object.__new__(ComplementGraphExtraction)
    object.__setattr__(fresh, "lattice_name", valid_name)
    object.__setattr__(fresh, "lattice_order", valid_order)
    object.__setattr__(fresh, "bot_index", valid_bot)
    object.__setattr__(fresh, "top_index", valid_top)
    object.__setattr__(fresh, "complement_graph", valid_graph)
    object.__setattr__(fresh, "components", valid_comps)
    object.__setattr__(fresh, "isolated_vertices", valid_iso)
    object.__setattr__(fresh, "non_extremal_non_isolated_components", valid_non_ext)
    return fresh


def extract_complement_graph(lattice: FiniteBoundedLattice) -> ComplementGraphExtraction:
    """Compute the exact complement graph (L, C) and its BFS connected components."""
    lat = validate_finite_bounded_lattice(lattice, "lattice")
    n = lat.order
    bot = lat.bot_index
    top = lat.top_index
    adj_rows: List[Tuple[int, ...]] = []
    for x in range(n):
        nbrs = [
            y
            for y in range(n)
            if y != x
            and lat.meet_table[x][y] == bot
            and lat.join_table[x][y] == top
        ]
        adj_rows.append(tuple(nbrs))
    comp_graph = SimpleGraph(
        name=f"Compl({lat.name})",
        vertex_labels=lat.labels,
        adjacency=tuple(adj_rows),
    )
    components = extract_connected_components(comp_graph)
    extremal_comp = (bot, top) if bot < top else (top, bot)
    _require_condition(
        extremal_comp in components,
        f"{lat.name}: extremal pair {extremal_comp} is not an isolated K_2 component",
    )
    isolated = tuple(u for u in range(n) if len(comp_graph.adjacency[u]) == 0)
    non_ext_non_iso = tuple(
        c for c in components if len(c) >= 2 and c != extremal_comp
    )
    return ComplementGraphExtraction(
        lattice_name=lat.name,
        lattice_order=n,
        bot_index=bot,
        top_index=top,
        complement_graph=comp_graph,
        components=components,
        isolated_vertices=isolated,
        non_extremal_non_isolated_components=non_ext_non_iso,
    )


# ---------------------------------------------------------------------------
# 5-Layer Dedekind-MacNeille Construction and Master Closure Dichotomy
# ---------------------------------------------------------------------------


def _compute_canonical_macneille_data(
    graph: SimpleGraph,
    mode: str,
) -> Tuple[
    Tuple[Tuple[int, int], ...],
    int,
    int,
    Tuple[int, ...],
    Tuple[int, ...],
    Tuple[int, ...],
    Tuple[Tuple[int, ...], ...],
    Tuple[Tuple[int, ...], ...],
    Tuple[Tuple[int, ...], ...],
    int,
    int,
]:
    """Compute canonical layered poset P(G), exact Galois-closed DM cuts, and tables.

    Returns:
        (pairs, poset_order, lower_layer_mask, le_down, elems, embedded_indices,
         le_table, join_table, meet_table, bot_index, top_index)
    """
    n = graph.order
    adj_sets = [set(graph.adjacency[u]) for u in range(n)]

    pairs_list: List[Tuple[int, int]] = []
    if mode == "ordered_all_non_adj":
        for u in range(n):
            for v in range(n):
                if v not in adj_sets[u]:
                    pairs_list.append((u, v))
    elif mode == "unordered_all_non_adj":
        for u in range(n):
            for v in range(u, n):
                if v not in adj_sets[u]:
                    pairs_list.append((u, v))
    else:
        non_edges = [
            (u, v)
            for u in range(n)
            for v in range(u + 1, n)
            if v not in adj_sets[u]
        ]
        if non_edges:
            covered: Set[int] = set()
            for u, v in non_edges:
                covered.add(u)
                covered.add(v)
            pairs_list = list(non_edges) + [(v, v) for v in range(n) if v not in covered]
        else:
            pairs_list = []

    pairs = tuple(pairs_list)
    m = len(pairs)
    poset_order = 2 * m + n + 2
    bot_poset = 0
    top_poset = poset_order - 1

    # Principal down-set bitmasks in P(G):
    #   0           : bot
    #   1..m        : lower(p_i)
    #   m+1..m+n    : mid(v)
    #   m+n+1..2m+n : upper(p_i)
    #   2m+n+1      : top
    le_down = [0] * poset_order
    for x in range(poset_order):
        le_down[x] |= (1 << bot_poset) | (1 << x)
        le_down[top_poset] |= 1 << x

    lower_layer_mask = ((1 << m) - 1) << 1
    for i, (u, v) in enumerate(pairs):
        a_idx = 1 + i
        b_idx = m + n + 1 + i
        le_down[m + 1 + u] |= 1 << a_idx
        le_down[m + 1 + v] |= 1 << a_idx
        le_down[b_idx] |= (1 << (m + 1 + u)) | (1 << (m + 1 + v)) | lower_layer_mask

    # Generate all Dedekind-MacNeille normal ideals = closure of principal down-sets
    # under arbitrary intersection (exact for finite posets).
    closed_set: Set[int] = {le_down[y] for y in range(poset_order)}
    frontier: List[int] = list(closed_set)
    while frontier:
        cur = frontier.pop()
        for y in range(poset_order):
            nxt = cur & le_down[y]
            if nxt not in closed_set:
                closed_set.add(nxt)
                frontier.append(nxt)

    # Verify every generated mask X equals lowerBounds(upperBounds(X)).
    le_up = [0] * poset_order
    for y in range(poset_order):
        dm = le_down[y]
        for x in range(poset_order):
            if (dm >> x) & 1:
                le_up[x] |= 1 << y

    full_poset_mask = (1 << poset_order) - 1
    for mask in closed_set:
        ub = full_poset_mask
        for x in range(poset_order):
            if (mask >> x) & 1:
                ub &= le_up[x]
        ul = full_poset_mask
        for y in range(poset_order):
            if (ub >> y) & 1:
                ul &= le_down[y]
        _require_condition(
            ul == mask,
            f"DM closure check failed for {graph.name} ({mode}): mask={mask}, ul={ul}",
        )

    elems = tuple(sorted(closed_set))
    lat_order = len(elems)
    mask_to_idx: Dict[int, int] = {mask: idx for idx, mask in enumerate(elems)}

    le_rows: List[Tuple[int, ...]] = []
    up_masks_lat = [0] * lat_order
    for i in range(lat_order):
        ei = elems[i]
        row: List[int] = []
        up_m = 0
        for j in range(lat_order):
            if (ei & elems[j]) == ei:
                row.append(1)
                up_m |= 1 << j
            else:
                row.append(0)
        le_rows.append(tuple(row))
        up_masks_lat[i] = up_m

    meet_rows: List[Tuple[int, ...]] = []
    join_rows: List[Tuple[int, ...]] = []
    for i in range(lat_order):
        ei = elems[i]
        up_i = up_masks_lat[i]
        m_row: List[int] = []
        j_row: List[int] = []
        for j in range(lat_order):
            m_row.append(mask_to_idx[ei & elems[j]])
            ub = up_i & up_masks_lat[j]
            # elems is sorted by increasing integer bitmask; inclusion implies <=,
            # so the lowest set bit of ub is the unique least upper bound.
            j_row.append((ub & -ub).bit_length() - 1)
        meet_rows.append(tuple(m_row))
        join_rows.append(tuple(j_row))

    embedded_indices = tuple(mask_to_idx[le_down[m + 1 + v]] for v in range(n))
    return (
        pairs,
        poset_order,
        lower_layer_mask,
        tuple(le_down),
        elems,
        embedded_indices,
        tuple(le_rows),
        tuple(join_rows),
        tuple(meet_rows),
        mask_to_idx[1],
        mask_to_idx[full_poset_mask],
    )


def _validate_and_normalize_macneille_fields(
    graph_name: object,
    target_graph: object,
    mode: object,
    poset_order: object,
    pair_count: object,
    lattice: object,
    embedded_vertex_indices: object,
    lower_layer_mask: object,
    element_masks: object,
    label: str = "construction",
) -> Tuple[
    str,
    SimpleGraph,
    str,
    int,
    int,
    FiniteBoundedLattice,
    Tuple[int, ...],
    int,
    Tuple[int, ...],
]:
    valid_name = require_strict_str(graph_name, f"{label}.graph_name")
    valid_target = validate_simple_graph(target_graph, f"{label}.target_graph")
    if valid_name != valid_target.name:
        raise ValueError(
            f"{label}.graph_name ({valid_name!r}) != target_graph.name ({valid_target.name!r})"
        )
    valid_mode = _require_construction_mode(mode, f"{label}.mode")
    valid_poset_order = require_strict_int(poset_order, f"{label}.poset_order")
    valid_pair_count = require_strict_int(pair_count, f"{label}.pair_count")
    if valid_pair_count < 0:
        raise ValueError(
            f"{label}.pair_count must be >= 0, got {valid_pair_count}"
        )
    valid_lattice = validate_finite_bounded_lattice(lattice, f"{label}.lattice")
    raw_emb = require_strict_tuple(
        embedded_vertex_indices, f"{label}.embedded_vertex_indices"
    )
    if len(raw_emb) != valid_target.order:
        raise ValueError(
            f"{label}.embedded_vertex_indices length ({len(raw_emb)}) != "
            f"target_graph.order ({valid_target.order})"
        )
    emb_list: List[int] = []
    seen_emb: Set[int] = set()
    for idx, item in enumerate(raw_emb):
        val = require_strict_int(item, f"{label}.embedded_vertex_indices[{idx}]")
        if not (0 <= val < valid_lattice.order):
            raise ValueError(
                f"{label}.embedded_vertex_indices[{idx}]={val} out of range"
            )
        if val == valid_lattice.bot_index or val == valid_lattice.top_index:
            raise ValueError(
                f"{label}.embedded_vertex_indices[{idx}]={val} must be non-extremal"
            )
        if val in seen_emb:
            raise ValueError(
                f"{label}.embedded_vertex_indices contains duplicate index {val}"
            )
        seen_emb.add(val)
        emb_list.append(val)
    valid_emb = tuple(emb_list)

    valid_lower_mask = require_strict_int(
        lower_layer_mask, f"{label}.lower_layer_mask"
    )

    raw_masks = require_strict_tuple(element_masks, f"{label}.element_masks")
    if len(raw_masks) != valid_lattice.order:
        raise ValueError(
            f"{label}.element_masks length ({len(raw_masks)}) != lattice.order ({valid_lattice.order})"
        )
    valid_masks_list: List[int] = []
    for idx, item in enumerate(raw_masks):
        valid_masks_list.append(
            require_strict_int(item, f"{label}.element_masks[{idx}]")
        )
    valid_masks = tuple(valid_masks_list)

    # Independently rebuild the canonical layered poset and complete set of
    # Galois-closed Dedekind-MacNeille cuts from (target_graph, mode) and
    # verify exact agreement of every structural field and lattice table.
    (
        exp_pairs,
        exp_poset_order,
        exp_lower_mask,
        _exp_le_down,
        exp_elems,
        exp_emb,
        exp_le_table,
        exp_join_table,
        exp_meet_table,
        exp_bot,
        exp_top,
    ) = _compute_canonical_macneille_data(valid_target, valid_mode)

    if valid_pair_count != len(exp_pairs):
        raise ValueError(
            f"{label}.pair_count ({valid_pair_count}) != canonical pair_count ({len(exp_pairs)})"
        )
    if valid_poset_order != exp_poset_order:
        raise ValueError(
            f"{label}.poset_order ({valid_poset_order}) != canonical poset_order ({exp_poset_order})"
        )
    if valid_lower_mask != exp_lower_mask:
        raise ValueError(
            f"{label}.lower_layer_mask ({valid_lower_mask}) != canonical ({exp_lower_mask})"
        )
    if valid_masks != exp_elems:
        raise ValueError(
            f"{label}.element_masks does not equal the exact canonical Dedekind-MacNeille "
            f"Galois-closed cuts of ({valid_target.name}, {valid_mode})"
        )
    if valid_emb != exp_emb:
        raise ValueError(
            f"{label}.embedded_vertex_indices ({valid_emb}) != canonical ({exp_emb})"
        )
    if (
        valid_lattice.bot_index != exp_bot
        or valid_lattice.top_index != exp_top
        or valid_lattice.le_table != exp_le_table
        or valid_lattice.join_table != exp_join_table
        or valid_lattice.meet_table != exp_meet_table
    ):
        raise ValueError(
            f"{label}.lattice tables/extrema do not match the canonical Dedekind-MacNeille "
            f"cut lattice of ({valid_target.name}, {valid_mode})"
        )

    return (
        valid_name,
        valid_target,
        valid_mode,
        valid_poset_order,
        valid_pair_count,
        valid_lattice,
        valid_emb,
        valid_lower_mask,
        valid_masks,
    )


@dataclass(frozen=True, slots=True)
class MacNeilleConstruction:
    """Dedekind-MacNeille lattice built from the 5-layer poset P(G) with exact masks."""

    graph_name: str
    target_graph: SimpleGraph
    mode: str
    poset_order: int
    pair_count: int
    lattice: FiniteBoundedLattice
    embedded_vertex_indices: Tuple[int, ...]
    lower_layer_mask: int
    element_masks: Tuple[int, ...]

    def __post_init__(self) -> None:
        raw_graph_name = object.__getattribute__(self, "graph_name")
        raw_target_graph = object.__getattribute__(self, "target_graph")
        raw_mode = object.__getattribute__(self, "mode")
        raw_poset_order = object.__getattribute__(self, "poset_order")
        raw_pair_count = object.__getattribute__(self, "pair_count")
        raw_lattice = object.__getattribute__(self, "lattice")
        raw_emb = object.__getattribute__(self, "embedded_vertex_indices")
        raw_lower_mask = object.__getattribute__(self, "lower_layer_mask")
        raw_elem_masks = object.__getattribute__(self, "element_masks")
        (
            valid_name,
            valid_target,
            valid_mode,
            valid_poset_order,
            valid_pair_count,
            valid_lattice,
            valid_emb,
            valid_lower_mask,
            valid_masks,
        ) = _validate_and_normalize_macneille_fields(
            raw_graph_name,
            raw_target_graph,
            raw_mode,
            raw_poset_order,
            raw_pair_count,
            raw_lattice,
            raw_emb,
            raw_lower_mask,
            raw_elem_masks,
        )
        object.__setattr__(self, "graph_name", valid_name)
        object.__setattr__(self, "target_graph", valid_target)
        object.__setattr__(self, "mode", valid_mode)
        object.__setattr__(self, "poset_order", valid_poset_order)
        object.__setattr__(self, "pair_count", valid_pair_count)
        object.__setattr__(self, "lattice", valid_lattice)
        object.__setattr__(self, "embedded_vertex_indices", valid_emb)
        object.__setattr__(self, "lower_layer_mask", valid_lower_mask)
        object.__setattr__(self, "element_masks", valid_masks)


def validate_macneille_construction(
    raw: object,
    label: str = "construction",
) -> MacNeilleConstruction:
    """Validate raw as an exact MacNeilleConstruction via consecutive single-pass snapshot."""
    if type(raw) is not MacNeilleConstruction:
        raise ValueError(
            f"{label} must be an exact MacNeilleConstruction, got {type(raw).__name__}"
        )
    try:
        raw_graph_name = object.__getattribute__(raw, "graph_name")
        raw_target_graph = object.__getattribute__(raw, "target_graph")
        raw_mode = object.__getattribute__(raw, "mode")
        raw_poset_order = object.__getattribute__(raw, "poset_order")
        raw_pair_count = object.__getattribute__(raw, "pair_count")
        raw_lattice = object.__getattribute__(raw, "lattice")
        raw_emb = object.__getattribute__(raw, "embedded_vertex_indices")
        raw_lower_mask = object.__getattribute__(raw, "lower_layer_mask")
        raw_elem_masks = object.__getattribute__(raw, "element_masks")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required MacNeilleConstruction attribute: {exc}"
        ) from exc
    (
        valid_name,
        valid_target,
        valid_mode,
        valid_poset_order,
        valid_pair_count,
        valid_lattice,
        valid_emb,
        valid_lower_mask,
        valid_masks,
    ) = _validate_and_normalize_macneille_fields(
        raw_graph_name,
        raw_target_graph,
        raw_mode,
        raw_poset_order,
        raw_pair_count,
        raw_lattice,
        raw_emb,
        raw_lower_mask,
        raw_elem_masks,
        label=label,
    )
    fresh = object.__new__(MacNeilleConstruction)
    object.__setattr__(fresh, "graph_name", valid_name)
    object.__setattr__(fresh, "target_graph", valid_target)
    object.__setattr__(fresh, "mode", valid_mode)
    object.__setattr__(fresh, "poset_order", valid_poset_order)
    object.__setattr__(fresh, "pair_count", valid_pair_count)
    object.__setattr__(fresh, "lattice", valid_lattice)
    object.__setattr__(fresh, "embedded_vertex_indices", valid_emb)
    object.__setattr__(fresh, "lower_layer_mask", valid_lower_mask)
    object.__setattr__(fresh, "element_masks", valid_masks)
    return fresh


def build_macneille_construction(
    graph: SimpleGraph,
    mode: str = "ordered_all_non_adj",
    lattice_name: Optional[str] = None,
) -> MacNeilleConstruction:
    """Build the 5-layer Dedekind-MacNeille lattice DM(P(G)) for a finite SimpleGraph."""
    g = validate_simple_graph(graph, "graph")
    valid_mode = _require_construction_mode(mode, "mode")
    n = g.order

    (
        pairs,
        poset_order,
        lower_layer_mask,
        le_down,
        elems,
        embedded_indices,
        le_table,
        join_table,
        meet_table,
        bot_index,
        top_index,
    ) = _compute_canonical_macneille_data(g, valid_mode)
    m = len(pairs)
    full_poset_mask = (1 << poset_order) - 1

    # Build human-readable unique labels for every element of DM(P(G)).
    mid_mask_to_v = {le_down[m + 1 + v]: v for v in range(n)}
    lower_mask_to_i = {le_down[1 + i]: i for i in range(m)}
    upper_mask_to_i = {le_down[m + n + 1 + i]: i for i in range(m)}
    labels_list: List[str] = []
    for idx, mask in enumerate(elems):
        if mask == 1:
            labels_list.append("bot")
        elif mask == full_poset_mask:
            labels_list.append("top")
        elif mask in mid_mask_to_v:
            v = mid_mask_to_v[mask]
            labels_list.append(f"mid({v}:{g.vertex_labels[v]})")
        elif mask in lower_mask_to_i:
            i = lower_mask_to_i[mask]
            labels_list.append(f"lower({i}:{pairs[i][0]},{pairs[i][1]})")
        elif mask in upper_mask_to_i:
            i = upper_mask_to_i[mask]
            labels_list.append(f"upper({i}:{pairs[i][0]},{pairs[i][1]})")
        else:
            labels_list.append(f"cut({idx}:0x{mask:x})")

    default_lat_name = {
        "ordered_all_non_adj": f"L_DM_ord({g.name})",
        "unordered_all_non_adj": f"L_unord({g.name})",
        "compact_non_edges": f"L_compact({g.name})",
    }[valid_mode]
    out_lat_name = (
        default_lat_name
        if lattice_name is None
        else require_strict_str(lattice_name, "lattice_name")
    )

    lattice = FiniteBoundedLattice(
        name=out_lat_name,
        labels=tuple(labels_list),
        le_table=le_table,
        join_table=join_table,
        meet_table=meet_table,
        bot_index=bot_index,
        top_index=top_index,
    )
    return MacNeilleConstruction(
        graph_name=g.name,
        target_graph=g,
        mode=valid_mode,
        poset_order=poset_order,
        pair_count=m,
        lattice=lattice,
        embedded_vertex_indices=embedded_indices,
        lower_layer_mask=lower_layer_mask,
        element_masks=elems,
    )


def verify_master_closure_dichotomy(
    construction: MacNeilleConstruction,
) -> Tuple[int, int, int, int]:
    """Verify the Master Closure Dichotomy on EVERY X in DM(P(G)) \\ {bot, top}.

    Returns ``(vertex_count, sub_lower_only_count, sup_lower_only_count, both_lower_count)``.
    Raises VerificationFailure if any non-extremal element violates the dichotomy.
    """
    c = validate_macneille_construction(construction, "construction")
    lat = c.lattice
    emb_set = set(c.embedded_vertex_indices)
    low_mask = c.lower_layer_mask
    allowed_low_mask = 1 | low_mask

    vertex_count = 0
    sub_only = 0
    sup_only = 0
    both_low = 0

    for idx in range(lat.order):
        if idx == lat.bot_index or idx == lat.top_index:
            continue
        if idx in emb_set:
            vertex_count += 1
            continue
        mask = c.element_masks[idx]
        is_sub_lower = (mask & ~allowed_low_mask) == 0
        is_sup_lower = (mask & low_mask) == low_mask
        _require_condition(
            is_sub_lower or is_sup_lower,
            f"{c.graph_name} ({c.mode}): non-extremal element {idx} ({lat.labels[idx]}) "
            "violates Master Closure Dichotomy",
        )
        if is_sub_lower and is_sup_lower:
            both_low += 1
        elif is_sub_lower:
            sub_only += 1
        else:
            sup_only += 1

    _require_condition(
        vertex_count == len(c.embedded_vertex_indices),
        f"{c.graph_name}: embedded vertex count mismatch",
    )
    return vertex_count, sub_only, sup_only, both_low


# ---------------------------------------------------------------------------
# Report Dataclasses (all frozen, slotted, pure tuples, tight invariants)
# ---------------------------------------------------------------------------


def _validate_and_normalize_realization_result_fields(
    graph_name: object,
    mode: object,
    graph_order: object,
    graph_edge_count: object,
    target_edges: object,
    graph_component_sizes: object,
    pair_count: object,
    poset_order: object,
    lattice_order: object,
    total_component_count: object,
    non_extremal_non_isolated_component_sizes: object,
    isolated_vertex_count: object,
    outside_embedded_isolated_count: object,
    master_dichotomy_vertex_count: object,
    master_dichotomy_sub_lower_only_count: object,
    master_dichotomy_sup_lower_only_count: object,
    master_dichotomy_both_lower_count: object,
    master_dichotomy_verified: object,
    exact_isomorphism_verified: object,
    outside_all_isolated_verified: object,
    label: str = "realization_result",
) -> RealizationCanonicalSpec:
    v_graph_name = require_strict_str(graph_name, f"{label}.graph_name")
    v_mode = _require_construction_mode(mode, f"{label}.mode")
    v_graph_order = require_strict_int(graph_order, f"{label}.graph_order")
    if v_graph_order < 1:
        raise ValueError(f"{label}.graph_order must be >= 1, got {v_graph_order}")
    v_graph_edges = require_strict_int(graph_edge_count, f"{label}.graph_edge_count")
    v_target_edges = _require_canonical_undirected_edges(
        target_edges, v_graph_order, f"{label}.target_edges"
    )
    if len(v_target_edges) != v_graph_edges:
        raise ValueError(
            f"{label}.target_edges length ({len(v_target_edges)}) != "
            f"graph_edge_count ({v_graph_edges})"
        )
    v_comp_sizes = _require_descending_positive_sizes(
        graph_component_sizes, f"{label}.graph_component_sizes", allow_empty=False
    )
    if sum(v_comp_sizes) != v_graph_order:
        raise ValueError(
            f"{label}.graph_component_sizes sum ({sum(v_comp_sizes)}) != graph_order ({v_graph_order})"
        )
    # Recompute exact BFS component sizes and degrees directly from target_edges.
    rebuilt_target = make_simple_graph(v_graph_name, v_graph_order, v_target_edges)
    rebuilt_comp_sizes = tuple(
        sorted((len(c) for c in extract_connected_components(rebuilt_target)), reverse=True)
    )
    if v_comp_sizes != rebuilt_comp_sizes:
        raise ValueError(
            f"{label}.graph_component_sizes ({v_comp_sizes}) != exact components of "
            f"target_edges ({rebuilt_comp_sizes})"
        )

    v_pair_count = require_strict_int(pair_count, f"{label}.pair_count")
    if v_pair_count < 0:
        raise ValueError(f"{label}.pair_count must be >= 0, got {v_pair_count}")
    if v_mode == "ordered_all_non_adj":
        expected_pairs = v_graph_order * v_graph_order - 2 * v_graph_edges
        if v_pair_count != expected_pairs:
            raise ValueError(
                f"{label}.pair_count ({v_pair_count}) != n^2 - 2|E| ({expected_pairs}) "
                "for ordered_all_non_adj"
            )
    elif v_mode == "unordered_all_non_adj":
        expected_pairs = v_graph_order * (v_graph_order + 1) // 2 - v_graph_edges
        if v_pair_count != expected_pairs:
            raise ValueError(
                f"{label}.pair_count ({v_pair_count}) != n(n+1)/2 - |E| ({expected_pairs}) "
                "for unordered_all_non_adj"
            )
    else:
        non_edge_count = v_graph_order * (v_graph_order - 1) // 2 - v_graph_edges
        if non_edge_count == 0:
            expected_compact_pairs = 0
        else:
            universal_count = sum(
                1
                for u in range(v_graph_order)
                if len(rebuilt_target.adjacency[u]) == v_graph_order - 1
            )
            expected_compact_pairs = non_edge_count + universal_count
        if v_pair_count != expected_compact_pairs:
            raise ValueError(
                f"{label}.pair_count ({v_pair_count}) != exact compact pair count "
                f"({expected_compact_pairs})"
            )

    v_poset_order = require_strict_int(poset_order, f"{label}.poset_order")
    expected_poset = 2 * v_pair_count + v_graph_order + 2
    if v_poset_order != expected_poset:
        raise ValueError(
            f"{label}.poset_order ({v_poset_order}) != 2*pair_count + graph_order + 2 ({expected_poset})"
        )

    v_lattice_order = require_strict_int(lattice_order, f"{label}.lattice_order")
    if v_lattice_order < v_poset_order:
        raise ValueError(
            f"{label}.lattice_order ({v_lattice_order}) < poset_order ({v_poset_order})"
        )

    v_non_iso_sizes = _require_descending_positive_sizes(
        non_extremal_non_isolated_component_sizes,
        f"{label}.non_extremal_non_isolated_component_sizes",
        allow_empty=True,
    )
    expected_non_iso = tuple(s for s in v_comp_sizes if s >= 2)
    if v_non_iso_sizes != expected_non_iso:
        raise ValueError(
            f"{label}.non_extremal_non_isolated_component_sizes ({v_non_iso_sizes}) != "
            f"non-singleton graph components ({expected_non_iso})"
        )

    v_outside_iso = require_strict_int(
        outside_embedded_isolated_count, f"{label}.outside_embedded_isolated_count"
    )
    expected_outside = v_lattice_order - 2 - v_graph_order
    if v_outside_iso != expected_outside or v_outside_iso < 0:
        raise ValueError(
            f"{label}.outside_embedded_isolated_count ({v_outside_iso}) != "
            f"lattice_order - 2 - graph_order ({expected_outside})"
        )

    v_iso = require_strict_int(isolated_vertex_count, f"{label}.isolated_vertex_count")
    expected_iso = v_outside_iso + v_comp_sizes.count(1)
    if v_iso != expected_iso:
        raise ValueError(
            f"{label}.isolated_vertex_count ({v_iso}) != expected ({expected_iso})"
        )

    v_total_comps = require_strict_int(
        total_component_count, f"{label}.total_component_count"
    )
    expected_total_comps = 1 + len(v_non_iso_sizes) + v_iso
    if v_total_comps != expected_total_comps:
        raise ValueError(
            f"{label}.total_component_count ({v_total_comps}) != "
            f"1 + |non_iso| + isolated ({expected_total_comps})"
        )

    v_dich_vert = require_strict_int(
        master_dichotomy_vertex_count, f"{label}.master_dichotomy_vertex_count"
    )
    if v_dich_vert != v_graph_order:
        raise ValueError(
            f"{label}.master_dichotomy_vertex_count ({v_dich_vert}) != graph_order ({v_graph_order})"
        )
    v_sub_only = require_strict_int(
        master_dichotomy_sub_lower_only_count,
        f"{label}.master_dichotomy_sub_lower_only_count",
    )
    v_sup_only = require_strict_int(
        master_dichotomy_sup_lower_only_count,
        f"{label}.master_dichotomy_sup_lower_only_count",
    )
    v_both = require_strict_int(
        master_dichotomy_both_lower_count,
        f"{label}.master_dichotomy_both_lower_count",
    )
    if v_sub_only < 0 or v_sup_only < 0 or v_both < 0:
        raise ValueError(f"{label} dichotomy counts must be non-negative")
    # X <= {bot} U A and A <= X uniquely forces X = {bot} U A, so at most 1 cut satisfies both.
    if v_both > 1:
        raise ValueError(
            f"{label}.master_dichotomy_both_lower_count must be <= 1, got {v_both}"
        )
    if v_sub_only + v_sup_only + v_both != v_outside_iso:
        raise ValueError(
            f"{label}: dichotomy partition sum ({v_sub_only + v_sup_only + v_both}) != "
            f"outside_embedded_isolated_count ({v_outside_iso})"
        )

    v_dich_ok = require_strict_bool(
        master_dichotomy_verified, f"{label}.master_dichotomy_verified"
    )
    v_iso_ok = require_strict_bool(
        exact_isomorphism_verified, f"{label}.exact_isomorphism_verified"
    )
    v_out_ok = require_strict_bool(
        outside_all_isolated_verified, f"{label}.outside_all_isolated_verified"
    )
    if not (v_dich_ok and v_iso_ok and v_out_ok):
        raise ValueError(f"{label}: all three verification booleans must be True")

    return (
        v_graph_name,
        v_mode,
        v_graph_order,
        v_graph_edges,
        v_target_edges,
        v_comp_sizes,
        v_pair_count,
        v_poset_order,
        v_lattice_order,
        v_total_comps,
        v_non_iso_sizes,
        v_iso,
        v_outside_iso,
        v_dich_vert,
        v_sub_only,
        v_sup_only,
        v_both,
        v_dich_ok,
        v_iso_ok,
        v_out_ok,
    )


@dataclass(frozen=True, slots=True)
class RealizationResult:
    """Verified finite Dedekind-MacNeille complement-graph realization report."""

    graph_name: str
    mode: str
    graph_order: int
    graph_edge_count: int
    target_edges: Tuple[Tuple[int, int], ...]
    graph_component_sizes: Tuple[int, ...]
    pair_count: int
    poset_order: int
    lattice_order: int
    total_component_count: int
    non_extremal_non_isolated_component_sizes: Tuple[int, ...]
    isolated_vertex_count: int
    outside_embedded_isolated_count: int
    master_dichotomy_vertex_count: int
    master_dichotomy_sub_lower_only_count: int
    master_dichotomy_sup_lower_only_count: int
    master_dichotomy_both_lower_count: int
    master_dichotomy_verified: bool
    exact_isomorphism_verified: bool
    outside_all_isolated_verified: bool

    def __post_init__(self) -> None:
        raw_graph_name = object.__getattribute__(self, "graph_name")
        raw_mode = object.__getattribute__(self, "mode")
        raw_graph_order = object.__getattribute__(self, "graph_order")
        raw_graph_edges = object.__getattribute__(self, "graph_edge_count")
        raw_target_edges = object.__getattribute__(self, "target_edges")
        raw_comp_sizes = object.__getattribute__(self, "graph_component_sizes")
        raw_pair_count = object.__getattribute__(self, "pair_count")
        raw_poset_order = object.__getattribute__(self, "poset_order")
        raw_lattice_order = object.__getattribute__(self, "lattice_order")
        raw_total_comps = object.__getattribute__(self, "total_component_count")
        raw_non_iso = object.__getattribute__(
            self, "non_extremal_non_isolated_component_sizes"
        )
        raw_iso = object.__getattribute__(self, "isolated_vertex_count")
        raw_outside_iso = object.__getattribute__(
            self, "outside_embedded_isolated_count"
        )
        raw_dich_vert = object.__getattribute__(self, "master_dichotomy_vertex_count")
        raw_sub_only = object.__getattribute__(
            self, "master_dichotomy_sub_lower_only_count"
        )
        raw_sup_only = object.__getattribute__(
            self, "master_dichotomy_sup_lower_only_count"
        )
        raw_both = object.__getattribute__(self, "master_dichotomy_both_lower_count")
        raw_dich_ok = object.__getattribute__(self, "master_dichotomy_verified")
        raw_iso_ok = object.__getattribute__(self, "exact_isomorphism_verified")
        raw_out_ok = object.__getattribute__(self, "outside_all_isolated_verified")
        validated = _validate_and_normalize_realization_result_fields(
            raw_graph_name,
            raw_mode,
            raw_graph_order,
            raw_graph_edges,
            raw_target_edges,
            raw_comp_sizes,
            raw_pair_count,
            raw_poset_order,
            raw_lattice_order,
            raw_total_comps,
            raw_non_iso,
            raw_iso,
            raw_outside_iso,
            raw_dich_vert,
            raw_sub_only,
            raw_sup_only,
            raw_both,
            raw_dich_ok,
            raw_iso_ok,
            raw_out_ok,
        )
        field_names = (
            "graph_name",
            "mode",
            "graph_order",
            "graph_edge_count",
            "target_edges",
            "graph_component_sizes",
            "pair_count",
            "poset_order",
            "lattice_order",
            "total_component_count",
            "non_extremal_non_isolated_component_sizes",
            "isolated_vertex_count",
            "outside_embedded_isolated_count",
            "master_dichotomy_vertex_count",
            "master_dichotomy_sub_lower_only_count",
            "master_dichotomy_sup_lower_only_count",
            "master_dichotomy_both_lower_count",
            "master_dichotomy_verified",
            "exact_isomorphism_verified",
            "outside_all_isolated_verified",
        )
        for fname, val in zip(field_names, validated):
            object.__setattr__(self, fname, val)

    def canonical_spec(self) -> RealizationCanonicalSpec:
        return (
            self.graph_name,
            self.mode,
            self.graph_order,
            self.graph_edge_count,
            self.target_edges,
            self.graph_component_sizes,
            self.pair_count,
            self.poset_order,
            self.lattice_order,
            self.total_component_count,
            self.non_extremal_non_isolated_component_sizes,
            self.isolated_vertex_count,
            self.outside_embedded_isolated_count,
            self.master_dichotomy_vertex_count,
            self.master_dichotomy_sub_lower_only_count,
            self.master_dichotomy_sup_lower_only_count,
            self.master_dichotomy_both_lower_count,
            self.master_dichotomy_verified,
            self.exact_isomorphism_verified,
            self.outside_all_isolated_verified,
        )


def validate_realization_result(
    raw: object,
    label: str = "realization_result",
) -> RealizationResult:
    """Validate raw as an exact RealizationResult via consecutive single-pass C-slot snapshot."""
    if type(raw) is not RealizationResult:
        raise ValueError(
            f"{label} must be an exact RealizationResult, got {type(raw).__name__}"
        )
    try:
        raw_graph_name = object.__getattribute__(raw, "graph_name")
        raw_mode = object.__getattribute__(raw, "mode")
        raw_graph_order = object.__getattribute__(raw, "graph_order")
        raw_graph_edges = object.__getattribute__(raw, "graph_edge_count")
        raw_target_edges = object.__getattribute__(raw, "target_edges")
        raw_comp_sizes = object.__getattribute__(raw, "graph_component_sizes")
        raw_pair_count = object.__getattribute__(raw, "pair_count")
        raw_poset_order = object.__getattribute__(raw, "poset_order")
        raw_lattice_order = object.__getattribute__(raw, "lattice_order")
        raw_total_comps = object.__getattribute__(raw, "total_component_count")
        raw_non_iso = object.__getattribute__(
            raw, "non_extremal_non_isolated_component_sizes"
        )
        raw_iso = object.__getattribute__(raw, "isolated_vertex_count")
        raw_outside_iso = object.__getattribute__(
            raw, "outside_embedded_isolated_count"
        )
        raw_dich_vert = object.__getattribute__(raw, "master_dichotomy_vertex_count")
        raw_sub_only = object.__getattribute__(
            raw, "master_dichotomy_sub_lower_only_count"
        )
        raw_sup_only = object.__getattribute__(
            raw, "master_dichotomy_sup_lower_only_count"
        )
        raw_both = object.__getattribute__(raw, "master_dichotomy_both_lower_count")
        raw_dich_ok = object.__getattribute__(raw, "master_dichotomy_verified")
        raw_iso_ok = object.__getattribute__(raw, "exact_isomorphism_verified")
        raw_out_ok = object.__getattribute__(raw, "outside_all_isolated_verified")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required RealizationResult attribute: {exc}"
        ) from exc
    validated = _validate_and_normalize_realization_result_fields(
        raw_graph_name,
        raw_mode,
        raw_graph_order,
        raw_graph_edges,
        raw_target_edges,
        raw_comp_sizes,
        raw_pair_count,
        raw_poset_order,
        raw_lattice_order,
        raw_total_comps,
        raw_non_iso,
        raw_iso,
        raw_outside_iso,
        raw_dich_vert,
        raw_sub_only,
        raw_sup_only,
        raw_both,
        raw_dich_ok,
        raw_iso_ok,
        raw_out_ok,
        label=label,
    )
    fresh = object.__new__(RealizationResult)
    field_names = (
        "graph_name",
        "mode",
        "graph_order",
        "graph_edge_count",
        "target_edges",
        "graph_component_sizes",
        "pair_count",
        "poset_order",
        "lattice_order",
        "total_component_count",
        "non_extremal_non_isolated_component_sizes",
        "isolated_vertex_count",
        "outside_embedded_isolated_count",
        "master_dichotomy_vertex_count",
        "master_dichotomy_sub_lower_only_count",
        "master_dichotomy_sup_lower_only_count",
        "master_dichotomy_both_lower_count",
        "master_dichotomy_verified",
        "exact_isomorphism_verified",
        "outside_all_isolated_verified",
    )
    for fname, val in zip(field_names, validated):
        object.__setattr__(fresh, fname, val)
    return fresh


def verify_graph_realization(
    graph: SimpleGraph,
    mode: str = "ordered_all_non_adj",
) -> RealizationResult:
    """Build DM(P(G)) in the requested mode and verify all realization theorems."""
    g = validate_simple_graph(graph, "graph")
    valid_mode = _require_construction_mode(mode, "mode")
    construction = build_macneille_construction(g, mode=valid_mode)
    lat = construction.lattice
    extraction = extract_complement_graph(lat)
    comp_g = extraction.complement_graph

    # 1. Verify Master Closure Dichotomy on every non-extremal closed set.
    dich_vert, sub_only, sup_only, both_low = verify_master_closure_dichotomy(
        construction
    )

    # 2. Verify exact canonical embedding v -> embedded_vertex_indices[v]
    #    and verify EVERY element outside {bot, top} union emb(V) is isolated!
    emb = construction.embedded_vertex_indices
    emb_set = set(emb)
    for u in range(g.order):
        lu = emb[u]
        for v in range(u + 1, g.order):
            lv = emb[v]
            adj_g = v in g.adjacency[u]
            adj_c = lv in comp_g.adjacency[lu]
            _require_condition(
                adj_g == adj_c,
                f"{g.name} ({valid_mode}): complement adjacency mismatch on ({u}, {v})",
            )

    outside_indices = [
        x
        for x in range(lat.order)
        if x != lat.bot_index and x != lat.top_index and x not in emb_set
    ]
    for x in outside_indices:
        _require_condition(
            len(comp_g.adjacency[x]) == 0,
            f"{g.name} ({valid_mode}): element {x} ({lat.labels[x]}) outside "
            f"{{bot, top}} union V(G) is not isolated (neighbors={comp_g.adjacency[x]})",
        )

    # 3. Independently check exact graph isomorphism on the non-extremal
    #    non-isolated BFS components (without relying on embedded_vertex_indices).
    g_comps = extract_connected_components(g)
    g_comp_sizes = tuple(sorted((len(c) for c in g_comps), reverse=True))
    g_non_iso_verts = tuple(sorted(v for c in g_comps if len(c) >= 2 for v in c))
    lat_non_iso_verts = tuple(
        sorted(v for c in extraction.non_extremal_non_isolated_components for v in c)
    )
    _require_condition(
        len(g_non_iso_verts) == len(lat_non_iso_verts),
        f"{g.name} ({valid_mode}): non-isolated vertex count mismatch "
        f"({len(g_non_iso_verts)} vs {len(lat_non_iso_verts)})",
    )
    if len(g_non_iso_verts) > 0:
        g_core = induced_subgraph(g, g_non_iso_verts, name=f"{g.name}_non_iso")
        lat_core = induced_subgraph(
            comp_g, lat_non_iso_verts, name=f"Compl({lat.name})_non_iso"
        )
        iso_perm = find_graph_isomorphism(g_core, lat_core)
        _require_condition(
            iso_perm is not None,
            f"{g.name} ({valid_mode}): non-extremal non-isolated components of (L, C) "
            "are NOT isomorphic to non-isolated part of G",
        )
    else:
        _require_condition(
            len(extraction.non_extremal_non_isolated_components) == 0,
            f"{g.name} ({valid_mode}): edgeless graph must produce 0 non-isolated non-extremal components",
        )

    non_iso_sizes = tuple(
        sorted(
            (len(c) for c in extraction.non_extremal_non_isolated_components),
            reverse=True,
        )
    )
    target_edges = tuple(
        (u, v) for u in range(g.order) for v in g.adjacency[u] if u < v
    )
    return RealizationResult(
        graph_name=g.name,
        mode=valid_mode,
        graph_order=g.order,
        graph_edge_count=g.edge_count,
        target_edges=target_edges,
        graph_component_sizes=g_comp_sizes,
        pair_count=construction.pair_count,
        poset_order=construction.poset_order,
        lattice_order=lat.order,
        total_component_count=len(extraction.components),
        non_extremal_non_isolated_component_sizes=non_iso_sizes,
        isolated_vertex_count=len(extraction.isolated_vertices),
        outside_embedded_isolated_count=len(outside_indices),
        master_dichotomy_vertex_count=dich_vert,
        master_dichotomy_sub_lower_only_count=sub_only,
        master_dichotomy_sup_lower_only_count=sup_only,
        master_dichotomy_both_lower_count=both_low,
        master_dichotomy_verified=True,
        exact_isomorphism_verified=True,
        outside_all_isolated_verified=True,
    )


# ---------------------------------------------------------------------------
# Triangle-Free Complement Obstruction & Transitive Orientation Verification
# ---------------------------------------------------------------------------


def _validate_and_normalize_tf_lattice_fields(
    lattice_name: object,
    lattice_order: object,
    non_extremal_order: object,
    complement_edge_count: object,
    non_complement_edge_count: object,
    comparability_edge_count: object,
    non_complement_triangle_count: object,
    non_complement_is_triangle_free: object,
    comparability_subset_of_non_complement: object,
    non_complement_equals_comparability: object,
    implication_holds: object,
    label: str = "triangle_free_lattice_result",
) -> TriangleFreeLatticeCanonicalSpec:
    v_name = require_strict_str(lattice_name, f"{label}.lattice_name")
    v_lat_order = require_strict_int(lattice_order, f"{label}.lattice_order")
    if v_lat_order < 2:
        raise ValueError(f"{label}.lattice_order must be >= 2, got {v_lat_order}")
    v_non_ext = require_strict_int(non_extremal_order, f"{label}.non_extremal_order")
    if v_non_ext != v_lat_order - 2:
        raise ValueError(
            f"{label}.non_extremal_order ({v_non_ext}) != lattice_order - 2 ({v_lat_order - 2})"
        )
    v_c_edges = require_strict_int(
        complement_edge_count, f"{label}.complement_edge_count"
    )
    v_nc_edges = require_strict_int(
        non_complement_edge_count, f"{label}.non_complement_edge_count"
    )
    v_comp_edges = require_strict_int(
        comparability_edge_count, f"{label}.comparability_edge_count"
    )
    total_pairs = v_non_ext * (v_non_ext - 1) // 2
    if v_c_edges < 0 or v_nc_edges < 0 or v_c_edges + v_nc_edges != total_pairs:
        raise ValueError(
            f"{label}: complement_edge_count ({v_c_edges}) + non_complement_edge_count "
            f"({v_nc_edges}) != C(|M|, 2) ({total_pairs})"
        )
    if not (0 <= v_comp_edges <= v_nc_edges):
        raise ValueError(
            f"{label}.comparability_edge_count ({v_comp_edges}) must lie in [0, {v_nc_edges}]"
        )
    v_tris = require_strict_int(
        non_complement_triangle_count, f"{label}.non_complement_triangle_count"
    )
    max_tris = (
        min(
            v_non_ext * (v_non_ext - 1) * (v_non_ext - 2) // 6,
            (v_nc_edges * (v_non_ext - 2)) // 3,
        )
        if (v_non_ext >= 3 and v_nc_edges >= 3)
        else 0
    )
    if not (0 <= v_tris <= max_tris):
        raise ValueError(
            f"{label}.non_complement_triangle_count ({v_tris}) outside [0, {max_tris}]"
        )
    v_tf = require_strict_bool(
        non_complement_is_triangle_free, f"{label}.non_complement_is_triangle_free"
    )
    if v_tf != (v_tris == 0):
        raise ValueError(
            f"{label}.non_complement_is_triangle_free ({v_tf}) disagrees with triangle count ({v_tris})"
        )
    # Mantel's theorem: every triangle-free graph on m vertices has at most floor(m^2 / 4) edges.
    if v_tf and v_nc_edges > (v_non_ext * v_non_ext) // 4:
        raise ValueError(
            f"{label}: triangle-free non-complement graph on {v_non_ext} vertices cannot have "
            f"{v_nc_edges} > {(v_non_ext * v_non_ext) // 4} edges (Mantel bound)"
        )
    v_sub = require_strict_bool(
        comparability_subset_of_non_complement,
        f"{label}.comparability_subset_of_non_complement",
    )
    if not v_sub:
        raise ValueError(
            f"{label}.comparability_subset_of_non_complement must be True"
        )
    v_eq = require_strict_bool(
        non_complement_equals_comparability,
        f"{label}.non_complement_equals_comparability",
    )
    if v_eq != (v_comp_edges == v_nc_edges):
        raise ValueError(
            f"{label}.non_complement_equals_comparability ({v_eq}) disagrees with "
            f"edge equality ({v_comp_edges} == {v_nc_edges})"
        )
    v_imp = require_strict_bool(implication_holds, f"{label}.implication_holds")
    expected_imp = (not v_tf) or v_eq
    if v_imp != expected_imp or not v_imp:
        raise ValueError(
            f"{label}.implication_holds must be True and equal (not tf or eq)"
        )
    return (
        v_name,
        v_lat_order,
        v_non_ext,
        v_c_edges,
        v_nc_edges,
        v_comp_edges,
        v_tris,
        v_tf,
        v_sub,
        v_eq,
        v_imp,
    )


@dataclass(frozen=True, slots=True)
class TriangleFreeObstructionLatticeResult:
    """Verification of the triangle-free non-complement comparability theorem on L."""

    lattice_name: str
    lattice_order: int
    non_extremal_order: int
    complement_edge_count: int
    non_complement_edge_count: int
    comparability_edge_count: int
    non_complement_triangle_count: int
    non_complement_is_triangle_free: bool
    comparability_subset_of_non_complement: bool
    non_complement_equals_comparability: bool
    implication_holds: bool

    def __post_init__(self) -> None:
        raw_name = object.__getattribute__(self, "lattice_name")
        raw_lat_order = object.__getattribute__(self, "lattice_order")
        raw_non_ext = object.__getattribute__(self, "non_extremal_order")
        raw_c_edges = object.__getattribute__(self, "complement_edge_count")
        raw_nc_edges = object.__getattribute__(self, "non_complement_edge_count")
        raw_comp_edges = object.__getattribute__(self, "comparability_edge_count")
        raw_tris = object.__getattribute__(self, "non_complement_triangle_count")
        raw_tf = object.__getattribute__(self, "non_complement_is_triangle_free")
        raw_sub = object.__getattribute__(
            self, "comparability_subset_of_non_complement"
        )
        raw_eq = object.__getattribute__(self, "non_complement_equals_comparability")
        raw_imp = object.__getattribute__(self, "implication_holds")
        validated = _validate_and_normalize_tf_lattice_fields(
            raw_name,
            raw_lat_order,
            raw_non_ext,
            raw_c_edges,
            raw_nc_edges,
            raw_comp_edges,
            raw_tris,
            raw_tf,
            raw_sub,
            raw_eq,
            raw_imp,
        )
        field_names = (
            "lattice_name",
            "lattice_order",
            "non_extremal_order",
            "complement_edge_count",
            "non_complement_edge_count",
            "comparability_edge_count",
            "non_complement_triangle_count",
            "non_complement_is_triangle_free",
            "comparability_subset_of_non_complement",
            "non_complement_equals_comparability",
            "implication_holds",
        )
        for fname, val in zip(field_names, validated):
            object.__setattr__(self, fname, val)

    def canonical_spec(self) -> TriangleFreeLatticeCanonicalSpec:
        return (
            self.lattice_name,
            self.lattice_order,
            self.non_extremal_order,
            self.complement_edge_count,
            self.non_complement_edge_count,
            self.comparability_edge_count,
            self.non_complement_triangle_count,
            self.non_complement_is_triangle_free,
            self.comparability_subset_of_non_complement,
            self.non_complement_equals_comparability,
            self.implication_holds,
        )


def validate_triangle_free_lattice_result(
    raw: object,
    label: str = "triangle_free_lattice_result",
) -> TriangleFreeObstructionLatticeResult:
    """Validate raw as an exact TriangleFreeObstructionLatticeResult."""
    if type(raw) is not TriangleFreeObstructionLatticeResult:
        raise ValueError(
            f"{label} must be an exact TriangleFreeObstructionLatticeResult, "
            f"got {type(raw).__name__}"
        )
    try:
        raw_name = object.__getattribute__(raw, "lattice_name")
        raw_lat_order = object.__getattribute__(raw, "lattice_order")
        raw_non_ext = object.__getattribute__(raw, "non_extremal_order")
        raw_c_edges = object.__getattribute__(raw, "complement_edge_count")
        raw_nc_edges = object.__getattribute__(raw, "non_complement_edge_count")
        raw_comp_edges = object.__getattribute__(raw, "comparability_edge_count")
        raw_tris = object.__getattribute__(raw, "non_complement_triangle_count")
        raw_tf = object.__getattribute__(raw, "non_complement_is_triangle_free")
        raw_sub = object.__getattribute__(
            raw, "comparability_subset_of_non_complement"
        )
        raw_eq = object.__getattribute__(raw, "non_complement_equals_comparability")
        raw_imp = object.__getattribute__(raw, "implication_holds")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required TriangleFreeObstructionLatticeResult attribute: {exc}"
        ) from exc
    validated = _validate_and_normalize_tf_lattice_fields(
        raw_name,
        raw_lat_order,
        raw_non_ext,
        raw_c_edges,
        raw_nc_edges,
        raw_comp_edges,
        raw_tris,
        raw_tf,
        raw_sub,
        raw_eq,
        raw_imp,
        label=label,
    )
    fresh = object.__new__(TriangleFreeObstructionLatticeResult)
    field_names = (
        "lattice_name",
        "lattice_order",
        "non_extremal_order",
        "complement_edge_count",
        "non_complement_edge_count",
        "comparability_edge_count",
        "non_complement_triangle_count",
        "non_complement_is_triangle_free",
        "comparability_subset_of_non_complement",
        "non_complement_equals_comparability",
        "implication_holds",
    )
    for fname, val in zip(field_names, validated):
        object.__setattr__(fresh, fname, val)
    return fresh


def verify_triangle_free_comparability_on_lattice(
    lattice: FiniteBoundedLattice,
) -> TriangleFreeObstructionLatticeResult:
    """Verify the triangle-free comparability theorem directly on a bounded lattice L."""
    lat = validate_finite_bounded_lattice(lattice, "lattice")
    bot = lat.bot_index
    top = lat.top_index
    non_ext = tuple(x for x in range(lat.order) if x != bot and x != top)
    m = len(non_ext)

    if m == 0:
        return TriangleFreeObstructionLatticeResult(
            lattice_name=lat.name,
            lattice_order=lat.order,
            non_extremal_order=0,
            complement_edge_count=0,
            non_complement_edge_count=0,
            comparability_edge_count=0,
            non_complement_triangle_count=0,
            non_complement_is_triangle_free=True,
            comparability_subset_of_non_complement=True,
            non_complement_equals_comparability=True,
            implication_holds=True,
        )

    c_edges = 0
    nc_adj_sets: List[Set[int]] = [set() for _ in range(m)]
    comp_adj_sets: List[Set[int]] = [set() for _ in range(m)]

    for a in range(m):
        x = non_ext[a]
        for b in range(a + 1, m):
            y = non_ext[b]
            is_c = lat.meet_table[x][y] == bot and lat.join_table[x][y] == top
            if is_c:
                c_edges += 1
            else:
                nc_adj_sets[a].add(b)
                nc_adj_sets[b].add(a)
            if lat.le_table[x][y] == 1 or lat.le_table[y][x] == 1:
                comp_adj_sets[a].add(b)
                comp_adj_sets[b].add(a)
                _require_condition(
                    not is_c,
                    f"{lat.name}: comparable non-extremal elements ({x}, {y}) cannot be complements",
                )

    labels_m = tuple(lat.labels[x] for x in non_ext)
    nc_graph = SimpleGraph(
        name=f"NonCompl({lat.name})",
        vertex_labels=labels_m,
        adjacency=tuple(tuple(sorted(s)) for s in nc_adj_sets),
    )
    comp_graph = SimpleGraph(
        name=f"Comp({lat.name})",
        vertex_labels=labels_m,
        adjacency=tuple(tuple(sorted(s)) for s in comp_adj_sets),
    )
    tris = count_triangles(nc_graph)
    is_tf = tris == 0
    equals_comp = nc_graph.adjacency == comp_graph.adjacency
    if is_tf:
        _require_condition(
            equals_comp,
            f"{lat.name}: triangle-free non-complement graph failed to equal comparability graph",
        )
    return TriangleFreeObstructionLatticeResult(
        lattice_name=lat.name,
        lattice_order=lat.order,
        non_extremal_order=m,
        complement_edge_count=c_edges,
        non_complement_edge_count=nc_graph.edge_count,
        comparability_edge_count=comp_graph.edge_count,
        non_complement_triangle_count=tris,
        non_complement_is_triangle_free=is_tf,
        comparability_subset_of_non_complement=True,
        non_complement_equals_comparability=equals_comp,
        implication_holds=True,
    )


def _validate_strict_partial_order_edges(
    vertex_count: int,
    directed_edges: object,
    label: str = "witness_directed_edges",
) -> Tuple[Tuple[int, int], ...]:
    """Validate that directed_edges is a sorted tuple defining a strict partial order."""
    n = require_strict_int(vertex_count, "vertex_count")
    if n < 1:
        raise ValueError(f"vertex_count must be >= 1, got {n}")
    raw_edges = require_strict_tuple(directed_edges, label)
    out_masks = [0] * n
    validated: List[Tuple[int, int]] = []
    prev: Optional[Tuple[int, int]] = None
    for idx, raw_pair in enumerate(raw_edges):
        pair = require_strict_tuple(raw_pair, f"{label}[{idx}]")
        if len(pair) != 2:
            raise ValueError(f"{label}[{idx}] must be a 2-tuple")
        u = require_strict_int(pair[0], f"{label}[{idx}][0]")
        v = require_strict_int(pair[1], f"{label}[{idx}][1]")
        if not (0 <= u < n) or not (0 <= v < n):
            raise ValueError(f"{label}[{idx}] ({u}, {v}) out of range [0, {n - 1}]")
        if u == v:
            raise ValueError(f"{label}[{idx}] has self-arc ({u}, {u})")
        edge = (u, v)
        if prev is not None and edge <= prev:
            raise ValueError(
                f"{label} must be strictly sorted without duplicates at index {idx}"
            )
        prev = edge
        if (out_masks[v] >> u) & 1:
            raise ValueError(
                f"{label} violates antisymmetry: both ({u}, {v}) and ({v}, {u}) present"
            )
        out_masks[u] |= 1 << v
        validated.append(edge)
    # Transitivity: u -> v implies out(v) subseteq out(u).
    for u, v in validated:
        if (out_masks[v] & out_masks[u]) != out_masks[v]:
            raise ValueError(
                f"{label} violates transitivity along arc ({u}, {v})"
            )
    return tuple(validated)


def find_transitive_orientation(
    graph: SimpleGraph,
) -> Optional[Tuple[Tuple[int, int], ...]]:
    """Find an exact transitive orientation of graph by sound backtracking, or None.

    Uses exact logical implication propagation (non-chordal P_3 alternation and
    triangle transitivity) paired with backtracking over remaining unoriented
    edges. Every returned orientation is independently verified as a strict
    partial order whose underlying undirected graph equals ``graph``.
    """
    g = validate_simple_graph(graph, "graph")
    n = g.order
    edges: List[Tuple[int, int]] = [
        (u, v) for u in range(n) for v in g.adjacency[u] if u < v
    ]
    if not edges:
        return ()

    adj_masks = [sum(1 << v for v in g.adjacency[u]) for u in range(n)]
    edge_index: Dict[Tuple[int, int], int] = {
        (u, v): idx for idx, (u, v) in enumerate(edges)
    }
    num_edges = len(edges)

    # state[e] in {0: unoriented, 1: u -> v, -1: v -> u} for edges[e] = (u, v).
    state = [0] * num_edges

    def get_dir(a: int, b: int) -> int:
        if a < b:
            return state[edge_index[(a, b)]]
        return -state[edge_index[(b, a)]]

    def assign_with_propagation(start_a: int, start_b: int) -> Optional[List[int]]:
        """Assign start_a -> start_b and propagate all forced orientations.

        Returns list of newly assigned edge indices on success, or None on conflict.
        """
        trail: List[int] = []
        queue: deque[Tuple[int, int]] = deque([(start_a, start_b)])
        while queue:
            u, v = queue.popleft()
            e_idx = edge_index[(u, v)] if u < v else edge_index[(v, u)]
            want = 1 if u < v else -1
            cur = state[e_idx]
            if cur == want:
                continue
            if cur == -want:
                for rev_idx in trail:
                    state[rev_idx] = 0
                return None
            state[e_idx] = want
            trail.append(e_idx)

            # Rule 1 (non-chordal P_3 at v): for every w adjacent to v (w != u):
            # if u and w are NOT adjacent, u -> v forces w -> v.
            # if u and w ARE adjacent and v -> w is already set, forces u -> w.
            for w in g.adjacency[v]:
                if w == u:
                    continue
                if not ((adj_masks[u] >> w) & 1):
                    queue.append((w, v))
                else:
                    if get_dir(v, w) == 1:
                        queue.append((u, w))

            # Rule 2 (non-chordal P_3 at u): for every w adjacent to u (w != v):
            # if w and v are NOT adjacent, u -> v forces u -> w.
            # if w and v ARE adjacent and w -> u is already set, forces w -> v.
            for w in g.adjacency[u]:
                if w == v:
                    continue
                if not ((adj_masks[w] >> v) & 1):
                    queue.append((u, w))
                else:
                    if get_dir(w, u) == 1:
                        queue.append((w, v))
        return trail

    def backtrack() -> bool:
        next_edge = -1
        for idx in range(num_edges):
            if state[idx] == 0:
                next_edge = idx
                break
        if next_edge == -1:
            return True
        u, v = edges[next_edge]
        for a, b in ((u, v), (v, u)):
            trail = assign_with_propagation(a, b)
            if trail is not None:
                if backtrack():
                    return True
                for rev_idx in trail:
                    state[rev_idx] = 0
        return False

    if not backtrack():
        return None

    directed = tuple(
        sorted(
            (u, v) if state[idx] == 1 else (v, u)
            for idx, (u, v) in enumerate(edges)
        )
    )
    # Independent end-to-end verification of the witness strict partial order.
    validated = _validate_strict_partial_order_edges(n, directed)
    undirected_from_witness = tuple(
        sorted((u, v) if u < v else (v, u) for u, v in validated)
    )
    _require_condition(
        undirected_from_witness == tuple(edges),
        f"{g.name}: witness transitive orientation does not match underlying edges",
    )
    return validated


def _validate_and_normalize_orientation_result_fields(
    target_graph_name: object,
    complement_graph_name: object,
    vertex_count: object,
    target_edge_count: object,
    complement_edge_count: object,
    complement_triangle_count: object,
    complement_is_triangle_free: object,
    complement_admits_transitive_orientation: object,
    witness_directed_edges: object,
    obstructed_as_full_lattice_complement_graph: object,
    label: str = "orientation_result",
) -> Tuple[
    str,
    str,
    int,
    int,
    int,
    int,
    bool,
    bool,
    Tuple[Tuple[int, int], ...],
    bool,
]:
    v_target_name = require_strict_str(
        target_graph_name, f"{label}.target_graph_name"
    )
    v_comp_name = require_strict_str(
        complement_graph_name, f"{label}.complement_graph_name"
    )
    v_n = require_strict_int(vertex_count, f"{label}.vertex_count")
    if v_n < 1:
        raise ValueError(f"{label}.vertex_count must be >= 1, got {v_n}")
    v_t_edges = require_strict_int(target_edge_count, f"{label}.target_edge_count")
    v_c_edges = require_strict_int(
        complement_edge_count, f"{label}.complement_edge_count"
    )
    total_pairs = v_n * (v_n - 1) // 2
    if v_t_edges < 0 or v_c_edges < 0 or v_t_edges + v_c_edges != total_pairs:
        raise ValueError(
            f"{label}: target_edge_count ({v_t_edges}) + complement_edge_count "
            f"({v_c_edges}) != C(n, 2) ({total_pairs})"
        )
    v_tris = require_strict_int(
        complement_triangle_count, f"{label}.complement_triangle_count"
    )
    max_tris = (
        min(
            v_n * (v_n - 1) * (v_n - 2) // 6,
            (v_c_edges * (v_n - 2)) // 3,
        )
        if (v_n >= 3 and v_c_edges >= 3)
        else 0
    )
    if not (0 <= v_tris <= max_tris):
        raise ValueError(
            f"{label}.complement_triangle_count ({v_tris}) outside [0, {max_tris}]"
        )
    v_tf = require_strict_bool(
        complement_is_triangle_free, f"{label}.complement_is_triangle_free"
    )
    if v_tf != (v_tris == 0):
        raise ValueError(
            f"{label}.complement_is_triangle_free ({v_tf}) disagrees with triangle count ({v_tris})"
        )
    # Mantel's theorem: every triangle-free graph on n vertices has at most floor(n^2 / 4) edges.
    if v_tf and v_c_edges > (v_n * v_n) // 4:
        raise ValueError(
            f"{label}: triangle-free complement graph on {v_n} vertices cannot have "
            f"{v_c_edges} > {(v_n * v_n) // 4} edges (Mantel bound)"
        )
    v_orient = require_strict_bool(
        complement_admits_transitive_orientation,
        f"{label}.complement_admits_transitive_orientation",
    )
    # Every simple graph on <= 4 vertices is a comparability graph (the smallest
    # non-comparability graph is C_5 on 5 vertices), every complete graph K_n is
    # transitively orientable by any linear order, every graph with <= 2 edges is
    # a forest (bipartite), and every triangle-free graph with < 5 edges has no
    # odd cycle (bipartite), hence always transitively orientable.
    if v_n <= 4 and not v_orient:
        raise ValueError(
            f"{label}: every simple graph on {v_n} <= 4 vertices is a comparability "
            "graph and must admit a transitive orientation"
        )
    if v_c_edges == v_n * (v_n - 1) // 2 and not v_orient:
        raise ValueError(
            f"{label}: complete complement graph K_{v_n} must admit a transitive orientation"
        )
    if v_c_edges <= 2 and not v_orient:
        raise ValueError(
            f"{label}: graph with {v_c_edges} <= 2 edges is a forest and must admit "
            "a transitive orientation"
        )
    if v_tf and v_c_edges < 5 and not v_orient:
        raise ValueError(
            f"{label}: triangle-free graph with {v_c_edges} < 5 edges is bipartite "
            "and must admit a transitive orientation"
        )
    v_witness = _validate_strict_partial_order_edges(
        v_n, witness_directed_edges, f"{label}.witness_directed_edges"
    )
    if v_orient:
        if len(v_witness) != v_c_edges:
            raise ValueError(
                f"{label}.witness_directed_edges length ({len(v_witness)}) != "
                f"complement_edge_count ({v_c_edges})"
            )
        # Recompute exact triangle count of underlying undirected graph of witness.
        adj_sets: List[Set[int]] = [set() for _ in range(v_n)]
        for u, v in v_witness:
            adj_sets[u].add(v)
            adj_sets[v].add(u)
        witness_undirected = SimpleGraph(
            name=f"witness({v_comp_name})",
            vertex_labels=tuple(f"v{i}" for i in range(v_n)),
            adjacency=tuple(tuple(sorted(s)) for s in adj_sets),
        )
        witness_tris = count_triangles(witness_undirected)
        if witness_tris != v_tris:
            raise ValueError(
                f"{label}: witness triangle count ({witness_tris}) != "
                f"complement_triangle_count ({v_tris})"
            )
    else:
        if len(v_witness) != 0:
            raise ValueError(
                f"{label}.witness_directed_edges must be empty when non-orientable"
            )

    v_obstructed = require_strict_bool(
        obstructed_as_full_lattice_complement_graph,
        f"{label}.obstructed_as_full_lattice_complement_graph",
    )
    expected_obstructed = v_tf and (not v_orient)
    if v_obstructed != expected_obstructed:
        raise ValueError(
            f"{label}.obstructed_as_full_lattice_complement_graph ({v_obstructed}) != "
            f"(triangle_free and not orientable) ({expected_obstructed})"
        )
    return (
        v_target_name,
        v_comp_name,
        v_n,
        v_t_edges,
        v_c_edges,
        v_tris,
        v_tf,
        v_orient,
        v_witness,
        v_obstructed,
    )


@dataclass(frozen=True, slots=True)
class TransitiveOrientationResult:
    """Verification of transitive orientability of overline(target) for obstruction."""

    target_graph_name: str
    complement_graph_name: str
    vertex_count: int
    target_edge_count: int
    complement_edge_count: int
    complement_triangle_count: int
    complement_is_triangle_free: bool
    complement_admits_transitive_orientation: bool
    witness_directed_edges: Tuple[Tuple[int, int], ...]
    obstructed_as_full_lattice_complement_graph: bool

    def __post_init__(self) -> None:
        raw_target_name = object.__getattribute__(self, "target_graph_name")
        raw_comp_name = object.__getattribute__(self, "complement_graph_name")
        raw_n = object.__getattribute__(self, "vertex_count")
        raw_t_edges = object.__getattribute__(self, "target_edge_count")
        raw_c_edges = object.__getattribute__(self, "complement_edge_count")
        raw_tris = object.__getattribute__(self, "complement_triangle_count")
        raw_tf = object.__getattribute__(self, "complement_is_triangle_free")
        raw_orient = object.__getattribute__(
            self, "complement_admits_transitive_orientation"
        )
        raw_witness = object.__getattribute__(self, "witness_directed_edges")
        raw_obstructed = object.__getattribute__(
            self, "obstructed_as_full_lattice_complement_graph"
        )
        validated = _validate_and_normalize_orientation_result_fields(
            raw_target_name,
            raw_comp_name,
            raw_n,
            raw_t_edges,
            raw_c_edges,
            raw_tris,
            raw_tf,
            raw_orient,
            raw_witness,
            raw_obstructed,
        )
        field_names = (
            "target_graph_name",
            "complement_graph_name",
            "vertex_count",
            "target_edge_count",
            "complement_edge_count",
            "complement_triangle_count",
            "complement_is_triangle_free",
            "complement_admits_transitive_orientation",
            "witness_directed_edges",
            "obstructed_as_full_lattice_complement_graph",
        )
        for fname, val in zip(field_names, validated):
            object.__setattr__(self, fname, val)

    def canonical_spec(self) -> OrientationCanonicalSpec:
        return (
            self.target_graph_name,
            self.complement_graph_name,
            self.vertex_count,
            self.target_edge_count,
            self.complement_edge_count,
            self.complement_triangle_count,
            self.complement_is_triangle_free,
            self.complement_admits_transitive_orientation,
            self.obstructed_as_full_lattice_complement_graph,
        )


def validate_transitive_orientation_result(
    raw: object,
    label: str = "orientation_result",
) -> TransitiveOrientationResult:
    """Validate raw as an exact TransitiveOrientationResult."""
    if type(raw) is not TransitiveOrientationResult:
        raise ValueError(
            f"{label} must be an exact TransitiveOrientationResult, got {type(raw).__name__}"
        )
    try:
        raw_target_name = object.__getattribute__(raw, "target_graph_name")
        raw_comp_name = object.__getattribute__(raw, "complement_graph_name")
        raw_n = object.__getattribute__(raw, "vertex_count")
        raw_t_edges = object.__getattribute__(raw, "target_edge_count")
        raw_c_edges = object.__getattribute__(raw, "complement_edge_count")
        raw_tris = object.__getattribute__(raw, "complement_triangle_count")
        raw_tf = object.__getattribute__(raw, "complement_is_triangle_free")
        raw_orient = object.__getattribute__(
            raw, "complement_admits_transitive_orientation"
        )
        raw_witness = object.__getattribute__(raw, "witness_directed_edges")
        raw_obstructed = object.__getattribute__(
            raw, "obstructed_as_full_lattice_complement_graph"
        )
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required TransitiveOrientationResult attribute: {exc}"
        ) from exc
    validated = _validate_and_normalize_orientation_result_fields(
        raw_target_name,
        raw_comp_name,
        raw_n,
        raw_t_edges,
        raw_c_edges,
        raw_tris,
        raw_tf,
        raw_orient,
        raw_witness,
        raw_obstructed,
        label=label,
    )
    fresh = object.__new__(TransitiveOrientationResult)
    field_names = (
        "target_graph_name",
        "complement_graph_name",
        "vertex_count",
        "target_edge_count",
        "complement_edge_count",
        "complement_triangle_count",
        "complement_is_triangle_free",
        "complement_admits_transitive_orientation",
        "witness_directed_edges",
        "obstructed_as_full_lattice_complement_graph",
    )
    for fname, val in zip(field_names, validated):
        object.__setattr__(fresh, fname, val)
    return fresh


def verify_target_complement_obstruction(
    target_graph: SimpleGraph,
    complement_name: Optional[str] = None,
) -> TransitiveOrientationResult:
    """Check triangle-freeness and transitive orientability of overline(target_graph)."""
    g = validate_simple_graph(target_graph, "target_graph")
    comp = graph_complement(g, name=complement_name)
    tris = count_triangles(comp)
    is_tf = tris == 0
    witness = find_transitive_orientation(comp)
    admits = witness is not None
    witness_edges = () if witness is None else witness
    return TransitiveOrientationResult(
        target_graph_name=g.name,
        complement_graph_name=comp.name,
        vertex_count=g.order,
        target_edge_count=g.edge_count,
        complement_edge_count=comp.edge_count,
        complement_triangle_count=tris,
        complement_is_triangle_free=is_tf,
        complement_admits_transitive_orientation=admits,
        witness_directed_edges=witness_edges,
        obstructed_as_full_lattice_complement_graph=is_tf and (not admits),
    )


# ---------------------------------------------------------------------------
# FullVerificationReport and Exact Default CLI Validator
# ---------------------------------------------------------------------------


def _validate_realization_suite_tuple(
    raw: object,
    expected_mode: str,
    label: str,
) -> Tuple[RealizationResult, ...]:
    raw_tuple = require_strict_tuple(raw, label)
    if len(raw_tuple) == 0:
        raise ValueError(f"{label} must be nonempty")
    seen_names: Set[str] = set()
    validated: List[RealizationResult] = []
    for idx, entry in enumerate(raw_tuple):
        item = validate_realization_result(entry, f"{label}[{idx}]")
        if item.mode != expected_mode:
            raise ValueError(
                f"{label}[{idx}].mode must be {expected_mode!r}, got {item.mode!r}"
            )
        if item.graph_name in seen_names:
            raise ValueError(
                f"{label} contains duplicate graph_name {item.graph_name!r}"
            )
        seen_names.add(item.graph_name)
        validated.append(item)
    return tuple(validated)


def _validate_and_normalize_full_report_fields(
    ordered_dm_results: object,
    unordered_dm_results: object,
    compact_dm_results: object,
    triangle_free_lattice_results: object,
    orientation_obstruction_results: object,
    total_realizations_verified: object,
    c5_compact_lattice_order: object,
    c5_unordered_lattice_order: object,
    c5_ordered_lattice_order: object,
    triangle_free_lattices_checked: object,
    triangle_free_true_count: object,
    obstructed_targets_count: object,
    orientable_controls_count: object,
    label: str = "report",
) -> Tuple[
    Tuple[RealizationResult, ...],
    Tuple[RealizationResult, ...],
    Tuple[RealizationResult, ...],
    Tuple[TriangleFreeObstructionLatticeResult, ...],
    Tuple[TransitiveOrientationResult, ...],
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
]:
    v_ord = _validate_realization_suite_tuple(
        ordered_dm_results, "ordered_all_non_adj", f"{label}.ordered_dm_results"
    )
    v_unord = _validate_realization_suite_tuple(
        unordered_dm_results, "unordered_all_non_adj", f"{label}.unordered_dm_results"
    )
    v_comp = _validate_realization_suite_tuple(
        compact_dm_results, "compact_non_edges", f"{label}.compact_dm_results"
    )

    raw_tf = require_strict_tuple(
        triangle_free_lattice_results, f"{label}.triangle_free_lattice_results"
    )
    if len(raw_tf) == 0:
        raise ValueError(f"{label}.triangle_free_lattice_results must be nonempty")
    seen_lats: Set[str] = set()
    v_tf_list: List[TriangleFreeObstructionLatticeResult] = []
    for idx, entry in enumerate(raw_tf):
        item = validate_triangle_free_lattice_result(
            entry, f"{label}.triangle_free_lattice_results[{idx}]"
        )
        if item.lattice_name in seen_lats:
            raise ValueError(
                f"{label}.triangle_free_lattice_results has duplicate lattice_name {item.lattice_name!r}"
            )
        seen_lats.add(item.lattice_name)
        v_tf_list.append(item)
    v_tf = tuple(v_tf_list)

    raw_ori = require_strict_tuple(
        orientation_obstruction_results, f"{label}.orientation_obstruction_results"
    )
    if len(raw_ori) == 0:
        raise ValueError(f"{label}.orientation_obstruction_results must be nonempty")
    seen_targets: Set[str] = set()
    v_ori_list: List[TransitiveOrientationResult] = []
    for idx, entry in enumerate(raw_ori):
        item = validate_transitive_orientation_result(
            entry, f"{label}.orientation_obstruction_results[{idx}]"
        )
        if item.target_graph_name in seen_targets:
            raise ValueError(
                f"{label}.orientation_obstruction_results has duplicate target_graph_name "
                f"{item.target_graph_name!r}"
            )
        seen_targets.add(item.target_graph_name)
        v_ori_list.append(item)
    v_ori = tuple(v_ori_list)

    v_total_real = require_strict_int(
        total_realizations_verified, f"{label}.total_realizations_verified"
    )
    expected_total_real = len(v_ord) + len(v_unord) + len(v_comp)
    if v_total_real != expected_total_real:
        raise ValueError(
            f"{label}.total_realizations_verified ({v_total_real}) != {expected_total_real}"
        )

    v_c5_comp = require_strict_int(
        c5_compact_lattice_order, f"{label}.c5_compact_lattice_order"
    )
    v_c5_unord = require_strict_int(
        c5_unordered_lattice_order, f"{label}.c5_unordered_lattice_order"
    )
    v_c5_ord = require_strict_int(
        c5_ordered_lattice_order, f"{label}.c5_ordered_lattice_order"
    )
    c5_comp_matches = [r.lattice_order for r in v_comp if r.graph_name == "C_5"]
    c5_unord_matches = [r.lattice_order for r in v_unord if r.graph_name == "C_5"]
    c5_ord_matches = [r.lattice_order for r in v_ord if r.graph_name == "C_5"]
    if c5_comp_matches != [v_c5_comp]:
        raise ValueError(
            f"{label}.c5_compact_lattice_order ({v_c5_comp}) disagrees with C_5 entry ({c5_comp_matches})"
        )
    if c5_unord_matches != [v_c5_unord]:
        raise ValueError(
            f"{label}.c5_unordered_lattice_order ({v_c5_unord}) disagrees with C_5 entry ({c5_unord_matches})"
        )
    if c5_ord_matches != [v_c5_ord]:
        raise ValueError(
            f"{label}.c5_ordered_lattice_order ({v_c5_ord}) disagrees with C_5 entry ({c5_ord_matches})"
        )

    v_tf_checked = require_strict_int(
        triangle_free_lattices_checked, f"{label}.triangle_free_lattices_checked"
    )
    if v_tf_checked != len(v_tf):
        raise ValueError(
            f"{label}.triangle_free_lattices_checked ({v_tf_checked}) != {len(v_tf)}"
        )
    v_tf_true = require_strict_int(
        triangle_free_true_count, f"{label}.triangle_free_true_count"
    )
    expected_tf_true = sum(1 for r in v_tf if r.non_complement_is_triangle_free)
    if v_tf_true != expected_tf_true:
        raise ValueError(
            f"{label}.triangle_free_true_count ({v_tf_true}) != {expected_tf_true}"
        )

    v_obs_cnt = require_strict_int(
        obstructed_targets_count, f"{label}.obstructed_targets_count"
    )
    expected_obs_cnt = sum(
        1 for r in v_ori if r.obstructed_as_full_lattice_complement_graph
    )
    if v_obs_cnt != expected_obs_cnt:
        raise ValueError(
            f"{label}.obstructed_targets_count ({v_obs_cnt}) != {expected_obs_cnt}"
        )

    v_orient_cnt = require_strict_int(
        orientable_controls_count, f"{label}.orientable_controls_count"
    )
    expected_orient_cnt = sum(
        1 for r in v_ori if r.complement_admits_transitive_orientation
    )
    if v_orient_cnt != expected_orient_cnt:
        raise ValueError(
            f"{label}.orientable_controls_count ({v_orient_cnt}) != {expected_orient_cnt}"
        )

    return (
        v_ord,
        v_unord,
        v_comp,
        v_tf,
        v_ori,
        v_total_real,
        v_c5_comp,
        v_c5_unord,
        v_c5_ord,
        v_tf_checked,
        v_tf_true,
        v_obs_cnt,
        v_orient_cnt,
    )


@dataclass(frozen=True, slots=True)
class FullVerificationReport:
    """Complete immutable report across all realizations and obstruction suites."""

    ordered_dm_results: Tuple[RealizationResult, ...]
    unordered_dm_results: Tuple[RealizationResult, ...]
    compact_dm_results: Tuple[RealizationResult, ...]
    triangle_free_lattice_results: Tuple[TriangleFreeObstructionLatticeResult, ...]
    orientation_obstruction_results: Tuple[TransitiveOrientationResult, ...]
    total_realizations_verified: int
    c5_compact_lattice_order: int
    c5_unordered_lattice_order: int
    c5_ordered_lattice_order: int
    triangle_free_lattices_checked: int
    triangle_free_true_count: int
    obstructed_targets_count: int
    orientable_controls_count: int

    def __post_init__(self) -> None:
        raw_ord = object.__getattribute__(self, "ordered_dm_results")
        raw_unord = object.__getattribute__(self, "unordered_dm_results")
        raw_comp = object.__getattribute__(self, "compact_dm_results")
        raw_tf = object.__getattribute__(self, "triangle_free_lattice_results")
        raw_ori = object.__getattribute__(self, "orientation_obstruction_results")
        raw_total_real = object.__getattribute__(self, "total_realizations_verified")
        raw_c5_comp = object.__getattribute__(self, "c5_compact_lattice_order")
        raw_c5_unord = object.__getattribute__(self, "c5_unordered_lattice_order")
        raw_c5_ord = object.__getattribute__(self, "c5_ordered_lattice_order")
        raw_tf_checked = object.__getattribute__(self, "triangle_free_lattices_checked")
        raw_tf_true = object.__getattribute__(self, "triangle_free_true_count")
        raw_obs_cnt = object.__getattribute__(self, "obstructed_targets_count")
        raw_orient_cnt = object.__getattribute__(self, "orientable_controls_count")
        validated = _validate_and_normalize_full_report_fields(
            raw_ord,
            raw_unord,
            raw_comp,
            raw_tf,
            raw_ori,
            raw_total_real,
            raw_c5_comp,
            raw_c5_unord,
            raw_c5_ord,
            raw_tf_checked,
            raw_tf_true,
            raw_obs_cnt,
            raw_orient_cnt,
        )
        field_names = (
            "ordered_dm_results",
            "unordered_dm_results",
            "compact_dm_results",
            "triangle_free_lattice_results",
            "orientation_obstruction_results",
            "total_realizations_verified",
            "c5_compact_lattice_order",
            "c5_unordered_lattice_order",
            "c5_ordered_lattice_order",
            "triangle_free_lattices_checked",
            "triangle_free_true_count",
            "obstructed_targets_count",
            "orientable_controls_count",
        )
        for fname, val in zip(field_names, validated):
            object.__setattr__(self, fname, val)


def validate_full_verification_report(
    raw: object,
    label: str = "report",
) -> FullVerificationReport:
    """Validate raw as an exact FullVerificationReport via consecutive single-pass snapshot."""
    if type(raw) is not FullVerificationReport:
        raise ValueError(
            f"{label} must be an exact FullVerificationReport, got {type(raw).__name__}"
        )
    try:
        raw_ord = object.__getattribute__(raw, "ordered_dm_results")
        raw_unord = object.__getattribute__(raw, "unordered_dm_results")
        raw_comp = object.__getattribute__(raw, "compact_dm_results")
        raw_tf = object.__getattribute__(raw, "triangle_free_lattice_results")
        raw_ori = object.__getattribute__(raw, "orientation_obstruction_results")
        raw_total_real = object.__getattribute__(raw, "total_realizations_verified")
        raw_c5_comp = object.__getattribute__(raw, "c5_compact_lattice_order")
        raw_c5_unord = object.__getattribute__(raw, "c5_unordered_lattice_order")
        raw_c5_ord = object.__getattribute__(raw, "c5_ordered_lattice_order")
        raw_tf_checked = object.__getattribute__(raw, "triangle_free_lattices_checked")
        raw_tf_true = object.__getattribute__(raw, "triangle_free_true_count")
        raw_obs_cnt = object.__getattribute__(raw, "obstructed_targets_count")
        raw_orient_cnt = object.__getattribute__(raw, "orientable_controls_count")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required FullVerificationReport attribute: {exc}"
        ) from exc
    validated = _validate_and_normalize_full_report_fields(
        raw_ord,
        raw_unord,
        raw_comp,
        raw_tf,
        raw_ori,
        raw_total_real,
        raw_c5_comp,
        raw_c5_unord,
        raw_c5_ord,
        raw_tf_checked,
        raw_tf_true,
        raw_obs_cnt,
        raw_orient_cnt,
        label=label,
    )
    fresh = object.__new__(FullVerificationReport)
    field_names = (
        "ordered_dm_results",
        "unordered_dm_results",
        "compact_dm_results",
        "triangle_free_lattice_results",
        "orientation_obstruction_results",
        "total_realizations_verified",
        "c5_compact_lattice_order",
        "c5_unordered_lattice_order",
        "c5_ordered_lattice_order",
        "triangle_free_lattices_checked",
        "triangle_free_true_count",
        "obstructed_targets_count",
        "orientable_controls_count",
    )
    for fname, val in zip(field_names, validated):
        object.__setattr__(fresh, fname, val)
    return fresh


# ---------------------------------------------------------------------------
# Concrete Default Suites (Graphs and Bounded Lattices)
# ---------------------------------------------------------------------------


def make_cycle_graph(length: int, name: Optional[str] = None) -> SimpleGraph:
    """Build the cycle graph C_length (length >= 3)."""
    n = require_strict_int(length, "length")
    if n < 3:
        raise ValueError(f"cycle length must be >= 3, got {n}")
    edges = tuple((i, (i + 1) % n) for i in range(n))
    return make_simple_graph(f"C_{n}" if name is None else name, n, edges)


def make_path_graph(order: int, name: Optional[str] = None) -> SimpleGraph:
    """Build the path graph P_order (order >= 1)."""
    n = require_strict_int(order, "order")
    if n < 1:
        raise ValueError(f"path order must be >= 1, got {n}")
    edges = tuple((i, i + 1) for i in range(n - 1))
    return make_simple_graph(f"P_{n}" if name is None else name, n, edges)


def make_complete_graph(order: int, name: Optional[str] = None) -> SimpleGraph:
    """Build the complete graph K_order (order >= 1)."""
    n = require_strict_int(order, "order")
    if n < 1:
        raise ValueError(f"complete graph order must be >= 1, got {n}")
    edges = tuple((i, j) for i in range(n) for j in range(i + 1, n))
    return make_simple_graph(f"K_{n}" if name is None else name, n, edges)


def make_petersen_graph(name: str = "Petersen") -> SimpleGraph:
    """Build the 10-vertex, 15-edge Petersen graph."""
    edges = (
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 0),
        (5, 7),
        (7, 9),
        (9, 6),
        (6, 8),
        (8, 5),
        (0, 5),
        (1, 6),
        (2, 7),
        (3, 8),
        (4, 9),
    )
    return make_simple_graph(name, 10, edges)


def default_target_graphs() -> Tuple[SimpleGraph, ...]:
    """Return the canonical 15-graph target suite."""
    return (
        make_complete_graph(1, "K_1"),
        make_complete_graph(2, "K_2"),
        make_simple_graph("2K_1", 2, ()),
        make_complete_graph(3, "K_3"),
        make_path_graph(3, "P_3"),
        make_path_graph(4, "P_4"),
        make_cycle_graph(4, "C_4"),
        make_cycle_graph(5, "C_5"),
        make_cycle_graph(6, "C_6"),
        make_cycle_graph(7, "C_7"),
        make_simple_graph("K_3 + K_1", 4, ((0, 1), (1, 2), (0, 2))),
        make_simple_graph("Paw", 4, ((0, 1), (1, 2), (0, 2), (2, 3))),
        make_simple_graph(
            "Wheel_5",
            6,
            (
                (0, 1),
                (0, 2),
                (0, 3),
                (0, 4),
                (0, 5),
                (1, 2),
                (2, 3),
                (3, 4),
                (4, 5),
                (5, 1),
            ),
        ),
        make_simple_graph(
            "C_5 + P_2",
            7,
            ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 6)),
        ),
        make_petersen_graph("Petersen"),
    )


def make_chain_lattice(order: int, name: Optional[str] = None) -> FiniteBoundedLattice:
    """Build the finite chain lattice 0 < 1 < ... < order - 1 (order >= 2)."""
    n = require_strict_int(order, "order")
    if n < 2:
        raise ValueError(f"chain lattice order must be >= 2, got {n}")
    labels = tuple(f"c{i}" for i in range(n))
    covers = tuple((i, i + 1) for i in range(n - 1))
    return make_bounded_lattice_from_covers(
        f"Chain_{n}" if name is None else name, labels, covers
    )


def make_boolean_lattice(atoms: int, name: Optional[str] = None) -> FiniteBoundedLattice:
    """Build the Boolean powerset lattice B_atoms of order 2**atoms (atoms >= 1)."""
    k = require_strict_int(atoms, "atoms")
    if k < 1:
        raise ValueError(f"atoms must be >= 1, got {k}")
    n = 1 << k
    labels = tuple(f"s{mask:0{k}b}" for mask in range(n))
    le_table = tuple(
        tuple(1 if (a & b) == a else 0 for b in range(n)) for a in range(n)
    )
    return make_bounded_lattice_from_le(
        f"B_{k}" if name is None else name, labels, le_table
    )


def make_modular_diamond_lattice(
    width: int,
    name: Optional[str] = None,
) -> FiniteBoundedLattice:
    """Build the height-2 lattice M_width = {0} + antichain(width) + {1}."""
    w = require_strict_int(width, "width")
    if w < 1:
        raise ValueError(f"width must be >= 1, got {w}")
    labels = ("0",) + tuple(f"a{i}" for i in range(w)) + ("1",)
    top = w + 1
    covers = tuple((0, 1 + i) for i in range(w)) + tuple(
        (1 + i, top) for i in range(w)
    )
    return make_bounded_lattice_from_covers(
        f"M_{w}" if name is None else name, labels, covers
    )


def make_pentagon_lattice(name: str = "N_5") -> FiniteBoundedLattice:
    """Build the 5-element non-modular pentagon lattice N_5."""
    labels = ("0", "a", "b", "c", "1")
    covers = ((0, 1), (1, 2), (2, 4), (0, 3), (3, 4))
    return make_bounded_lattice_from_covers(name, labels, covers)


def make_product_lattice(
    left: FiniteBoundedLattice,
    right: FiniteBoundedLattice,
    name: Optional[str] = None,
) -> FiniteBoundedLattice:
    """Build the direct product bounded lattice left x right."""
    l1 = validate_finite_bounded_lattice(left, "left")
    l2 = validate_finite_bounded_lattice(right, "right")
    out_name = (
        f"{l1.name} x {l2.name}"
        if name is None
        else require_strict_str(name, "name")
    )
    n1 = l1.order
    n2 = l2.order
    labels = tuple(
        f"({l1.labels[i]!r}, {l2.labels[j]!r})" for i in range(n1) for j in range(n2)
    )
    le_table = tuple(
        tuple(
            1
            if (l1.le_table[a // n2][b // n2] == 1 and l2.le_table[a % n2][b % n2] == 1)
            else 0
            for b in range(n1 * n2)
        )
        for a in range(n1 * n2)
    )
    return make_bounded_lattice_from_le(out_name, labels, le_table)


def default_triangle_free_test_lattices() -> Tuple[FiniteBoundedLattice, ...]:
    """Return the canonical 14-lattice suite for triangle-free comparability verification."""
    c5 = make_cycle_graph(5, "C_5")
    b2 = make_boolean_lattice(2, "B_2")
    chain3 = make_chain_lattice(3, "Chain_3")
    ordinal_l2_l2 = make_bounded_lattice_from_covers(
        "Ordinal_L2_L2",
        ("0", "a1", "a2", "b1", "b2", "1"),
        ((0, 1), (1, 2), (2, 5), (0, 3), (3, 4), (4, 5)),
    )
    ordinal_l2_l1_l1 = make_bounded_lattice_from_covers(
        "Ordinal_L2_L1_L1",
        ("0", "a1", "a2", "b", "c", "1"),
        ((0, 1), (1, 2), (2, 5), (0, 3), (3, 5), (0, 4), (4, 5)),
    )
    return (
        chain3,
        make_chain_lattice(4, "Chain_4"),
        make_chain_lattice(5, "Chain_5"),
        b2,
        make_modular_diamond_lattice(3, "M_3"),
        make_modular_diamond_lattice(4, "M_4"),
        make_pentagon_lattice("N_5"),
        ordinal_l2_l2,
        ordinal_l2_l1_l1,
        make_boolean_lattice(3, "B_3"),
        make_product_lattice(b2, chain3, "B_2 x Chain_3"),
        build_macneille_construction(c5, mode="compact_non_edges").lattice,
        build_macneille_construction(c5, mode="unordered_all_non_adj").lattice,
        build_macneille_construction(c5, mode="ordered_all_non_adj").lattice,
    )


def default_orientation_obstruction_targets() -> Tuple[Tuple[SimpleGraph, str], ...]:
    """Return the canonical 8-target suite for transitive-orientation obstruction."""
    c6 = make_cycle_graph(6, "C_6")
    c7 = make_cycle_graph(7, "C_7")
    c9 = make_cycle_graph(9, "C_9")
    return (
        (make_cycle_graph(5, "C_5"), "overline(C_5)"),
        (graph_complement(c7, "overline(C_7)"), "C_7"),
        (graph_complement(c9, "overline(C_9)"), "C_9"),
        (make_cycle_graph(4, "C_4"), "overline(C_4)"),
        (make_path_graph(4, "P_4"), "overline(P_4)"),
        (graph_complement(c6, "overline(C_6)"), "C_6"),
        (make_complete_graph(3, "K_3"), "overline(K_3)"),
        (c6, "overline(C_6)"),
    )


def run_full_verification() -> FullVerificationReport:
    """Execute the full verification suite and return a validated report."""
    targets = default_target_graphs()
    ordered_results = tuple(
        verify_graph_realization(g, mode="ordered_all_non_adj") for g in targets
    )
    unordered_results = tuple(
        verify_graph_realization(g, mode="unordered_all_non_adj") for g in targets
    )
    compact_results = tuple(
        verify_graph_realization(g, mode="compact_non_edges") for g in targets
    )

    tf_lattices = default_triangle_free_test_lattices()
    tf_results = tuple(
        verify_triangle_free_comparability_on_lattice(lat) for lat in tf_lattices
    )

    ori_targets = default_orientation_obstruction_targets()
    ori_results = tuple(
        verify_target_complement_obstruction(g, complement_name=cname)
        for g, cname in ori_targets
    )

    c5_compact = next(r.lattice_order for r in compact_results if r.graph_name == "C_5")
    c5_unord = next(r.lattice_order for r in unordered_results if r.graph_name == "C_5")
    c5_ord = next(r.lattice_order for r in ordered_results if r.graph_name == "C_5")

    return FullVerificationReport(
        ordered_dm_results=ordered_results,
        unordered_dm_results=unordered_results,
        compact_dm_results=compact_results,
        triangle_free_lattice_results=tf_results,
        orientation_obstruction_results=ori_results,
        total_realizations_verified=(
            len(ordered_results) + len(unordered_results) + len(compact_results)
        ),
        c5_compact_lattice_order=c5_compact,
        c5_unordered_lattice_order=c5_unord,
        c5_ordered_lattice_order=c5_ord,
        triangle_free_lattices_checked=len(tf_results),
        triangle_free_true_count=sum(
            1 for r in tf_results if r.non_complement_is_triangle_free
        ),
        obstructed_targets_count=sum(
            1 for r in ori_results if r.obstructed_as_full_lattice_complement_graph
        ),
        orientable_controls_count=sum(
            1 for r in ori_results if r.complement_admits_transitive_orientation
        ),
    )


def _validate_default_cli_report(
    report: object,
    orientation_targets: Optional[Tuple[Tuple[SimpleGraph, str], ...]] = None,
) -> FullVerificationReport:
    """Strictly verify EVERY field of EVERY entry of the default CLI report."""
    rep = validate_full_verification_report(report, "report")

    got_ord = tuple(r.canonical_spec() for r in rep.ordered_dm_results)
    _require_condition(
        got_ord == DEFAULT_ORDERED_DM_EXPECTED_SPECS,
        "Default CLI report ordered_dm_results does not match exact canonical specs",
    )

    got_unord = tuple(r.canonical_spec() for r in rep.unordered_dm_results)
    _require_condition(
        got_unord == DEFAULT_UNORDERED_DM_EXPECTED_SPECS,
        "Default CLI report unordered_dm_results does not match exact canonical specs",
    )

    got_comp = tuple(r.canonical_spec() for r in rep.compact_dm_results)
    _require_condition(
        got_comp == DEFAULT_COMPACT_DM_EXPECTED_SPECS,
        "Default CLI report compact_dm_results does not match exact canonical specs",
    )

    got_tf = tuple(r.canonical_spec() for r in rep.triangle_free_lattice_results)
    _require_condition(
        got_tf == DEFAULT_TRIANGLE_FREE_LATTICE_EXPECTED_SPECS,
        "Default CLI report triangle_free_lattice_results does not match exact canonical specs",
    )

    got_ori = tuple(r.canonical_spec() for r in rep.orientation_obstruction_results)
    _require_condition(
        got_ori == DEFAULT_ORIENTATION_EXPECTED_SPECS,
        "Default CLI report orientation_obstruction_results does not match exact canonical specs",
    )

    # Validate orientation_targets strictly against DEFAULT_ORIENTATION_TARGET_EDGES
    # (rejecting empty, truncated, reordered, or substituted targets), and verify every
    # orientable witness actually orients the exact complement graph of its canonical target.
    raw_ori_targets = (
        default_orientation_obstruction_targets()
        if orientation_targets is None
        else orientation_targets
    )
    checked_ori_targets = require_strict_tuple(raw_ori_targets, "orientation_targets")
    _require_condition(
        len(checked_ori_targets) == len(DEFAULT_ORIENTATION_TARGET_EDGES)
        and len(checked_ori_targets) == len(rep.orientation_obstruction_results),
        f"orientation_targets length ({len(checked_ori_targets)}) must equal canonical "
        f"orientation suite length ({len(DEFAULT_ORIENTATION_TARGET_EDGES)})",
    )
    for (exp_name, exp_cname, exp_order, exp_edges), raw_pair, res in zip(
        DEFAULT_ORIENTATION_TARGET_EDGES,
        checked_ori_targets,
        rep.orientation_obstruction_results,
        strict=True,
    ):
        pair = require_strict_tuple(raw_pair, "orientation_targets entry")
        _require_condition(
            len(pair) == 2,
            f"orientation_targets entry must be a 2-tuple, got length {len(pair)}",
        )
        target_g = validate_simple_graph(pair[0], "orientation_targets graph")
        cname = require_strict_str(pair[1], "orientation_targets complement_name")
        target_edges = tuple(
            (u, v) for u in range(target_g.order) for v in target_g.adjacency[u] if u < v
        )
        _require_condition(
            target_g.name == exp_name
            and cname == exp_cname
            and target_g.order == exp_order
            and target_edges == exp_edges,
            f"orientation_targets entry ({target_g.name!r}, {cname!r}) does not match "
            f"canonical default target ({exp_name!r}, {exp_cname!r})",
        )
        if res.complement_admits_transitive_orientation:
            comp_g = graph_complement(target_g)
            expected_undirected = tuple(
                (u, v) for u in range(comp_g.order) for v in comp_g.adjacency[u] if u < v
            )
            got_undirected = tuple(
                sorted(
                    (u, v) if u < v else (v, u)
                    for u, v in res.witness_directed_edges
                )
            )
            _require_condition(
                got_undirected == expected_undirected,
                f"Default CLI orientation witness for {res.target_graph_name} does not match "
                "underlying edges of overline(target)",
            )

    _require_condition(
        rep.total_realizations_verified == 45,
        f"Expected 45 total realizations, got {rep.total_realizations_verified}",
    )
    _require_condition(
        rep.c5_compact_lattice_order == 28,
        f"Expected compact C_5 lattice order 28, got {rep.c5_compact_lattice_order}",
    )
    _require_condition(
        rep.c5_unordered_lattice_order == 38,
        f"Expected unordered C_5 lattice order 38, got {rep.c5_unordered_lattice_order}",
    )
    _require_condition(
        rep.c5_ordered_lattice_order == 58,
        f"Expected ordered C_5 lattice order 58, got {rep.c5_ordered_lattice_order}",
    )
    _require_condition(
        rep.triangle_free_lattices_checked == 14 and rep.triangle_free_true_count == 8,
        f"Unexpected triangle-free lattice counts: checked={rep.triangle_free_lattices_checked}, "
        f"tf_true={rep.triangle_free_true_count}",
    )
    _require_condition(
        rep.obstructed_targets_count == 3 and rep.orientable_controls_count == 4,
        f"Unexpected orientation obstruction counts: obstructed={rep.obstructed_targets_count}, "
        f"orientable={rep.orientable_controls_count}",
    )
    return rep


def format_report(report: FullVerificationReport) -> str:
    """Format a validated FullVerificationReport as an exact plain-text summary."""
    rep = validate_full_verification_report(report, "report")
    lines: List[str] = [
        "=== Bounded Lattice Complement Graphs: Exact Finite Verification ===",
        "",
        f"1. Dedekind-MacNeille 5-Layer Realizations ({rep.total_realizations_verified} total: "
        f"{len(rep.ordered_dm_results)} ordered, {len(rep.unordered_dm_results)} unordered, "
        f"{len(rep.compact_dm_results)} compact)",
        f"   C_5 realizations: compact |L| = {rep.c5_compact_lattice_order}, "
        f"unordered |L| = {rep.c5_unordered_lattice_order}, "
        f"ordered (Lean) |L| = {rep.c5_ordered_lattice_order}",
    ]
    for title, suite in (
        ("Ordered non-adjacent pairs (Lean MacNeilleLattice)", rep.ordered_dm_results),
        ("Unordered non-adjacent pairs (with diagonal)", rep.unordered_dm_results),
        ("Compact non-edges (diagonal only for universal vertices)", rep.compact_dm_results),
    ):
        lines.append(f"   --- {title} ---")
        for r in suite:
            lines.append(
                f"     {r.graph_name:10s} |V|={r.graph_order:2d} |E|={r.graph_edge_count:2d} "
                f"|T|={r.pair_count:2d} |P|={r.poset_order:3d} |L|={r.lattice_order:3d} "
                f"iso={r.isolated_vertex_count:3d} "
                f"dich(V/sub/sup/both)=({r.master_dichotomy_vertex_count}/"
                f"{r.master_dichotomy_sub_lower_only_count}/"
                f"{r.master_dichotomy_sup_lower_only_count}/"
                f"{r.master_dichotomy_both_lower_count}) OK"
            )

    lines.append("")
    lines.append(
        f"2. Triangle-Free Non-Complement Comparability Theorem "
        f"({rep.triangle_free_lattices_checked} lattices, "
        f"{rep.triangle_free_true_count} triangle-free)"
    )
    for r in rep.triangle_free_lattice_results:
        lines.append(
            f"     {r.lattice_name:17s} |L|={r.lattice_order:2d} |M|={r.non_extremal_order:2d} "
            f"|E(C)|={r.complement_edge_count:2d} |E(H)|={r.non_complement_edge_count:4d} "
            f"|E(Comp)|={r.comparability_edge_count:3d} tri(H)={r.non_complement_triangle_count:5d} "
            f"tf={str(r.non_complement_is_triangle_free):5s} "
            f"H==Comp={str(r.non_complement_equals_comparability):5s} OK"
        )

    lines.append("")
    lines.append(
        f"3. Transitive Orientation Obstruction ({len(rep.orientation_obstruction_results)} targets: "
        f"{rep.obstructed_targets_count} obstructed, {rep.orientable_controls_count} orientable)"
    )
    for r in rep.orientation_obstruction_results:
        status = (
            "OBSTRUCTED (no bounded lattice L has (L,C) = G + K_2)"
            if r.obstructed_as_full_lattice_complement_graph
            else (
                "orientable"
                if r.complement_admits_transitive_orientation
                else "non-orientable (has triangles)"
            )
        )
        lines.append(
            f"     target={r.target_graph_name:14s} H={r.complement_graph_name:14s} "
            f"n={r.vertex_count:2d} |E(H)|={r.complement_edge_count:2d} "
            f"tri(H)={r.complement_triangle_count:2d} -> {status}"
        )

    lines.append("")
    lines.append("ALL BOUNDED LATTICE COMPLEMENT GRAPH CHECKS PASSED.")
    return "\n".join(lines)


def main() -> int:
    report = _validate_default_cli_report(run_full_verification())
    print(format_report(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
