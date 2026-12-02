#!/usr/bin/env python3
"""Exact verifier for finite sweeps and explicit witnesses of double broom weak saturation.

The universal if-and-only-if classification of minimum weakly saturated double
brooms B(n, m, ell) for all integers n, m, ell >= 1 is formally proved in Lean
(TruthMines/DoubleBroomWeakSaturation/). This Python script independently
verifies finite parameter sweeps and explicit constructive/barrier witnesses
supporting the disproof of Conjecture 10 (con:double-broom) in Roman Vasquez,
"Minimum Weakly Saturated Graphs and Bootstrap Percolation in General Host
Graphs" (arXiv:2609.01851), and the discrepancy with Theorem 20(2) of Faudree,
Gould, and Jacobson (DMGT 33(4), 2013, DOI 10.7151/dmgt.1688):

1. Single-leaf broom sweep (n = 1, m >= 1, ell >= 2, q >= 0): explicit
   zero-search percolation witness sequences from (B(1, m, ell) - e) + q K_1
   (with |E(H)| - 1 edges) to K_N across 120 instances (m in 1..6, ell in 2..6,
   q in 0..3), consisting of 72 even-backbone counterexamples (ell in {2, 4, 6})
   that refute Vasquez Conjecture 10 (including the minimal non-path
   counterexample B(1, 2, 2) at q in {0, 1, 2, 3}) and 48 odd-backbone
   single-leaf instances (ell in {3, 5}).
2. FGJ Theorem 20(2) discrepancy witness: explicit 114-step percolation replay
   for B(1, 2, 4) at q = 8 (N = 16) from |E(H)| - 1 = 6 edges to K_16,
   confirming wsat(16, B(1, 2, 4)) = 6 < 7.
3. Odd-backbone double brooms (2 <= n <= m, odd ell >= 3, q >= 1): explicit
   zero-search (+2)-rotation odd-cycle witness sequences from
   (B(n, m, ell) - e) + q K_1 to K_N across 60 instances (2 <= n <= m <= 5,
   ell in {3, 5, 7}, q in {1, 2}).
4. Percolating double stars (ell = 1, n in {1, 2}, m >= n, q >= 1): explicit
   zero-search witness sequences from (B(n, m, 1) - e) + q K_1 to K_N across
   33 instances (n in {1, 2}, n <= m <= 6, q in {1, 2, 3}). The uniform builder
   uses a pivot vertex and therefore requires q >= 1 even though B(1, 1, 1) = P_4
   and B(1, 2, 1) also percolate at q = 0.
5. Impossibility barriers:
   - Even backbones (ell = 2k >= 2, n >= 2, m >= 2): direct graph-cut
     bipartition inequalities across every edge cut (cross-checked with closed
     forms) for 2 <= n <= m <= 6, k in 1..5, and exhaustive no-new-edge-copy
     (bootstrap-closed) checks on K_{E, O} for B(2, 2, 2) (q in {0, 1, 2}) and
     B(2, 3, 2) (q in {0, 1}). Here K_{E, O} contains copies of H, and the check
     proves zero copies use any newly added missing edge; contrasted with an
     escape copy found for B(1, 2, 2) in K_{2, 4} + {(1, 3)}.
   - High-degree double stars (ell = 1, n >= 3, m >= 3): degree barrier in
     G* = K_{2, N - 2} + v_0 v_1 across 3 <= n <= m <= 6, q in {0, 1, 2}, plus
     exhaustive no-new-edge-copy (bootstrap-closed) checks on B(3, 3, 1)
     (q in {0, 1}) and B(3, 4, 1) (q = 0), where G* contains copies of H but
     zero copies use any newly added missing edge; contrasted with an escape
     copy found for B(2, 3, 1) in G* + {(2, 3)}.

Every percolation witness is replayed by an independent verifier that checks
exact initial edge count |E(H)| - 1, injectivity of each copy embedding,
presence of all prerequisite edges, strict novelty of each added edge, and
final completeness K_N.

All arithmetic is exact built-in int. No floats and no assert statements appear
anywhere in this module.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Mapping, Set as AbstractSet
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Set, Tuple


Edge = Tuple[int, int]


class VerificationFailure(RuntimeError):
    """Raised when an exact mathematical verification check fails."""


def _require_condition(condition: bool, message: str) -> None:
    """Raise VerificationFailure if condition is False."""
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


def require_positive_int(value: object, label: str) -> int:
    """Validate that value is an exact int >= 1."""
    checked = require_strict_int(value, label)
    if checked < 1:
        raise ValueError(f"{label} must be >= 1, got {checked}")
    return checked


def require_non_negative_int(value: object, label: str) -> int:
    """Validate that value is an exact int >= 0."""
    checked = require_strict_int(value, label)
    if checked < 0:
        raise ValueError(f"{label} must be >= 0, got {checked}")
    return checked


def require_strict_sequence(raw: object, label: str) -> Tuple[object, ...]:
    """Convert an ordered non-string/non-bytes/non-mapping/non-set container to a tuple."""
    if isinstance(raw, (str, bytes, bytearray, memoryview, Mapping, AbstractSet)):
        raise ValueError(f"{label} must be a sequence of items, got {type(raw).__name__}")
    try:
        items = tuple(raw)  # type: ignore[arg-type]
    except (TypeError, NotImplementedError) as exc:
        raise ValueError(f"{label} is not an iterable sequence: {exc}") from exc
    return items


def require_int_tuple(
    raw: object,
    label: str,
    expected_length: Optional[int] = None,
) -> Tuple[int, ...]:
    """Validate every item as a strict int before checking optional length."""
    items = require_strict_sequence(raw, label)
    validated: List[int] = []
    for index, item in enumerate(items):
        validated.append(require_strict_int(item, f"{label}[{index}]"))
    if expected_length is not None:
        exp_len = require_non_negative_int(expected_length, "expected_length")
        if len(validated) != exp_len:
            raise ValueError(f"{label} must have length {exp_len}, got {len(validated)}")
    return tuple(validated)


def require_exact_int_tuple(
    raw: object,
    label: str,
    expected_length: Optional[int] = None,
) -> Tuple[int, ...]:
    """Validate that raw is an exact built-in tuple of strict ints."""
    if type(raw) is not tuple:
        raise ValueError(f"{label} must be an exact tuple, got {type(raw).__name__}")
    return require_int_tuple(raw, label, expected_length=expected_length)


def require_canonical_edge(
    raw: object,
    num_vertices: int,
    label: str,
) -> Edge:
    """Validate an unordered simple edge on 0 .. num_vertices - 1 and return (min, max)."""
    n_verts = require_positive_int(num_vertices, "num_vertices")
    left, right = require_int_tuple(raw, label, expected_length=2)
    if not (0 <= left < n_verts):
        raise ValueError(f"{label}[0] out of bounds [0, {n_verts - 1}]: {left}")
    if not (0 <= right < n_verts):
        raise ValueError(f"{label}[1] out of bounds [0, {n_verts - 1}]: {right}")
    if left == right:
        raise ValueError(f"{label} cannot be a self-loop ({left}, {right})")
    return (left, right) if left < right else (right, left)


def require_edge_sequence(
    raw: object,
    num_vertices: int,
    label: str,
) -> Tuple[Edge, ...]:
    """Validate a duplicate-free sequence of simple edges on 0 .. num_vertices - 1."""
    n_verts = require_positive_int(num_vertices, "num_vertices")
    items = require_strict_sequence(raw, label)
    seen: Set[Edge] = set()
    validated: List[Edge] = []
    for index, item in enumerate(items):
        edge = require_canonical_edge(item, n_verts, f"{label}[{index}]")
        if edge in seen:
            raise ValueError(f"{label} contains duplicate edge {edge}")
        seen.add(edge)
        validated.append(edge)
    return tuple(validated)


def require_injective_embedding(
    raw: object,
    expected_length: int,
    num_vertices: int,
    label: str,
) -> Tuple[int, ...]:
    """Validate an injection from 0 .. expected_length - 1 into 0 .. num_vertices - 1."""
    exp_len = require_positive_int(expected_length, "expected_length")
    n_verts = require_positive_int(num_vertices, "num_vertices")
    if exp_len > n_verts:
        raise ValueError(
            f"expected_length ({exp_len}) cannot exceed num_vertices ({n_verts})"
        )
    vertices = require_int_tuple(raw, label, expected_length=exp_len)
    seen: Set[int] = set()
    for index, vertex in enumerate(vertices):
        if not (0 <= vertex < n_verts):
            raise ValueError(
                f"{label}[{index}] out of bounds [0, {n_verts - 1}]: {vertex}"
            )
        if vertex in seen:
            raise ValueError(f"{label} contains duplicate vertex {vertex}")
        seen.add(vertex)
    return vertices


@dataclass(frozen=True)
class DoubleBroom:
    """Double broom B(n, m, ell): backbone path of length ell with n and m pendant leaves.

    Canonical vertex labeling on 0 .. ell + n + m:
    - Backbone vertices: 0, 1, ..., ell
    - Left leaves (attached to 0): ell + 1, ..., ell + n
    - Right leaves (attached to ell): ell + 1 + n, ..., ell + n + m
    """

    left_leaves: int
    right_leaves: int
    backbone_length: int

    def __post_init__(self) -> None:
        require_positive_int(self.left_leaves, "left_leaves")
        require_positive_int(self.right_leaves, "right_leaves")
        require_positive_int(self.backbone_length, "backbone_length")

    @property
    def num_vertices(self) -> int:
        DoubleBroom.__post_init__(self)
        return self.backbone_length + 1 + self.left_leaves + self.right_leaves

    @property
    def num_edges(self) -> int:
        DoubleBroom.__post_init__(self)
        return self.backbone_length + self.left_leaves + self.right_leaves

    @property
    def backbone_vertices(self) -> Tuple[int, ...]:
        DoubleBroom.__post_init__(self)
        return tuple(range(self.backbone_length + 1))

    @property
    def left_leaf_vertices(self) -> Tuple[int, ...]:
        DoubleBroom.__post_init__(self)
        start = self.backbone_length + 1
        return tuple(range(start, start + self.left_leaves))

    @property
    def right_leaf_vertices(self) -> Tuple[int, ...]:
        DoubleBroom.__post_init__(self)
        start = self.backbone_length + 1 + self.left_leaves
        return tuple(range(start, start + self.right_leaves))

    @property
    def edges(self) -> Tuple[Edge, ...]:
        DoubleBroom.__post_init__(self)
        ell = self.backbone_length
        edge_list: List[Edge] = [(idx, idx + 1) for idx in range(ell)]
        for leaf in self.left_leaf_vertices:
            edge_list.append((0, leaf))
        for leaf in self.right_leaf_vertices:
            edge_list.append((ell, leaf))
        return tuple(edge_list)

    def is_minimum_weakly_saturated_asymptotic(self) -> bool:
        """Return True iff wsat(N, B(n, m, ell)) = |E(B(n, m, ell))| - 1 for large N."""
        DoubleBroom.__post_init__(self)
        small = min(self.left_leaves, self.right_leaves)
        if self.backbone_length == 1:
            return small <= 2
        if self.backbone_length % 2 == 1:
            return True
        return small == 1

    def classification_regime(self) -> str:
        """Return the classification regime name for this double broom."""
        DoubleBroom.__post_init__(self)
        small = min(self.left_leaves, self.right_leaves)
        if self.backbone_length == 1:
            return "double_star_percolating" if small <= 2 else "double_star_barrier"
        if self.backbone_length % 2 == 0:
            return "single_leaf_even_counterexample" if small == 1 else "even_backbone_barrier"
        return "single_leaf_odd_broom" if small == 1 else "odd_backbone_percolating"


def _require_double_broom(raw: object, label: str) -> DoubleBroom:
    """Validate raw as a DoubleBroom and return a brand-new immutable snapshot."""
    if type(raw) is not DoubleBroom:
        raise ValueError(f"{label} must be a DoubleBroom, got {type(raw).__name__}")
    DoubleBroom.__post_init__(raw)
    n = raw.left_leaves
    m = raw.right_leaves
    ell = raw.backbone_length
    return DoubleBroom(left_leaves=n, right_leaves=m, backbone_length=ell)


@dataclass(frozen=True)
class PercolationStep:
    """Single H-bootstrap percolation edge addition together with its witness embedding."""

    new_edge: Edge
    embedding: Tuple[int, ...]

    def __post_init__(self) -> None:
        left, right = require_exact_int_tuple(self.new_edge, "new_edge", expected_length=2)
        if left < 0 or right < 0:
            raise ValueError(f"new_edge vertices must be non-negative, got {self.new_edge}")
        if left >= right:
            raise ValueError(
                f"new_edge must be strictly ordered (u < v), got {self.new_edge}"
            )
        emb = require_exact_int_tuple(self.embedding, "embedding")
        if len(emb) < 2:
            raise ValueError(f"embedding must contain at least 2 vertices, got {len(emb)}")
        seen: Set[int] = set()
        for index, vertex in enumerate(emb):
            if vertex < 0:
                raise ValueError(f"embedding[{index}] must be non-negative, got {vertex}")
            if vertex in seen:
                raise ValueError(f"embedding contains duplicate vertex {vertex}")
            seen.add(vertex)


@dataclass(frozen=True)
class PercolationWitness:
    """Complete explicit witness showing (B(n, m, ell) - e) + q K_1 percolates to K_N."""

    broom: DoubleBroom
    extra_vertices: int
    initial_edges: Tuple[Edge, ...]
    steps: Tuple[PercolationStep, ...]

    def __post_init__(self) -> None:
        broom = _require_double_broom(self.broom, "broom")
        extra = require_non_negative_int(self.extra_vertices, "extra_vertices")
        num_vertices = broom.num_vertices + extra
        if type(self.initial_edges) is not tuple:
            raise ValueError(
                f"initial_edges must be an exact tuple, got {type(self.initial_edges).__name__}"
            )
        for index, raw_edge in enumerate(self.initial_edges):
            if type(raw_edge) is not tuple:
                raise ValueError(
                    f"initial_edges[{index}] must be an exact tuple, got {type(raw_edge).__name__}"
                )
        checked_initial = require_edge_sequence(
            self.initial_edges, num_vertices, "initial_edges"
        )
        if checked_initial != self.initial_edges:
            raise ValueError("initial_edges must contain strictly canonical (u < v) tuples")
        if len(checked_initial) != broom.num_edges - 1:
            raise ValueError(
                f"initial_edges must have exact length |E(H)| - 1 = {broom.num_edges - 1}, "
                f"got {len(checked_initial)}"
            )
        if type(self.steps) is not tuple:
            raise ValueError(f"steps must be an exact tuple, got {type(self.steps).__name__}")
        for index, step in enumerate(self.steps):
            if type(step) is not PercolationStep:
                raise ValueError(
                    f"steps[{index}] must be a PercolationStep, got {type(step).__name__}"
                )
            PercolationStep.__post_init__(step)
            require_canonical_edge(step.new_edge, num_vertices, f"steps[{index}].new_edge")
            require_injective_embedding(
                step.embedding,
                broom.num_vertices,
                num_vertices,
                f"steps[{index}].embedding",
            )


def verify_percolation_sequence(
    broom: DoubleBroom,
    num_vertices: int,
    initial_edges: object,
    steps: object,
) -> int:
    """Independently replay and verify an H-bootstrap percolation sequence to K_N.

    Verifies:
    1. Initial graph has exact edge count |E(H)| - 1 (proving wsat(N, H) = |E(H)| - 1).
    2. At every step, new_edge is not yet in G, copy_embedding is an injection
       V(H) -> V(G), every edge of H maps into G union {new_edge}, and at least
       one edge of H maps to new_edge.
    3. At the end, G has exact edge count N * (N - 1) // 2 (so G == K_N).
    """
    valid_broom = _require_double_broom(broom, "broom")
    n_verts = require_positive_int(num_vertices, "num_vertices")
    if n_verts < valid_broom.num_vertices:
        raise ValueError(
            f"num_vertices ({n_verts}) must be >= |V(H)| ({valid_broom.num_vertices})"
        )

    valid_initial = require_edge_sequence(initial_edges, n_verts, "initial_edges")
    expected_initial_edges = valid_broom.num_edges - 1
    _require_condition(
        len(valid_initial) == expected_initial_edges,
        f"Initial graph must have |E(H)| - 1 = {expected_initial_edges} edges, "
        f"got {len(valid_initial)}",
    )

    graph_edges: Set[Edge] = set(valid_initial)
    template_edges = valid_broom.edges
    template_size = valid_broom.num_vertices

    step_items = require_strict_sequence(steps, "steps")
    validated_steps: List[Tuple[Edge, Tuple[int, ...]]] = []
    for step_index, raw_step in enumerate(step_items):
        if type(raw_step) is PercolationStep:
            PercolationStep.__post_init__(raw_step)
            new_edge = require_canonical_edge(
                raw_step.new_edge, n_verts, f"steps[{step_index}].new_edge"
            )
            embedding = require_injective_embedding(
                raw_step.embedding,
                template_size,
                n_verts,
                f"steps[{step_index}].embedding",
            )
        else:
            pair = require_strict_sequence(raw_step, f"steps[{step_index}]")
            if len(pair) != 2:
                raise ValueError(
                    f"steps[{step_index}] must be a PercolationStep or 2-item "
                    f"(new_edge, embedding) sequence, got length {len(pair)}"
                )
            new_edge = require_canonical_edge(
                pair[0], n_verts, f"steps[{step_index}][0]"
            )
            embedding = require_injective_embedding(
                pair[1],
                template_size,
                n_verts,
                f"steps[{step_index}][1]",
            )
        validated_steps.append((new_edge, embedding))

    for step_index, (new_edge, embedding) in enumerate(validated_steps):
        _require_condition(
            new_edge not in graph_edges,
            f"Step {step_index}: edge {new_edge} is already present in graph",
        )

        uses_new_edge = False
        for src, dst in template_edges:
            mapped_u = embedding[src]
            mapped_v = embedding[dst]
            mapped_edge = (mapped_u, mapped_v) if mapped_u < mapped_v else (mapped_v, mapped_u)
            if mapped_edge == new_edge:
                uses_new_edge = True
            else:
                _require_condition(
                    mapped_edge in graph_edges,
                    f"Step {step_index}: prerequisite edge {mapped_edge} missing when "
                    f"infecting {new_edge}",
                )
        _require_condition(
            uses_new_edge,
            f"Step {step_index}: embedding does not use new_edge {new_edge}",
        )
        graph_edges.add(new_edge)

    complete_edge_count = n_verts * (n_verts - 1) // 2
    _require_condition(
        len(graph_edges) == complete_edge_count,
        f"Percolation ended with {len(graph_edges)} edges, expected K_{n_verts} "
        f"({complete_edge_count} edges)",
    )
    return len(step_items)


def verify_percolation_witness(witness: PercolationWitness) -> int:
    """Validate a PercolationWitness object and independently replay it to K_N."""
    if type(witness) is not PercolationWitness:
        raise ValueError(
            f"witness must be a PercolationWitness, got {type(witness).__name__}"
        )
    PercolationWitness.__post_init__(witness)
    valid_broom = _require_double_broom(witness.broom, "witness.broom")
    extra = require_non_negative_int(witness.extra_vertices, "witness.extra_vertices")
    num_vertices = valid_broom.num_vertices + extra
    return verify_percolation_sequence(
        valid_broom,
        num_vertices,
        witness.initial_edges,
        witness.steps,
    )


def _select_initial_graph_and_restore_step(
    broom: DoubleBroom,
    removed_edge: Optional[Edge],
) -> Tuple[Tuple[Edge, ...], PercolationStep]:
    """Return initial edges of H - e and the first step restoring e via identity."""
    canonical_edges = broom.edges
    if removed_edge is None:
        chosen_edge = canonical_edges[0]
    else:
        chosen_edge = require_canonical_edge(
            removed_edge, broom.num_vertices, "removed_edge"
        )
        if chosen_edge not in canonical_edges:
            raise ValueError(
                f"removed_edge {chosen_edge} is not an edge of {broom}"
            )
    initial_edges = tuple(edge for edge in canonical_edges if edge != chosen_edge)
    restore_step = PercolationStep(
        new_edge=chosen_edge,
        embedding=tuple(range(broom.num_vertices)),
    )
    return initial_edges, restore_step


def _make_step(
    backbone: Sequence[int],
    left_leaves: Sequence[int],
    right_leaves: Sequence[int],
    u: int,
    v: int,
) -> PercolationStep:
    """Build a canonical PercolationStep from (backbone, left_leaves, right_leaves)."""
    edge = (u, v) if u < v else (v, u)
    embedding = tuple(backbone) + tuple(left_leaves) + tuple(right_leaves)
    return PercolationStep(new_edge=edge, embedding=embedding)


def build_single_leaf_broom_witness(
    right_leaves: int,
    backbone_length: int,
    extra_vertices: int,
    removed_edge: Optional[Edge] = None,
) -> PercolationWitness:
    """Construct an explicit zero-search witness for B(1, m, ell) (m >= 1, ell >= 2, q >= 0).

    For even ell = 2k >= 2, every B(1, m, 2k) is a counterexample to Vasquez
    Conjecture 10 (arXiv:2609.01851, con:double-broom), with B(1, 2, 2) the
    minimal non-path counterexample.
    """
    m_count = require_positive_int(right_leaves, "right_leaves")
    ell = require_positive_int(backbone_length, "backbone_length")
    if ell < 2:
        raise ValueError(f"backbone_length must be >= 2 for single-leaf broom witness, got {ell}")
    q_count = require_non_negative_int(extra_vertices, "extra_vertices")

    broom = DoubleBroom(left_leaves=1, right_leaves=m_count, backbone_length=ell)
    initial_edges, restore_step = _select_initial_graph_and_restore_step(broom, removed_edge)

    # View B(1, m, ell) as a broom with handle path P = [a_0, v_0, v_1, ..., v_ell]
    # of length r = ell + 1 >= 3 and star leaves S at endpoint P[r] = v_ell.
    handle_len = ell + 1
    handle: List[int] = [broom.left_leaf_vertices[0], *broom.backbone_vertices]
    star_leaves: List[int] = list(broom.right_leaf_vertices)
    isolated: List[int] = list(
        range(broom.num_vertices, broom.num_vertices + q_count)
    )

    steps: List[PercolationStep] = [restore_step]

    def append_handle_step(
        path_vertices: Sequence[int],
        hub_leaves: Sequence[int],
        u: int,
        v: int,
    ) -> None:
        steps.append(_make_step(path_vertices[1:], (path_vertices[0],), hub_leaves, u, v))

    # Stage A: chords from handle[0] to handle[j] for 2 <= j <= handle_len.
    for target_idx in range(2, handle_len):
        path = (
            [handle[idx] for idx in range(target_idx - 1, -1, -1)]
            + [handle[idx] for idx in range(target_idx, handle_len + 1)]
        )
        append_handle_step(path, star_leaves, handle[0], handle[target_idx])
    append_handle_step(
        [handle[idx] for idx in range(handle_len - 1, -1, -1)] + [handle[handle_len]],
        star_leaves,
        handle[0],
        handle[handle_len],
    )

    # Stage B: all remaining chords handle[a] - handle[b] (1 <= a < b <= handle_len, b >= a + 2).
    for left_idx in range(1, handle_len):
        for right_idx in range(left_idx + 2, handle_len):
            path = (
                [handle[idx] for idx in range(left_idx - 1, -1, -1)]
                + [handle[idx] for idx in range(right_idx - 1, left_idx - 1, -1)]
                + [handle[idx] for idx in range(right_idx, handle_len + 1)]
            )
            append_handle_step(path, star_leaves, handle[left_idx], handle[right_idx])
        if left_idx <= handle_len - 2:
            path = (
                [handle[idx] for idx in range(left_idx - 1, -1, -1)]
                + [handle[idx] for idx in range(handle_len - 1, left_idx - 1, -1)]
                + [handle[handle_len]]
            )
            append_handle_step(path, star_leaves, handle[left_idx], handle[handle_len])

    # Stage C: connect hub handle[handle_len] to every isolated vertex in Q.
    for extra_vertex in isolated:
        append_handle_step(
            handle,
            star_leaves[1:] + [extra_vertex],
            handle[handle_len],
            extra_vertex,
        )

    # Stage D: connect every non-hub handle vertex handle[idx] to every vertex in S union Q.
    for idx in range(handle_len):
        other_handle = [handle[pos] for pos in range(handle_len) if pos != idx]
        for extra_vertex in isolated:
            path = [extra_vertex, handle[idx]] + other_handle[: handle_len - 2] + [handle[handle_len]]
            append_handle_step(path, star_leaves, handle[idx], extra_vertex)
        for leaf in star_leaves:
            spare_handle_leaf = other_handle[0]
            path = [leaf, handle[idx]] + other_handle[1:] + [handle[handle_len]]
            leaves = [item for item in star_leaves if item != leaf] + [spare_handle_leaf]
            append_handle_step(path, leaves, handle[idx], leaf)

    # Stage E: complete the clique on S union Q.
    outer_vertices = star_leaves + isolated
    for first_pos in range(len(outer_vertices)):
        for second_pos in range(first_pos + 1, len(outer_vertices)):
            first_v = outer_vertices[first_pos]
            second_v = outer_vertices[second_pos]
            path = [second_v, first_v] + handle[: handle_len - 2] + [handle[handle_len]]
            available_leaves = (
                [item for item in star_leaves if item not in (first_v, second_v)]
                + [handle[handle_len - 2], handle[handle_len - 1]]
            )
            append_handle_step(path, available_leaves[:m_count], first_v, second_v)

    return PercolationWitness(
        broom=broom,
        extra_vertices=q_count,
        initial_edges=initial_edges,
        steps=tuple(steps),
    )


def build_odd_backbone_witness(
    left_leaves: int,
    right_leaves: int,
    backbone_length: int,
    extra_vertices: int,
    removed_edge: Optional[Edge] = None,
) -> PercolationWitness:
    """Construct an explicit (+2)-rotation odd-cycle witness for B(n, m, 2k + 1).

    Requires 2 <= n <= m, odd ell >= 3, and q >= 1.
    """
    n_count = require_positive_int(left_leaves, "left_leaves")
    m_count = require_positive_int(right_leaves, "right_leaves")
    ell = require_positive_int(backbone_length, "backbone_length")
    q_count = require_positive_int(extra_vertices, "extra_vertices")

    if n_count < 2:
        raise ValueError(f"left_leaves must be >= 2 for odd-backbone witness, got {n_count}")
    if m_count < n_count:
        raise ValueError(
            f"right_leaves ({m_count}) must be >= left_leaves ({n_count})"
        )
    if ell < 3 or ell % 2 != 1:
        raise ValueError(f"backbone_length must be an odd integer >= 3, got {ell}")

    broom = DoubleBroom(left_leaves=n_count, right_leaves=m_count, backbone_length=ell)
    initial_edges, restore_step = _select_initial_graph_and_restore_step(broom, removed_edge)

    backbone = list(broom.backbone_vertices)
    left_set = list(broom.left_leaf_vertices)
    right_set = list(broom.right_leaf_vertices)
    isolated = list(range(broom.num_vertices, broom.num_vertices + q_count))

    steps: List[PercolationStep] = [restore_step]

    # Stage A: connect both hubs v_0 and v_ell to every isolated vertex in Q.
    for extra_vertex in isolated:
        steps.append(
            _make_step(backbone, left_set[1:] + [extra_vertex], right_set, backbone[0], extra_vertex)
        )
        steps.append(
            _make_step(backbone, left_set, right_set[1:] + [extra_vertex], backbone[ell], extra_vertex)
        )

    # Stage B: cross-connect v_0 to right leaves and v_ell to left leaves using pivot z_0 = Q[0].
    pivot = isolated[0]
    for leaf_b in right_set:
        steps.append(
            _make_step(
                backbone,
                left_set[1:] + [leaf_b],
                [item for item in right_set if item != leaf_b] + [pivot],
                backbone[0],
                leaf_b,
            )
        )
    for leaf_a in left_set:
        steps.append(
            _make_step(
                backbone,
                [item for item in left_set if item != leaf_a] + [pivot],
                right_set[1:] + [leaf_a],
                backbone[ell],
                leaf_a,
            )
        )

    # Stage C: (+2)-rotation around the odd cycle C = [v_0, ..., v_ell, z_0] of odd length M = ell + 2.
    # Starting at i = 0, (i + 2) mod M visits every vertex of C \ {v_0, v_ell} exactly once
    # across M - 2 rotations, infecting all edges between C \ {v_0, v_ell} and L_star.
    cycle = backbone + [pivot]
    cycle_len = len(cycle)
    leaf_pool = left_set + right_set + isolated[1:]

    cur_idx = 0
    for _ in range(cycle_len - 2):
        u_start = cycle[cur_idx]
        u_next = cycle[(cur_idx + 2) % cycle_len]
        u_prev = cycle[(cur_idx - 1) % cycle_len]
        for outer_v in leaf_pool:
            step_backbone = [u_start, outer_v] + [
                cycle[(cur_idx + offset) % cycle_len] for offset in range(2, ell + 1)
            ]
            available = [item for item in leaf_pool if item != outer_v] + [u_prev]
            steps.append(
                _make_step(
                    step_backbone,
                    available[:n_count],
                    available[n_count : n_count + m_count],
                    u_next,
                    outer_v,
                )
            )
        cur_idx = (cur_idx + 2) % cycle_len

    # Stage D: infect every chord C[a] - C[b] inside the cycle C.
    for first_idx in range(cycle_len):
        for second_idx in range(first_idx + 2, cycle_len):
            if first_idx == 0 and second_idx == cycle_len - 1:
                continue
            backward_arc: List[int] = []
            cursor = (second_idx - 1) % cycle_len
            while True:
                backward_arc.append(cycle[cursor])
                if cursor == first_idx:
                    break
                cursor = (cursor - 1) % cycle_len
            forward_arc: List[int] = []
            cursor = second_idx
            while len(backward_arc) + len(forward_arc) < ell + 1:
                forward_arc.append(cycle[cursor])
                cursor = (cursor + 1) % cycle_len
            chord_backbone = backward_arc + forward_arc
            steps.append(
                _make_step(
                    chord_backbone,
                    leaf_pool[:n_count],
                    leaf_pool[n_count : n_count + m_count],
                    cycle[first_idx],
                    cycle[second_idx],
                )
            )

    # Stage E: infect every edge inside leaf_pool.
    for first_pos in range(len(leaf_pool)):
        for second_pos in range(first_pos + 1, len(leaf_pool)):
            first_v = leaf_pool[first_pos]
            second_v = leaf_pool[second_pos]
            pool_backbone = [cycle[0], first_v, second_v] + cycle[1 : ell - 1]
            available = [
                item for item in leaf_pool if item not in (first_v, second_v)
            ] + cycle[ell - 1 :]
            steps.append(
                _make_step(
                    pool_backbone,
                    available[:n_count],
                    available[n_count : n_count + m_count],
                    first_v,
                    second_v,
                )
            )

    return PercolationWitness(
        broom=broom,
        extra_vertices=q_count,
        initial_edges=initial_edges,
        steps=tuple(steps),
    )


def build_double_star_witness(
    left_leaves: int,
    right_leaves: int,
    extra_vertices: int,
    removed_edge: Optional[Edge] = None,
) -> PercolationWitness:
    """Construct an explicit zero-search witness for double star B(n, m, 1).

    Requires n in {1, 2}, m >= n, and q >= 1 (uses a pivot vertex z_0 in Q
    uniformly, even though B(1, 1, 1) = P_4 and B(1, 2, 1) also percolate at q = 0).
    """
    n_count = require_positive_int(left_leaves, "left_leaves")
    m_count = require_positive_int(right_leaves, "right_leaves")
    q_count = require_positive_int(extra_vertices, "extra_vertices")

    if n_count > 2:
        raise ValueError(f"left_leaves must be in {{1, 2}} for percolating double star, got {n_count}")
    if m_count < n_count:
        raise ValueError(
            f"right_leaves ({m_count}) must be >= left_leaves ({n_count})"
        )

    broom = DoubleBroom(left_leaves=n_count, right_leaves=m_count, backbone_length=1)
    initial_edges, restore_step = _select_initial_graph_and_restore_step(broom, removed_edge)

    hub_left, hub_right = broom.backbone_vertices
    left_set = list(broom.left_leaf_vertices)
    right_set = list(broom.right_leaf_vertices)
    isolated = list(range(broom.num_vertices, broom.num_vertices + q_count))

    steps: List[PercolationStep] = [restore_step]

    # Stage A: connect both hubs to every isolated vertex in Q.
    for extra_vertex in isolated:
        steps.append(
            _make_step(
                (hub_left, hub_right),
                left_set[1:] + [extra_vertex],
                right_set,
                hub_left,
                extra_vertex,
            )
        )
        steps.append(
            _make_step(
                (hub_left, hub_right),
                left_set,
                right_set[1:] + [extra_vertex],
                hub_right,
                extra_vertex,
            )
        )

    # Stage B: cross-connect hub_left to right_set and hub_right to left_set via z_0 = Q[0].
    pivot = isolated[0]
    for leaf_b in right_set:
        steps.append(
            _make_step(
                (hub_left, hub_right),
                left_set[1:] + [leaf_b],
                [item for item in right_set if item != leaf_b] + [pivot],
                hub_left,
                leaf_b,
            )
        )
    for leaf_a in left_set:
        steps.append(
            _make_step(
                (hub_left, hub_right),
                [item for item in left_set if item != leaf_a] + [pivot],
                right_set[1:] + [leaf_a],
                hub_right,
                leaf_a,
            )
        )

    # Stage C: complete the clique on R = A union B union Q.
    # For each pair (x, y) in R, place backbone [x, hub_right], left leaves [y] (if n=1)
    # or [y, hub_left] (if n=2), and m right leaves from R \ {x, y}.
    outer_vertices = left_set + right_set + isolated
    for first_pos in range(len(outer_vertices)):
        for second_pos in range(first_pos + 1, len(outer_vertices)):
            first_v = outer_vertices[first_pos]
            second_v = outer_vertices[second_pos]
            chosen_left = (second_v,) if n_count == 1 else (second_v, hub_left)
            available_right = [
                item for item in outer_vertices if item not in (first_v, second_v)
            ]
            steps.append(
                _make_step(
                    (first_v, hub_right),
                    chosen_left,
                    available_right[:m_count],
                    first_v,
                    second_v,
                )
            )

    return PercolationWitness(
        broom=broom,
        extra_vertices=q_count,
        initial_edges=initial_edges,
        steps=tuple(steps),
    )


def _mirror_witness(
    canonical_witness: PercolationWitness,
    target_broom: DoubleBroom,
) -> PercolationWitness:
    """Relabel a witness for B(m, n, ell) to B(n, m, ell) via backbone reversal."""
    ell = target_broom.backbone_length
    n_count = target_broom.left_leaves
    m_count = target_broom.right_leaves
    total_vertices = target_broom.num_vertices + canonical_witness.extra_vertices

    # Map vertex labels of B(m, n, ell) -> B(n, m, ell) by reversing backbone and swapping leaf blocks.
    src_broom = canonical_witness.broom
    relabel: List[int] = list(range(total_vertices))
    for idx in range(ell + 1):
        relabel[idx] = ell - idx
    for idx, src_leaf in enumerate(src_broom.left_leaf_vertices):
        relabel[src_leaf] = target_broom.right_leaf_vertices[idx]
    for idx, src_leaf in enumerate(src_broom.right_leaf_vertices):
        relabel[src_leaf] = target_broom.left_leaf_vertices[idx]

    def map_edge(edge: Edge) -> Edge:
        u = relabel[edge[0]]
        v = relabel[edge[1]]
        return (u, v) if u < v else (v, u)

    mirrored_initial = tuple(map_edge(edge) for edge in canonical_witness.initial_edges)
    mirrored_steps: List[PercolationStep] = []
    for step in canonical_witness.steps:
        mapped_emb = [relabel[vertex] for vertex in step.embedding]
        rev_backbone = tuple(reversed(mapped_emb[: ell + 1]))
        swapped_left = tuple(mapped_emb[ell + 1 + m_count : ell + 1 + m_count + n_count])
        swapped_right = tuple(mapped_emb[ell + 1 : ell + 1 + m_count])
        mirrored_steps.append(
            PercolationStep(
                new_edge=map_edge(step.new_edge),
                embedding=rev_backbone + swapped_left + swapped_right,
            )
        )

    return PercolationWitness(
        broom=target_broom,
        extra_vertices=canonical_witness.extra_vertices,
        initial_edges=mirrored_initial,
        steps=tuple(mirrored_steps),
    )


def build_percolation_witness(
    broom: DoubleBroom,
    extra_vertices: int,
    removed_edge: Optional[Edge] = None,
) -> PercolationWitness:
    """Build an explicit witness for any minimum weakly saturated DoubleBroom(n, m, ell).

    Host-size conventions match the dispatched constructive family:
    - q >= 0 when min(n, m) == 1 and ell >= 2 (single-leaf broom witness);
    - q >= 1 when ell == 1 (double-star pivot witness, even though B(1, 1, 1)
      and B(1, 2, 1) also percolate at q = 0) or when ell >= 3 is odd with
      min(n, m) >= 2 (odd-backbone pivot witness).
    """
    valid_broom = _require_double_broom(broom, "broom")
    q_count = require_non_negative_int(extra_vertices, "extra_vertices")
    if not DoubleBroom.is_minimum_weakly_saturated_asymptotic(valid_broom):
        raise ValueError(
            f"{valid_broom} is in barrier regime "
            f"{DoubleBroom.classification_regime(valid_broom)} "
            "and is not minimum weakly saturated"
        )
    if valid_broom.left_leaves > valid_broom.right_leaves:
        swapped = DoubleBroom(
            left_leaves=valid_broom.right_leaves,
            right_leaves=valid_broom.left_leaves,
            backbone_length=valid_broom.backbone_length,
        )
        swapped_removed: Optional[Edge] = None
        if removed_edge is not None:
            valid_removed = require_canonical_edge(
                removed_edge, valid_broom.num_vertices, "removed_edge"
            )
            if valid_removed not in valid_broom.edges:
                raise ValueError(
                    f"removed_edge {valid_removed} is not an edge of {valid_broom}"
                )
            ell = valid_broom.backbone_length
            inv_map: Dict[int, int] = {idx: ell - idx for idx in range(ell + 1)}
            for idx, v in enumerate(valid_broom.left_leaf_vertices):
                inv_map[v] = swapped.right_leaf_vertices[idx]
            for idx, v in enumerate(valid_broom.right_leaf_vertices):
                inv_map[v] = swapped.left_leaf_vertices[idx]
            mu, mv = inv_map[valid_removed[0]], inv_map[valid_removed[1]]
            swapped_removed = (mu, mv) if mu < mv else (mv, mu)
        base_witness = build_percolation_witness(swapped, q_count, removed_edge=swapped_removed)
        return _mirror_witness(base_witness, valid_broom)

    if valid_broom.backbone_length == 1:
        return build_double_star_witness(
            valid_broom.left_leaves,
            valid_broom.right_leaves,
            q_count,
            removed_edge=removed_edge,
        )
    if valid_broom.left_leaves == 1:
        return build_single_leaf_broom_witness(
            valid_broom.right_leaves,
            valid_broom.backbone_length,
            q_count,
            removed_edge=removed_edge,
        )
    return build_odd_backbone_witness(
        valid_broom.left_leaves,
        valid_broom.right_leaves,
        valid_broom.backbone_length,
        q_count,
        removed_edge=removed_edge,
    )


def _select_disjoint_leaves(
    left_candidates: Set[int],
    right_candidates: Set[int],
    need_left: int,
    need_right: int,
) -> Optional[Tuple[Tuple[int, ...], Tuple[int, ...]]]:
    """Return disjoint subsets L subseteq left_candidates, R subseteq right_candidates if they exist."""
    if len(left_candidates) < need_left or len(right_candidates) < need_right:
        return None
    if len(left_candidates | right_candidates) < need_left + need_right:
        return None
    only_left = sorted(left_candidates - right_candidates)
    only_right = sorted(right_candidates - left_candidates)
    shared = sorted(left_candidates & right_candidates)

    chosen_left = only_left[:need_left]
    rem_left = need_left - len(chosen_left)
    chosen_left.extend(shared[:rem_left])

    chosen_right = only_right[:need_right]
    rem_right = need_right - len(chosen_right)
    chosen_right.extend(shared[rem_left : rem_left + rem_right])

    return tuple(chosen_left), tuple(chosen_right)


def find_double_broom_copy_using_edge(
    broom: DoubleBroom,
    num_vertices: int,
    graph_edges: object,
    candidate_edge: object,
) -> Optional[Tuple[int, ...]]:
    """Exhaustively search for an embedding of broom in graph_edges U {candidate_edge} using candidate_edge.

    Returns a verified injective embedding tuple of length |V(broom)| if a copy exists,
    or None if no copy of broom in G U {candidate_edge} uses candidate_edge.
    """
    valid_broom = _require_double_broom(broom, "broom")
    n_verts = require_positive_int(num_vertices, "num_vertices")
    if n_verts < valid_broom.num_vertices:
        raise ValueError(
            f"num_vertices ({n_verts}) must be >= |V(H)| ({valid_broom.num_vertices})"
        )
    valid_edges = require_edge_sequence(graph_edges, n_verts, "graph_edges")
    cand = require_canonical_edge(candidate_edge, n_verts, "candidate_edge")
    edge_set: Set[Edge] = set(valid_edges)
    if cand in edge_set:
        raise ValueError(f"candidate_edge {cand} is already in graph_edges")

    augmented_edges: Set[Edge] = edge_set | {cand}
    adj: List[Set[int]] = [set() for _ in range(n_verts)]
    for u, v in augmented_edges:
        adj[u].add(v)
        adj[v].add(u)

    ell = valid_broom.backbone_length
    n_count = valid_broom.left_leaves
    m_count = valid_broom.right_leaves
    cand_u, cand_v = cand

    def verify_found_embedding(embedding: Tuple[int, ...]) -> Tuple[int, ...]:
        _require_condition(
            len(embedding) == valid_broom.num_vertices and len(set(embedding)) == len(embedding),
            "Internal detector error: non-injective embedding",
        )
        saw_cand = False
        for src, dst in valid_broom.edges:
            mu, mv = embedding[src], embedding[dst]
            mapped = (mu, mv) if mu < mv else (mv, mu)
            _require_condition(
                mapped in augmented_edges,
                f"Internal detector error: mapped edge {mapped} not in G + e",
            )
            if mapped == cand:
                saw_cand = True
        _require_condition(saw_cand, "Internal detector error: candidate_edge not used")
        return embedding

    path: List[int] = []
    used: List[bool] = [False] * n_verts

    def dfs(depth: int, used_cand_in_backbone: bool) -> Optional[Tuple[int, ...]]:
        if depth == ell + 1:
            start_v = path[0]
            end_v = path[ell]
            left_pool = {nbr for nbr in adj[start_v] if not used[nbr]}
            right_pool = {nbr for nbr in adj[end_v] if not used[nbr]}

            if used_cand_in_backbone:
                res = _select_disjoint_leaves(left_pool, right_pool, n_count, m_count)
                if res is not None:
                    return verify_found_embedding(tuple(path) + res[0] + res[1])
                return None

            # Check if candidate_edge can serve as a left leaf edge incident to start_v.
            if start_v == cand_u and cand_v in left_pool:
                res = _select_disjoint_leaves(
                    left_pool - {cand_v}, right_pool - {cand_v}, n_count - 1, m_count
                )
                if res is not None:
                    return verify_found_embedding(tuple(path) + (cand_v,) + res[0] + res[1])
            elif start_v == cand_v and cand_u in left_pool:
                res = _select_disjoint_leaves(
                    left_pool - {cand_u}, right_pool - {cand_u}, n_count - 1, m_count
                )
                if res is not None:
                    return verify_found_embedding(tuple(path) + (cand_u,) + res[0] + res[1])

            # Check if candidate_edge can serve as a right leaf edge incident to end_v.
            if end_v == cand_u and cand_v in right_pool:
                res = _select_disjoint_leaves(
                    left_pool - {cand_v}, right_pool - {cand_v}, n_count, m_count - 1
                )
                if res is not None:
                    return verify_found_embedding(tuple(path) + res[0] + (cand_v,) + res[1])
            elif end_v == cand_v and cand_u in right_pool:
                res = _select_disjoint_leaves(
                    left_pool - {cand_u}, right_pool - {cand_u}, n_count, m_count - 1
                )
                if res is not None:
                    return verify_found_embedding(tuple(path) + res[0] + (cand_u,) + res[1])
            return None

        if depth == 0:
            candidates = range(n_verts)
        else:
            candidates = sorted(adj[path[-1]])
        for nxt in candidates:
            if used[nxt]:
                continue
            step_uses_cand = used_cand_in_backbone
            if depth > 0:
                prev = path[-1]
                edge = (prev, nxt) if prev < nxt else (nxt, prev)
                if edge == cand:
                    step_uses_cand = True
            used[nxt] = True
            path.append(nxt)
            found = dfs(depth + 1, step_uses_cand)
            if found is not None:
                return found
            path.pop()
            used[nxt] = False
        return None

    return dfs(0, False)


def build_complete_bipartite_edges(
    num_vertices: int,
    left_part: Sequence[int],
) -> Tuple[Edge, ...]:
    """Return canonical edge tuple of complete bipartite graph K_{left_part, V \\ left_part}."""
    n_verts = require_positive_int(num_vertices, "num_vertices")
    left_tuple = require_int_tuple(left_part, "left_part")
    left_set: Set[int] = set()
    for idx, vertex in enumerate(left_tuple):
        if not (0 <= vertex < n_verts):
            raise ValueError(f"left_part[{idx}] out of bounds [0, {n_verts - 1}]: {vertex}")
        if vertex in left_set:
            raise ValueError(f"left_part contains duplicate vertex {vertex}")
        left_set.add(vertex)
    right_part = [vertex for vertex in range(n_verts) if vertex not in left_set]
    edges: List[Edge] = []
    for u in sorted(left_set):
        for v in right_part:
            edges.append((u, v) if u < v else (v, u))
    edges.sort()
    return tuple(edges)


def build_double_star_barrier_edges(num_vertices: int) -> Tuple[Edge, ...]:
    """Return canonical edge tuple of G* = K_{2, N - 2} + {0, 1} on 0 .. N - 1."""
    n_verts = require_positive_int(num_vertices, "num_vertices")
    if n_verts < 3:
        raise ValueError(f"num_vertices must be >= 3 for double-star barrier, got {n_verts}")
    edges: List[Edge] = [(0, 1)]
    for vertex in range(2, n_verts):
        edges.append((0, vertex))
        edges.append((1, vertex))
    edges.sort()
    return tuple(edges)


def _compute_tree_bipartition(broom: DoubleBroom) -> Tuple[Set[int], Set[int]]:
    """Compute the unique bipartition (even_part, odd_part) of B(n, m, ell) with 0 in even_part."""
    n_verts = broom.num_vertices
    adj: List[List[int]] = [[] for _ in range(n_verts)]
    for u, v in broom.edges:
        adj[u].append(v)
        adj[v].append(u)
    color: Dict[int, int] = {0: 0}
    queue: deque[int] = deque([0])
    while queue:
        cur = queue.popleft()
        for nbr in adj[cur]:
            if nbr not in color:
                color[nbr] = 1 - color[cur]
                queue.append(nbr)
            else:
                _require_condition(
                    color[nbr] == 1 - color[cur],
                    f"Graph {broom} is not bipartite",
                )
    _require_condition(len(color) == n_verts, f"Graph {broom} is disconnected")
    even_part = {v for v, c in color.items() if c == 0}
    odd_part = {v for v, c in color.items() if c == 1}
    return even_part, odd_part


def _split_tree_at_edge(broom: DoubleBroom, cut_edge: Edge) -> Tuple[Set[int], Set[int]]:
    """Return the two connected component vertex sets of broom - cut_edge."""
    n_verts = broom.num_vertices
    adj: List[List[int]] = [[] for _ in range(n_verts)]
    for edge in broom.edges:
        if edge != cut_edge:
            adj[edge[0]].append(edge[1])
            adj[edge[1]].append(edge[0])
    comp_first: Set[int] = {cut_edge[0]}
    queue: deque[int] = deque([cut_edge[0]])
    while queue:
        cur = queue.popleft()
        for nbr in adj[cur]:
            if nbr not in comp_first:
                comp_first.add(nbr)
                queue.append(nbr)
    comp_second = set(range(n_verts)) - comp_first
    _require_condition(
        cut_edge[1] in comp_second and len(comp_first) + len(comp_second) == n_verts,
        f"Deleting {cut_edge} did not split tree {broom} into two components",
    )
    return comp_first, comp_second


def verify_even_backbone_barrier_instance(
    left_leaves: int,
    right_leaves: int,
    half_backbone: int,
) -> int:
    """Verify bipartition-cut inequalities for B(n, m, 2k) across every edge cut.

    Returns the exact number of edge cuts verified (2k + n + m).
    """
    n_count = require_positive_int(left_leaves, "left_leaves")
    m_count = require_positive_int(right_leaves, "right_leaves")
    half_ell = require_positive_int(half_backbone, "half_backbone")
    if n_count < 2 or m_count < 2:
        raise ValueError(
            f"Even-backbone barrier requires n >= 2 and m >= 2, got ({n_count}, {m_count})"
        )

    ell = 2 * half_ell
    broom = DoubleBroom(left_leaves=n_count, right_leaves=m_count, backbone_length=ell)
    even_part, odd_part = _compute_tree_bipartition(broom)
    e_size = half_ell + 1
    _require_condition(
        len(even_part) == e_size and len(odd_part) == half_ell + n_count + m_count,
        f"Unexpected bipartition sizes for {broom}: |E|={len(even_part)}, |O|={len(odd_part)}",
    )

    cuts_checked = 0
    for cut_edge in broom.edges:
        comp_a, comp_b = _split_tree_at_edge(broom, cut_edge)
        # Ensure comp_a holds vertex 0 if it is a backbone cut, for formula cross-check.
        if 0 in comp_b:
            comp_a, comp_b = comp_b, comp_a
        left_tree_even = len(comp_a & even_part)
        left_tree_odd = len(comp_a & odd_part)
        right_tree_even = len(comp_b & even_part)
        right_tree_odd = len(comp_b & odd_part)
        _require_condition(
            left_tree_even + right_tree_even == e_size
            and left_tree_odd + right_tree_odd == len(odd_part),
            f"Cut partition size mismatch on edge {cut_edge} of {broom}",
        )
        # Any embedding of B(n, m, 2k) into K_{E, O} + {e} using e inside E or inside O
        # must map either (comp_a cap E) U (comp_b cap O) or (comp_a cap O) U (comp_b cap E)
        # into the small side E of size k + 1. Both exceed k + 1!
        flip_first = left_tree_even + right_tree_odd
        flip_second = left_tree_odd + right_tree_even
        _require_condition(
            flip_first > e_size and flip_second > e_size,
            f"Bipartition barrier violated on {broom} cut {cut_edge}: "
            f"flip_first={flip_first}, flip_second={flip_second}, |E|={e_size}",
        )

        # Cross-check against the closed-form formulas for backbone and leaf cuts.
        if cut_edge[1] == cut_edge[0] + 1 and cut_edge[1] <= ell:
            idx = cut_edge[0]
            expected_left_even = idx // 2 + 1
            expected_left_odd = (idx + 1) // 2 + n_count
            expected_right_even = half_ell - idx // 2
            expected_right_odd = half_ell - (idx + 1) // 2 + m_count
            _require_condition(
                (left_tree_even, left_tree_odd, right_tree_even, right_tree_odd)
                == (
                    expected_left_even,
                    expected_left_odd,
                    expected_right_even,
                    expected_right_odd,
                ),
                f"Backbone cut closed-form mismatch at i={idx} for {broom}",
            )
        else:
            _require_condition(
                {flip_first, flip_second} == {e_size + 1, half_ell + n_count + m_count - 1},
                f"Leaf cut closed-form mismatch on {cut_edge} for {broom}",
            )
        cuts_checked += 1

    _require_condition(cuts_checked == broom.num_edges, "Did not check every edge cut")
    return cuts_checked


def verify_k_eo_has_no_infectable_edge(
    broom: DoubleBroom,
    extra_vertices: int,
) -> int:
    """Brute-force verify K_{E, O} contains H + q K_1 and is bootstrap-closed (no-new-edge-copy)."""
    valid_broom = _require_double_broom(broom, "broom")
    q_count = require_non_negative_int(extra_vertices, "extra_vertices")
    if valid_broom.backbone_length % 2 != 0:
        raise ValueError(
            f"K_{{E, O}} barrier requires even backbone_length, got {valid_broom.backbone_length}"
        )
    num_vertices = valid_broom.num_vertices + q_count
    even_part = tuple(range(0, valid_broom.backbone_length + 1, 2))
    k_eo_edges = build_complete_bipartite_edges(num_vertices, even_part)
    k_eo_set = set(k_eo_edges)
    _require_condition(
        set(valid_broom.edges).issubset(k_eo_set),
        f"{valid_broom} is not a subgraph of K_{{E, O}}",
    )

    missing_checked = 0
    for u in range(num_vertices):
        for v in range(u + 1, num_vertices):
            edge = (u, v)
            if edge in k_eo_set:
                continue
            copy_found = find_double_broom_copy_using_edge(
                valid_broom, num_vertices, k_eo_edges, edge
            )
            _require_condition(
                copy_found is None,
                f"Unexpected copy of {valid_broom} found in K_{{E, O}} + {edge}: {copy_found}",
            )
            missing_checked += 1
    return missing_checked


def verify_double_star_degree_barrier_instance(
    left_leaves: int,
    right_leaves: int,
    extra_vertices: int,
) -> int:
    """Verify G* = K_{2, N - 2} + v_0 v_1 degree barrier for B(n, m, 1) with n, m >= 3.

    Returns the exact number of missing edges checked in G*.
    """
    n_count = require_positive_int(left_leaves, "left_leaves")
    m_count = require_positive_int(right_leaves, "right_leaves")
    q_count = require_non_negative_int(extra_vertices, "extra_vertices")
    if n_count < 3 or m_count < 3:
        raise ValueError(
            f"Double-star degree barrier requires n >= 3 and m >= 3, got ({n_count}, {m_count})"
        )

    broom = DoubleBroom(left_leaves=n_count, right_leaves=m_count, backbone_length=1)
    num_vertices = broom.num_vertices + q_count
    g_star_edges = build_double_star_barrier_edges(num_vertices)
    g_star_set = set(g_star_edges)
    _require_condition(
        set(broom.edges).issubset(g_star_set),
        f"{broom} is not a subgraph of G*",
    )

    # Compute exact degrees in broom and verify every edge of broom touches a vertex of degree >= min(n, m) + 1.
    broom_deg = [0] * broom.num_vertices
    for u, v in broom.edges:
        broom_deg[u] += 1
        broom_deg[v] += 1
    min_hub_deg = min(n_count, m_count) + 1
    for u, v in broom.edges:
        _require_condition(
            max(broom_deg[u], broom_deg[v]) >= min_hub_deg,
            f"Edge {(u, v)} of {broom} does not touch a hub of degree >= {min_hub_deg}",
        )

    # Compute exact degrees in G* and check every missing edge e = (u, v).
    g_star_deg = [0] * num_vertices
    for u, v in g_star_edges:
        g_star_deg[u] += 1
        g_star_deg[v] += 1

    missing_checked = 0
    for u in range(num_vertices):
        for v in range(u + 1, num_vertices):
            edge = (u, v)
            if edge in g_star_set:
                continue
            deg_u_plus = g_star_deg[u] + 1
            deg_v_plus = g_star_deg[v] + 1
            _require_condition(
                deg_u_plus == 3 and deg_v_plus == 3 and max(deg_u_plus, deg_v_plus) < min_hub_deg,
                f"Degree barrier violated for {broom} on missing edge {edge}: "
                f"degs=({deg_u_plus}, {deg_v_plus}), min_hub_deg={min_hub_deg}",
            )
            missing_checked += 1

    expected_missing = (num_vertices - 2) * (num_vertices - 3) // 2
    _require_condition(
        missing_checked == expected_missing,
        f"Expected {expected_missing} missing edges in G*, got {missing_checked}",
    )
    return missing_checked


def verify_double_star_barrier_bruteforce(
    left_leaves: int,
    right_leaves: int,
    extra_vertices: int,
) -> int:
    """Brute-force verify G* = K_{2, N - 2} + v_0 v_1 contains H + q K_1 and is bootstrap-closed (no-new-edge-copy)."""
    n_count = require_positive_int(left_leaves, "left_leaves")
    m_count = require_positive_int(right_leaves, "right_leaves")
    q_count = require_non_negative_int(extra_vertices, "extra_vertices")
    if n_count < 3 or m_count < 3:
        raise ValueError(
            f"Double-star barrier requires n >= 3 and m >= 3, got ({n_count}, {m_count})"
        )
    broom = DoubleBroom(left_leaves=n_count, right_leaves=m_count, backbone_length=1)
    num_vertices = broom.num_vertices + q_count
    g_star_edges = build_double_star_barrier_edges(num_vertices)
    g_star_set = set(g_star_edges)
    _require_condition(
        set(broom.edges).issubset(g_star_set),
        f"{broom} is not a subgraph of G*",
    )
    missing_checked = 0
    for u in range(num_vertices):
        for v in range(u + 1, num_vertices):
            edge = (u, v)
            if edge in g_star_set:
                continue
            copy_found = find_double_broom_copy_using_edge(
                broom, num_vertices, g_star_edges, edge
            )
            _require_condition(
                copy_found is None,
                f"Unexpected copy of {broom} found in G* + {edge}: {copy_found}",
            )
            missing_checked += 1
    return missing_checked


@dataclass(frozen=True)
class CounterexampleSweepResult:
    """Verification summary for single-leaf brooms B(1, m, ell), disproving Vasquez Conjecture 10."""

    minimal_counterexample: DoubleBroom
    minimal_counterexample_qs: Tuple[int, ...]
    minimal_counterexample_steps: Tuple[int, ...]
    even_counterexample_instances: int
    total_single_leaf_instances: int
    total_steps_replayed: int

    def __post_init__(self) -> None:
        minimal = _require_double_broom(self.minimal_counterexample, "minimal_counterexample")
        if minimal != DoubleBroom(1, 2, 2):
            raise ValueError(
                f"minimal_counterexample must be DoubleBroom(1, 2, 2), got {minimal}"
            )
        qs = require_exact_int_tuple(
            self.minimal_counterexample_qs, "minimal_counterexample_qs"
        )
        if qs != (0, 1, 2, 3):
            raise ValueError(
                f"minimal_counterexample_qs must be (0, 1, 2, 3), got {qs}"
            )
        steps = require_exact_int_tuple(
            self.minimal_counterexample_steps,
            "minimal_counterexample_steps",
            expected_length=len(qs),
        )
        expected_steps = tuple(
            (minimal.num_vertices + q_val) * (minimal.num_vertices + q_val - 1) // 2
            - (minimal.num_edges - 1)
            for q_val in qs
        )
        if steps != expected_steps:
            raise ValueError(
                f"minimal_counterexample_steps must equal {expected_steps}, got {steps}"
            )
        even_inst = require_positive_int(
            self.even_counterexample_instances, "even_counterexample_instances"
        )
        if even_inst < len(qs):
            raise ValueError(
                f"even_counterexample_instances ({even_inst}) < len(minimal_counterexample_qs) ({len(qs)})"
            )
        total_inst = require_positive_int(
            self.total_single_leaf_instances, "total_single_leaf_instances"
        )
        if total_inst < even_inst:
            raise ValueError(
                f"total_single_leaf_instances ({total_inst}) < even_counterexample_instances ({even_inst})"
            )
        total_steps = require_positive_int(self.total_steps_replayed, "total_steps_replayed")
        odd_inst = total_inst - even_inst
        # Even single-leaf B(1, m, 2k) (m >= 1, k >= 1, q >= 0) has N >= 5, |E|-1 >= 3 -> >= 7 steps.
        # Odd single-leaf B(1, m, 2k+1) (m >= 1, k >= 1, q >= 0) has N >= 6, |E|-1 >= 4 -> >= 11 steps.
        min_total_steps = sum(steps) + 7 * (even_inst - len(qs)) + 11 * odd_inst
        if total_steps < min_total_steps:
            raise ValueError(
                f"total_steps_replayed ({total_steps}) < minimum possible {min_total_steps} "
                f"for {even_inst} even and {odd_inst} odd single-leaf instances"
            )


@dataclass(frozen=True)
class FgjDiscrepancyResult:
    """Explicit witness for B(1, 2, 4) at N = 16 contradicting FGJ (2013) Theorem 20(2)."""

    broom: DoubleBroom
    extra_vertices: int
    host_vertices: int
    initial_edge_count: int
    steps_replayed: int

    def __post_init__(self) -> None:
        valid_broom = _require_double_broom(self.broom, "broom")
        if valid_broom != DoubleBroom(1, 2, 4):
            raise ValueError(
                f"broom must be DoubleBroom(1, 2, 4), got {valid_broom}"
            )
        extra = require_non_negative_int(self.extra_vertices, "extra_vertices")
        if extra != 8:
            raise ValueError(f"extra_vertices must be 8 (for N = 16), got {extra}")
        host = require_positive_int(self.host_vertices, "host_vertices")
        expected_host = valid_broom.num_vertices + extra
        if host != expected_host:
            raise ValueError(
                f"host_vertices must equal {expected_host}, got {host}"
            )
        init_edges = require_positive_int(self.initial_edge_count, "initial_edge_count")
        expected_init = valid_broom.num_edges - 1
        if init_edges != expected_init:
            raise ValueError(
                f"initial_edge_count must equal {expected_init}, got {init_edges}"
            )
        steps = require_positive_int(self.steps_replayed, "steps_replayed")
        expected_steps = host * (host - 1) // 2 - init_edges
        if steps != expected_steps:
            raise ValueError(
                f"steps_replayed must equal {expected_steps}, got {steps}"
            )


@dataclass(frozen=True)
class OddBackboneSweepResult:
    """Verification summary for odd-backbone double brooms B(n, m, 2k + 1)."""

    instances_verified: int
    backbone_lengths: Tuple[int, ...]
    q_values: Tuple[int, ...]
    total_steps_replayed: int

    def __post_init__(self) -> None:
        inst = require_positive_int(self.instances_verified, "instances_verified")
        ells = require_exact_int_tuple(self.backbone_lengths, "backbone_lengths")
        if not ells or len(set(ells)) != len(ells):
            raise ValueError(f"backbone_lengths must be a nonempty unique tuple, got {ells}")
        for idx, ell in enumerate(ells):
            if ell < 3 or ell % 2 != 1:
                raise ValueError(f"backbone_lengths[{idx}] must be odd >= 3, got {ell}")
        qs = require_exact_int_tuple(self.q_values, "q_values")
        if not qs or len(set(qs)) != len(qs):
            raise ValueError(f"q_values must be a nonempty unique tuple, got {qs}")
        for idx, q_val in enumerate(qs):
            if q_val < 1:
                raise ValueError(f"q_values[{idx}] must be >= 1, got {q_val}")
        if inst < len(ells) * len(qs):
            raise ValueError(
                f"instances_verified ({inst}) < len(backbone_lengths) * len(q_values) "
                f"({len(ells) * len(qs)})"
            )
        total_steps = require_positive_int(self.total_steps_replayed, "total_steps_replayed")
        # Every odd-backbone instance B(n, m, 2k+1) (n, m >= 2, ell >= 3 odd, q >= 1) has
        # N >= 9 and |E| - 1 >= 6, so it requires at least 9*8//2 - 6 = 30 steps.
        grid_min_steps = [
            (ell + 5 + q_val) * (ell + 4 + q_val) // 2 - (ell + 3)
            for ell in ells
            for q_val in qs
        ]
        min_total_steps = max(
            30 * inst,
            sum(grid_min_steps) + min(grid_min_steps) * (inst - len(grid_min_steps)),
        )
        if total_steps < min_total_steps:
            raise ValueError(
                f"total_steps_replayed ({total_steps}) < minimum possible {min_total_steps} "
                f"for {inst} odd-backbone instances (>= 30 steps/instance)"
            )


@dataclass(frozen=True)
class DoubleStarSweepResult:
    """Verification summary for percolating double stars B(n, m, 1) with n <= 2."""

    instances_verified: int
    n_values: Tuple[int, ...]
    q_values: Tuple[int, ...]
    total_steps_replayed: int

    def __post_init__(self) -> None:
        inst = require_positive_int(self.instances_verified, "instances_verified")
        ns = require_exact_int_tuple(self.n_values, "n_values")
        if not ns or len(set(ns)) != len(ns):
            raise ValueError(f"n_values must be a nonempty unique tuple, got {ns}")
        for idx, n_val in enumerate(ns):
            if n_val not in (1, 2):
                raise ValueError(f"n_values[{idx}] must be in {{1, 2}}, got {n_val}")
        qs = require_exact_int_tuple(self.q_values, "q_values")
        if not qs or len(set(qs)) != len(qs):
            raise ValueError(f"q_values must be a nonempty unique tuple, got {qs}")
        for idx, q_val in enumerate(qs):
            if q_val < 1:
                raise ValueError(f"q_values[{idx}] must be >= 1, got {q_val}")
        if inst < len(ns) * len(qs):
            raise ValueError(
                f"instances_verified ({inst}) < len(n_values) * len(q_values) "
                f"({len(ns) * len(qs)})"
            )
        total_steps = require_positive_int(self.total_steps_replayed, "total_steps_replayed")
        # Every double-star instance B(n, m, 1) (n in {1, 2}, m >= n, q >= 1) has
        # N >= 5 and |E| - 1 = n + m >= 2, so it requires at least 5*4//2 - 2 = 8 steps.
        grid_min_steps = [
            (2 * n_val + 2 + q_val) * (2 * n_val + 1 + q_val) // 2 - 2 * n_val
            for n_val in ns
            for q_val in qs
        ]
        min_total_steps = max(
            8 * inst,
            sum(grid_min_steps) + min(grid_min_steps) * (inst - len(grid_min_steps)),
        )
        if total_steps < min_total_steps:
            raise ValueError(
                f"total_steps_replayed ({total_steps}) < minimum possible {min_total_steps} "
                f"for {inst} double-star instances (>= 8 steps/instance)"
            )


@dataclass(frozen=True)
class ImpossibilityBarrierResult:
    """Verification summary for both impossibility barrier families."""

    even_algebraic_instances: int
    even_cuts_checked: int
    even_bruteforce_instances: Tuple[Tuple[int, int, int, int], ...]
    even_bruteforce_missing_edges_checked: int
    even_contrast_copy_found: bool
    double_star_degree_instances: int
    double_star_missing_edges_checked: int
    double_star_bruteforce_instances: Tuple[Tuple[int, int, int], ...]
    double_star_bruteforce_missing_edges_checked: int
    double_star_contrast_copy_found: bool

    def __post_init__(self) -> None:
        even_alg = require_positive_int(
            self.even_algebraic_instances, "even_algebraic_instances"
        )
        even_cuts = require_positive_int(self.even_cuts_checked, "even_cuts_checked")
        if even_cuts < 6 * even_alg:
            raise ValueError(
                f"even_cuts_checked ({even_cuts}) < 6 * even_algebraic_instances ({6 * even_alg})"
            )
        if type(self.even_bruteforce_instances) is not tuple or not self.even_bruteforce_instances:
            raise ValueError("even_bruteforce_instances must be a nonempty exact tuple")
        seen_even: Set[Tuple[int, int, int, int]] = set()
        expected_bf_missing = 0
        for idx, entry in enumerate(self.even_bruteforce_instances):
            n_val, m_val, ell_val, q_val = require_exact_int_tuple(
                entry, f"even_bruteforce_instances[{idx}]", expected_length=4
            )
            if n_val < 2 or m_val < 2 or ell_val < 2 or ell_val % 2 != 0 or q_val < 0:
                raise ValueError(
                    f"even_bruteforce_instances[{idx}] out of barrier domain: {entry}"
                )
            if entry in seen_even:
                raise ValueError(f"even_bruteforce_instances contains duplicate {entry}")
            seen_even.add(entry)
            total_v = ell_val + 1 + n_val + m_val + q_val
            e_part = ell_val // 2 + 1
            o_part = total_v - e_part
            expected_bf_missing += (
                e_part * (e_part - 1) // 2 + o_part * (o_part - 1) // 2
            )
        if (2, 2, 2, 0) not in seen_even or (2, 3, 2, 0) not in seen_even:
            raise ValueError(
                "even_bruteforce_instances must include (2, 2, 2, 0) and (2, 3, 2, 0)"
            )
        distinct_even_brooms = {
            (min(n_val, m_val), max(n_val, m_val), ell_val)
            for n_val, m_val, ell_val, _ in seen_even
        }
        if even_alg < len(distinct_even_brooms):
            raise ValueError(
                f"even_algebraic_instances ({even_alg}) < distinct even brute-force brooms "
                f"({len(distinct_even_brooms)})"
            )
        min_even_cuts = (
            sum(n_v + m_v + ell_v for n_v, m_v, ell_v in distinct_even_brooms)
            + 6 * (even_alg - len(distinct_even_brooms))
        )
        if even_cuts < min_even_cuts:
            raise ValueError(
                f"even_cuts_checked ({even_cuts}) < minimum possible {min_even_cuts} "
                f"for {even_alg} even-backbone instances including {sorted(distinct_even_brooms)}"
            )
        even_bf_missing = require_positive_int(
            self.even_bruteforce_missing_edges_checked,
            "even_bruteforce_missing_edges_checked",
        )
        if even_bf_missing != expected_bf_missing:
            raise ValueError(
                f"even_bruteforce_missing_edges_checked ({even_bf_missing}) != "
                f"expected K_{{E, O}} missing edge count ({expected_bf_missing})"
            )
        if require_strict_bool(self.even_contrast_copy_found, "even_contrast_copy_found") is not True:
            raise ValueError("even_contrast_copy_found must be True")

        ds_deg = require_positive_int(
            self.double_star_degree_instances, "double_star_degree_instances"
        )
        ds_missing = require_positive_int(
            self.double_star_missing_edges_checked, "double_star_missing_edges_checked"
        )
        if ds_missing < 15 * ds_deg:
            raise ValueError(
                f"double_star_missing_edges_checked ({ds_missing}) < "
                f"15 * double_star_degree_instances ({15 * ds_deg})"
            )
        if (
            type(self.double_star_bruteforce_instances) is not tuple
            or not self.double_star_bruteforce_instances
        ):
            raise ValueError("double_star_bruteforce_instances must be a nonempty exact tuple")
        seen_ds: Set[Tuple[int, int, int]] = set()
        expected_ds_bf_missing = 0
        for idx, entry in enumerate(self.double_star_bruteforce_instances):
            n_val, m_val, q_val = require_exact_int_tuple(
                entry, f"double_star_bruteforce_instances[{idx}]", expected_length=3
            )
            if n_val < 3 or m_val < 3 or q_val < 0:
                raise ValueError(
                    f"double_star_bruteforce_instances[{idx}] out of barrier domain: {entry}"
                )
            if entry in seen_ds:
                raise ValueError(f"double_star_bruteforce_instances contains duplicate {entry}")
            seen_ds.add(entry)
            outer_count = n_val + m_val + q_val
            expected_ds_bf_missing += outer_count * (outer_count - 1) // 2
        if (3, 3, 0) not in seen_ds:
            raise ValueError("double_star_bruteforce_instances must include (3, 3, 0)")
        if ds_deg < len(seen_ds):
            raise ValueError(
                f"double_star_degree_instances ({ds_deg}) < len(double_star_bruteforce_instances) "
                f"({len(seen_ds)})"
            )
        min_ds_missing = expected_ds_bf_missing + 15 * (ds_deg - len(seen_ds))
        if ds_missing < min_ds_missing:
            raise ValueError(
                f"double_star_missing_edges_checked ({ds_missing}) < minimum possible "
                f"{min_ds_missing} for {ds_deg} double-star instances including {sorted(seen_ds)}"
            )
        ds_bf_missing = require_positive_int(
            self.double_star_bruteforce_missing_edges_checked,
            "double_star_bruteforce_missing_edges_checked",
        )
        if ds_bf_missing != expected_ds_bf_missing:
            raise ValueError(
                f"double_star_bruteforce_missing_edges_checked ({ds_bf_missing}) != "
                f"expected G* missing edge count ({expected_ds_bf_missing})"
            )
        if (
            require_strict_bool(
                self.double_star_contrast_copy_found, "double_star_contrast_copy_found"
            )
            is not True
        ):
            raise ValueError("double_star_contrast_copy_found must be True")


@dataclass(frozen=True)
class FullVerificationReport:
    """Combined exact verification report for the finite sweeps and explicit witnesses."""

    counterexample_sweep: CounterexampleSweepResult
    fgj_discrepancy: FgjDiscrepancyResult
    odd_backbone_sweep: OddBackboneSweepResult
    double_star_sweep: DoubleStarSweepResult
    impossibility_barriers: ImpossibilityBarrierResult

    def __post_init__(self) -> None:
        _validate_full_verification_report(self)


def _validate_full_verification_report(report: object) -> FullVerificationReport:
    """Strictly validate a FullVerificationReport and every sub-report via class __post_init__."""
    if type(report) is not FullVerificationReport:
        raise ValueError(
            f"report must be a FullVerificationReport, got {type(report).__name__}"
        )
    if type(report.counterexample_sweep) is not CounterexampleSweepResult:
        raise ValueError("counterexample_sweep must be a CounterexampleSweepResult")
    CounterexampleSweepResult.__post_init__(report.counterexample_sweep)

    if type(report.fgj_discrepancy) is not FgjDiscrepancyResult:
        raise ValueError("fgj_discrepancy must be a FgjDiscrepancyResult")
    FgjDiscrepancyResult.__post_init__(report.fgj_discrepancy)

    if type(report.odd_backbone_sweep) is not OddBackboneSweepResult:
        raise ValueError("odd_backbone_sweep must be an OddBackboneSweepResult")
    OddBackboneSweepResult.__post_init__(report.odd_backbone_sweep)

    if type(report.double_star_sweep) is not DoubleStarSweepResult:
        raise ValueError("double_star_sweep must be a DoubleStarSweepResult")
    DoubleStarSweepResult.__post_init__(report.double_star_sweep)

    if type(report.impossibility_barriers) is not ImpossibilityBarrierResult:
        raise ValueError("impossibility_barriers must be an ImpossibilityBarrierResult")
    ImpossibilityBarrierResult.__post_init__(report.impossibility_barriers)
    return report


_DEFAULT_EVEN_BRUTEFORCE_INSTANCES: Tuple[Tuple[int, int, int, int], ...] = (
    (2, 2, 2, 0),
    (2, 2, 2, 1),
    (2, 2, 2, 2),
    (2, 3, 2, 0),
    (2, 3, 2, 1),
)
_DEFAULT_DOUBLE_STAR_BRUTEFORCE_INSTANCES: Tuple[Tuple[int, int, int], ...] = (
    (3, 3, 0),
    (3, 3, 1),
    (3, 4, 0),
)


def _validate_default_cli_report(report: object) -> FullVerificationReport:
    """Validate a FullVerificationReport AND enforce the exact default CLI sweep totals."""
    valid = _validate_full_verification_report(report)

    ce = valid.counterexample_sweep
    if (
        ce.even_counterexample_instances != 72
        or ce.total_single_leaf_instances != 120
        or ce.total_steps_replayed != 6070
    ):
        raise ValueError(
            "counterexample_sweep does not match exact default CLI totals "
            f"(expected even=72, total=120, steps=6070; got even={ce.even_counterexample_instances}, "
            f"total={ce.total_single_leaf_instances}, steps={ce.total_steps_replayed})"
        )

    fgj = valid.fgj_discrepancy
    if (
        fgj.broom != DoubleBroom(1, 2, 4)
        or fgj.extra_vertices != 8
        or fgj.host_vertices != 16
        or fgj.initial_edge_count != 6
        or fgj.steps_replayed != 114
    ):
        raise ValueError(
            "fgj_discrepancy does not match exact default B(1, 2, 4) at N = 16 witness "
            f"(expected 6 initial edges, 114 steps; got {fgj})"
        )

    odd = valid.odd_backbone_sweep
    if (
        odd.instances_verified != 60
        or odd.backbone_lengths != (3, 5, 7)
        or odd.q_values != (1, 2)
        or odd.total_steps_replayed != 5390
    ):
        raise ValueError(
            "odd_backbone_sweep does not match exact default CLI totals "
            f"(expected instances=60, ells=(3, 5, 7), q=(1, 2), steps=5390; got {odd})"
        )

    ds = valid.double_star_sweep
    if (
        ds.instances_verified != 33
        or ds.n_values != (1, 2)
        or ds.q_values != (1, 2, 3)
        or ds.total_steps_replayed != 1130
    ):
        raise ValueError(
            "double_star_sweep does not match exact default CLI totals "
            f"(expected instances=33, n=(1, 2), q=(1, 2, 3), steps=1130; got {ds})"
        )

    bar = valid.impossibility_barriers
    if (
        bar.even_algebraic_instances != 75
        or bar.even_cuts_checked != 1050
        or bar.even_bruteforce_instances != _DEFAULT_EVEN_BRUTEFORCE_INSTANCES
        or bar.even_bruteforce_missing_edges_checked != 87
        or bar.even_contrast_copy_found is not True
        or bar.double_star_degree_instances != 30
        or bar.double_star_missing_edges_checked != 1405
        or bar.double_star_bruteforce_instances != _DEFAULT_DOUBLE_STAR_BRUTEFORCE_INSTANCES
        or bar.double_star_bruteforce_missing_edges_checked != 57
        or bar.double_star_contrast_copy_found is not True
    ):
        raise ValueError(
            f"impossibility_barriers does not match exact default CLI totals: {bar}"
        )

    return valid


def verify_counterexample_family() -> CounterexampleSweepResult:
    """Verify single-leaf brooms B(1, m, ell) across m=1..6, ell=2..6, q=0..3."""
    minimal = DoubleBroom(1, 2, 2)
    minimal_qs = (0, 1, 2, 3)
    minimal_steps: List[int] = []
    even_instances = 0
    total_instances = 0
    total_steps = 0

    for m_val in range(1, 7):
        for ell_val in range(2, 7):
            for q_val in range(0, 4):
                witness = build_single_leaf_broom_witness(m_val, ell_val, q_val)
                replayed = verify_percolation_witness(witness)
                total_instances += 1
                total_steps += replayed
                if ell_val % 2 == 0:
                    even_instances += 1
                if m_val == 2 and ell_val == 2:
                    minimal_steps.append(replayed)

    return CounterexampleSweepResult(
        minimal_counterexample=minimal,
        minimal_counterexample_qs=minimal_qs,
        minimal_counterexample_steps=tuple(minimal_steps),
        even_counterexample_instances=even_instances,
        total_single_leaf_instances=total_instances,
        total_steps_replayed=total_steps,
    )


def verify_fgj_theorem_20_discrepancy() -> FgjDiscrepancyResult:
    """Verify B(1, 2, 4) at q = 8 (N = 16): 6 initial edges -> K_16 in 114 steps.

    Confirms wsat(16, B(1, 2, 4)) = 6 < 7, contradicting Faudree, Gould, and
    Jacobson (DMGT 33(4), 2013, DOI 10.7151/dmgt.1688), Theorem 20(2).
    """
    witness = build_single_leaf_broom_witness(
        right_leaves=2, backbone_length=4, extra_vertices=8
    )
    replayed = verify_percolation_witness(witness)
    return FgjDiscrepancyResult(
        broom=witness.broom,
        extra_vertices=witness.extra_vertices,
        host_vertices=witness.broom.num_vertices + witness.extra_vertices,
        initial_edge_count=len(witness.initial_edges),
        steps_replayed=replayed,
    )


def verify_odd_backbone_family() -> OddBackboneSweepResult:
    """Verify odd-backbone double brooms B(n, m, ell) for 2<=n<=m<=5, ell in {3,5,7}, q in {1,2}."""
    ells = (3, 5, 7)
    q_values = (1, 2)
    instances = 0
    total_steps = 0

    for n_val in range(2, 6):
        for m_val in range(n_val, 6):
            for ell_val in ells:
                for q_val in q_values:
                    witness = build_odd_backbone_witness(n_val, m_val, ell_val, q_val)
                    replayed = verify_percolation_witness(witness)
                    instances += 1
                    total_steps += replayed

    return OddBackboneSweepResult(
        instances_verified=instances,
        backbone_lengths=ells,
        q_values=q_values,
        total_steps_replayed=total_steps,
    )


def verify_double_star_family() -> DoubleStarSweepResult:
    """Verify percolating double stars B(n, m, 1) for n in {1,2}, n<=m<=6, q in {1,2,3}."""
    n_values = (1, 2)
    q_values = (1, 2, 3)
    instances = 0
    total_steps = 0

    for n_val in n_values:
        for m_val in range(n_val, 7):
            for q_val in q_values:
                witness = build_double_star_witness(n_val, m_val, q_val)
                replayed = verify_percolation_witness(witness)
                instances += 1
                total_steps += replayed

    return DoubleStarSweepResult(
        instances_verified=instances,
        n_values=n_values,
        q_values=q_values,
        total_steps_replayed=total_steps,
    )


def verify_impossibility_barriers() -> ImpossibilityBarrierResult:
    """Verify both algebraic and brute-force impossibility barriers, plus positive contrasts."""
    even_alg_instances = 0
    even_cuts_total = 0
    for n_val in range(2, 7):
        for m_val in range(n_val, 7):
            for half_ell in range(1, 6):
                even_cuts_total += verify_even_backbone_barrier_instance(
                    n_val, m_val, half_ell
                )
                even_alg_instances += 1

    even_bf_specs = _DEFAULT_EVEN_BRUTEFORCE_INSTANCES
    even_bf_missing_total = 0
    for n_val, m_val, ell_val, q_val in even_bf_specs:
        broom = DoubleBroom(n_val, m_val, ell_val)
        even_bf_missing_total += verify_k_eo_has_no_infectable_edge(broom, q_val)

    # Positive contrast: B(1, 2, 2) escapes K_{2, 4} on missing edge (1, 3) inside O.
    contrast_even_broom = DoubleBroom(1, 2, 2)
    contrast_k_eo = build_complete_bipartite_edges(contrast_even_broom.num_vertices, (0, 2))
    contrast_even_copy = find_double_broom_copy_using_edge(
        contrast_even_broom, contrast_even_broom.num_vertices, contrast_k_eo, (1, 3)
    )
    _require_condition(
        contrast_even_copy is not None,
        "Expected B(1, 2, 2) to have an infectable edge in K_{2, 4}",
    )

    ds_deg_instances = 0
    ds_missing_total = 0
    for n_val in range(3, 7):
        for m_val in range(n_val, 7):
            for q_val in range(0, 3):
                ds_missing_total += verify_double_star_degree_barrier_instance(
                    n_val, m_val, q_val
                )
                ds_deg_instances += 1

    ds_bf_specs = _DEFAULT_DOUBLE_STAR_BRUTEFORCE_INSTANCES
    ds_bf_missing_total = 0
    for n_val, m_val, q_val in ds_bf_specs:
        ds_bf_missing_total += verify_double_star_barrier_bruteforce(n_val, m_val, q_val)

    # Positive contrast: B(2, 3, 1) escapes G* = K_{2, 5} + {0, 1} on missing edge (2, 3).
    contrast_ds_broom = DoubleBroom(2, 3, 1)
    contrast_g_star = build_double_star_barrier_edges(contrast_ds_broom.num_vertices)
    contrast_ds_copy = find_double_broom_copy_using_edge(
        contrast_ds_broom, contrast_ds_broom.num_vertices, contrast_g_star, (2, 3)
    )
    _require_condition(
        contrast_ds_copy is not None,
        "Expected B(2, 3, 1) to have an infectable edge in G*",
    )

    return ImpossibilityBarrierResult(
        even_algebraic_instances=even_alg_instances,
        even_cuts_checked=even_cuts_total,
        even_bruteforce_instances=even_bf_specs,
        even_bruteforce_missing_edges_checked=even_bf_missing_total,
        even_contrast_copy_found=contrast_even_copy is not None,
        double_star_degree_instances=ds_deg_instances,
        double_star_missing_edges_checked=ds_missing_total,
        double_star_bruteforce_instances=ds_bf_specs,
        double_star_bruteforce_missing_edges_checked=ds_bf_missing_total,
        double_star_contrast_copy_found=contrast_ds_copy is not None,
    )


def run_all_verifications() -> FullVerificationReport:
    """Execute all finite sweeps and explicit witness verification suites."""
    return FullVerificationReport(
        counterexample_sweep=verify_counterexample_family(),
        fgj_discrepancy=verify_fgj_theorem_20_discrepancy(),
        odd_backbone_sweep=verify_odd_backbone_family(),
        double_star_sweep=verify_double_star_family(),
        impossibility_barriers=verify_impossibility_barriers(),
    )


def main() -> int:
    report = _validate_default_cli_report(run_all_verifications())
    ce = report.counterexample_sweep
    fgj = report.fgj_discrepancy
    odd = report.odd_backbone_sweep
    ds = report.double_star_sweep
    bar = report.impossibility_barriers
    odd_single_leaf_instances = (
        ce.total_single_leaf_instances - ce.even_counterexample_instances
    )

    print(
        "Finite sweep & explicit witness verification "
        "(universal classification proved in Lean: TruthMines/DoubleBroomWeakSaturation/)"
    )
    print("Single-leaf brooms B(1, m, ell): OK")
    print(
        f"  - Minimal non-path counterexample to Vasquez Conjecture 10: "
        f"B({ce.minimal_counterexample.left_leaves}, "
        f"{ce.minimal_counterexample.right_leaves}, {ce.minimal_counterexample.backbone_length}) "
        f"replayed from |E(H)| - 1 = 4 edges at q={ce.minimal_counterexample_qs} "
        f"(steps={ce.minimal_counterexample_steps})"
    )
    print(
        f"  - Sweep verified: {ce.total_single_leaf_instances} single-leaf instances "
        f"({ce.even_counterexample_instances} even-backbone counterexamples for ell in {{2, 4, 6}}; "
        f"{odd_single_leaf_instances} odd-backbone instances for ell in {{3, 5}}), "
        f"{ce.total_steps_replayed} edge-addition steps replayed"
    )
    print("FGJ (2013) Theorem 20(2) discrepancy witness B(1, 2, 4) at N = 16: OK")
    print(
        f"  - Replayed B({fgj.broom.left_leaves}, {fgj.broom.right_leaves}, "
        f"{fgj.broom.backbone_length}) at q={fgj.extra_vertices} (N={fgj.host_vertices}) "
        f"from |E(H)| - 1 = {fgj.initial_edge_count} edges to K_{fgj.host_vertices} "
        f"in {fgj.steps_replayed} steps (wsat(16, B(1, 2, 4)) = 6 < 7)"
    )
    print("Odd-backbone double brooms B(n, m, 2k + 1): OK")
    print(
        f"  - Sweep verified: {odd.instances_verified} instances "
        f"(ell in {odd.backbone_lengths}, q in {odd.q_values}), "
        f"{odd.total_steps_replayed} edge-addition steps replayed"
    )
    print("Percolating double stars B(n, m, 1) with n <= 2: OK")
    print(
        f"  - Sweep verified: {ds.instances_verified} instances "
        f"(n in {ds.n_values}, q in {ds.q_values}), "
        f"{ds.total_steps_replayed} edge-addition steps replayed"
    )
    print("Impossibility barriers (even ell >= 2 with n, m >= 2; ell = 1 with n, m >= 3): OK")
    print(
        f"  - Even-backbone bipartition cuts: {bar.even_algebraic_instances} instances "
        f"({bar.even_cuts_checked} cuts); K_{{E, O}} bootstrap-closed (no-new-edge-copy) on "
        f"{len(bar.even_bruteforce_instances)} graphs "
        f"({bar.even_bruteforce_missing_edges_checked} missing edges; K_{{E, O}} contains H "
        f"but zero copies use any added missing edge); "
        f"B(1, 2, 2) escape copy found={bar.even_contrast_copy_found}"
    )
    print(
        f"  - Double-star degree barrier in G*: {bar.double_star_degree_instances} instances "
        f"({bar.double_star_missing_edges_checked} missing edges); G* bootstrap-closed "
        f"(no-new-edge-copy) on {len(bar.double_star_bruteforce_instances)} graphs "
        f"({bar.double_star_bruteforce_missing_edges_checked} missing edges; G* contains H "
        f"but zero copies use any added missing edge); "
        f"B(2, 3, 1) escape copy found={bar.double_star_contrast_copy_found}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
