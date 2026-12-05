#!/usr/bin/env python3
"""Exact rational and finite-graph verifier for uniform < 2n/3 Gallai path decomposition bounds.

Verifies two pillars with exact int and Fraction arithmetic only (no floats, no assert statements):
  1. Exact algebraic inequalities: mod-8 ceiling bound, even-degree saving >= 1/3, all 16 small
     even regular bounds (d in [4, 34]), large even regular expectation (d >= 36, alpha = 1/36),
     and all four branches of the connected bounded-ratio bound (Delta <= K * d_bar, K >= 1).
  2. Constructive and exhaustive finite-graph checks: shortest two-arc 4-cycle star decomposition
     into <= 5 simple paths (Walecki K_9, adversarial shared-triangle stars, seeded trials),
     exhaustive Master Subset-Deletion (general and exact E(H_bad) = empty forms) across all
     4- and 5-vertex simple graphs and subsets, and m*K_3 sharpness controls.
"""

from __future__ import annotations

from collections import defaultdict, deque
from fractions import Fraction
import itertools
import random
from typing import Sequence

UNIFORM_REGULAR_SAVING = Fraction(1, 3456)
UNIFORM_REGULAR_SLOPE = Fraction(2, 3) - UNIFORM_REGULAR_SAVING
BOUNDED_RATIO_SAVING_NUMERATOR = Fraction(1, 120000)
SMALL_EVEN_REGULAR_DEGREES = tuple(range(4, 36, 2))
EXPECTED_EXHAUSTIVE_PAIRS: dict[int, int] = {4: 1024, 5: 32768}
EXPECTED_EXACT_NONEMPTY_ODD_MGE_AT_ORDER: dict[int, int] = {5: 2650}
EXPECTED_GENERAL_EVEN_MULTI_HIT_AT_ORDER: dict[int, int] = {5: 9960}


class VerificationFailure(ValueError):
    """Raised when an exact verification check or type guard fails."""


def require(condition: bool, message: str) -> None:
    """Explicit runtime check active even under python -O."""
    if not condition:
        raise VerificationFailure(message)


def require_exact_int(value: object, name: str) -> int:
    if type(value) is not int:
        raise VerificationFailure(f"{name} must be exact int, got {type(value).__name__}")
    return value


def require_exact_fraction(value: object, name: str) -> Fraction:
    if type(value) is not Fraction:
        raise VerificationFailure(f"{name} must be exact Fraction, got {type(value).__name__}")
    return value


def ceil_div(numerator: int, denominator: int) -> int:
    """Return exact integer ceil(numerator / denominator) for denominator > 0."""
    require_exact_int(numerator, "numerator")
    require_exact_int(denominator, "denominator")
    require(denominator > 0, f"denominator must be positive, got {denominator}")
    return -((-numerator) // denominator)


def even_vertex_saving(degree: int) -> Fraction:
    """Return exact per-vertex saving 2/3 + b/6 - ceil(b/8) for an even degree b >= 0."""
    require_exact_int(degree, "degree")
    require(degree >= 0 and degree % 2 == 0, f"degree must be non-negative even int, got {degree}")
    return Fraction(2, 3) + Fraction(degree, 6) - Fraction(ceil_div(degree, 8))


def verify_residue_and_saving_inequalities() -> dict[str, int]:
    """Verify mod-8 ceiling bound, Master Lemma coefficients, and even b >= 4 saving >= 1/3."""
    tight_residues: list[int] = []
    for residue in range(8):
        lhs = Fraction(ceil_div(residue // 2, 4))
        rhs = Fraction(residue, 8) + Fraction(3, 4)
        require(lhs <= rhs, f"ceiling bound failed at residue {residue}: {lhs} > {rhs}")
        if lhs == rhs:
            tight_residues.append(residue)
        for q in (1, 2, 3):
            val = 8 * q + residue
            require(Fraction(ceil_div(val // 2, 4)) == lhs + q, f"periodicity failed at b={val}")
            require(Fraction(val, 8) + Fraction(3, 4) == rhs + q, f"shift failed at b={val}")
    require(tight_residues == [2], f"expected unique tight residue [2], got {tight_residues}")
    require(-Fraction(2, 3) + Fraction(3, 4) + Fraction(2, 3) == Fraction(3, 4), "bad |I| coeff")
    require(-Fraction(1, 6) + Fraction(1, 8) == -Fraction(1, 24), "bad |M_1| coeff")

    small_evens = (4, 6, 8, 10, 12, 14, 16)
    for deg in small_evens:
        saving = even_vertex_saving(deg)
        require(saving >= Fraction(deg, 24) - Fraction(1, 12), f"linear lower failed at b={deg}")
        require(saving >= Fraction(1, 3), f"saving < 1/3 at b={deg}: {saving}")
    require(even_vertex_saving(4) == Fraction(1, 3), "unexpected b=4 saving")
    require(even_vertex_saving(6) == Fraction(2, 3), "unexpected b=6 saving")
    require(even_vertex_saving(8) == Fraction(1), "unexpected b=8 saving")
    require(Fraction(10, 24) - Fraction(1, 12) == Fraction(1, 3), "linear cutoff at b=10 failed")
    return {"residues_checked": 8, "small_evens_checked": len(small_evens), "tight_residue": 2}


def verify_small_even_regular_bounds(
    target_saving: Fraction = UNIFORM_REGULAR_SAVING,
) -> dict[str, object]:
    """Verify exact distance-3 packing slopes for all 16 even degrees d in [4, 34]."""
    require_exact_fraction(target_saving, "target_saving")
    require(target_saving > Fraction(0), f"target_saving must be positive, got {target_saving}")
    worst_degree, worst_saving = SMALL_EVEN_REGULAR_DEGREES[0], Fraction(1)
    slopes: dict[int, Fraction] = {}
    for deg in SMALL_EVEN_REGULAR_DEGREES:
        improvement = even_vertex_saving(deg) / (deg * deg + 1)
        slopes[deg] = Fraction(2, 3) - improvement
        require(improvement > target_saving, f"d={deg} improvement {improvement} <= {target_saving}")
        if improvement < worst_saving:
            worst_degree, worst_saving = deg, improvement
    require(slopes[6] == Fraction(24, 37), f"d=6 slope mismatch: {slopes[6]}")
    require(slopes[8] == Fraction(127, 195), f"d=8 slope mismatch: {slopes[8]}")
    require(worst_degree == 34 and worst_saving == Fraction(4, 3471), "d=34 worst-case mismatch")
    return {
        "degrees_checked": len(SMALL_EVEN_REGULAR_DEGREES),
        "slope_six": slopes[6],
        "slope_eight": slopes[8],
        "worst_degree": worst_degree,
        "worst_saving": worst_saving,
    }


def verify_large_even_regular_expectation(
    min_degree: int = 36,
    alpha: Fraction = Fraction(1, 36),
    target_saving: Fraction = UNIFORM_REGULAR_SAVING,
) -> dict[str, Fraction]:
    """Verify exact weighted-averaging expectation bound for even d >= min_degree."""
    require_exact_int(min_degree, "min_degree")
    require_exact_fraction(alpha, "alpha")
    require_exact_fraction(target_saving, "target_saving")
    require(min_degree >= 4, f"min_degree must be >= 4, got {min_degree}")
    require(Fraction(0) < alpha < Fraction(1), f"alpha must lie in (0, 1), got {alpha}")
    require(target_saving > Fraction(0), f"target_saving must be positive, got {target_saving}")

    linear_coeff = -Fraction(1, 24) + Fraction(3, 4 * min_degree)
    quad_coeff = Fraction(1, 24) + Fraction(1, 3)
    net_delta = (
        -Fraction(1, 24) * alpha * (Fraction(1) - alpha)
        + Fraction(3, 4) * (alpha / min_degree)
        + Fraction(2, 3) * (alpha * alpha / 2)
    )
    require(net_delta == linear_coeff * alpha + quad_coeff * alpha * alpha, "expansion mismatch")
    require(net_delta <= -target_saving, f"large regular saving {-net_delta} < {target_saving}")
    if min_degree == 36 and alpha == Fraction(1, 36):
        require(linear_coeff == -Fraction(1, 48) and quad_coeff == Fraction(3, 8), "coeff mismatch")
        require(net_delta == -UNIFORM_REGULAR_SAVING, f"unexpected exact delta {net_delta}")
    return {"net_delta": net_delta, "resulting_slope": Fraction(2, 3) + net_delta}


def verify_bounded_ratio_bounds(
    ratio_bound: Fraction = Fraction(1),
    target_numerator: Fraction = BOUNDED_RATIO_SAVING_NUMERATOR,
) -> dict[str, Fraction]:
    """Verify exact coefficients for all branches of Delta(G) <= K * d_bar(G) (K >= 1)."""
    require_exact_fraction(ratio_bound, "ratio_bound")
    require_exact_fraction(target_numerator, "target_numerator")
    require(ratio_bound >= Fraction(1), f"ratio_bound K must be >= 1, got {ratio_bound}")
    require(target_numerator > Fraction(0), "target_numerator must be positive")

    k_sq = ratio_bound * ratio_bound
    target_saving = target_numerator / k_sq
    deg_two_threshold = Fraction(1, 10)
    odd_threshold = Fraction(1, 20000) / k_sq

    odd_saving = Fraction(1, 6) * odd_threshold
    require(odd_saving >= target_saving, f"odd-vertex saving {odd_saving} < {target_saving}")

    deg_two_rate = min(Fraction(1, 6), Fraction(1, 9), Fraction(1, 12), Fraction(1, 72)) / 4
    deg_two_saving = deg_two_threshold * deg_two_rate
    require(deg_two_rate == Fraction(1, 288) and deg_two_saving == Fraction(1, 2880), "deg-2 mismatch")
    require(deg_two_saving >= target_saving, f"deg-2 saving {deg_two_saving} < {target_saving}")

    require(Fraction(1) / ratio_bound - odd_threshold >= Fraction(1, 2) / ratio_bound, "even weight")
    alpha = Fraction(1, 72) / ratio_bound
    require(Fraction(1, 48) / ratio_bound + Fraction(1, 3) <= Fraction(3, 8), "quad cap failed")
    random_saving = -(
        -alpha / (96 * ratio_bound) + Fraction(3, 8) * alpha * alpha + Fraction(2, 3) * odd_threshold
    )
    require(random_saving == Fraction(337, 8640000) / k_sq, f"random saving mismatch: {random_saving}")
    require(random_saving > Fraction(1, 26000) / k_sq and random_saving >= target_saving, "random cap")

    require((Fraction(1) + 72 * ratio_bound) * odd_threshold < Fraction(1, 100), "N[U] cap failed")
    good_fraction = Fraction(1) - deg_two_threshold - Fraction(1, 100)
    radius_two_cap = Fraction(5185) * k_sq
    require(Fraction(1) + (72 * ratio_bound) ** 2 <= radius_two_cap, "1 + Delta^2 <= 5185 K^2 failed")
    packing_saving = Fraction(1, 3) * good_fraction / radius_two_cap
    require(packing_saving == Fraction(89, 1555500) / k_sq, f"packing mismatch: {packing_saving}")
    require(packing_saving > Fraction(1, 18000) / k_sq and packing_saving >= target_saving, "pack cap")
    return {
        "target_saving": target_saving,
        "odd_saving": odd_saving,
        "deg_two_saving": deg_two_saving,
        "random_saving": random_saving,
        "packing_saving": packing_saving,
    }


def canonical_edge(u: int, v: int) -> tuple[int, int]:
    require_exact_int(u, "u")
    require_exact_int(v, "v")
    require(u != v, f"self-loop not allowed on vertex {u}")
    return (u, v) if u < v else (v, u)


def cycle_edges(cycle: Sequence[int]) -> list[tuple[int, int]]:
    length = len(cycle)
    require(length >= 3 and len(set(cycle)) == length, f"invalid simple cycle: {cycle}")
    return [canonical_edge(cycle[i], cycle[(i + 1) % length]) for i in range(length)]


def _path_edges(verts: Sequence[int]) -> list[tuple[int, int]]:
    require(len(verts) >= 2, "path requires at least 2 vertices")
    return [canonical_edge(verts[i], verts[i + 1]) for i in range(len(verts) - 1)]


def _cycle_minus_arc(cycle: Sequence[int], arc: Sequence[int]) -> list[tuple[int, int]]:
    all_e, rem_e = set(cycle_edges(cycle)), set(_path_edges(arc))
    require(rem_e.issubset(all_e) and len(rem_e) < len(all_e), "arc must be a proper subarc")
    return sorted(all_e - rem_e)


def is_simple_path(edges: Sequence[tuple[int, int]]) -> bool:
    """Return True iff edges form a non-empty simple path with no duplicate edges."""
    if not edges:
        return False
    seen: set[tuple[int, int]] = set()
    adj: dict[int, list[int]] = defaultdict(list)
    for raw_u, raw_v in edges:
        if type(raw_u) is not int or type(raw_v) is not int or raw_u == raw_v:
            return False
        edge = (raw_u, raw_v) if raw_u < raw_v else (raw_v, raw_u)
        if edge in seen:
            return False
        seen.add(edge)
        adj[raw_u].append(raw_v)
        adj[raw_v].append(raw_u)
    if sum(len(nbrs) == 1 for nbrs in adj.values()) != 2:
        return False
    if any(len(nbrs) not in (1, 2) for nbrs in adj.values()):
        return False
    start = next(iter(adj))
    visited, queue = {start}, deque([start])
    while queue:
        cur = queue.popleft()
        for nbr in adj[cur]:
            if nbr not in visited:
                visited.add(nbr)
                queue.append(nbr)
    return len(visited) == len(adj)


def verify_path_decomposition(
    expected_edges: Sequence[tuple[int, int]],
    paths: Sequence[Sequence[tuple[int, int]]],
    max_paths: int,
) -> None:
    """Verify exact edge partition of expected_edges into <= max_paths simple paths."""
    require_exact_int(max_paths, "max_paths")
    require(max_paths >= 0 and len(paths) <= max_paths, f"path count {len(paths)} > {max_paths}")
    expected = sorted(canonical_edge(u, v) for u, v in expected_edges)
    require(len(set(expected)) == len(expected), "expected_edges contains duplicate edges")
    used: list[tuple[int, int]] = []
    for path in paths:
        require(is_simple_path(path), f"not a valid simple path: {path}")
        used.extend(canonical_edge(u, v) for u, v in path)
    require(sorted(used) == expected, "paths do not exactly partition expected_edges")


def _decompose_pair_small_overlap(
    cycle_a: Sequence[int], cycle_b: Sequence[int]
) -> list[list[tuple[int, int]]]:
    overlap = [v for v in cycle_a if v in set(cycle_b)]
    require(1 <= len(overlap) <= 2, f"expected overlap 1 or 2, got {len(overlap)}")
    if len(overlap) == 1:
        pivot = overlap[0]
        rot_a = list(cycle_a[cycle_a.index(pivot) :]) + list(cycle_a[: cycle_a.index(pivot)])
        rot_b = list(cycle_b[cycle_b.index(pivot) :]) + list(cycle_b[: cycle_b.index(pivot)])
        return [
            _cycle_minus_arc(rot_a, [pivot, rot_a[1]]) + [canonical_edge(pivot, rot_b[1])],
            _cycle_minus_arc(rot_b, [pivot, rot_b[1]]) + [canonical_edge(pivot, rot_a[1])],
        ]
    end_x, end_y = overlap[0], overlap[1]

    def split_arcs(cycle: Sequence[int]) -> tuple[list[int], list[int]]:
        pos = cycle.index(end_x)
        rot = list(cycle[pos:]) + list(cycle[:pos])
        pos_y = rot.index(end_y)
        fwd, rev = rot[: pos_y + 1], [rot[0]] + list(reversed(rot[pos_y:]))
        if len(fwd) < len(rev):
            fwd, rev = rev, fwd
        require(len(fwd) >= 3, "longer arc must contain an internal vertex")
        return fwd, rev

    long_a, short_a = split_arcs(cycle_a)
    long_b, short_b = split_arcs(cycle_b)
    return [
        _path_edges(list(reversed(long_a[:2]))) + _path_edges(short_a) + _path_edges(list(reversed(long_b[1:]))),
        _path_edges(long_a[1:]) + _path_edges(list(reversed(short_b))) + _path_edges(long_b[:2]),
    ]


def decompose_four_cycle_star(cycles: Sequence[Sequence[int]]) -> list[list[tuple[int, int]]]:
    """Constructive shortest two-arc decomposition of 4 edge-disjoint cycles sharing a vertex."""
    require(len(cycles) == 4, f"expected 4 cycles, got {len(cycles)}")
    vsets = [set(c) for c in cycles]
    require(bool(set.intersection(*vsets)), "cycles do not share a common vertex")
    all_edges = [e for c in cycles for e in cycle_edges(c)]
    require(len(set(all_edges)) == len(all_edges), "cycles are not edge-disjoint")

    for i in range(4):
        for j in range(i + 1, 4):
            if len(vsets[i] & vsets[j]) <= 2:
                ra, rb = [k for k in range(4) if k not in (i, j)]
                pivot = next(iter(vsets[ra] & vsets[rb]))
                ca = list(cycles[ra][cycles[ra].index(pivot) :]) + list(cycles[ra][: cycles[ra].index(pivot)])
                cb = list(cycles[rb][cycles[rb].index(pivot) :]) + list(cycles[rb][: cycles[rb].index(pivot)])
                return _decompose_pair_small_overlap(cycles[i], cycles[j]) + [
                    _cycle_minus_arc(ca, [pivot, ca[1]]),
                    _cycle_minus_arc(cb, [pivot, cb[1]]),
                    [canonical_edge(pivot, ca[1]), canonical_edge(pivot, cb[1])],
                ]

    arcs_by_cycle = [
        [
            (c[s], c[(s + d * o) % len(c)], [c[(s + d * t) % len(c)] for t in range(o + 1)])
            for s in range(len(c))
            for d in (1, -1)
            for o in range(1, len(c))
        ]
        for c in cycles
    ]
    best: tuple[int, int, int, int, int, list[int], list[int]] | None = None
    for idx_a, idx_b, idx_c, idx_d in itertools.permutations(range(4)):
        left_by_mid: dict[int, list[tuple[int, list[int]]]] = defaultdict(list)
        for end_u, mid_z, arc_a in arcs_by_cycle[idx_a]:
            if end_u in vsets[idx_c] and mid_z in vsets[idx_b]:
                left_by_mid[mid_z].append((end_u, arc_a))
        for mid_z, end_v, arc_b in arcs_by_cycle[idx_b]:
            if mid_z not in left_by_mid or end_v not in vsets[idx_d]:
                continue
            set_b, len_b = set(arc_b), len(arc_b) - 1
            for end_u, arc_a in left_by_mid[mid_z]:
                tot = (len(arc_a) - 1) + len_b
                if (best is None or tot < best[0]) and end_u != end_v and len(set(arc_a) & set_b) == 1:
                    best = (tot, idx_a, idx_b, idx_c, idx_d, arc_a, arc_b)

    require(best is not None, "no valid two-arc tuple found")
    _, idx_a, idx_b, idx_c, idx_d, arc_a, arc_b = best
    end_u, end_v, spine = arc_a[0], arc_b[-1], set(arc_a) | set(arc_b)
    def _cycle_nbrs(cycle: Sequence[int], vertex: int) -> list[int]:
        pos = cycle.index(vertex)
        return [cycle[(pos - 1) % len(cycle)], cycle[(pos + 1) % len(cycle)]]

    ext_u = [w for w in _cycle_nbrs(cycles[idx_c], end_u) if w not in spine]
    ext_v = [w for w in _cycle_nbrs(cycles[idx_d], end_v) if w not in spine]
    require(len(ext_u) >= 1 and len(ext_v) >= 1 and len(ext_u) + len(ext_v) >= 3, "extension failed")
    u_ext, v_ext = next((a, b) for a in ext_u for b in ext_v if a != b)
    return [
        _cycle_minus_arc(cycles[idx_a], arc_a),
        _cycle_minus_arc(cycles[idx_b], arc_b),
        _cycle_minus_arc(cycles[idx_c], [u_ext, end_u]),
        _cycle_minus_arc(cycles[idx_d], [end_v, v_ext]),
        _path_edges([u_ext] + arc_a + arc_b[1:] + [v_ext]),
    ]


def walecki_k_nine_cycles() -> list[list[int]]:
    """Return Walecki's decomposition of K_9 into 4 edge-disjoint Hamiltonian cycles."""
    offsets = (0, 1, -1, 2, -2, 3, -3, 4)
    cycles = [[0] + [1 + ((rot + off) % 8) for off in offsets] for rot in range(4)]
    all_edges = [e for c in cycles for e in cycle_edges(c)]
    require(len(set(all_edges)) == 36 and len(all_edges) == 36, "invalid Walecki K_9")
    return cycles


def verify_four_cycle_star_suite(random_trials_per_order: int = 40) -> dict[str, int]:
    """Verify constructive 4-cycle star decomposition on K_9, adversarial stars, and random stars."""
    require_exact_int(random_trials_per_order, "random_trials_per_order")
    require(random_trials_per_order >= 0, "random_trials_per_order must be non-negative")
    specials = [
        walecki_k_nine_cycles(),
        [[0, 2, 1, 3], [0, 4, 1, 5], [0, 6, 1, 7], [0, 8, 1, 9]],
        [[0, 3, 1, 4, 2, 5], [0, 6, 1, 7, 2, 8], [0, 9, 1, 10, 2, 11], [0, 12, 1, 13, 2, 14]],
        [[0, 1, 3, 2, 4], [1, 2, 5, 0, 6], [2, 0, 7, 1, 8], [0, 9, 1, 10, 2, 11]],
        [[0, 1, 2], [0, 3, 1, 4, 2, 5], [0, 6, 1, 7, 2, 8], [0, 9, 1, 10, 2, 11]],
    ]
    all_pair_ge_three = 0
    for idx, star in enumerate(specials):
        paths = decompose_four_cycle_star(star)
        verify_path_decomposition([e for c in star for e in cycle_edges(c)], paths, max_paths=5)
        if idx == 0:
            require(len(paths) == 5, f"K_9 requires at least 5 paths, got {len(paths)}")
        if min(len(set(star[i]) & set(star[j])) for i in range(4) for j in range(i + 1, 4)) >= 3:
            all_pair_ge_three += 1

    rng = random.Random(202612)
    random_verified = 0
    for order in (9, 10, 11, 12):
        for _ in range(random_trials_per_order):
            used: set[tuple[int, int]] = set()
            star: list[list[int]] = []
            for _ in range(4):
                placed = False
                for _ in range(150):
                    verts = [0] + rng.sample(range(1, order), rng.randint(3, min(order, 9)) - 1)
                    edges = cycle_edges(verts)
                    if not (used & set(edges)):
                        used.update(edges)
                        star.append(verts)
                        placed = True
                        break
                if not placed:
                    star = []
                    break
            if star:
                verify_path_decomposition(list(used), decompose_four_cycle_star(star), max_paths=5)
                random_verified += 1
                if min(len(set(star[i]) & set(star[j])) for i in range(4) for j in range(i + 1, 4)) >= 3:
                    all_pair_ge_three += 1
    return {
        "special_verified": len(specials),
        "random_verified": random_verified,
        "all_pair_ge_three": all_pair_ge_three,
    }


def exact_path_numbers_all_graphs(order: int) -> list[int]:
    """Compute exact path number p(G) for every labeled simple graph on `order` vertices (<= 5)."""
    require_exact_int(order, "order")
    require(2 <= order <= 5, f"order must be in [2, 5], got {order}")
    edge_pairs = [(u, v) for u in range(order) for v in range(u + 1, order)]
    edge_index = {pair: idx for idx, pair in enumerate(edge_pairs)}
    path_masks = [
        sum(1 << edge_index[canonical_edge(seq[i], seq[i + 1])] for i in range(length - 1))
        for length in range(2, order + 1)
        for seq in itertools.permutations(range(order), length)
        if seq[0] < seq[-1]
    ]
    dist = [-1] * (1 << len(edge_pairs))
    dist[0], layer, step = 0, [0], 0
    while layer:
        step += 1
        next_layer: list[int] = []
        for graph_mask in layer:
            for p_mask in path_masks:
                if (graph_mask & p_mask) == 0 and dist[graph_mask | p_mask] == -1:
                    dist[graph_mask | p_mask] = step
                    next_layer.append(graph_mask | p_mask)
        layer = next_layer
    require(all(val >= 0 for val in dist), "unreached graph mask in BFS")
    return dist


def verify_exhaustive_subset_deletion(orders: tuple[int, ...] = (4, 5)) -> dict[str, int]:
    """Exhaustively verify Dean-Kouider and both forms of Master Subset-Deletion on small orders."""
    total_graphs = total_pairs = exact_pairs = 0
    nonempty_odd_mge_by_order: dict[int, int] = {}
    general_even_multi_hit_by_order: dict[int, int] = {}
    for order in orders:
        edge_pairs = [(u, v) for u in range(order) for v in range(u + 1, order)]
        path_nums = exact_path_numbers_all_graphs(order)
        total_graphs += len(path_nums)
        pairs_this_order = nonempty_odd_mge = general_even_multi_hit = 0
        for g_mask, p_val in enumerate(path_nums):
            adj = [0] * order
            for bit_idx, (u, v) in enumerate(edge_pairs):
                if (g_mask >> bit_idx) & 1:
                    adj[u] |= 1 << v
                    adj[v] |= 1 << u
            odd_m = sum(1 << v for v in range(order) if adj[v].bit_count() % 2 == 1)
            even_m = sum(1 << v for v in range(order) if adj[v] and adj[v].bit_count() % 2 == 0)
            require(p_val <= odd_m.bit_count() // 2 + (2 * even_m.bit_count()) // 3, "DK failed")
            for sub in range(1 << order):
                pairs_this_order += 1
                odd_out = odd_m & ~sub
                m_one = even_multi_hit = 0
                for y in range(order):
                    if ((even_m & ~sub) >> y) & 1:
                        deg_in = (adj[y] & sub).bit_count()
                        if deg_in == 1:
                            m_one |= 1 << y
                        elif deg_in >= 2:
                            even_multi_hit |= 1 << y
                m_ge = odd_out | even_multi_hit
                general_even_multi_hit += int(even_multi_hit != 0)
                gen_rhs = (
                    Fraction(2 * order, 3)
                    - Fraction(m_one.bit_count(), 24)
                    + Fraction(3 * sub.bit_count(), 4)
                    + Fraction(2 * m_ge.bit_count(), 3)
                )
                require(Fraction(p_val) <= gen_rhs, f"general form failed: n={order}, g={g_mask}")
                if not any(((sub >> x) & 1) and (adj[x] & (sub | m_ge)) for x in range(order)):
                    exact_pairs += 1
                    require(even_multi_hit == 0, "clean exact form cannot have even multi-hit")
                    nonempty_odd_mge += int(odd_out != 0)
                    exact_rhs = Fraction(2 * order, 3) + sum(
                        (
                            -Fraction(2, 3)
                            - Fraction((adj[x] & m_one).bit_count(), 6)
                            + Fraction(ceil_div((adj[x] & m_one).bit_count() // 2, 4))
                            for x in range(order)
                            if (sub >> x) & 1
                        ),
                        Fraction(0),
                    )
                    require(Fraction(p_val) <= exact_rhs, f"exact form failed: n={order}, g={g_mask}")
        if order in EXPECTED_EXHAUSTIVE_PAIRS:
            require(pairs_this_order == EXPECTED_EXHAUSTIVE_PAIRS[order], "pair count mismatch")
        if order in EXPECTED_EXACT_NONEMPTY_ODD_MGE_AT_ORDER:
            require(
                nonempty_odd_mge == EXPECTED_EXACT_NONEMPTY_ODD_MGE_AT_ORDER[order],
                "exact odd-outside-I count mismatch",
            )
        if order in EXPECTED_GENERAL_EVEN_MULTI_HIT_AT_ORDER:
            require(
                general_even_multi_hit == EXPECTED_GENERAL_EVEN_MULTI_HIT_AT_ORDER[order],
                "general even-multi-hit count mismatch",
            )
        total_pairs += pairs_this_order
        nonempty_odd_mge_by_order[order] = nonempty_odd_mge
        general_even_multi_hit_by_order[order] = general_even_multi_hit
    return {
        "graphs_checked": total_graphs,
        "pairs_checked": total_pairs,
        "exact_form_pairs": exact_pairs,
        "exact_nonempty_odd_mge_at_five": nonempty_odd_mge_by_order.get(5, 0),
        "general_even_multi_hit_at_five": general_even_multi_hit_by_order.get(5, 0),
    }


def verify_triangle_union_sharpness(
    component_counts: tuple[int, ...] = (1, 2, 3, 4),
    max_slope: Fraction | None = None,
) -> dict[str, object]:
    """Verify p(m * K_3) = 2m = (2/3)n (upper bound + exact K_3 lower bound), showing d = 2
    must be excluded from general regular bounds and n >= 4 is needed without an additive +1."""
    if max_slope is not None:
        require_exact_fraction(max_slope, "max_slope")
    # Exhaustively confirm p(K_3) = 2 on the 3-vertex complete graph (mask 0b111 = 7).
    # Since every simple path is connected, each component of m * K_3 requires at least p(K_3) = 2
    # paths, giving the exact lower bound p(m * K_3) >= 2m.
    k_three_path_num = exact_path_numbers_all_graphs(3)[7]
    require(k_three_path_num == 2, f"expected exact p(K_3) = 2, got {k_three_path_num}")
    for count in component_counts:
        require_exact_int(count, "count")
        require(count >= 1, f"component count must be >= 1, got {count}")
        edges: list[tuple[int, int]] = []
        paths: list[list[tuple[int, int]]] = []
        for idx in range(count):
            base = 3 * idx
            edges.extend([(base, base + 1), (base + 1, base + 2), (base, base + 2)])
            paths.extend([[(base, base + 1), (base + 1, base + 2)], [(base, base + 2)]])
        exact_min_paths = count * k_three_path_num
        verify_path_decomposition(edges, paths, max_paths=exact_min_paths)
        require(len(paths) == exact_min_paths, "upper bound did not match exact lower bound")
        ratio = Fraction(exact_min_paths, 3 * count)
        require(ratio == Fraction(2, 3), f"expected exact ratio 2/3, got {ratio}")
        if max_slope is not None:
            require(ratio <= max_slope, f"{count}*K_3 ratio {ratio} > {max_slope}")
    return {"triangle_unions_checked": len(component_counts), "exact_ratio": Fraction(2, 3)}


def main() -> int:
    residues = verify_residue_and_saving_inequalities()
    small_reg = verify_small_even_regular_bounds()
    large_reg = verify_large_even_regular_expectation()
    bounded = verify_bounded_ratio_bounds(Fraction(1))
    stars = verify_four_cycle_star_suite()
    exhaustive = verify_exhaustive_subset_deletion((4, 5))
    sharpness = verify_triangle_union_sharpness()
    print(f"Residue & saving bounds verified: {residues}")
    print(
        f"Small even regular bounds verified (4..34): d=6->{small_reg['slope_six']}, "
        f"d=8->{small_reg['slope_eight']}, worst d={small_reg['worst_degree']} "
        f"saving={small_reg['worst_saving']} > 1/3456"
    )
    print(
        f"Large even regular expectation verified (d>=36, alpha=1/36): "
        f"delta={large_reg['net_delta']}, slope={large_reg['resulting_slope']}"
    )
    print(
        f"Bounded-ratio bounds verified (K=1): odd={bounded['odd_saving']}, "
        f"deg2={bounded['deg_two_saving']}, random={bounded['random_saving']}, "
        f"packing={bounded['packing_saving']} >= {bounded['target_saving']}"
    )
    print(f"4-cycle star constructive suite verified: {stars}")
    print(f"Exhaustive Master Subset-Deletion verified (n=4,5): {exhaustive}")
    print(f"Sharpness controls verified: {sharpness['triangle_unions_checked']} m*K_3 -> {sharpness['exact_ratio']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
