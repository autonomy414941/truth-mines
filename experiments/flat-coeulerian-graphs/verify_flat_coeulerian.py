"""Deterministic verifier for flat co-Eulerian graphs over F_2.

Checks Majid's graph flatness criterion (Lemma 4.2 of arXiv:2611.39915v1)
against known even-order flat co-Eulerian graphs, negative odd-order
co-Eulerian controls, and the finite combinatorial obstructions that rule
out connected odd-order flat co-Eulerian graphs of order n < 29.
"""

from __future__ import annotations

import itertools
from typing import Dict, FrozenSet, List, Sequence, Set, Tuple

AdjacencyMatrix = List[List[int]]


def gf2_rank(matrix: Sequence[Sequence[int]]) -> int:
    """Return the rank over F_2 of a binary matrix."""
    if not matrix or not matrix[0]:
        return 0
    num_cols = len(matrix[0])
    rows: List[int] = []
    for row in matrix:
        bits = 0
        for col, val in enumerate(row):
            if val & 1:
                bits |= 1 << col
        rows.append(bits)
    rank = 0
    for col in range(num_cols):
        pivot = None
        for row_idx in range(rank, len(rows)):
            if (rows[row_idx] >> col) & 1:
                pivot = row_idx
                break
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for row_idx in range(len(rows)):
            if row_idx != rank and ((rows[row_idx] >> col) & 1):
                rows[row_idx] ^= rows[rank]
        rank += 1
    return rank


def is_co_eulerian(adj: AdjacencyMatrix) -> bool:
    """Return True if every pair of distinct vertices has even codegree."""
    n = len(adj)
    for u in range(n):
        if adj[u][u] != 0:
            return False
        for v in range(u + 1, n):
            if adj[u][v] != adj[v][u]:
                return False
            codeg = sum(adj[u][k] & adj[v][k] for k in range(n))
            if codeg % 2 != 0:
                return False
    return True


def is_eulerian(adj: AdjacencyMatrix) -> bool:
    """Return True if every vertex has even degree."""
    return all(sum(row) % 2 == 0 for row in adj)


def is_flat_coeulerian(adj: AdjacencyMatrix) -> bool:
    """Check Majid's Lemma 4.2 flatness criterion for co-Eulerian graphs."""
    if not is_co_eulerian(adj):
        return False
    n = len(adj)
    neighbors = [[v for v in range(n) if adj[u][v]] for u in range(n)]
    neighbor_sets = [set(vs) for vs in neighbors]
    for x in range(n):
        for y in neighbors[x]:
            for b in range(n):
                common = [v for v in neighbors[x] if adj[b][v]]
                if len(common) <= 1:
                    continue
                for c in neighbors[b]:
                    first_val = None
                    for v in common:
                        triple = len(
                            neighbor_sets[v]
                            & neighbor_sets[y]
                            & neighbor_sets[c]
                        )
                        val = (
                            (1 if v == y else 0)
                            + (0 if v == c else 1) * ((triple + adj[x][c]) % 2)
                        ) % 2
                        if first_val is None:
                            first_val = val
                        elif val != first_val:
                            return False
    return True


def bipartite_blocks(
    adj: AdjacencyMatrix, x: int, w: int
) -> Tuple[List[Tuple[List[int], List[int]]], int]:
    """Return nontrivial bipartite components between N(x) and N(w) and block count.

    Each returned pair (left, right) is a nontrivial connected component of
    the bipartite graph with sides N(x) and N(w) and edges given by adj.
    The second return value is the total number of blocks on the N(x) side
    (isolated rows plus nontrivial components).
    """
    n = len(adj)
    nx = [u for u in range(n) if adj[x][u]]
    nw = [u for u in range(n) if adj[w][u]]
    rx = len(nx)
    rw = len(nw)
    visited: Set[int] = set()
    components: List[Tuple[List[int], List[int]]] = []
    isolated_left = 0
    for start in range(rx + rw):
        if start in visited:
            continue
        stack = [start]
        visited.add(start)
        left_idx: List[int] = []
        right_idx: List[int] = []
        while stack:
            node = stack.pop()
            if node < rx:
                left_idx.append(node)
                u = nx[node]
                for j, v in enumerate(nw):
                    if adj[u][v] and (rx + j) not in visited:
                        visited.add(rx + j)
                        stack.append(rx + j)
            else:
                j = node - rx
                right_idx.append(j)
                v = nw[j]
                for i, u in enumerate(nx):
                    if adj[u][v] and i not in visited:
                        visited.add(i)
                        stack.append(i)
        if left_idx and right_idx:
            components.append(([nx[i] for i in left_idx], [nw[j] for j in right_idx]))
        elif left_idx:
            isolated_left += len(left_idx)
    return components, isolated_left + len(components)


def local_block_count(adj: AdjacencyMatrix, x: int) -> int:
    """Return m(x), the number of odd blocks in the double cover of G[N(x)]."""
    _, count = bipartite_blocks(adj, x, x)
    return count


def verify_odd_square_components(adj: AdjacencyMatrix) -> None:
    """Verify the odd-square bipartite component theorem on all nonadjacent pairs."""
    n = len(adj)
    for x in range(n):
        for w in range(n):
            if adj[x][w]:
                continue
            comps, _ = bipartite_blocks(adj, x, w)
            for left, right in comps:
                if len(left) != len(right):
                    raise ValueError(
                        f"Unequal component sizes at ({x}, {w}): {len(left)} vs {len(right)}"
                    )
                if len(left) < 3 or len(left) % 2 == 0:
                    raise ValueError(
                        f"Component size at ({x}, {w}) not odd >= 3: {len(left)}"
                    )
                for i, u in enumerate(left):
                    deg_u = sum(adj[u][v] for v in right)
                    if deg_u == 0 or deg_u % 2 != 0:
                        raise ValueError(f"Non-even degree in component at ({x}, {w})")
                    for u_other in left[i + 1 :]:
                        dot = sum(adj[u][v] & adj[u_other][v] for v in right)
                        if dot % 2 != 1:
                            raise ValueError(
                                f"Odd-square Gram check failed at ({x}, {w})"
                            )


def verify_block_parity_and_rank(adj: AdjacencyMatrix) -> None:
    """Verify Block Parity, Local-Block Rank Bound, and Two-Block Even-Order."""
    n = len(adj)
    deg = sum(adj[0])
    rank = gf2_rank(adj)
    eulerian = is_eulerian(adj)
    for x in range(n):
        comps, m_x = bipartite_blocks(adj, x, x)
        nx = {u for u in range(n) if adj[x][u]}
        blocks: List[Set[int]] = [set(left) for left, _ in comps]
        covered = set().union(*blocks) if blocks else set()
        for iso in nx - covered:
            blocks.append({iso})
        if len(blocks) != m_x:
            raise ValueError(f"Block partition size mismatch at x={x}")
        for w in range(n):
            if w == x or w in nx:
                continue
            for block in blocks:
                touch = sum(adj[w][v] for v in block)
                if touch > 0 and touch % 2 == 0:
                    raise ValueError(
                        f"Block parity violated for x={x}, w={w}: touch={touch}"
                    )
        if eulerian:
            if rank < deg + m_x - 2:
                raise ValueError(
                    f"Rank bound failed: rank={rank} < deg+m-2={deg + m_x - 2}"
                )
            if m_x == 2 and n % 2 != 0:
                raise ValueError("Two-block even-order theorem violated")


def complete_graph(order: int) -> AdjacencyMatrix:
    """Construct K_order."""
    return [[1 if i != j else 0 for j in range(order)] for i in range(order)]


def cartesian_product(adj_a: AdjacencyMatrix, adj_b: AdjacencyMatrix) -> AdjacencyMatrix:
    """Construct the Cartesian product G_a box G_b."""
    na, nb = len(adj_a), len(adj_b)
    n = na * nb
    out = [[0] * n for _ in range(n)]
    for ia in range(na):
        for ib in range(nb):
            u = ia * nb + ib
            for ja in range(na):
                if adj_a[ia][ja]:
                    out[u][ja * nb + ib] = 1
            for jb in range(nb):
                if adj_b[ib][jb]:
                    out[u][ia * nb + jb] = 1
    return out


def hypercube(dim: int) -> AdjacencyMatrix:
    """Construct the dim-dimensional hypercube Q_dim."""
    n = 1 << dim
    adj = [[0] * n for _ in range(n)]
    for u in range(n):
        for bit in range(dim):
            adj[u][u ^ (1 << bit)] = 1
    return adj


def folded_cube(degree: int) -> AdjacencyMatrix:
    """Construct the folded cube FQ_degree on 2^(degree - 1) vertices."""
    n = 1 << (degree - 1)
    gens = [1 << bit for bit in range(degree - 1)] + [n - 1]
    adj = [[0] * n for _ in range(n)]
    for u in range(n):
        for gen in gens:
            adj[u][u ^ gen] = 1
    return adj


def complete_bipartite_minus_matching(half: int) -> AdjacencyMatrix:
    """Construct K_{half, half} minus a perfect matching."""
    n = 2 * half
    adj = [[0] * n for _ in range(n)]
    for i in range(half):
        for j in range(half):
            if i != j:
                adj[i][half + j] = 1
                adj[half + j][i] = 1
    return adj


def majid_graph_h_twelve() -> AdjacencyMatrix:
    """Construct Majid's twelve-vertex flat co-Eulerian Cayley graph H_12."""
    verts = [(a, b) for a in range(6) for b in range(2)]
    idx = {v: i for i, v in enumerate(verts)}
    gens = [(0, 1), (3, 0), (1, 0), (5, 0), (1, 1), (5, 1)]
    adj = [[0] * 12 for _ in range(12)]
    for i, (a, b) in enumerate(verts):
        for da, db in gens:
            adj[i][idx[((a + da) % 6, (b + db) % 2)]] = 1
    return adj


def symplectic_nonorth_graph(half_dim: int) -> AdjacencyMatrix:
    """Construct the odd-order symplectic non-orthogonality graph on F_2^(2*half_dim) \\ {0}."""
    verts = list(range(1, 1 << (2 * half_dim)))
    n = len(verts)

    def symp(x: int, y: int) -> int:
        acc = 0
        for k in range(half_dim):
            x0 = (x >> (2 * k)) & 1
            x1 = (x >> (2 * k + 1)) & 1
            y0 = (y >> (2 * k)) & 1
            y1 = (y >> (2 * k + 1)) & 1
            acc ^= (x0 & y1) ^ (x1 & y0)
        return acc

    return [[symp(verts[i], verts[j]) for j in range(n)] for i in range(n)]


def quadric_nonorth_graph(half_dim: int, elliptic: bool) -> AdjacencyMatrix:
    """Construct the odd-order non-orthogonality graph on isotropic points of Q+-."""
    def qform(x: int) -> int:
        acc = 0
        start = 0
        if elliptic:
            x0 = x & 1
            x1 = (x >> 1) & 1
            acc = x0 ^ (x0 & x1) ^ x1
            start = 1
        for k in range(start, half_dim):
            acc ^= ((x >> (2 * k)) & 1) & ((x >> (2 * k + 1)) & 1)
        return acc

    def symp(x: int, y: int) -> int:
        acc = 0
        for k in range(half_dim):
            x0 = (x >> (2 * k)) & 1
            x1 = (x >> (2 * k + 1)) & 1
            y0 = (y >> (2 * k)) & 1
            y1 = (y >> (2 * k + 1)) & 1
            acc ^= (x0 & y1) ^ (x1 & y0)
        return acc

    verts = [x for x in range(1, 1 << (2 * half_dim)) if qform(x) == 0]
    n = len(verts)
    return [[symp(verts[i], verts[j]) for j in range(n)] for i in range(n)]


def verify_small_local_components() -> Dict[str, Dict[Tuple[int, ...], int]]:
    """Exhaustively classify odd-square local components on 3, 5, and 3+3 vertices."""
    results: Dict[str, Dict[Tuple[int, ...], int]] = {}
    for order in (3, 5):
        edges = [(i, j) for i in range(order) for j in range(i + 1, order)]
        profiles: Dict[Tuple[int, ...], int] = {}
        for mask in range(1 << len(edges)):
            adj = [[0] * order for _ in range(order)]
            for bit, (u, v) in enumerate(edges):
                if (mask >> bit) & 1:
                    adj[u][v] = adj[v][u] = 1
            if any(sum(row) == 0 or sum(row) % 2 != 0 for row in adj):
                continue
            ok = True
            for u in range(order):
                for v in range(u + 1, order):
                    dot = sum(adj[u][k] & adj[v][k] for k in range(order))
                    if dot % 2 != 1:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                deg_seq = tuple(sorted(sum(row) for row in adj))
                profiles[deg_seq] = profiles.get(deg_seq, 0) + 1
        results[f"nonbipartite_{order}"] = profiles

    if results["nonbipartite_3"] != {(2, 2, 2): 1}:
        raise ValueError(f"Unexpected order-3 local components: {results['nonbipartite_3']}")
    if results["nonbipartite_5"] != {(2, 2, 2, 2, 4): 15, (4, 4, 4, 4, 4): 1}:
        raise ValueError(f"Unexpected order-5 local components: {results['nonbipartite_5']}")

    # Bipartite 3x3 biadjacency matrices with even nonzero row/col sums and C C^T = J + I
    bip_count = 0
    for mask in range(1 << 9):
        mat = [[(mask >> (3 * i + j)) & 1 for j in range(3)] for i in range(3)]
        if any(sum(row) != 2 for row in mat):
            continue
        if any(sum(mat[i][j] for i in range(3)) != 2 for j in range(3)):
            continue
        ok = True
        for i in range(3):
            for i_other in range(i + 1, 3):
                if sum(mat[i][j] & mat[i_other][j] for j in range(3)) % 2 != 1:
                    ok = False
        if ok:
            bip_count += 1
    if bip_count != 6:
        raise ValueError(f"Expected 6 labeled C_6 biadjacency matrices, got {bip_count}")
    results["bipartite_three_by_three"] = {(2, 2, 2): bip_count}
    return results


def verify_f2_five_orthonormal_obstruction() -> Tuple[int, int, int]:
    """Exhaustively verify the F_2^5 orthonormal basis bound (31 < 35) for m(x) = 6."""
    odd_vecs = [v for v in range(1, 32) if bin(v).count("1") % 2 == 1]
    bases: List[Tuple[int, ...]] = []

    def search(chosen: List[int], start: int) -> None:
        if len(chosen) == 5:
            bases.append(tuple(chosen))
            return
        for idx in range(start, len(odd_vecs)):
            vec = odd_vecs[idx]
            if all(bin(vec & other).count("1") % 2 == 0 for other in chosen):
                search(chosen + [vec], idx + 1)

    search([], 0)
    weight_sums = sorted(sum(bin(v).count("1") for v in basis) for basis in bases)
    if weight_sums != [5, 13, 13, 13, 13, 13]:
        raise ValueError(f"Unexpected F_2^5 orthonormal basis weight sums: {weight_sums}")

    def cross_compatible(left: Sequence[int], right: Sequence[int]) -> bool:
        for u in left:
            for v in right:
                overlap = bin(u & v).count("1")
                if overlap > 0 and overlap % 2 == 0:
                    return False
        return True

    nonstd = [b for b in bases if sum(bin(v).count("1") for v in b) == 13]
    for b_left in nonstd:
        for b_right in nonstd:
            if cross_compatible(b_left, b_right):
                raise ValueError("Unexpected compatible pair of non-standard F_2^5 bases")

    even_nonzero = [v for v in range(1, 32) if bin(v).count("1") % 2 == 0]
    max_total = 0
    for b_a, b_b, b_c in itertools.product(bases, repeat=3):
        if not (
            cross_compatible(b_a, b_b)
            and cross_compatible(b_a, b_c)
            and cross_compatible(b_b, b_c)
        ):
            continue
        base_sum = sum(
            bin(v).count("1") for basis in (b_a, b_b, b_c) for v in basis
        )
        compat_even = [
            w
            for w in even_nonzero
            if cross_compatible([w], b_a)
            and cross_compatible([w], b_b)
            and cross_compatible([w], b_c)
        ]
        # Up to 3 distinct extra even-weight vertices (for n <= 27, |N_2(x)| <= 18)
        for count in range(4):
            for extra in itertools.combinations(compat_even, count):
                if all(
                    bin(u & v).count("1") in (0, 1, 3, 5)
                    for i, u in enumerate(extra)
                    for v in extra[i + 1 :]
                ):
                    total = base_sum + sum(bin(w).count("1") for w in extra)
                    if total > max_total:
                        max_total = total
    if max_total >= 35:
        raise ValueError(f"Expected max edge sum < 35, got {max_total}")
    return len(bases), len(nonstd), max_total


def verify_bowtie_triple_subset_bound() -> int:
    """Exhaustively verify that bowtie + 3 K_1 forces |W_3| <= 4 (and zero full-sig W_3)."""
    # Bowtie: center = 4, leaves = {0, 1, 2, 3}, triangles {4, 0, 1} and {4, 2, 3}.
    bowtie_nbrs = [{1, 4}, {0, 4}, {3, 4}, {2, 4}, {0, 1, 2, 3}]
    allowed_three: List[FrozenSet[int]] = []
    for mask in range(1 << 5):
        subset = frozenset(i for i in range(5) if (mask >> i) & 1)
        if all(len(subset & bowtie_nbrs[y]) in (0, 1, 3, 5) for y in range(5)):
            if len(subset) % 2 == 0 and len(subset) > 0:
                raise ValueError(f"Bowtie allowed nonzero even subset {subset}")
            if len(subset) == 3:
                if 4 in subset:
                    raise ValueError(f"Bowtie 3-subset unexpectedly contains center: {subset}")
                allowed_three.append(subset)
    if len(allowed_three) != 4:
        raise ValueError(f"Expected 4 allowed bowtie 3-subsets, got {len(allowed_three)}")

    sigs = [
        frozenset({0}),
        frozenset({1}),
        frozenset({2}),
        frozenset({0, 1, 2}),
    ]
    pairs = [(subset, sig) for subset in allowed_three for sig in sigs]
    adj: List[Set[int]] = [set() for _ in range(len(pairs))]
    for i, (t_i, s_i) in enumerate(pairs):
        for j in range(i + 1, len(pairs)):
            t_j, s_j = pairs[j]
            overlap = len(t_i & t_j) + len(s_i & s_j)
            if overlap == 0 or overlap % 2 == 1:
                adj[i].add(j)
                adj[j].add(i)

    max_valid_w3 = 0

    def search_cliques(chosen: List[int], candidates: List[int]) -> None:
        nonlocal max_valid_w3
        # Check if every leaf with degree < 5 in chosen admits at least one compatible W_1 pair
        items = [pairs[idx] for idx in chosen]
        leaf_counts = [sum(1 for t_sub, _ in items if leaf in t_sub) for leaf in range(4)]
        valid = True
        for leaf in range(4):
            if leaf_counts[leaf] > 5:
                valid = False
                break
            if leaf_counts[leaf] < 5:
                if not any(
                    all(
                        (len({leaf} & t_sub) + len(sig_w & s_sub)) in (0, 1, 3, 5)
                        for t_sub, s_sub in items
                    )
                    for sig_w in sigs
                ):
                    valid = False
                    break
        if valid and len(chosen) > max_valid_w3:
            max_valid_w3 = len(chosen)
        for pos, node in enumerate(candidates):
            search_cliques(
                chosen + [node],
                [other for other in candidates[pos + 1 :] if other in adj[node]],
            )

    search_cliques([], list(range(len(pairs))))
    if max_valid_w3 != 4:
        raise ValueError(f"Expected max valid |W_3| == 4, got {max_valid_w3}")
    return max_valid_w3


def has_two_vertex_disjoint_triangles(
    num_verts: int, edges: Sequence[FrozenSet[int]]
) -> bool:
    """Return True if the graph with given 2-element edge sets has two disjoint triangles."""
    edge_set = set(edges)
    triangles: List[FrozenSet[int]] = []
    for a, b, c in itertools.combinations(range(num_verts), 3):
        if (
            frozenset((a, b)) in edge_set
            and frozenset((b, c)) in edge_set
            and frozenset((a, c)) in edge_set
        ):
            triangles.append(frozenset((a, b, c)))
    for i, tri_a in enumerate(triangles):
        for tri_b in triangles[i + 1 :]:
            if tri_a.isdisjoint(tri_b):
                return True
    return False


def verify_disjoint_triangles_obstruction() -> None:
    """Verify the two-disjoint-triangles obstruction at n = 27."""
    # K_5 U 3 K_1 without z_{5,6} = {5, 6}:
    k5_edges = [frozenset((i, s)) for i in range(5) for s in (5, 6, 7)] + [
        frozenset((5, 7)),
        frozenset((6, 7)),
    ]
    if has_two_vertex_disjoint_triangles(8, k5_edges):
        raise ValueError("K_5 U 3 K_1 unexpectedly has two disjoint triangles")

    # Bowtie U 3 K_1 without z_{6,7} = {6, 7} (where W_3 occupies singleton 5):
    bowtie_edges = (
        [frozenset((4, 5))]
        + [frozenset((i, 6)) for i in range(5)]
        + [frozenset((i, 7)) for i in range(5)]
        + [frozenset((5, 6)), frozenset((5, 7))]
    )
    if has_two_vertex_disjoint_triangles(8, bowtie_edges):
        raise ValueError("Bowtie U 3 K_1 unexpectedly has two disjoint triangles")


def verify_all() -> Dict[str, object]:
    """Run all positive, negative, and obstruction checks."""
    positive_graphs = {
        "C_4": hypercube(2),
        "Q_3": hypercube(3),
        "Q_4": hypercube(4),
        "K_4_box_K_2": cartesian_product(complete_graph(4), complete_graph(2)),
        "K_6_box_K_2": cartesian_product(complete_graph(6), complete_graph(2)),
        "K_6_6_minus_M": complete_bipartite_minus_matching(6),
        "H_12": majid_graph_h_twelve(),
        "K_4_box_K_4": cartesian_product(complete_graph(4), complete_graph(4)),
        "K_6_box_K_4": cartesian_product(complete_graph(6), complete_graph(4)),
        "FQ_5": folded_cube(5),
        "FQ_6": folded_cube(6),
    }
    for name, adj in positive_graphs.items():
        if not is_flat_coeulerian(adj):
            raise ValueError(f"Expected {name} to be flat co-Eulerian")
        verify_odd_square_components(adj)
        verify_block_parity_and_rank(adj)

    negative_odd_controls = {
        "Sp_nonorth_4": symplectic_nonorth_graph(2),
        "Q_minus_6": quadric_nonorth_graph(3, elliptic=True),
        "Q_plus_6": quadric_nonorth_graph(3, elliptic=False),
    }
    for name, adj in negative_odd_controls.items():
        if len(adj) % 2 != 1:
            raise ValueError(f"Expected odd order for {name}")
        if not is_co_eulerian(adj):
            raise ValueError(f"Expected {name} to be co-Eulerian")
        if is_flat_coeulerian(adj):
            raise ValueError(f"Unexpected flat odd-order graph {name}")

    local_components = verify_small_local_components()
    num_bases, num_nonstd, max_f2_five_sum = verify_f2_five_orthonormal_obstruction()
    max_w3 = verify_bowtie_triple_subset_bound()
    verify_disjoint_triangles_obstruction()

    return {
        "positive_flat_count": len(positive_graphs),
        "negative_odd_controls": len(negative_odd_controls),
        "local_components": local_components,
        "f2_five_bases": num_bases,
        "f2_five_nonstd": num_nonstd,
        "f2_five_max_edge_sum": max_f2_five_sum,
        "bowtie_max_valid_w3": max_w3,
    }


if __name__ == "__main__":
    summary = verify_all()
    print(f"Verified {summary['positive_flat_count']} positive flat co-Eulerian graphs.")
    print(f"Verified {summary['negative_odd_controls']} odd-order non-flat co-Eulerian controls.")
    print(
        f"Verified F_2^5 orthonormal basis bound: "
        f"{summary['f2_five_bases']} bases ({summary['f2_five_nonstd']} non-standard), "
        f"max edge sum {summary['f2_five_max_edge_sum']} < 35."
    )
    print(f"Verified bowtie |W_3| <= {summary['bowtie_max_valid_w3']} and n = 27 disjoint-triangles obstruction.")
