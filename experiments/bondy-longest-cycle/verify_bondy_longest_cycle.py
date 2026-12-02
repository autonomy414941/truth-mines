#!/usr/bin/env python3
"""Exact integer verifier for Bondy's 1980 longest-cycle theorem (minimum-degree form) at k = 4.

Verifies the four finite computational pillars supporting our self-contained
Lean 4 formalization of the local and global minimum-degree theorems at k = 4
for all n:
  1. Low-circumference quadratic bound d^2 - 5d + 9 vs 4(d - 2) and the d = 6 cutoff.
  2. Integer boundary inequalities for n = 5..120 (initial degree, circumference, width-5 steps).
  3. Exhaustive check of Fan's bound, Ma-Ning-Zhao Theorem 4.1, and the biconnected
     detour lemma across all 11,617 labeled 2-connected simple graphs on 3..6 vertices.
  4. Explicit 49-vertex 4-triple system demonstrating that end-block contraction
     drops both d_{G_0}(b_0) < delta and the unexcluded average degree below delta
     for every end-block, while excluding b_0 (as in Theorem 4.1) restores the average.
"""

from __future__ import annotations

EXPECTED_TWO_CONNECTED_COUNTS: dict[int, int] = {3: 1, 4: 10, 5: 238, 6: 11368}


def ceil_div(numerator: int, denominator: int) -> int:
    """Return exact integer ceil(numerator / denominator) for denominator > 0."""
    if type(numerator) is not int or type(denominator) is not int:
        raise ValueError("ceil_div requires exact int arguments")
    if denominator <= 0:
        raise ValueError(f"denominator must be positive, got {denominator}")
    return -((-numerator) // denominator)


def verify_case24_bounds(
    delta_min: int = 6, delta_max: int = 40, target_slack: int = 0
) -> dict[str, int]:
    """Verify Case 2.4 cycle bounds for all integer delta in [delta_min, delta_max]."""
    if delta_min < 6 or delta_max < delta_min:
        raise ValueError(f"invalid delta range [{delta_min}, {delta_max}]")
    d6_verified = 0
    for d in range(delta_min, delta_max + 1):
        c_case24 = (d - 2) * (d - 4) + 4 + (d - 3)
        poly = d * d - 5 * d + 9
        if c_case24 != poly:
            raise ValueError(f"Case 2.4 identity failed at delta={d}: {c_case24} != {poly}")
        if d == 6:
            max_n = 5 * d - 12
            if c_case24 != 15 or max_n != 18 or c_case24 + 4 <= max_n + target_slack:
                raise ValueError(f"Case 2.4 delta=6 contradiction failed: c={c_case24}, max_n={max_n}")
            d6_verified = 1
        else:
            diff = c_case24 - 4 * (d - 2)
            factored = (d - 7) * (d - 2) + 3
            if diff != factored or diff < 3 + target_slack:
                raise ValueError(f"Case 2.4 bound failed at delta={d}: diff={diff}, slack={target_slack}")
    return {"checked": delta_max - delta_min + 1, "delta6_contradiction": d6_verified}


def verify_integer_bounds(
    n_min: int = 5, n_max: int = 120, step3_slack: int = 0
) -> dict[str, int]:
    """Verify Step 1, Step 2, and Step 3 integer bounds for Bondy k = 4."""
    if n_min < 5 or n_max < n_min:
        raise ValueError(f"invalid order range [{n_min}, {n_max}]")
    step1_killed = step2_killed = step3_killed = 0
    delta8_step3_orders: list[int] = []

    for n in range(n_min, n_max + 1):
        delta_min = ceil_div(n + 12, 5)
        if 5 * delta_min < n + 12 or 5 * (delta_min - 1) >= n + 12:
            raise ValueError(f"invalid ceiling at n={n}: delta_min={delta_min}")
        if n < 16:
            if 12 + 4 <= n:
                raise ValueError(f"Step 1 failed at n={n}")
            step1_killed += 1
            continue
        if delta_min < 6:
            raise ValueError(f"Step 1 failed to force delta >= 6 at n={n}: {delta_min}")

        h_max = n - 4 * (delta_min - 2)
        if h_max > delta_min - 4:
            raise ValueError(f"Step 2 failed h_max <= delta - 4 at n={n}: h_max={h_max}, delta={delta_min}")
        if delta_min in (6, 7) and h_max >= 4:
            raise ValueError(f"expected delta={delta_min} to avoid Step 3 at n={n}")
        if h_max < 4:
            step2_killed += 1
            continue

        if delta_min == 8:
            delta8_step3_orders.append(n)
        if delta_min - (h_max - 1) < 5:
            raise ValueError(f"local 5-connectivity bound failed at n={n}: delta={delta_min}, h_max={h_max}")
        c_step3 = 5 * (delta_min - 3)
        if c_step3 < n - 3 + step3_slack or c_step3 + 4 <= n + step3_slack:
            raise ValueError(f"Step 3 contradiction failed at n={n}: c_step3={c_step3}, slack={step3_slack}")
        step3_killed += 1

    if n_min <= 24 and n_max >= 28 and delta8_step3_orders != [28]:
        raise ValueError(f"expected unique delta=8 Step 3 case at n=28, got {delta8_step3_orders}")
    return {
        "orders_checked": n_max - n_min + 1,
        "step1_killed": step1_killed,
        "step2_killed": step2_killed,
        "step3_killed": step3_killed,
        "delta8_tight_n": delta8_step3_orders[0] if delta8_step3_orders else 0,
    }


def is_connected(adj: list[int], excluded: int = -1) -> bool:
    """Return True iff the simple graph (minus `excluded` if >= 0) is connected."""
    n = len(adj)
    target = ((1 << n) - 1) & ~(1 << excluded if excluded >= 0 else 0)
    if target == 0:
        return True
    seen = frontier = target & -target
    while frontier:
        nxt = 0
        rem = frontier
        while rem:
            lsb = rem & -rem
            nxt |= adj[lsb.bit_length() - 1]
            rem ^= lsb
        nxt &= target & ~seen
        seen |= nxt
        frontier = nxt
    return seen == target


def is_two_connected(adj: list[int]) -> bool:
    """Return True iff the simple graph on n >= 3 vertices is 2-connected."""
    n = len(adj)
    if n < 3 or any(mask.bit_count() < 2 for mask in adj):
        return False
    if not is_connected(adj):
        return False
    return all(is_connected(adj, excluded=cut) for cut in range(n))


def all_pairs_longest_path(adj: list[int]) -> list[list[int]]:
    """Compute exact longest simple (x, y)-path lengths (in edges) for all x, y."""
    n = len(adj)
    if n < 2:
        raise ValueError(f"graph must have at least 2 vertices, got {n}")
    best = [[0] * n for _ in range(n)]
    full_size = 1 << n
    for src in range(n - 1):
        dp = [0] * full_size
        src_bit = 1 << src
        dp[src_bit] = src_bit
        best_src = best[src]
        for mask in range(src_bit, full_size):
            ends = dp[mask]
            if not ends:
                continue
            length = mask.bit_count() - 1
            rem = ends
            while rem:
                lsb = rem & -rem
                u = lsb.bit_length() - 1
                if length > best_src[u]:
                    best_src[u] = length
                nxt_mask = adj[u] & ~mask
                while nxt_mask:
                    nlsb = nxt_mask & -nxt_mask
                    dp[mask | nlsb] |= nlsb
                    nxt_mask ^= nlsb
                rem ^= lsb
        for dst in range(src + 1, n):
            best[dst][src] = best_src[dst]
    return best


def check_two_connected_graph_bounds(
    adj: list[int],
    fan_slack: int = 0,
    thm24_slack: int = 0,
    require_two_connected: bool = True,
) -> None:
    """Verify Fan's bound, Ma-Ning-Zhao Theorem 4.1, and the biconnected detour lemma on one graph."""
    n = len(adj)
    if n < 3:
        raise ValueError(f"graph order must be >= 3, got {n}")
    if require_two_connected and not is_two_connected(adj):
        raise ValueError("graph is not 2-connected")
    longest = all_pairs_longest_path(adj)
    deg = [mask.bit_count() for mask in adj]
    total_deg = sum(deg)
    for x in range(n - 1):
        for y in range(x + 1, n):
            path_len = longest[x][y]
            fan_rhs = total_deg - deg[x] - deg[y]
            if (n - 2) * path_len < fan_rhs + fan_slack:
                raise ValueError(f"Fan bound failed for ({x}, {y}): {(n - 2) * path_len} < {fan_rhs + fan_slack}")
            if n >= 4:
                if path_len < 2:
                    raise ValueError(f"Miracle 1 failed for ({x}, {y}): L={path_len} < 2")
                for z in range(n):
                    if z == x or z == y:
                        continue
                    t24_rhs = fan_rhs - deg[z]
                    if (n - 3) * path_len < t24_rhs + thm24_slack:
                        raise ValueError(
                            f"Theorem 2.4 failed for ({x}, {y}; z={z}): {(n - 3) * path_len} < {t24_rhs + thm24_slack}"
                        )


def verify_all_small_two_connected_graphs(
    min_order: int = 3, max_order: int = 6
) -> dict[int, int]:
    """Exhaustively check every labeled 2-connected graph on min_order..max_order vertices."""
    if min_order < 3 or max_order < min_order or max_order > 6:
        raise ValueError(f"order range must satisfy 3 <= min <= max <= 6, got [{min_order}, {max_order}]")
    counts: dict[int, int] = {}
    for n in range(min_order, max_order + 1):
        pairs = [(u, v) for u in range(n - 1) for v in range(u + 1, n)]
        num_edges = len(pairs)
        adj = [0] * n
        found = 0

        def dfs(edge_idx: int) -> None:
            nonlocal found
            if edge_idx == num_edges:
                if is_two_connected(adj):
                    check_two_connected_graph_bounds(adj, require_two_connected=False)
                    found += 1
                return
            u, v = pairs[edge_idx]
            dfs(edge_idx + 1)
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            dfs(edge_idx + 1)
            adj[u] ^= 1 << v
            adj[v] ^= 1 << u

        dfs(0)
        if found != EXPECTED_TWO_CONNECTED_COUNTS[n]:
            raise ValueError(f"2-connected count mismatch at n={n}: {found} != {EXPECTED_TWO_CONNECTED_COUNTS[n]}")
        counts[n] = found
    return counts


def verify_case22_contraction_counterexample() -> dict[str, int]:
    """Verify the 4-triple system where Case 2.2 contraction drops d_{G_0}(b_0) < delta."""
    c_len = 40
    attachments = (0, 10, 20, 30)
    h_vertices = list(range(c_len, c_len + 9))
    b_cut = c_len
    blocks = (
        [b_cut, c_len + 1, c_len + 2, c_len + 3, c_len + 4],
        [b_cut, c_len + 5, c_len + 6, c_len + 7, c_len + 8],
    )
    adj: list[set[int]] = [set() for _ in range(c_len + 9)]

    def add_edge(u: int, v: int) -> None:
        adj[u].add(v)
        adj[v].add(u)

    for i in range(c_len):
        add_edge(i, (i + 1) % c_len)
    # Each block is K_4 with one edge (u1, u2) subdivided by the shared cut-vertex b_cut.
    for b, u1, u2, u3, u4 in blocks:
        for u, v in ((b, u1), (b, u2), (u1, u3), (u1, u4), (u2, u3), (u2, u4), (u3, u4)):
            add_edge(u, v)
    for v in h_vertices:
        for a in attachments:
            add_edge(v, a)

    delta_h = min(len(adj[v]) for v in h_vertices)
    if delta_h != 7:
        raise ValueError(f"expected delta_G(H)=7, got {delta_h}")
    if any(sum(1 for u in adj[v] if u < c_len) < 4 for v in h_vertices):
        raise ValueError("every vertex of H must have 4 direct neighbors on C")

    h_adj = [0] * 9
    for idx, v in enumerate(h_vertices):
        for u in adj[v]:
            if u >= c_len:
                h_adj[idx] |= 1 << (u - c_len)
    if not is_connected(h_adj) or is_connected(h_adj, excluded=0):
        raise ValueError("H must be connected with b_cut as a cut-vertex")
    if any(not is_connected(h_adj, excluded=idx) for idx in range(1, 9)):
        raise ValueError("b_cut must be the unique cut-vertex of H")

    h_longest = all_pairs_longest_path(h_adj)
    max_ext_path_len = max(h_longest[i][j] for i in range(9) for j in range(9) if i != j) + 2
    for i in range(len(attachments)):
        for j in range(i + 1, len(attachments)):
            arc = abs(attachments[i] - attachments[j])
            if max_ext_path_len > min(arc, c_len - arc):
                raise ValueError(f"C is not locally longest: ext path {max_ext_path_len} > arc")

    contracted_deg = full_sum = excl_sum = 0
    for blk in blocks:
        blk_set = set(blk)
        blk_index = {v: i for i, v in enumerate(blk)}
        blk_adj = [0] * len(blk)
        for v in blk:
            for u in adj[v]:
                if u in blk_set:
                    blk_adj[blk_index[v]] |= 1 << blk_index[u]
        if len(blk) < 4 or not is_two_connected(blk_adj):
            raise ValueError("end-block must be 2-connected of order >= 4")

        contracted_set = (set(h_vertices) - blk_set) | {b_cut}
        b0_in_b = {u for u in adj[b_cut] if u in blk_set}
        b0_in_c = {u for w in contracted_set for u in adj[w] if u < c_len}
        contracted_deg = len(b0_in_b) + len(b0_in_c)
        excl_sum = sum(len(adj[v]) for v in blk if v != b_cut)
        full_sum = contracted_deg + excl_sum
        if contracted_deg >= delta_h or full_sum >= len(blk) * delta_h:
            raise ValueError(f"expected contraction drop below delta_h={delta_h}")
        if excl_sum < (len(blk) - 1) * delta_h:
            raise ValueError("Theorem 2.4 excluded degree sum failed")

    return {
        "cycle_len": c_len,
        "h_order": len(h_vertices),
        "delta_h": delta_h,
        "max_ext_path_len": max_ext_path_len,
        "contracted_b0_deg": contracted_deg,
        "full_deg_sum": full_sum,
        "excluded_deg_sum": excl_sum,
    }


def main() -> int:
    case24 = verify_case24_bounds()
    bounds = verify_integer_bounds()
    small = verify_all_small_two_connected_graphs()
    cex = verify_case22_contraction_counterexample()
    print(f"Case 2.4 bounds verified: delta=6..40 ({case24['checked']} values, delta=6 contradiction ok)")
    print(
        f"Integer bounds verified: n=5..120 ({bounds['orders_checked']} orders; "
        f"Step1={bounds['step1_killed']}, Step2={bounds['step2_killed']}, "
        f"Step3={bounds['step3_killed']}, unique delta=8 tight n={bounds['delta8_tight_n']})"
    )
    print(f"Small 2-connected graphs verified: {small} (total={sum(small.values())})")
    print(
        f"Case 2.2 contraction counterexample verified: |C|={cex['cycle_len']}, "
        f"|V(H)|={cex['h_order']}, delta={cex['delta_h']}, "
        f"d_G0(b0)={cex['contracted_b0_deg']} < {cex['delta_h']}, "
        f"full_sum={cex['full_deg_sum']} < 35, excl_sum={cex['excluded_deg_sum']} >= 28"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
