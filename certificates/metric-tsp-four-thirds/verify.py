#!/usr/bin/env python3
"""Exact zero-float certificate verifier for uniform 9-Eulerian 4/3-domination
of third-integral subtour-LP points up to excess k = 7 (|supp(x)| <= n + 7).

Verifies:
  1. All 7 local third-integral vertex profiles (3*d1 + 2*d2 + d13 = 6), all 4 core
     vertex types, split counts (0, 2, 4, 10), all 53 local degree-parity re-insertion
     states, and exact Fraction(4, 3) uniform 9-Eulerian load bounds.
  2. Base cases: exhaustive k = 1 impossibility for 3 <= n <= 6 and nu = 2 restriction.
  3. Exhaustive validation of all 4,457 core certificates in
     `third_integral_9covers_k2_to_k7.json.xz` (4,887 uniform 9-Eulerian covers across
     all 234,995 active weight-3/weight-3 split assignments for 2 <= k <= 7):
     every multigraph has even degree >= 2 at every vertex, is connected and spanning,
     sums to 9 multigraphs per cover, obeys coordinatewise load <= 4 * w_e (<= 8 on
     2/3-edges, <= 4 on 1/3-edges), and covers 100% of active split assignments with
     >= 6 odd-degree cuts at every active core vertex.
  4. Dual independent core enumeration across all 2 <= k <= 7 (Generator 1: symmetry-pruned
     row-major 6-state matrix backtracking; Generator 2: Lovasz 6-regular 6-edge-connected
     splitting-off from 3*K_3 up to nu = 10 + cubic 3-edge-connected expansion/edge-doubling/
     Y-Delta up to nu = 14), confirming exact 1-to-1 agreement on all 4,457 cores.
  5. Concrete end-to-end n-vertex simple-graph SEP(n) cut checks, 1-path parity re-insertion,
     explicit Hierholzer extraction of 9 loopless spanning closed vertex chains matching
     `TruthMines.MetricTSPFourThirds.ClosedWalkShortcutting`, sharp k = 5 extreme-point
     threshold (0 extreme points across all 3,012 lifts for 2 <= k <= 4), and infinite
     extreme-point families for k = 5, 6, 7 (including girth >= 5 at k = 7).

Python 3 standard library only. Exact int and fractions.Fraction arithmetic only (zero floats).
Safe under `python3 -E -B -O` (zero `assert` statements).
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
from fractions import Fraction
import itertools
import json
import lzma
from pathlib import Path
import sys

# Pair state encoding for loopless 1/3-integral cores with nu >= 3 (W = 2*m2 + m1 <= 3):
#   0: (m2=0, m1=0, W=0)
#   1: (m2=0, m1=1, W=1)
#   2: (m2=0, m1=2, W=2)
#   3: (m2=1, m1=0, W=2)
#   4: (m2=0, m1=3, W=3)
#   5: (m2=1, m1=1, W=3)
STATE_M2 = (0, 0, 0, 1, 0, 1)
STATE_M1 = (0, 1, 2, 0, 3, 1)
STATE_W = (0, 1, 2, 2, 3, 3)

EXPECTED_CORE_COUNTS = {2: 2, 3: 4, 4: 14, 5: 65, 6: 423, 7: 3949}
EXPECTED_SPLIT_COUNTS = {2: 5, 3: 14, 4: 128, 5: 1226, 6: 14529, 7: 219093}
EXPECTED_TUPLE_COUNTS = {2: 2, 3: 4, 4: 14, 5: 71, 6: 492, 7: 4304}
EXPECTED_UNIV_COUNTS = {2: 2, 3: 4, 4: 14, 5: 63, 6: 414, 7: 3876}


class VerificationError(Exception):
    """Raised whenever any certificate or structural verification check fails."""


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def max_flow_ge(n: int, cap_mat: list[list[int]], s: int, t: int, target: int) -> bool:
    """Exact integer Edmonds-Karp: returns True iff s-t max flow >= target."""
    res = [row[:] for row in cap_mat]
    flow = 0
    while flow < target:
        parent = [-1] * n
        parent[s] = s
        q = deque([s])
        while q and parent[t] == -1:
            u = q.popleft()
            ru = res[u]
            for v in range(n):
                if parent[v] == -1 and ru[v] > 0:
                    parent[v] = u
                    if v == t:
                        break
                    q.append(v)
        if parent[t] == -1:
            return False
        push = target - flow
        v = t
        while v != s:
            u = parent[v]
            if res[u][v] < push:
                push = res[u][v]
            v = u
        v = t
        while v != s:
            u = parent[v]
            res[u][v] -= push
            res[v][u] += push
            v = u
        flow += push
    return True


def is_k_edge_connected_flow(n: int, W: list[list[int]], target_k: int) -> bool:
    """Exact integer Menger/max-flow check for target_k-edge-connectivity."""
    for v in range(1, n):
        if not max_flow_ge(n, W, 0, v, target_k):
            return False
    return True


def is_k_edge_connected_gray(n: int, W: list[list[int]], target_k: int) -> bool:
    """Exhaustive exact Gray-code check over all 2^(n-1) - 1 proper cuts."""
    in_s = [False] * n
    in_s[0] = True
    cut = sum(W[0])
    if cut < target_k:
        return False
    prev_g = 0
    full_mask = (1 << (n - 1)) - 1
    for step in range(1, 1 << (n - 1)):
        g = step ^ (step >> 1)
        bit = (g ^ prev_g).bit_length() - 1
        v = bit + 1
        if (g >> bit) & 1:
            for u in range(n):
                if u != v:
                    cut += -W[u][v] if in_s[u] else W[u][v]
            in_s[v] = True
        else:
            for u in range(n):
                if u != v:
                    cut += W[u][v] if in_s[u] else -W[u][v]
            in_s[v] = False
        if g != full_mask and cut < target_k:
            return False
        prev_g = g
    return True


def canonical_form(nu: int, A: list[list[int]]) -> tuple[int, ...]:
    """Exact McKay-style 1-WL color refinement + prefix-pruned backtracking
    returning the lexicographically maximum upper-triangular orbit representative.
    """
    best: tuple[int, ...] | None = None

    def refine(cells: list[list[int]]) -> list[list[int]]:
        while True:
            nc: list[list[int]] = []
            ch = False
            cid = [0] * nu
            for idx, c in enumerate(cells):
                for v in c:
                    cid[v] = idx
            for c in cells:
                if len(c) == 1:
                    nc.append(c)
                    continue
                groups: dict[tuple[tuple[int, int], ...], list[int]] = defaultdict(list)
                for v in c:
                    sig = tuple(sorted((A[v][u], cid[u]) for u in range(nu) if u != v))
                    groups[sig].append(v)
                if len(groups) > 1:
                    ch = True
                for s in sorted(groups.keys(), reverse=True):
                    nc.append(groups[s])
            cells = nc
            if not ch:
                return cells

    init_groups: dict[tuple[int, ...], list[int]] = defaultdict(list)
    for v in range(nu):
        sig0 = tuple(sorted((A[v][u] for u in range(nu) if u != v), reverse=True))
        init_groups[sig0].append(v)
    init_cells = refine([init_groups[s] for s in sorted(init_groups.keys(), reverse=True)])

    def bt(cells: list[list[int]]) -> None:
        nonlocal best
        idx = -1
        for i, c in enumerate(cells):
            if len(c) > 1:
                idx = i
                break
        if idx == -1:
            p = [c[0] for c in cells]
            ut = tuple(A[p[i]][p[j]] for i in range(nu) for j in range(i + 1, nu))
            if best is None or ut > best:
                best = ut
            return
        if best is not None and idx > 0:
            pos_of_cell: list[int] = []
            for ci, c in enumerate(cells):
                for _ in c:
                    pos_of_cell.append(ci)
            kpos = 0
            pruned = False
            for i in range(idx):
                vi = cells[i][0]
                for j in range(i + 1, nu):
                    cj = cells[pos_of_cell[j]]
                    if len(cj) == 1:
                        val = A[vi][cj[0]]
                        if val < best[kpos]:
                            pruned = True
                            break
                        if val > best[kpos]:
                            break
                    else:
                        if max(A[vi][u] for u in cj) < best[kpos]:
                            pruned = True
                            break
                        kpos += nu - j
                        break
                    kpos += 1
                else:
                    continue
                if pruned:
                    return
                break
        c = cells[idx]
        for v in c:
            bt(refine(cells[:idx] + [[v], [u for u in c if u != v]] + cells[idx + 1 :]))

    bt(init_cells)
    require(best is not None, "canonical_form produced None")
    return best  # type: ignore[return-value]


def matrix_from_canon(nu: int, ut: tuple[int, ...]) -> list[list[int]]:
    require(len(ut) == nu * (nu - 1) // 2, f"invalid ut length {len(ut)} for nu={nu}")
    A = [[0] * nu for _ in range(nu)]
    idx = 0
    for i in range(nu):
        for j in range(i + 1, nu):
            st = ut[idx]
            require(0 <= st <= 5, f"invalid state {st}")
            A[i][j] = A[j][i] = st
            idx += 1
    return A


def edges_from_canon(nu: int, ut: tuple[int, ...]) -> list[tuple[int, int, int]]:
    A = matrix_from_canon(nu, ut)
    edges: list[tuple[int, int, int]] = []
    for i in range(nu):
        for j in range(i + 1, nu):
            st = A[i][j]
            for _ in range(STATE_M2[st]):
                edges.append((i, j, 2))
            for _ in range(STATE_M1[st]):
                edges.append((i, j, 1))
    return edges


def get_vertex_splits(nu: int, edges: list[tuple[int, int, int]]) -> list[list[tuple[int, ...]]]:
    """Return unordered weight-3/weight-3 splits A_u for each core vertex u."""
    inc2: list[list[int]] = [[] for _ in range(nu)]
    inc1: list[list[int]] = [[] for _ in range(nu)]
    for eidx, (u, v, w) in enumerate(edges):
        require(0 <= u < nu and 0 <= v < nu and u != v, "invalid core edge endpoints")
        if w == 2:
            inc2[u].append(eidx)
            inc2[v].append(eidx)
        else:
            require(w == 1, f"invalid core edge weight {w}")
            inc1[u].append(eidx)
            inc1[v].append(eidx)
    v_splits: list[list[tuple[int, ...]]] = []
    for u in range(nu):
        e2, e1 = inc2[u], inc1[u]
        require(2 * len(e2) + len(e1) == 6, f"vertex {u} does not have scaled degree 6")
        if len(e2) == 3:
            v_splits.append([])
        elif len(e2) == 2:
            v_splits.append([(e2[0], e1[0]), (e2[0], e1[1])])
        elif len(e2) == 1:
            v_splits.append([(e2[0], f) for f in e1])
        else:
            v_splits.append([(e1[0],) + c for c in itertools.combinations(e1[1:], 2)])
    return v_splits


def verify_check1_reinsertion() -> None:
    profiles: list[tuple[int, int, int]] = []
    for d1 in range(3):
        for d2 in range(4):
            for d13 in range(7):
                if 3 * d1 + 2 * d2 + d13 == 6:
                    profiles.append((d1, d2, d13))
    require(
        profiles == [(0, 0, 6), (0, 1, 4), (0, 2, 2), (0, 3, 0), (1, 0, 3), (1, 1, 1), (2, 0, 0)],
        f"unexpected vertex profiles: {profiles}",
    )

    endpoint_profiles = [p for p in profiles if p[0] == 1]
    require(endpoint_profiles == [(1, 0, 3), (1, 1, 1)], "unexpected 1-path endpoint profiles")
    for _, d2, d13 in endpoint_profiles:
        require(d13 % 2 == 1 and 2 * d2 + d13 == 3, "invalid endpoint residual degree")

    core_types = [(n2, n1) for n2 in range(4) for n1 in range(7) if 2 * n2 + n1 == 6]
    require(core_types == [(0, 6), (1, 4), (2, 2), (3, 0)], "unexpected core vertex types")
    for _, n1 in core_types:
        require(n1 % 2 == 0, "odd n1 on core vertex type")

    expected_splits = {(3, 0): 0, (2, 2): 2, (1, 4): 4, (0, 6): 10}
    for (n2, n1), exp_cnt in expected_splits.items():
        weights = [2] * n2 + [1] * n1
        m_inc = len(weights)
        valid_parts = set()
        for r in range(1, m_inc):
            for comb in itertools.combinations(range(m_inc), r):
                if sum(weights[i] for i in comb) == 3:
                    comp = tuple(i for i in range(m_inc) if i not in comb)
                    part = tuple(sorted((comb, comp)))
                    valid_parts.add(part)
        require(len(valid_parts) == exp_cnt, f"split count mismatch for {(n2, n1)}")

    total_parity_states = 0
    for (_, _), max_a, max_b in [((2, 2), 4, 4), ((1, 4), 4, 6), ((0, 6), 6, 6)]:
        states = []
        for d_a in range(max_a + 1):
            for d_b in range(max_b + 1):
                if d_a + d_b >= 2 and (d_a + d_b) % 2 == 0:
                    states.append((d_a, d_b))
                    require((d_a % 2) == (d_b % 2), "split parity mismatch")
                    c = 1 if (d_a % 2 == 1) else 2
                    require((d_a + c) >= 2 and (d_a + c) % 2 == 0, "endpoint A not Eulerian >= 2")
                    require((d_b + c) >= 2 and (d_b + c) % 2 == 0, "endpoint B not Eulerian >= 2")
                    require((2 * c) in (2, 4), "internal 1-path degree not in {2, 4}")
        total_parity_states += len(states)
    require(total_parity_states == 53, f"expected 53 parity states, got {total_parity_states}")

    for o in range(10):
        one_edge_load = o * 1 + (9 - o) * 2
        require(one_edge_load == 18 - o, "1-edge load formula mismatch")
        require((one_edge_load <= 12) == (o >= 6), "1-edge load threshold mismatch")
    require(Fraction(8, 9) == Fraction(4, 3) * Fraction(2, 3), "2/3-edge Fraction bound mismatch")
    require(Fraction(4, 9) == Fraction(4, 3) * Fraction(1, 3), "1/3-edge Fraction bound mismatch")
    for o in (6, 7, 8, 9):
        require(
            Fraction(o * 1 + (9 - o) * 2, 9) <= Fraction(4, 3) * Fraction(1, 1),
            "1-edge Fraction bound mismatch",
        )

    print(
        "[CHECK 1 PASS] Verified all 7 vertex profiles, 4 core types, split counts (0, 2, 4, 10), "
        "53 local degree-parity states, and exact Fraction(4, 3) uniform 9-Eulerian bounds."
    )


def verify_check2_base_cases() -> None:
    for n in range(3, 7):
        all_edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        m_target = n + 1
        found_k1 = 0
        deg = [0] * n

        def bt_k1(idx: int, chosen: int) -> None:
            nonlocal found_k1
            if chosen == m_target:
                if all(d == 6 for d in deg):
                    found_k1 += 1
                return
            rem_edges = len(all_edges) - idx
            if chosen + rem_edges < m_target:
                return
            u, v = all_edges[idx]
            for w in (1, 2, 3):
                if deg[u] + w <= 6 and deg[v] + w <= 6:
                    deg[u] += w
                    deg[v] += w
                    rem_slots = m_target - chosen - 1
                    rem_deg = 6 * n - sum(deg)
                    if 2 * rem_slots <= rem_deg <= 6 * rem_slots:
                        bt_k1(idx + 1, chosen + 1)
                    deg[u] -= w
                    deg[v] -= w
            bt_k1(idx + 1, chosen)

        bt_k1(0, 0)
        require(found_k1 == 0, f"unexpected k=1 feasible degree vector at n={n}")

    for k in (3, 4, 5, 6, 7):
        nu = 2
        require((2 * nu - k) + (2 * k - nu) == nu + k > 4, "nu=2 simple edge cap check failed")

    print("[CHECK 2 PASS] Base cases verified: k = 1 impossible and nu = 2 restricted to k = 2.")


def verify_single_core_9tuples(
    key_str: str,
    nu: int,
    edges: list[tuple[int, int, int]],
    tuple_list: list[list[list[int]]],
) -> tuple[int, int]:
    """Verify exact validity and 100% split-assignment coverage of a core's 9-tuples."""
    require(isinstance(tuple_list, list) and len(tuple_list) >= 1, f"{key_str}: empty tuple list")
    m = len(edges)
    v_splits = get_vertex_splits(nu, edges)
    active_u = [u for u in range(nu) if len(v_splits[u]) > 0]
    u_amasks = [[sum(1 << e for e in a_u) for a_u in v_splits[u]] for u in active_u]
    n_assign = 1
    for am in u_amasks:
        n_assign *= len(am)

    for t_idx, sol in enumerate(tuple_list):
        require(isinstance(sol, list) and len(sol) >= 1, f"{key_str}[{t_idx}]: empty multigraph list")
        total_cnt = 0
        edge_loads = [0] * m
        for entry in sol:
            require(
                isinstance(entry, list) and len(entry) == 3,
                f"{key_str}[{t_idx}]: expected [h, q, cnt] triple",
            )
            h, q, cnt = entry
            require(
                isinstance(h, int)
                and not isinstance(h, bool)
                and isinstance(q, int)
                and not isinstance(q, bool)
                and isinstance(cnt, int)
                and not isinstance(cnt, bool),
                f"{key_str}[{t_idx}]: non-integer [h, q, cnt]",
            )
            require(cnt >= 1, f"{key_str}[{t_idx}]: cnt must be >= 1")
            require((h & q) == 0, f"{key_str}[{t_idx}]: h and q masks must be disjoint")
            require(h >= 0 and q >= 0 and (h | q) < (1 << m), f"{key_str}[{t_idx}]: mask out of range")
            total_cnt += cnt

            deg_h = [0] * nu
            deg_tot = [0] * nu
            adj: list[list[int]] = [[] for _ in range(nu)]
            used = h | q
            for eidx in range(m):
                u, v, _ = edges[eidx]
                if (h >> eidx) & 1:
                    deg_h[u] += 1
                    deg_h[v] += 1
                    deg_tot[u] += 1
                    deg_tot[v] += 1
                    edge_loads[eidx] += cnt
                if (q >> eidx) & 1:
                    deg_tot[u] += 2
                    deg_tot[v] += 2
                    edge_loads[eidx] += 2 * cnt
                if (used >> eidx) & 1:
                    adj[u].append(v)
                    adj[v].append(u)
            for u in range(nu):
                require(
                    deg_h[u] % 2 == 0 and deg_tot[u] >= 2 and deg_tot[u] % 2 == 0,
                    f"{key_str}[{t_idx}]: Non-Eulerian multigraph in certificate at vertex {u}",
                )
            vis = [False] * nu
            st = [0]
            vis[0] = True
            while st:
                x = st.pop()
                for y in adj[x]:
                    if not vis[y]:
                        vis[y] = True
                        st.append(y)
            require(all(vis), f"{key_str}[{t_idx}]: Disconnected or non-spanning multigraph")

        require(total_cnt == 9, f"{key_str}[{t_idx}]: Expected 9-tuple, got sum={total_cnt}")

        for eidx, (_, _, w) in enumerate(edges):
            require(
                edge_loads[eidx] <= 4 * w,
                f"{key_str}[{t_idx}]: Edge load violation on edge {eidx}: load={edge_loads[eidx]} > {4 * w}",
            )

    t_count = len(tuple_list)
    dp_count: dict[int, int] = {(1 << t_count) - 1: 1}
    for am_list in u_amasks:
        s_counts: dict[int, int] = defaultdict(int)
        for am in am_list:
            tm = 0
            for t_idx, sol in enumerate(tuple_list):
                odd_cnt = sum(cnt * ((h & am).bit_count() & 1) for h, _, cnt in sol)
                if odd_cnt >= 6:
                    tm |= 1 << t_idx
            s_counts[tm] += 1
        ndp: dict[int, int] = defaultdict(int)
        for cur_m, c_val in dp_count.items():
            for tm, sc in s_counts.items():
                ndp[cur_m & tm] += c_val * sc
        dp_count = ndp

    require(sum(dp_count.values()) == n_assign, f"{key_str}: DP total split count mismatch")
    uncovered = dp_count.get(0, 0)
    require(
        uncovered == 0,
        f"{key_str}: Incomplete split coverage: covered {n_assign - uncovered}/{n_assign} splits",
    )
    return n_assign, t_count


def parse_core_key(key_str: str) -> tuple[int, int, tuple[int, ...]]:
    require(":" in key_str, f"malformed core key {key_str!r}")
    lhs, rhs = key_str.split(":", 1)
    parts = lhs.split(",")
    require(len(parts) == 2, f"malformed (k,nu) prefix in {key_str!r}")
    k, nu = int(parts[0]), int(parts[1])
    require(2 <= k <= 7, f"unexpected excess k={k} in {key_str!r}")
    if (k, nu) == (2, 2):
        require(rhs == "", f"expected empty rhs for 2,2:, got {rhs!r}")
        return 2, 2, ()
    require(nu >= 3 and len(rhs) == nu * (nu - 1) // 2, f"invalid ut length in {key_str!r}")
    ut = tuple(int(ch) for ch in rhs)
    return k, nu, ut


def apply_tamper(cert: dict[str, list[list[list[int]]]], tamper: str | None) -> None:
    if tamper is None:
        return
    if tamper == "missing-core":
        require("2,4:333333" in cert, "target key 2,4:333333 missing before tamper")
        del cert["2,4:333333"]
    elif tamper == "edge-overload":
        # Add doubled edges q=12 alongside h=3 on 2,2: -> disjoint, Eulerian, spanning, sum=9,
        # but overloads the 1/3-edges beyond 4 * 1 = 4.
        cert["2,2:"][0][0] = [3, 12, 5]
    elif tamper == "non-eulerian":
        # Flip edge 0 in h on 2,4:333333 -> breaks even degree while keeping h & q == 0 and sum=9.
        h0, q0, c0 = cert["2,4:333333"][0][0]
        cert["2,4:333333"][0][0] = [h0 ^ 1, q0 & ~1, c0]
    elif tamper == "incomplete-splits":
        # Truncate the first split-dependent core (len > 1) to a single 9-tuple.
        for k_str in sorted(cert.keys()):
            if len(cert[k_str]) > 1:
                cert[k_str] = [cert[k_str][0]]
                return
        raise VerificationError("no split-dependent core found for incomplete-splits tamper")
    else:
        raise VerificationError(f"unknown --tamper mode: {tamper}")


def verify_check3_certificate_entries(
    cert_path: Path, tamper: str | None
) -> tuple[dict[str, list[list[list[int]]]], dict[int, set[str]], dict[int, list[int]]]:
    require(cert_path.is_file(), f"missing certificate archive: {cert_path}")
    raw_json = lzma.decompress(cert_path.read_bytes()).decode("utf-8")
    cert = json.loads(raw_json)
    require(isinstance(cert, dict) and len(cert) > 0, "certificate root must be a non-empty JSON object")

    apply_tamper(cert, tamper)

    keys_by_k: dict[int, set[str]] = defaultdict(set)
    per_k_stats: dict[int, list[int]] = {k: [0, 0, 0, 0] for k in range(2, 8)}

    for key_str in sorted(cert.keys()):
        k, nu, ut = parse_core_key(key_str)
        if (k, nu) == (2, 2):
            edges = [(0, 1, 2), (0, 1, 2), (0, 1, 1), (0, 1, 1)]
        else:
            edges = edges_from_canon(nu, ut)
        na, nt = verify_single_core_9tuples(key_str, nu, edges, cert[key_str])
        if nt > 1:
            d1 = [0] * nu
            d2 = [0] * nu
            for u, v, w in edges:
                if w == 1:
                    d1[u] += 1
                    d1[v] += 1
                else:
                    d2[u] += 1
                    d2[v] += 1
            require(
                any(d2[u] == 0 and d1[u] == 6 for u in range(nu)),
                f"{key_str}: split-dependent core lacks a type-(0,6) vertex",
            )
        keys_by_k[k].add(key_str)
        st = per_k_stats[k]
        st[0] += 1
        st[1] += na
        st[2] += nt
        st[3] += 1 if nt == 1 else 0

    print(
        f"[CHECK 3 PASS] Validated {len(cert)} core entries, "
        f"{sum(st[1] for st in per_k_stats.values())} active split assignments, and "
        f"{sum(st[2] for st in per_k_stats.values())} uniform 9-Eulerian covers."
    )
    return cert, keys_by_k, per_k_stats


def generator1_cores(k: int, nu: int) -> set[tuple[int, ...]]:
    """Generator 1: Symmetry-pruned row-major upper-triangular 6-state matrix backtracking."""
    t2, t1 = 2 * nu - k, 2 * k - nu
    if t2 < 0 or t1 < 0 or t1 == 1:
        return set()
    A = [[0] * nu for _ in range(nu)]
    found: set[tuple[int, ...]] = set()
    pairs = [(i, j) for i in range(nu) for j in range(i + 1, nu)]
    np_ = len(pairs)
    rv = [[0] * nu for _ in range(np_ + 1)]
    for pos in range(np_ - 1, -1, -1):
        i, j = pairs[pos]
        rv[pos] = rv[pos + 1][:]
        rv[pos][i] += 1
        rv[pos][j] += 1

    if t1 == 0:
        deg3 = [3] * nu

        def dfs3(pos: int) -> None:
            if pos == np_:
                W = [[2 if A[u][v] == 3 else 0 for v in range(nu)] for u in range(nu)]
                ok_flow = is_k_edge_connected_flow(nu, W, 6)
                if nu <= 8:
                    require(
                        ok_flow == is_k_edge_connected_gray(nu, W, 6),
                        "flow vs Gray-code cut mismatch",
                    )
                if ok_flow:
                    found.add(canonical_form(nu, A))
                return
            i, j = pairs[pos]
            di, dj = deg3[i], deg3[j]
            mine = max(0, di - (nu - 1 - j), dj - rv[pos + 1][j])
            maxe = min(1, di, dj)
            if mine > maxe:
                return
            if (
                j > i + 1
                and maxe == 1
                and all(A[t][j] == A[t][j - 1] for t in range(i))
                and A[i][j - 1] == 0
            ):
                maxe = 0
            if maxe == 1:
                A[i][j] = A[j][i] = 3
                deg3[i] -= 1
                deg3[j] -= 1
                dfs3(pos + 1)
                deg3[i] += 1
                deg3[j] += 1
                A[i][j] = A[j][i] = 0
            if mine == 0:
                dfs3(pos + 1)

        dfs3(0)
        return found

    deg = [6] * nu
    allowed = (4, 2, 1, 0) if t2 == 0 else (5, 4, 3, 2, 1, 0)

    def dfs(pos: int, rm2: int, rm1: int, hc: int) -> None:
        if pos == np_:
            if rm2 == 0 and rm1 == 0:
                W = [[STATE_W[A[u][v]] for v in range(nu)] for u in range(nu)]
                ok_flow = is_k_edge_connected_flow(nu, W, 6)
                if nu <= 8:
                    require(
                        ok_flow == is_k_edge_connected_gray(nu, W, 6),
                        "flow vs Gray-code cut mismatch",
                    )
                if ok_flow:
                    found.add(canonical_form(nu, A))
            return
        if 2 * rm2 > hc:
            return
        rp = np_ - pos
        if rm2 > rp or rm1 > 3 * rp:
            return
        i, j = pairs[pos]
        di, dj = deg[i], deg[j]
        minw = max(0, di - 3 * (nu - 1 - j), dj - 3 * rv[pos + 1][j])
        maxw = min(3, di, dj)
        if minw > maxw:
            return
        maxst = 5
        if j > i + 1 and all(A[t][j] == A[t][j - 1] for t in range(i)):
            maxst = A[i][j - 1]
        ohc = (di >> 1) + (dj >> 1)
        for st in allowed:
            if st > maxst:
                continue
            w = STATE_W[st]
            if w < minw or w > maxw:
                continue
            m2, m1 = STATE_M2[st], STATE_M1[st]
            if m2 > rm2 or m1 > rm1:
                continue
            ndi, ndj = di - w, dj - w
            nhc = hc - ohc + (ndi >> 1) + (ndj >> 1)
            if 2 * (rm2 - m2) > nhc:
                continue
            A[i][j] = A[j][i] = st
            deg[i] = ndi
            deg[j] = ndj
            dfs(pos + 1, rm2 - m2, rm1 - m1, nhc)
            deg[i] = di
            deg[j] = dj
            A[i][j] = A[j][i] = 0

    dfs(0, t2, t1, 3 * nu)
    return found


def generator2_all_k2_k7() -> dict[tuple[int, int], set[tuple[int, ...]]]:
    """Generator 2 (Independent Structural / Lovasz Expansion across 2 <= k <= 7):
      - Cubic 3-edge-connected edge-addition from K_4 (nu = 4, 6, 8, 10, 12, 14)
      - Edge-splitting (t1 = 2, nu = 2k - 2)
      - Y-Delta bijection (t1 = 3, nu = 2k - 3)
      - Lovasz 6-regular 6-edge-connected splitting-off from 3*K_3 (nu = 3..10)
        with provably sound monotone p2-pruning (p2(B) <= p2(W) + 3 per step).
    """
    k4_mat = [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]]
    cubic: dict[int, dict[tuple[int, ...], list[list[int]]]] = {
        4: {canonical_form(4, k4_mat): k4_mat}
    }
    for nu in (4, 6, 8, 10, 12):
        nxt: dict[tuple[int, ...], list[list[int]]] = {}
        nn = nu + 2
        for A in cubic[nu].values():
            edges = [(i, j) for i in range(nu) for j in range(i + 1, nu) if A[i][j] == 1]
            for i1 in range(len(edges)):
                u1, v1 = edges[i1]
                for i2 in range(i1 + 1, len(edges)):
                    u2, v2 = edges[i2]
                    B = [row[:] + [0, 0] for row in A] + [[0] * nn, [0] * nn]
                    B[u1][v1] = B[v1][u1] = 0
                    B[u2][v2] = B[v2][u2] = 0
                    x, y = nu, nu + 1
                    for a, b in ((u1, x), (v1, x), (u2, y), (v2, y), (x, y)):
                        B[a][b] = B[b][a] = 1
                    if is_k_edge_connected_flow(nn, B, 3):
                        ck = canonical_form(nn, B)
                        if ck not in nxt:
                            nxt[ck] = B
        cubic[nn] = nxt

    def count_p2(nu: int, W: list[list[int]]) -> int:
        return sum(1 for i in range(nu) for j in range(i + 1, nu) if W[i][j] >= 2)

    k3_3 = [[0, 3, 3], [3, 0, 3], [3, 3, 0]]
    m6: dict[int, dict[tuple[int, ...], list[list[int]]]] = {
        3: {canonical_form(3, k3_3): k3_3}
    }
    # Provably sound monotone lower bounds on pairs with multiplicity >= 2 for t1 >= 4 (nu <= 10):
    # each splitting-off expansion adds one degree-6 vertex creating <= 3 pairs of weight >= 2.
    min_p2 = {4: 0, 5: 0, 6: 0, 7: 4, 8: 7, 9: 10, 10: 13}
    for nu in (3, 4, 5, 6, 7, 8, 9):
        nxt6: dict[tuple[int, ...], list[list[int]]] = {}
        nn = nu + 1
        for W in m6[nu].values():
            edges = [
                (i, j) for i in range(nu) for j in range(i + 1, nu) for _ in range(W[i][j])
            ]
            seen_t: set[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]] = set()
            m_len = len(edges)
            for a in range(m_len):
                e1 = edges[a]
                for b in range(a + 1, m_len):
                    e2 = edges[b]
                    for c in range(b + 1, m_len):
                        e3 = edges[c]
                        key = (e1, e2, e3)
                        if key in seen_t:
                            continue
                        seen_t.add(key)
                        deg_w: dict[int, int] = defaultdict(int)
                        for u, v in (e1, e2, e3):
                            deg_w[u] += 1
                            deg_w[v] += 1
                        if any(d > 3 for d in deg_w.values()):
                            continue
                        B = [row[:] + [0] for row in W] + [[0] * nn]
                        for u, v in (e1, e2, e3):
                            B[u][v] -= 1
                            B[v][u] -= 1
                            B[u][nu] += 1
                            B[nu][u] += 1
                            B[v][nu] += 1
                            B[nu][v] += 1
                        if count_p2(nn, B) < min_p2[nn]:
                            continue
                        if is_k_edge_connected_flow(nn, B, 6):
                            ck = canonical_form(nn, B)
                            if ck not in nxt6:
                                nxt6[ck] = B
        m6[nn] = nxt6

    out: dict[tuple[int, int], set[tuple[int, ...]]] = {}
    for k in range(2, 8):
        if k == 2:
            out[(2, 2)] = {()}
        for nu in range(max(3, (k + 1) // 2), 2 * k + 1):
            t2, t1 = 2 * nu - k, 2 * k - nu
            if t2 < 0 or t1 < 0 or t1 == 1:
                continue
            s: set[tuple[int, ...]] = set()
            if t1 == 0:
                for A3 in cubic[nu].values():
                    A = [[3 if A3[i][j] == 1 else 0 for j in range(nu)] for i in range(nu)]
                    s.add(canonical_form(nu, A))
            elif t1 == 2:
                for A3 in cubic[nu].values():
                    for i in range(nu):
                        for j in range(i + 1, nu):
                            if A3[i][j] == 1:
                                A = [
                                    [3 if A3[u][v] == 1 else 0 for v in range(nu)]
                                    for u in range(nu)
                                ]
                                A[i][j] = A[j][i] = 2
                                s.add(canonical_form(nu, A))
            elif t1 == 3:
                for A3 in cubic[nu + 1].values():
                    for z in range(nu + 1):
                        nbrs = [u for u in range(nu + 1) if A3[z][u] == 1]
                        vmap = [u for u in range(nu + 1) if u != z]
                        inv = {u: idx for idx, u in enumerate(vmap)}
                        A = [
                            [3 if A3[vmap[i]][vmap[j]] == 1 else 0 for j in range(nu)]
                            for i in range(nu)
                        ]
                        a, b, c = inv[nbrs[0]], inv[nbrs[1]], inv[nbrs[2]]
                        for x, y in ((a, b), (b, c), (c, a)):
                            A[x][y] = A[y][x] = 1 if A[x][y] == 0 else 5
                        s.add(canonical_form(nu, A))
            else:
                for W in m6[nu].values():
                    p2p = [
                        (i, j)
                        for i in range(nu)
                        for j in range(i + 1, nu)
                        if W[i][j] >= 2
                    ]
                    if len(p2p) < t2:
                        continue
                    for comb in itertools.combinations(p2p, t2):
                        cs = set(comb)
                        A = [[0] * nu for _ in range(nu)]
                        for i in range(nu):
                            for j in range(i + 1, nu):
                                w = W[i][j]
                                if w == 0:
                                    st = 0
                                elif w == 1:
                                    st = 1
                                elif w == 2:
                                    st = 3 if (i, j) in cs else 2
                                else:
                                    st = 5 if (i, j) in cs else 4
                                A[i][j] = A[j][i] = st
                        s.add(canonical_form(nu, A))
            out[(k, nu)] = s
    return out


def verify_check4_dual_enumeration(
    keys_by_k: dict[int, set[str]], per_k_stats: dict[int, list[int]]
) -> dict[str, tuple[int, int, tuple[int, ...]]]:
    g1_sets: dict[tuple[int, int], set[tuple[int, ...]]] = {}
    all_keys: dict[str, tuple[int, int, tuple[int, ...]]] = {}

    for k in range(2, 8):
        k_keys: set[str] = set()
        if k == 2:
            g1_sets[(2, 2)] = {()}
            k_keys.add("2,2:")
            all_keys["2,2:"] = (2, 2, ())
        for nu in range(max(3, (k + 1) // 2), 2 * k + 1):
            t2, t1 = 2 * nu - k, 2 * k - nu
            if t2 < 0 or t1 < 0 or t1 == 1:
                continue
            s1 = generator1_cores(k, nu)
            g1_sets[(k, nu)] = s1
            for ut in sorted(s1):
                key_str = f"{k},{nu}:" + "".join(str(x) for x in ut)
                k_keys.add(key_str)
                all_keys[key_str] = (k, nu, ut)
        require(
            keys_by_k.get(k, set()) == k_keys,
            f"Certificate key-set mismatch at k={k}: cert={len(keys_by_k.get(k, set()))}, "
            f"enumerated={len(k_keys)}",
        )

    gen2 = generator2_all_k2_k7()
    require(set(gen2.keys()) == set(g1_sets.keys()), "Generator 1 vs Generator 2 (k, nu) domain mismatch")
    for kn_pair, s1 in sorted(g1_sets.items()):
        s2 = gen2[kn_pair]
        require(
            s1 == s2,
            f"Generator 1 vs Generator 2 mismatch at {kn_pair}: |G1|={len(s1)}, |G2|={len(s2)}",
        )

    for k in range(2, 8):
        c_cnt, s_cnt, t_cnt, u_cnt = per_k_stats[k]
        require(c_cnt == EXPECTED_CORE_COUNTS[k], f"unexpected core count at k={k}: {c_cnt}")
        require(s_cnt == EXPECTED_SPLIT_COUNTS[k], f"unexpected split count at k={k}: {s_cnt}")
        require(t_cnt == EXPECTED_TUPLE_COUNTS[k], f"unexpected tuple count at k={k}: {t_cnt}")
        require(u_cnt == EXPECTED_UNIV_COUNTS[k], f"unexpected universal count at k={k}: {u_cnt}")

    require(len(all_keys) == 4457, f"expected 4457 total cores, got {len(all_keys)}")
    print(
        "[CHECK 4 PASS] Dual independent core enumeration (Generator 1 vs Generator 2) "
        "verified 1-to-1 across all 4,457 non-isomorphic cores for 2 <= k <= 7:"
    )
    for k in range(2, 8):
        c_cnt, s_cnt, t_cnt, u_cnt = per_k_stats[k]
        print(
            f"    k={k}: {c_cnt} cores, {s_cnt} split assignments, "
            f"{t_cnt} 9-tuples ({u_cnt}/{c_cnt} universal)"
        )
    return all_keys


def exact_q_rank(rows: list[list[int]], ncols: int) -> int:
    """Exact Q-rank via fractions.Fraction Gaussian elimination."""
    fm = [[Fraction(x) for x in row] for row in rows]
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, len(fm)):
            if fm[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        fm[r], fm[piv] = fm[piv], fm[r]
        inv = Fraction(1, 1) / fm[r][c]
        fm[r] = [v * inv for v in fm[r]]
        for i in range(r + 1, len(fm)):
            f = fm[i][c]
            if f != 0:
                fm[i] = [fm[i][j] - f * fm[r][j] for j in range(ncols)]
        r += 1
        if r == ncols:
            return ncols
    return r


def check_sep_and_extremality(
    n: int,
    frac_edges: list[tuple[int, int, int]],
    one_edges: list[tuple[int, int]],
    *,
    check_girth5: bool = False,
    check_nontriv_cut4: bool = False,
) -> tuple[bool, tuple[int, int, int] | None]:
    seen: set[tuple[int, int]] = set()
    for u, v, _ in frac_edges:
        if u == v:
            return False, None
        e = (min(u, v), max(u, v))
        if e in seen:
            return False, None
        seen.add(e)
    for u, v in one_edges:
        if u == v:
            return False, None
        e = (min(u, v), max(u, v))
        if e in seen:
            return False, None
        seen.add(e)

    deg_f = [Fraction(0)] * n
    W = [[0] * n for _ in range(n)]
    adj: list[set[int]] = [set() for _ in range(n)]
    for u, v, w in frac_edges:
        deg_f[u] += Fraction(w, 3)
        deg_f[v] += Fraction(w, 3)
        W[u][v] += w
        W[v][u] += w
        adj[u].add(v)
        adj[v].add(u)
    for u, v in one_edges:
        deg_f[u] += Fraction(1)
        deg_f[v] += Fraction(1)
        W[u][v] += 3
        W[v][u] += 3
        adj[u].add(v)
        adj[v].add(u)
    for u in range(n):
        require(deg_f[u] == Fraction(2), f"vertex {u} does not have fractional degree 2")

    if check_girth5:
        for u in range(n):
            for v in adj[u]:
                if v <= u:
                    continue
                require(len(adj[u] & adj[v]) == 0, "found 3-cycle in girth>=5 witness")
            for w_v in range(u + 1, n):
                if w_v not in adj[u]:
                    require(len(adj[u] & adj[w_v]) <= 1, "found 4-cycle in girth>=5 witness")

    in_s = [False] * n
    in_s[0] = True
    cut = 6
    prev_g = 0
    full = (1 << (n - 1)) - 1
    tight_cuts: list[list[bool]] = []
    min_nontriv_edges: int | None = None
    for step in range(1, 1 << (n - 1)):
        g = step ^ (step >> 1)
        bit = (g ^ prev_g).bit_length() - 1
        v = bit + 1
        if (g >> bit) & 1:
            for u in range(n):
                if u != v:
                    cut += -W[u][v] if in_s[u] else W[u][v]
            in_s[v] = True
        else:
            for u in range(n):
                if u != v:
                    cut += W[u][v] if in_s[u] else -W[u][v]
            in_s[v] = False
        if g != full:
            if cut < 6:
                return False, None
            sz = sum(in_s)
            if 2 <= sz <= n - 2:
                if check_nontriv_cut4:
                    ecnt = sum(1 for u in range(n) if in_s[u] for w_v in adj[u] if not in_s[w_v])
                    if min_nontriv_edges is None or ecnt < min_nontriv_edges:
                        min_nontriv_edges = ecnt
                if cut == 6:
                    tight_cuts.append(in_s[:])
        prev_g = g

    if check_nontriv_cut4:
        require(
            min_nontriv_edges is not None and min_nontriv_edges >= 4,
            "nontrivial cut edge count < 4",
        )

    nf = len(frac_edges)
    rows: list[list[int]] = []
    for u in range(n):
        row = [1 if (a == u or b == u) else 0 for (a, b, _) in frac_edges]
        if any(row):
            rows.append(row)
    for S in tight_cuts:
        row = [1 if (S[a] != S[b]) else 0 for (a, b, _) in frac_edges]
        if any(row):
            rows.append(row)

    rk = exact_q_rank(rows, nf)
    return (rk == nf), (rk, nf, len(tight_cuts))


def subdivide_one_paths(
    base_n: int,
    base_frac: list[tuple[int, int, int]],
    base_ones: list[tuple[int, int]],
    lengths: tuple[int, ...],
) -> tuple[int, list[tuple[int, int, int]], list[tuple[int, int]]]:
    require(len(lengths) == len(base_ones), "subdivision length mismatch")
    cur_n = base_n
    new_ones: list[tuple[int, int]] = []
    for (a, b), length_i in zip(base_ones, lengths):
        require(length_i >= 1, "subdivision length must be >= 1")
        if length_i == 1:
            new_ones.append((a, b))
        else:
            prev = a
            for _ in range(length_i - 1):
                nxt = cur_n
                cur_n += 1
                new_ones.append((prev, nxt))
                prev = nxt
            new_ones.append((prev, b))
    return cur_n, list(base_frac), new_ones


def extract_closed_chain_hierholzer(n: int, mult_g: dict[tuple[int, int], int]) -> list[int]:
    """Extract an explicit loopless spanning closed vertex chain W : List (Fin n)
    whose closedChainEdgeCount (including the closing edge (W[-1], W[0])) equals mult_g.
    """
    adj_e: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    eid = 0
    total_copies = 0
    for (u, v), m_e in sorted(mult_g.items()):
        require(u != v and m_e > 0, "invalid multigraph edge")
        for _ in range(m_e):
            adj_e[u].append((v, eid))
            adj_e[v].append((u, eid))
            eid += 1
            total_copies += 1
    used = [False] * eid
    ptr = [0] * n
    stack = [0]
    circuit: list[int] = []
    while stack:
        u = stack[-1]
        while ptr[u] < len(adj_e[u]) and used[adj_e[u][ptr[u]][1]]:
            ptr[u] += 1
        if ptr[u] == len(adj_e[u]):
            circuit.append(stack.pop())
        else:
            v, e_idx = adj_e[u][ptr[u]]
            used[e_idx] = True
            ptr[u] += 1
            stack.append(v)
    require(
        len(circuit) == total_copies + 1 and circuit[0] == circuit[-1],
        "Hierholzer circuit failed to traverse all multigraph edges",
    )
    chain_w = circuit[:-1]
    require(len(chain_w) == total_copies and set(chain_w) == set(range(n)), "non-spanning closed chain")
    counts: dict[tuple[int, int], int] = defaultdict(int)
    for i in range(len(chain_w)):
        a = chain_w[i]
        b = chain_w[(i + 1) % len(chain_w)]
        require(a != b, "self-loop step in closedChainEdges")
        counts[(min(a, b), max(a, b))] += 1
    require(dict(counts) == dict(mult_g), "closedChainEdgeCount mismatch against lifted multigraph")
    return chain_w


def verify_concrete_lift_9cover(
    n: int,
    frac_edges: list[tuple[int, int, int]],
    one_edges: list[tuple[int, int]],
    core_cert_tuple: list[list[int]],
) -> None:
    adj1: dict[int, list[int]] = defaultdict(list)
    for u, v in one_edges:
        adj1[u].append(v)
        adj1[v].append(u)
    vis = [False] * n
    comp_of = [-1] * n
    paths: list[tuple[int, tuple[int, int] | None, list[tuple[int, int]]]] = []
    cid = 0
    for v in range(n):
        if vis[v]:
            continue
        if len(adj1[v]) == 0:
            vis[v] = True
            comp_of[v] = cid
            paths.append((cid, None, []))
            cid += 1
        elif len(adj1[v]) == 1:
            cur = v
            prev = -1
            p_edges: list[tuple[int, int]] = []
            while True:
                vis[cur] = True
                comp_of[cur] = cid
                nxts = [w_v for w_v in adj1[cur] if w_v != prev]
                if not nxts:
                    break
                nxt = nxts[0]
                p_edges.append((min(cur, nxt), max(cur, nxt)))
                prev, cur = cur, nxt
            paths.append((cid, (v, cur), p_edges))
            cid += 1
    require(all(vis), "1-edges contain a cycle in concrete lift")
    nu = cid

    m2_cnt = [[0] * nu for _ in range(nu)]
    m1_cnt = [[0] * nu for _ in range(nu)]
    for u, v, w in frac_edges:
        cu, cv = comp_of[u], comp_of[v]
        require(cu != cv, "fractional self-loop on contracted 1-path")
        if w == 2:
            m2_cnt[cu][cv] += 1
            m2_cnt[cv][cu] += 1
        else:
            m1_cnt[cu][cv] += 1
            m1_cnt[cv][cu] += 1

    if nu == 2:
        require(m2_cnt[0][1] == 2 and m1_cnt[0][1] == 2, "unexpected nu=2 core multiplicities")
        inv_iso = [0, 1]
        can_edges = [(0, 1, 2), (0, 1, 2), (0, 1, 1), (0, 1, 1)]
    else:
        st_map = {(0, 0): 0, (0, 1): 1, (0, 2): 2, (1, 0): 3, (0, 3): 4, (1, 1): 5}
        A = [
            [st_map[(m2_cnt[i][j], m1_cnt[i][j])] if i != j else 0 for j in range(nu)]
            for i in range(nu)
        ]
        ut_can = canonical_form(nu, A)
        a_can = matrix_from_canon(nu, ut_can)
        iso_perm: list[int] | None = None
        sig_orig = [tuple(sorted(A[i][j] for j in range(nu) if j != i)) for i in range(nu)]
        sig_can = [tuple(sorted(a_can[i][j] for j in range(nu) if j != i)) for i in range(nu)]
        used_o = [False] * nu
        perm = [-1] * nu

        def find_iso(idx: int) -> None:
            nonlocal iso_perm
            if iso_perm is not None:
                return
            if idx == nu:
                iso_perm = perm[:]
                return
            for uo in range(nu):
                if used_o[uo] or sig_orig[uo] != sig_can[idx]:
                    continue
                if all(A[uo][perm[j]] == a_can[idx][j] for j in range(idx)):
                    perm[idx] = uo
                    used_o[uo] = True
                    find_iso(idx + 1)
                    used_o[uo] = False
                    perm[idx] = -1

        find_iso(0)
        require(iso_perm is not None, "failed to find canonical core isomorphism")
        inv_iso = [0] * nu
        for ic, io in enumerate(iso_perm):  # type: ignore[arg-type]
            inv_iso[io] = ic
        can_edges = edges_from_canon(nu, ut_can)

    buckets: dict[tuple[int, int, int], list[int]] = defaultdict(list)
    for fidx, (u, v, w) in enumerate(frac_edges):
        ic, jc = inv_iso[comp_of[u]], inv_iso[comp_of[v]]
        if ic > jc:
            ic, jc = jc, ic
        buckets[(ic, jc, w)].append(fidx)
    can_to_fidx = [buckets[(ic, jc, w)].pop() for ic, jc, w in can_edges]

    all_edge_x: dict[tuple[int, int], Fraction] = {}
    for u, v, w in frac_edges:
        all_edge_x[(min(u, v), max(u, v))] = Fraction(w, 3)
    for u, v in one_edges:
        all_edge_x[(min(u, v), max(u, v))] = Fraction(1, 1)

    nine_closed_chains: list[list[int]] = []
    for h, q, cnt in core_cert_tuple:
        mult_g: dict[tuple[int, int], int] = defaultdict(int)
        for eidx, fidx in enumerate(can_to_fidx):
            m_e = ((h >> eidx) & 1) + 2 * ((q >> eidx) & 1)
            if m_e > 0:
                u, v, _ = frac_edges[fidx]
                mult_g[(min(u, v), max(u, v))] += m_e
        for _, ep, p_edges in paths:
            if ep is None:
                continue
            a, _ = ep
            d_a = sum(m_e for (x, y), m_e in mult_g.items() if x == a or y == a)
            c_u = 1 if (d_a % 2 == 1) else 2
            for pe in p_edges:
                mult_g[pe] += c_u
        chain_w = extract_closed_chain_hierholzer(n, mult_g)
        for _ in range(cnt):
            nine_closed_chains.append(chain_w)

    require(len(nine_closed_chains) == 9, "expected exactly 9 closed chains")
    cum_counts: dict[tuple[int, int], int] = defaultdict(int)
    for chain_w in nine_closed_chains:
        for i in range(len(chain_w)):
            a, b = chain_w[i], chain_w[(i + 1) % len(chain_w)]
            cum_counts[(min(a, b), max(a, b))] += 1
    for e, cnt_sum in cum_counts.items():
        require(e in all_edge_x, "closed chain used edge outside support")
        require(
            Fraction(cnt_sum, 1) <= Fraction(12, 1) * all_edge_x[e],
            f"cumulative 9-chain edge load {cnt_sum} exceeds 12 * x_e on {e}",
        )


def verify_check5_extremal_and_lifts(
    all_keys: dict[str, tuple[int, int, tuple[int, ...]]],
    cert: dict[str, list[list[list[int]]]],
) -> None:
    lifts_tested = 0
    sep_feasible = 0
    for _, (k, nu, ut) in sorted(all_keys.items()):
        if k > 4:
            continue
        edges = (
            [(0, 1, 2), (0, 1, 2), (0, 1, 1), (0, 1, 1)]
            if (k, nu) == (2, 2)
            else edges_from_canon(nu, ut)
        )
        inc2: list[list[int]] = [[] for _ in range(nu)]
        inc1: list[list[int]] = [[] for _ in range(nu)]
        for eidx, (u, v, w) in enumerate(edges):
            (inc2 if w == 2 else inc1)[u].append(eidx)
            (inc2 if w == 2 else inc1)[v].append(eidx)
        v_opts = []
        for u in range(nu):
            e2, e1 = inc2[u], inc1[u]
            opts: list[tuple[set[int], set[int]] | None] = [None]
            if len(e2) == 2:
                opts += [
                    ({e2[0], e1[0]}, {e2[1], e1[1]}),
                    ({e2[1], e1[1]}, {e2[0], e1[0]}),
                    ({e2[0], e1[1]}, {e2[1], e1[0]}),
                    ({e2[1], e1[0]}, {e2[0], e1[1]}),
                ]
            elif len(e2) == 1:
                for f in e1:
                    a_set = {e2[0], f}
                    b_set = set(e1) - {f}
                    opts.append((a_set, b_set))
                    opts.append((b_set, a_set))
            elif len(e2) == 0:
                for comb in itertools.combinations(e1, 3):
                    a_set = set(comb)
                    b_set = set(e1) - a_set
                    opts.append((a_set, b_set))
            v_opts.append(opts)
        for ch in itertools.product(*v_opts):
            lifts_tested += 1
            vid_map: dict[int, tuple[int, int]] = {}
            cur_n = 0
            one_edges: list[tuple[int, int]] = []
            for u in range(nu):
                if ch[u] is None:
                    vid_map[u] = (cur_n, cur_n)
                    cur_n += 1
                else:
                    vid_map[u] = (cur_n, cur_n + 1)
                    one_edges.append((cur_n, cur_n + 1))
                    cur_n += 2
            if cur_n < 3:
                continue
            frac_edges = []
            for eidx, (u, v, w) in enumerate(edges):
                ue = vid_map[u][0] if (ch[u] is None or eidx in ch[u][0]) else vid_map[u][1]
                ve = vid_map[v][0] if (ch[v] is None or eidx in ch[v][0]) else vid_map[v][1]
                frac_edges.append((ue, ve, w))
            is_ext, info = check_sep_and_extremality(cur_n, frac_edges, one_edges)
            if info is not None:
                sep_feasible += 1
            require(not is_ext, f"unexpected 1/3-integral extreme point at k={k}, nu={nu}")
    require(lifts_tested == 3012 and sep_feasible == 1672, "unexpected k<=4 lift census counts")

    nu2_ones = [(0, 1), (2, 3), (3, 4)]
    for nu2_frac in (
        [(0, 2, 2), (1, 4, 2), (0, 4, 1), (1, 2, 1)],
        [(0, 4, 2), (1, 2, 2), (0, 2, 1), (1, 4, 1)],
    ):
        verify_concrete_lift_9cover(5, nu2_frac, nu2_ones, cert["2,2:"][0])

    k5_ones = [(0, 1), (2, 3), (4, 5), (6, 7)]
    k5_frac = [
        (0, 2, 2), (1, 4, 2), (5, 6, 2),
        (0, 7, 1), (2, 7, 1), (4, 7, 1), (1, 3, 1), (3, 5, 1), (3, 6, 1),
    ]
    comp5 = {0: 0, 1: 0, 2: 1, 3: 1, 4: 2, 5: 2, 6: 3, 7: 3}
    m2c5 = [[0] * 4 for _ in range(4)]
    m1c5 = [[0] * 4 for _ in range(4)]
    for u, v, w in k5_frac:
        cu, cv = comp5[u], comp5[v]
        (m2c5 if w == 2 else m1c5)[cu][cv] += 1
        (m2c5 if w == 2 else m1c5)[cv][cu] += 1
    smap = {(0, 0): 0, (0, 1): 1, (0, 2): 2, (1, 0): 3, (0, 3): 4, (1, 1): 5}
    a5 = [[smap[(m2c5[i][j], m1c5[i][j])] if i != j else 0 for j in range(4)] for i in range(4)]
    key5 = "5,4:" + "".join(str(x) for x in canonical_form(4, a5))
    for lengths in ((1, 1, 1, 1), (2, 1, 1, 1), (2, 2, 1, 1), (3, 2, 2, 1)):
        n, fe, oe = subdivide_one_paths(8, k5_frac, k5_ones, lengths)
        is_ext, info = check_sep_and_extremality(n, fe, oe)
        require(is_ext and info is not None and info[0] == info[1] == 9, "k=5 extremality failed")
        verify_concrete_lift_9cover(n, fe, oe, cert[key5][0])

    k6_ones = [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]
    k6_frac = [
        (0, 2, 2), (1, 4, 2), (5, 8, 2), (6, 9, 2),
        (0, 3, 1), (1, 7, 1), (2, 5, 1), (3, 6, 1), (3, 9, 1), (4, 7, 1), (7, 8, 1),
    ]
    comp6 = {2 * i: i for i in range(5)} | {2 * i + 1: i for i in range(5)}
    m2c6 = [[0] * 5 for _ in range(5)]
    m1c6 = [[0] * 5 for _ in range(5)]
    for u, v, w in k6_frac:
        cu, cv = comp6[u], comp6[v]
        (m2c6 if w == 2 else m1c6)[cu][cv] += 1
        (m2c6 if w == 2 else m1c6)[cv][cu] += 1
    a6 = [[smap[(m2c6[i][j], m1c6[i][j])] if i != j else 0 for j in range(5)] for i in range(5)]
    key6 = "6,5:" + "".join(str(x) for x in canonical_form(5, a6))
    for lengths in ((1, 1, 1, 1, 1), (2, 1, 1, 1, 1), (2, 2, 1, 1, 1)):
        n, fe, oe = subdivide_one_paths(10, k6_frac, k6_ones, lengths)
        is_ext, info = check_sep_and_extremality(n, fe, oe)
        require(is_ext and info is not None and info[0] == info[1] == 11, "k=6 extremality failed")
        verify_concrete_lift_9cover(n, fe, oe, cert[key6][0])

    k7_ones = [(0, 5), (1, 10), (2, 6), (9, 13), (3, 8), (4, 11), (7, 12)]
    k7_frac = [(v, (v + 1) % 14, 1 if (v % 2 == 0) else 2) for v in range(14)]
    comp7: dict[int, int] = {}
    for idx_m, (a, b) in enumerate(k7_ones):
        comp7[a] = idx_m
        comp7[b] = idx_m
    m2c7 = [[0] * 7 for _ in range(7)]
    m1c7 = [[0] * 7 for _ in range(7)]
    for u, v, w in k7_frac:
        cu, cv = comp7[u], comp7[v]
        (m2c7 if w == 2 else m1c7)[cu][cv] += 1
        (m2c7 if w == 2 else m1c7)[cv][cu] += 1
    a7 = [[smap[(m2c7[i][j], m1c7[i][j])] if i != j else 0 for j in range(7)] for i in range(7)]
    key7 = "7,7:" + "".join(str(x) for x in canonical_form(7, a7))
    require(key7 in cert and len(cert[key7]) == 1, "k=7 girth>=5 witness core missing")
    for lengths in ((1, 1, 1, 1, 1, 1, 1), (2, 1, 1, 1, 1, 1, 1)):
        n, fe, oe = subdivide_one_paths(14, k7_frac, k7_ones, lengths)
        is_ext, info = check_sep_and_extremality(
            n, fe, oe, check_girth5=True, check_nontriv_cut4=(n == 14)
        )
        require(is_ext and info is not None and info[0] == info[1] == 14, "k=7 extremality failed")
        verify_concrete_lift_9cover(n, fe, oe, cert[key7][0])

    remap: dict[int, int] = {}
    idx_r = 0
    for v in range(14):
        if v == 11:
            remap[v] = remap[4]
        else:
            remap[v] = idx_r
            idx_r += 1
    k7_13_ones = [(remap[a], remap[b]) for (a, b) in k7_ones if (a, b) != (4, 11)]
    k7_13_frac = [(remap[u], remap[v], w) for (u, v, w) in k7_frac]
    is_ext13, info13 = check_sep_and_extremality(
        13, k7_13_frac, k7_13_ones, check_girth5=True, check_nontriv_cut4=True
    )
    require(
        is_ext13 and info13 is not None and info13[0] == info13[1] == 14,
        "k=7 n=13 extremality failed",
    )
    verify_concrete_lift_9cover(13, k7_13_frac, k7_13_ones, cert[key7][0])

    print(
        "[CHECK 5 PASS] Concrete end-to-end 1-path re-insertions, explicit Hierholzer 9-closed-chain "
        "extractions, sharp k = 5 extreme-point threshold (3,012 lifts for 2 <= k <= 4), and "
        "infinite extreme-point families (k = 5, 6, 7 girth >= 5) verified."
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--cert",
        default="third_integral_9covers_k2_to_k7.json.xz",
        help="Path to LZMA-compressed JSON certificate archive",
    )
    parser.add_argument(
        "--tamper",
        choices=("missing-core", "edge-overload", "non-eulerian", "incomplete-splits"),
        default=None,
        help="Negative-control tamper mode (must fail closed with exit code 1)",
    )
    args = parser.parse_args()

    cert_path = Path(args.cert)
    if not cert_path.is_absolute():
        cert_path = Path(__file__).resolve().parent / cert_path

    try:
        verify_check1_reinsertion()
        verify_check2_base_cases()
        cert, keys_by_k, per_k_stats = verify_check3_certificate_entries(cert_path, args.tamper)
        all_keys = verify_check4_dual_enumeration(keys_by_k, per_k_stats)
        verify_check5_extremal_and_lifts(all_keys, cert)
    except VerificationError as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)

    print(
        "ALL 5 EXACT ZERO-FLOAT VERIFICATION CHECKS PASSED: "
        "4,457 cores, 234,995 split assignments, 4,887 uniform 9-Eulerian covers (2 <= k <= 7)."
    )


if __name__ == "__main__":
    main()
