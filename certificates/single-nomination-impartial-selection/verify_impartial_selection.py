#!/usr/bin/env python3
"""Independent exact-rational verifier for single-nomination impartial selection.

Verifies the exact minimax approximation ratios on all n-vertex loopless single-nomination
(functional) digraphs G_n for n in {5, 6, 7, 8, 9}:
  - alpha*(G_5) = 3/4
  - alpha*(G_6) = 35/48
  - alpha*(G_7) = 76/105
  - alpha*(G_8) = 139/192
  - alpha*(G_9) = 457/630

For each n in {5, 6, 7, 8, 9}, this verifier independently:
1. Generates all unlabeled loopless functional digraph classes via rooted-tree necklace
   enumeration and certifies completeness by checking the exact Burnside / orbit-stabilizer
   identity sum_{[G]} n! / |Aut(G)| = (n - 1)^n.
2. Computes exact rooted vertex-deletion canonical certificates [G_{-v}] and verifies that
   their count matches the certificate table.
3. Checks exact rational primal feasibility (non-negativity, exact selection probability sum 1
   on every graph class, and expected indegree >= alpha*(G_n) * Delta(G) on every graph class).
4. Checks exact rational LP-duality / Farkas optimality (non-negative dual multipliers u_i,
   normalization sum_i u_i * Delta(G_i) = 1, dual objective sum_i y_i = alpha*(G_n), and dual
   feasibility on every deleted-graph class [G_{-v}]).
5. Directly evaluates the certified symmetric impartial mechanism on all 4^5 = 1,024 (n = 5)
   and 5^6 = 15,625 (n = 6) labeled loopless functional digraphs, verifying vertex-by-vertex
   impartiality, exact probability sum 1, and alpha*(G_n)-optimality.

Uses only the Python standard library and never relies on `assert` statements so it remains
sound under `python3 -E -B -O`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from functools import lru_cache
import itertools
import json
import math
from pathlib import Path
import sys


def fail(msg: str) -> None:
    sys.stderr.write(f"Certificate rejected: {msg}\n")
    sys.exit(1)


@lru_cache(None)
def rooted_trees(sz: int) -> tuple[tuple, ...]:
    if sz == 1:
        return ((),)
    res = []

    def partitions(rem: int, max_p: int):
        if rem == 0:
            yield ()
            return
        for p in range(min(rem, max_p), 0, -1):
            for rest in partitions(rem - p, p):
                yield (p,) + rest

    for part in partitions(sz - 1, sz - 1):
        groups = []
        i = 0
        while i < len(part):
            j = i
            while j < len(part) and part[j] == part[i]:
                j += 1
            sub = rooted_trees(part[i])
            groups.append(list(itertools.combinations_with_replacement(sub, j - i)))
            i = j
        for prod in itertools.product(*groups):
            children = ()
            for g in prod:
                children += g
            res.append(children)
    return tuple(sorted(res))


def canon_necklace(seq: tuple) -> tuple:
    length = len(seq)
    return min(seq[i:] + seq[:i] for i in range(length))


def connected_func_digraphs(m: int) -> list[tuple]:
    res = []

    def compositions(rem: int, k: int):
        if k == 1:
            yield (rem,)
            return
        for x in range(1, rem - k + 2):
            for rest in compositions(rem - x, k - 1):
                yield (x,) + rest

    for length in range(2, m + 1):
        seen = set()
        for comp in compositions(m, length):
            if any(comp[i:] + comp[:i] < comp for i in range(1, length)):
                continue
            tree_lists = [rooted_trees(sz) for sz in comp]
            for choice in itertools.product(*tree_lists):
                cn = canon_necklace(choice)
                if cn not in seen:
                    seen.add(cn)
                    res.append(cn)
    return sorted(res)


def all_func_digraphs(n: int) -> list[tuple]:
    def partitions_min2(rem: int, max_p: int):
        if rem == 0:
            yield ()
            return
        for p in range(min(rem, max_p), 1, -1):
            for rest in partitions_min2(rem - p, p):
                yield (p,) + rest

    conn_by_m = {m: connected_func_digraphs(m) for m in range(2, n + 1)}
    res = []
    for part in partitions_min2(n, n):
        groups = []
        i = 0
        while i < len(part):
            j = i
            while j < len(part) and part[j] == part[i]:
                j += 1
            sub = conn_by_m[part[i]]
            groups.append(list(itertools.combinations_with_replacement(sub, j - i)))
            i = j
        for prod in itertools.product(*groups):
            comps = ()
            for g in prod:
                comps += g
            res.append(comps)
    return res


def build_graph(comps: tuple) -> list[int]:
    out: list[int] = []

    def add_tree(tree: tuple, parent: int) -> int:
        u = len(out)
        out.append(parent)
        for ch in tree:
            add_tree(ch, u)
        return u

    for cyc in comps:
        length = len(cyc)
        base = len(out)
        for i in range(length):
            out.append(base + ((i + 1) % length))
        for i in range(length):
            root = base + i
            for ch in cyc[i]:
                add_tree(ch, root)
    return out


def tree_aut(tree: tuple) -> int:
    if not tree:
        return 1
    ans = 1
    i = 0
    st = sorted(tree)
    while i < len(st):
        j = i
        while j < len(st) and st[j] == st[i]:
            j += 1
        mult = j - i
        ans *= math.factorial(mult) * (tree_aut(st[i]) ** mult)
        i = j
    return ans


def comp_aut(cyc: tuple) -> int:
    length = len(cyc)
    prod_trees = 1
    for tree in cyc:
        prod_trees *= tree_aut(tree)
    rot = sum(1 for s in range(length) if cyc[s:] + cyc[:s] == cyc)
    return rot * prod_trees


def graph_aut(comps: tuple) -> int:
    ans = 1
    sc = sorted(comps)
    i = 0
    while i < len(sc):
        j = i
        while j < len(sc) and sc[j] == sc[i]:
            j += 1
        mult = j - i
        ans *= math.factorial(mult) * (comp_aut(sc[i]) ** mult)
        i = j
    return ans


def canon_deleted_from_out(out: list[int], v: int) -> tuple:
    n = len(out)
    children: list[list[int]] = [[] for _ in range(n)]
    for u in range(n):
        if u != v:
            children[out[u]].append(u)

    def encode_sub(u: int) -> tuple:
        return tuple(sorted(encode_sub(c) for c in children[u]))

    vis = [0] * n
    in_root = [False] * n

    def mark(u: int) -> None:
        in_root[u] = True
        for c in children[u]:
            mark(c)

    mark(v)
    root_code = encode_sub(v)
    other_comps = []
    for start in range(n):
        if in_root[start] or vis[start] != 0:
            continue
        curr = start
        path = []
        while vis[curr] == 0:
            vis[curr] = 1
            path.append(curr)
            curr = out[curr]
        if vis[curr] == 1:
            idx = path.index(curr)
            cyc_nodes = path[idx:]
            cyc_set = set(cyc_nodes)
            seq = []
            for w in cyc_nodes:
                sub = tuple(sorted(encode_sub(c) for c in children[w] if c not in cyc_set))
                seq.append(sub)
            other_comps.append(canon_necklace(tuple(seq)))

        def mark_comp(w: int) -> None:
            if vis[w] == 2:
                return
            vis[w] = 2
            for c in children[w]:
                mark_comp(c)
            if w != v and vis[out[w]] != 2:
                mark_comp(out[w])

        for w in path:
            mark_comp(w)
    return (root_code, tuple(sorted(other_comps)))


def parse_frac_pair(pair: list[str]) -> Fraction:
    if not isinstance(pair, list) or len(pair) != 2:
        fail(f"invalid fraction pair {pair!r}")
    num = int(pair[0])
    den = int(pair[1])
    if den <= 0:
        fail(f"non-positive denominator in {pair!r}")
    return Fraction(num, den)


def verify_labeled_exhaustive(n: int, var_id: dict[tuple, int], x: list[Fraction], alpha: Fraction) -> int:
    count = 0
    choices_per_v = [[w for w in range(n) if w != u] for u in range(n)]
    for out_tuple in itertools.product(*choices_per_v):
        out = list(out_tuple)
        count += 1
        indeg = [0] * n
        for u in range(n):
            indeg[out[u]] += 1
        delta = max(indeg)
        probs = []
        for v in range(n):
            key = canon_deleted_from_out(out, v)
            if key not in var_id:
                fail(f"n={n}: labeled deleted graph missing from canonical table")
            p = x[var_id[key]]
            if p < 0:
                fail(f"n={n}: negative selection probability {p}")
            probs.append(p)
        if sum(probs) != 1:
            fail(f"n={n}: probabilities sum to {sum(probs)} != 1 on labeled graph {out}")
        exp_indeg = sum(probs[v] * indeg[v] for v in range(n))
        if exp_indeg < alpha * delta:
            fail(f"n={n}: expected indegree {exp_indeg} < {alpha * delta} on labeled graph {out}")
    # Also check explicit single-vertex deviation impartiality on representative graphs
    sample_step = max(1, count // 250)
    idx = 0
    for out_tuple in itertools.product(*choices_per_v):
        idx += 1
        if idx % sample_step != 0:
            continue
        out = list(out_tuple)
        for v in range(n):
            base_key = canon_deleted_from_out(out, v)
            for alt_w in choices_per_v[v]:
                if alt_w == out[v]:
                    continue
                alt_out = list(out)
                alt_out[v] = alt_w
                if canon_deleted_from_out(alt_out, v) != base_key:
                    fail(f"n={n}: canonical G_{{-v}} depended on outgoing edge of v")
    return count


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify exact minimax impartial selection certificates.")
    parser.add_argument(
        "--cert",
        default="exact_minimax_n5_to_n9.json",
        help="Path to exact rational primal/dual certificate JSON.",
    )
    parser.add_argument(
        "--require-n7-at-least",
        default=None,
        help="Optional rational threshold p/q required for alpha*(G_7) (for negative controls).",
    )
    parser.add_argument(
        "--skip-labeled-n6",
        action="store_true",
        help="Skip exhaustive 15,625-graph labeled check at n=6.",
    )
    args = parser.parse_args()

    cert_path = Path(args.cert)
    if not cert_path.is_file():
        fail(f"certificate file not found: {cert_path}")
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    if data.get("schema") != "single-nomination-impartial-selection-exact-minimax-v1":
        fail(f"unexpected schema: {data.get('schema')!r}")

    expected_alphas = {
        5: Fraction(3, 4),
        6: Fraction(35, 48),
        7: Fraction(76, 105),
        8: Fraction(139, 192),
        9: Fraction(457, 630),
    }

    levels = data.get("levels", {})
    for n in (5, 6, 7, 8, 9):
        key = str(n)
        if key not in levels:
            fail(f"missing level n={n}")
        rec = levels[key]
        if rec.get("n") != n:
            fail(f"level {key} has mismatched n={rec.get('n')}")
        alpha_pair = rec.get("alpha")
        if not isinstance(alpha_pair, list) or len(alpha_pair) != 2:
            fail(f"level n={n}: invalid alpha pair")
        alpha = Fraction(int(alpha_pair[0]), int(alpha_pair[1]))
        if alpha != expected_alphas[n]:
            fail(f"level n={n}: expected alpha={expected_alphas[n]}, got {alpha}")

        # 1. Generate unlabeled functional digraphs and check Burnside orbit-stabilizer identity
        graphs = all_func_digraphs(n)
        if len(graphs) != rec.get("num_graph_classes"):
            fail(f"level n={n}: graph class count {len(graphs)} != {rec.get('num_graph_classes')}")
        n_fact = math.factorial(n)
        total_labeled = 0
        for comps in graphs:
            aut = graph_aut(comps)
            if n_fact % aut != 0:
                fail(f"level n={n}: |Aut(G)|={aut} does not divide n!={n_fact}")
            total_labeled += n_fact // aut
        expected_labeled = (n - 1) ** n
        if total_labeled != expected_labeled:
            fail(f"level n={n}: Burnside labeled sum {total_labeled} != {expected_labeled}")

        # 2. Build canonical deleted-graph classes [G_{-v}] in deterministic order
        var_id: dict[tuple, int] = {}
        rows: list[tuple[int, dict[int, int], dict[int, int]]] = []
        for comps in graphs:
            out = build_graph(comps)
            if len(out) != n or any(out[u] == u or not (0 <= out[u] < n) for u in range(n)):
                fail(f"level n={n}: invalid functional digraph {out}")
            indeg = [0] * n
            for u in range(n):
                indeg[out[u]] += 1
            delta = max(indeg)
            cnt_map: dict[int, int] = {}
            deg_map: dict[int, int] = {}
            for v in range(n):
                cm = canon_deleted_from_out(out, v)
                if cm not in var_id:
                    var_id[cm] = len(var_id)
                j = var_id[cm]
                cnt_map[j] = cnt_map.get(j, 0) + 1
                deg_map[j] = deg_map.get(j, 0) + indeg[v]
            rows.append((delta, cnt_map, deg_map))

        num_vars = len(var_id)
        if num_vars != rec.get("num_deleted_classes"):
            fail(f"level n={n}: deleted class count {num_vars} != {rec.get('num_deleted_classes')}")

        # 3. Exact rational primal verification
        raw_x = rec.get("primal_x", [])
        if len(raw_x) != num_vars:
            fail(f"level n={n}: primal_x length {len(raw_x)} != {num_vars}")
        x = [parse_frac_pair(p) for p in raw_x]
        for j, xj in enumerate(x):
            if xj < 0 or xj > 1:
                fail(f"level n={n}: primal x[{j}]={xj} out of [0, 1]")

        for i, (delta, cnt_map, deg_map) in enumerate(rows):
            prob_sum = sum((cnt * x[j] for j, cnt in cnt_map.items()), Fraction(0, 1))
            if prob_sum != 1:
                fail(f"level n={n}: primal sum on graph class {i} is {prob_sum} != 1")
            exp_indeg = sum((dsum * x[j] for j, dsum in deg_map.items()), Fraction(0, 1))
            if exp_indeg < alpha * delta:
                fail(f"level n={n}: primal expected indegree on class {i} is {exp_indeg} < {alpha * delta}")

        # 4. Exact rational dual Farkas optimality verification
        # Primal LP: max alpha s.t. sum_j C_{i,j} x_j = 1, alpha * Delta_i - sum_j D_{i,j} x_j <= 0, x_j >= 0.
        # Dual certificate (y_i free, u_i >= 0):
        #   sum_i u_i * Delta_i = 1
        #   for every j: sum_i (y_i * C_{i,j} - u_i * D_{i,j}) >= 0
        # Weak/strong duality: for ANY feasible (x, alpha_any),
        #   alpha_any = alpha_any * sum_i u_i * Delta_i <= sum_i u_i * sum_j D_{i,j} x_j
        #            <= sum_i y_i * sum_j C_{i,j} x_j = sum_i y_i!
        dual_y = {int(k): parse_frac_pair(v) for k, v in rec.get("dual_y", {}).items()}
        dual_u = {int(k): parse_frac_pair(v) for k, v in rec.get("dual_u", {}).items()}
        for i_idx, ui in dual_u.items():
            if not (0 <= i_idx < len(rows)):
                fail(f"level n={n}: dual_u index {i_idx} out of range")
            if ui < 0:
                fail(f"level n={n}: negative dual_u[{i_idx}]={ui}")
        for i_idx in dual_y:
            if not (0 <= i_idx < len(rows)):
                fail(f"level n={n}: dual_y index {i_idx} out of range")

        u_delta_sum = sum((ui * rows[i_idx][0] for i_idx, ui in dual_u.items()), Fraction(0, 1))
        if u_delta_sum != 1:
            fail(f"level n={n}: dual normalization sum u_i * Delta_i = {u_delta_sum} != 1")

        dual_col_lhs = [Fraction(0, 1) for _ in range(num_vars)]
        for i_idx, yi in dual_y.items():
            for j, cnt in rows[i_idx][1].items():
                dual_col_lhs[j] += yi * cnt
        for i_idx, ui in dual_u.items():
            for j, dsum in rows[i_idx][2].items():
                dual_col_lhs[j] -= ui * dsum
        for j, slack in enumerate(dual_col_lhs):
            if slack < 0:
                fail(f"level n={n}: dual constraint violated at deleted class {j}: {slack} < 0")

        dual_obj = sum(dual_y.values(), Fraction(0, 1))
        if dual_obj != alpha:
            fail(f"level n={n}: dual objective {dual_obj} != primal alpha {alpha}")

        # 5. Exhaustive labeled functional-digraph audit for n = 5 (1,024) and n = 6 (15,625)
        labeled_checked = 0
        if n == 5 or (n == 6 and not args.skip_labeled_n6):
            labeled_checked = verify_labeled_exhaustive(n, var_id, x, alpha)

        print(
            f"CERTIFIED n={n}: alpha*={alpha.numerator}/{alpha.denominator}, "
            f"classes={len(graphs)}, deleted_classes={num_vars}, "
            f"burnside_labeled={total_labeled}, direct_labeled={labeled_checked}"
        )

    if args.require_n7_at_least is not None:
        req = Fraction(args.require_n7_at_least)
        if expected_alphas[7] < req:
            fail(f"alpha*(G_7) = {expected_alphas[7]} is strictly below requested threshold {req}")

    print("ALL EXACT MINIMAX CERTIFICATES VERIFIED (n=5..9): 3/4, 35/48, 76/105, 139/192, 457/630")


if __name__ == "__main__":
    main()
