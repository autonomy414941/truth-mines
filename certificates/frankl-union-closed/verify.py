#!/usr/bin/env python3
"""Independent verifier for boundary-cover certificates, beyond-D(L) single-deficit
witnesses, universal max-non-atom sharpness witnesses, labeled m=4 census, and
reproducible minimum-filter matching checks for Frankl's union-closed sets conjecture.

Runs under `python3 -E -B -O` without `assert` statements.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import math
import random
import sys


def fail(msg: str) -> None:
    sys.stderr.write(f"VERIFICATION FAILED: {msg}\n")
    sys.exit(1)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def shift_z3_mask(mask: int, shift: int, block_size: int = 3) -> int:
    out = 0
    for g in range(3):
        for t in range(block_size):
            if (mask >> (g * block_size + t)) & 1:
                ng = (g + shift) % 3
                out |= 1 << (ng * block_size + t)
    return out


def generate_reachable_sets(
    n: int, rules: list[list[int]], cap: int | None = None
) -> list[int] | None:
    visited = {0}
    queue = [0]
    while queue:
        cur = queue.pop()
        for x in range(n):
            if not ((cur >> x) & 1):
                if any((cl & cur) == cl for cl in rules[x]):
                    nxt = cur | (1 << x)
                    if nxt not in visited:
                        visited.add(nxt)
                        if cap is not None and len(visited) > cap:
                            return None
                        queue.append(nxt)
    return sorted(visited, key=lambda s: (s.bit_count(), s))


def verify_is_antimatroid(n: int, elems: list[int], label: str) -> dict[int, int]:
    elem_set = set(elems)
    require(0 in elem_set, f"{label}: empty set missing")
    require(len(elem_set) == len(elems), f"{label}: duplicate sets")
    for a in elems:
        for b in elems:
            require((a | b) in elem_set, f"{label}: union closure violated at {a}, {b}")
    rem_mask: dict[int, int] = {}
    for x in elems:
        rm = 0
        for e in range(n):
            if ((x >> e) & 1) and (x ^ (1 << e)) in elem_set:
                rm |= 1 << e
        if x != 0:
            require(rm != 0, f"{label}: accessibility violated at nonempty set {x}")
        rem_mask[x] = rm
    return rem_mask


def max_bipartite_matching(adj: dict[int, list[int]], left_nodes: list[int]) -> int:
    match_r: dict[int, int] = {}

    def dfs(u: int, vis: set[int]) -> bool:
        for v in adj[u]:
            if v in vis:
                continue
            vis.add(v)
            if v not in match_r or dfs(match_r[v], vis):
                match_r[v] = u
                return True
        return False

    return sum(1 for u in left_nodes if dfs(u, set()))


def direct_deficits_stats(
    j: int, up_j: list[int], rem_mask: dict[int, int]
) -> tuple[bool, int, dict[int, int]]:
    """Computes |directDeficits(j, s)| for every s in surplus(j) (applicable to arbitrary j,
    not only minimum-filter elements). Returns (all_within_excess, max_dd, dd_by_s)."""
    defs_j = [x for x in up_j if (rem_mask[x] & j) == 0]
    surps_j = [s for s in up_j if (rem_mask[s] & j).bit_count() >= 2]
    all_ok = True
    max_dd = 0
    dd_by_s: dict[int, int] = {}
    for s in surps_j:
        deg_s = (rem_mask[s] & j).bit_count()
        dd = [
            x
            for x in defs_j
            if x != s
            and (x & s) == s
            and not any(
                s2 != s and s2 != x and (s2 & s) == s and (x & s2) == s2
                for s2 in surps_j
            )
        ]
        dd_by_s[s] = len(dd)
        if len(dd) > max_dd:
            max_dd = len(dd)
        if len(dd) > deg_s - 1:
            all_ok = False
    return all_ok, max_dd, dd_by_s


def strict_descent_surplus_matching_size(
    j: int, up_j: list[int], rem_mask: dict[int, int]
) -> tuple[int, int]:
    """Computes maximum strictly-descending surplus assignment (s in surplus(j) with s < x,
    each s having capacity deg(s) - 1), instantiating
    two_mul_card_upperFilter_le_of_strictDescent_partial_assignment with D0 = deficit(j)."""
    defs_j = [x for x in up_j if (rem_mask[x] & j) == 0]
    surps_j = [s for s in up_j if (rem_mask[s] & j).bit_count() >= 2]
    adj: dict[int, list[int]] = {}
    slot_map: dict[tuple[int, int], int] = {}
    nxt = 0
    for x in defs_j:
        slots: list[int] = []
        for s in surps_j:
            if s != x and (x & s) == s:
                deg = (rem_mask[s] & j).bit_count()
                for sl in range(deg - 1):
                    key = (s, sl)
                    if key not in slot_map:
                        slot_map[key] = nxt
                        nxt += 1
                    slots.append(slot_map[key])
        adj[x] = slots
    return max_bipartite_matching(adj, defs_j), len(defs_j)


def verify_maximal_master_erase_bound(
    n: int, elems: list[int], rem_mask: dict[int, int], label: str
) -> tuple[int, int, int]:
    """Verifies:
    1. Exact Weighted Fiber Surplus Identity across all J in J(A):
       |bd(up(J))| + |deficit(J)| = |up(J)| + sum_{s in surplus(J)} (|boundaryLowerCovers(J, s)| - 1)
    2. Exact Deletion-Filter Sum Identity across all J in max(J(A)):
       |bd(up(J))| + |J| * |up(J)| = sum_{e in J} |{Z in A : J \\ {e} <= Z}|
    3. Global Deletion-Filter Master Inequality across all J in max(J(A)):
       - When |bd(up(J))| < |up(J)| (neg_bd_count), strictly J-avoiding candidates Q in Q_e
         (Q != J, |up(Q)| < |up(J)|) must non-tautologically compensate the deficit
         u_j - bd_cnt <= sum_{e in J} max(0, u_j - min_{Q in Q_e} |up(Q)|).
       - On every minimum-filter J* (|up(J*)| == min_up), tracks multi-deficit instances
         (|deficit(J*)| >= 2) and verifies weighted surplus excess >= |deficit(J*)|.
    Returns (len(max_jis), neg_bd_count, multi_def_argmin_count).
    """
    join_irreds = [s for s in elems if s != 0 and rem_mask[s].bit_count() == 1]
    require(len(join_irreds) >= 1, f"{label}: empty J(L)")
    singletons = [s for s in elems if s.bit_count() == 1]
    require(len(singletons) >= 1, f"{label}: missing accessible singleton")
    for sing in singletons:
        freq_sing = sum(1 for x in elems if (x & sing) == sing)
        require(
            len(elems) <= 2 * freq_sing,
            f"{label}: direct set-family singleton half-size bound failed at {sing}",
        )
    ups = {q: [x for x in elems if (x & q) == q] for q in join_irreds}
    up_sets = {q: set(ups[q]) for q in join_irreds}
    up_cnts = {q: len(ups[q]) for q in join_irreds}
    min_up = min(up_cnts.values())
    avoid_by_bit = [sum(1 for y in elems if not ((y >> e) & 1)) for e in range(n)]

    for q in join_irreds:
        up_q = ups[q]
        bd_q = 0
        def_q = 0
        excess_q = 0
        for x in up_q:
            deg = (rem_mask[x] & q).bit_count()
            bd_q += deg
            if deg == 0:
                def_q += 1
            elif deg >= 2:
                excess_q += deg - 1
        sdiff_one_q = 0
        non_bd_compl_q = 0
        non_bd_sdiff_sum_q = 0
        for y in elems:
            miss = (q & ~y).bit_count()
            if miss == 1:
                sdiff_one_q += 1
            elif miss >= 2:
                non_bd_compl_q += 1
                non_bd_sdiff_sum_q += miss
        sum_avoid_q = sum(avoid_by_bit[e] for e in range(n) if (q >> e) & 1)
        require(
            bd_q == sdiff_one_q,
            f"{label}: single-missing-element boundary characterization failed at {q}",
        )
        require(
            sum_avoid_q == bd_q + non_bd_sdiff_sum_q,
            f"{label}: three-way missing-element first-moment identity failed at {q}",
        )
        require(
            (len(elems) - len(up_q)) + non_bd_compl_q <= sum_avoid_q
            and sum_avoid_q
            <= (len(elems) - len(up_q)) + (q.bit_count() - 1) * non_bd_compl_q,
            f"{label}: single-element avoidance sandwich failed at {q}",
        )
        require(
            bd_q + def_q == len(up_q) + excess_q,
            f"{label}: weighted fiber surplus identity failed at {q}",
        )
        require(
            len(elems) + def_q == 2 * len(up_q) + excess_q + non_bd_compl_q,
            f"{label}: master exact half-size identity failed at {q}",
        )
        require(
            q.bit_count() - 1 <= non_bd_compl_q,
            f"{label}: antimatroid non-boundary complement chain bound failed at {q}",
        )

    max_jis = [
        j for j in join_irreds if not any(q != j and (q & j) == j for q in join_irreds)
    ]
    require(len(max_jis) >= 1, f"{label}: empty max(J(L))")

    neg_bd_count = 0
    multi_def_argmin_count = 0

    for j in max_jis:
        up_j = ups[j]
        u_j = len(up_j)
        bd_cnt = sum((rem_mask[x] & j).bit_count() for x in up_j)
        def_cnt = sum(1 for x in up_j if (rem_mask[x] & j) == 0)
        excess_cnt = sum(
            (rem_mask[x] & j).bit_count() - 1
            for x in up_j
            if (rem_mask[x] & j).bit_count() >= 2
        )
        bits_j = [e for e in range(n) if (j >> e) & 1]
        sum_erase = 0
        sum_phi = 0
        strict_q_compensation = 0
        for e in bits_j:
            er = j ^ (1 << e)
            sum_erase += sum(1 for z in elems if (z & er) == er)
            strict_qe = [q for q in join_irreds if ((q >> e) & 1) and (q & j) != j]
            if strict_qe:
                best_strict = min(up_cnts[q] for q in strict_qe)
                if best_strict < u_j:
                    strict_q_compensation += u_j - best_strict
            cands = strict_qe + [j]
            sum_phi += min(up_cnts[q] for q in cands)
        non_bd_compl_j = sum(1 for y in elems if (j & ~y).bit_count() >= 2)
        require(
            bd_cnt + len(bits_j) * u_j == sum_erase,
            f"{label}: deletion-filter sum identity failed at {j}",
        )
        require(
            u_j + sum_phi <= sum_erase + non_bd_compl_j,
            f"{label}: global deletion-filter + nonBoundaryCompl inequality failed at {j} "
            f"({u_j} + {sum_phi} > {sum_erase} + {non_bd_compl_j})",
        )
        if bd_cnt < u_j:
            if u_j > min_up:
                neg_bd_count += 1
                require(
                    u_j - bd_cnt <= strict_q_compensation,
                    f"{label}: non-argmin negative boundary surplus {bd_cnt - u_j} not compensated by strict Q_e",
                )
            else:
                require(
                    u_j - bd_cnt <= non_bd_compl_j,
                    f"{label}: argmin negative boundary surplus {bd_cnt - u_j} not compensated by nonBoundaryCompl",
                )
        if u_j == min_up:
            if def_cnt >= 2:
                multi_def_argmin_count += 1
            require(
                def_cnt <= excess_cnt + non_bd_compl_j and 2 * u_j <= len(elems),
                f"{label}: master surplus-excess + nonBoundaryCompl argmin check failed at {j}",
            )
            if len(bits_j) >= 2:
                sum_avoid_j = sum(avoid_by_bit[e] for e in bits_j)
                require(
                    (len(bits_j) - 1) * def_cnt + (len(elems) - u_j)
                    <= (len(bits_j) - 1) * excess_cnt + sum_avoid_j,
                    f"{label}: first-moment avoidance bound failed on argmin {j}",
                )
            matched_defs, total_defs = strict_descent_surplus_matching_size(j, up_j, rem_mask)
            require(
                matched_defs + non_bd_compl_j >= total_defs,
                f"{label}: partial strict-descent + nonBoundaryCompl assignment failed on argmin {j} "
                f"({matched_defs} + {non_bd_compl_j} < {total_defs})",
            )
            if total_defs > 0:
                defs_j = [x for x in up_j if (rem_mask[x] & j) == 0]
                up_j_set = up_sets[j]
                single_ok = any(
                    2 * len(up_j_set & up_sets[q])
                    + sum(1 for d in defs_j if (d & q) != q)
                    <= u_j
                    for q in join_irreds
                )
                if not single_ok:
                    surps_j = [x for x in up_j if (rem_mask[x] & j).bit_count() >= 2]
                    nbc_list_j = [y for y in elems if (j & ~y).bit_count() >= 2]
                    cap_targets_j = surps_j + nbc_list_j
                    max_other = [
                        q
                        for q in join_irreds
                        if q != j and not any(w != q and (w & q) == q for w in join_irreds)
                    ]
                    mu_max = max(
                        max(
                            (sum(1 for q in max_other if (z & q) == q) for z in cap_targets_j),
                            default=1,
                        ),
                        1,
                    )
                    require(
                        len(max_other) >= 1
                        and mu_max * len(defs_j)
                        + 2 * sum(len(up_j_set & up_sets[q]) for q in max_other)
                        <= len(max_other) * u_j
                        + sum(sum(1 for d in defs_j if (d & q) == q) for q in max_other),
                        f"{label}: both single-witness and multiplicity-bounded witness cover failed on argmin {j}",
                    )
    return len(max_jis), neg_bd_count, multi_def_argmin_count


def verify_argmin_order_lowering_matching(
    n: int, elems: list[int], rem_mask: dict[int, int], label: str
) -> None:
    join_irreds = [s for s in elems if s != 0 and rem_mask[s].bit_count() == 1]
    require(len(join_irreds) >= 1, f"{label}: empty J(L)")
    ups = {j: [x for x in elems if (x & j) == j] for j in join_irreds}
    min_up = min(len(ups[j]) for j in join_irreds)
    for j in join_irreds:
        if len(ups[j]) == min_up:
            up_j = ups[j]
            bd_cnt = sum((rem_mask[x] & j).bit_count() for x in up_j)
            require(
                bd_cnt >= len(up_j),
                f"{label}: minimum-filter J failed |bd| >= |up| ({bd_cnt} < {len(up_j)})",
            )
            b_nodes: set[int] = set()
            for x in up_j:
                rm = rem_mask[x] & j
                for e in range(n):
                    if (rm >> e) & 1:
                        b_nodes.add(x ^ (1 << e))
            b_list = sorted(b_nodes)
            adj = {x: [y for y in b_list if (x & y) == y] for x in up_j}
            m_sz = max_bipartite_matching(adj, up_j)
            require(
                m_sz == len(up_j),
                f"{label}: order-lowering matching size {m_sz} < |up(J*)| = {len(up_j)}",
            )


def verify_z3_dl_obstruction_and_boundary_cert(
    tamper_dl: bool = False,
    tamper_boundary: bool = False,
    tamper_union: bool = False,
) -> None:
    base_rules = [[0, 72, 144], [4, 13, 64, 328], [258, 17]]
    n = 9
    rules = [
        [shift_z3_mask(cl, g, 3) for cl in base_rules[t]]
        for g in range(3)
        for t in range(3)
    ]
    elems_opt = generate_reachable_sets(n, rules)
    require(elems_opt is not None, "Z3-109: reachability failed")
    elems = elems_opt if elems_opt is not None else []
    if tamper_union:
        elems = [x for x in elems if x != elems[-1]]
    rem_mask = verify_is_antimatroid(n, elems, "Z3-109")
    require(len(elems) == 109, f"Z3-109: expected 109 feasible sets, got {len(elems)}")

    join_irreds = [s for s in elems if s != 0 and rem_mask[s].bit_count() == 1]
    require(
        len(join_irreds) == 15,
        f"Z3-109: expected 15 join-irreducibles, got {len(join_irreds)}",
    )

    # Verify Joshi-Waphare Theorem 1.3(A) & (B) both fail on Z3-109 (1' = top AND no pair P, Q in J(L) joins to top)
    jw_one_prime = 0
    for q in join_irreds:
        jw_one_prime |= q ^ rem_mask[q]
    require(
        jw_one_prime == elems[-1]
        and all((p | q) != elems[-1] for p in join_irreds for q in join_irreds),
        f"Z3-109: expected Joshi-Waphare 1' == top and P | Q != top, got {jw_one_prime}",
    )

    dl_count = 0
    positive_ranks: list[int] = []
    positive_surpluses: list[int] = []
    required_surplus = 9 if tamper_boundary else 8
    j_stats: list[tuple[int, int, int]] = []

    for j in join_irreds:
        up_sets = [x for x in elems if (x & j) == j]
        up_cnt = len(up_sets)
        bd_cnt = sum((rem_mask[x] & j).bit_count() for x in up_sets)
        def_cnt = sum(1 for x in up_sets if (rem_mask[x] & j) == 0)
        j_stats.append((up_cnt, def_cnt, j))
        if def_cnt == 0:
            dl_count += 1
        if bd_cnt >= up_cnt:
            positive_ranks.append(j.bit_count())
            positive_surpluses.append(bd_cnt - up_cnt)
            require(
                2 * up_cnt <= len(elems),
                f"Z3-109: boundary-cover soundness violated for {j}",
            )

    if tamper_dl:
        require(dl_count > 0, "Z3-109 tampered check: expected nonempty J(L) intersect D(L)")
    require(
        dl_count == 0,
        f"Z3-109: expected J(L) intersect D(L) = empty, found {dl_count}",
    )
    require(
        len(positive_surpluses) == 6,
        f"Z3-109: expected 6 boundary-cover certified join-irreducibles, got {len(positive_surpluses)}",
    )
    require(
        positive_ranks == [4, 4, 4, 4, 4, 4],
        f"Z3-109: expected all 6 certified join-irreducibles to have rank 4, got {positive_ranks}",
    )
    require(
        sorted(positive_surpluses) == [5, 5, 5, 8, 8, 8],
        f"Z3-109: expected exact sorted surpluses [5, 5, 5, 8, 8, 8], got {sorted(positive_surpluses)}",
    )

    # Verify the 3 minimum-filter elements (|up| = 19) all have |deficitUpperFilter J*| = 1
    # (directly instantiating two_mul_card_upperFilter_le_of_min_upperFilter_of_card_deficit_le_one)
    min_up = min(u for u, _, _ in j_stats)
    argmin_defs = [d for u, d, _ in j_stats if u == min_up]
    require(
        min_up == 19 and argmin_defs == [1, 1, 1],
        f"Z3-109: expected 3 minimum-filter elements (|up|=19) with |deficit|=1, got {min_up}, {argmin_defs}",
    )

    max_surplus = max(positive_surpluses)
    require(
        max_surplus >= required_surplus,
        f"Z3-109: max boundary surplus {max_surplus} below required {required_surplus}",
    )
    _, neg109, _ = verify_maximal_master_erase_bound(n, elems, rem_mask, "Z3-109")
    require(neg109 == 0, f"Z3-109: unexpected neg_bd on max(J): {neg109}")
    verify_argmin_order_lowering_matching(n, elems, rem_mask, "Z3-109")


def verify_universal_max_nonatom_witnesses() -> tuple[int, int]:
    total_neg_bd = 0
    total_mdef_argmin = 0

    # 1. CrossGate-19: non-planar breadth-3 witness with 1' = top and |max(J(L) \ A(L))| = 2,
    # where BOTH maximal non-atoms belong to D(L) (illustrating universal D(L) membership).
    rules5 = [
        [0],
        [0],
        [1 << 0, 1 << 3],
        [(1 << 1) | (1 << 4), 1 << 2],
        [0],
    ]
    elems19 = generate_reachable_sets(5, rules5)
    require(elems19 is not None, "CrossGate-19: reachability failed")
    el19 = elems19 if elems19 is not None else []
    rem19 = verify_is_antimatroid(5, el19, "CrossGate-19")
    require(len(el19) == 19, f"CrossGate-19: expected 19 sets, got {len(el19)}")

    atom_bits = [0, 1, 4]
    for mask3 in range(8):
        s = 0
        for idx, b in enumerate(atom_bits):
            if (mask3 >> idx) & 1:
                s |= 1 << b
        require(s in el19, "CrossGate-19: missing 2^3 Boolean sublattice element")

    jis19 = [s for s in el19 if s != 0 and rem19[s].bit_count() == 1]
    na19 = [s for s in jis19 if s.bit_count() > 1]
    max_na19 = [m for m in na19 if not any(q != m and (q & m) == m for q in na19)]
    require(len(na19) == 4 and len(max_na19) == 2, "CrossGate-19: unexpected non-atom counts")

    jw19 = 0
    for q in jis19:
        jw19 |= q ^ rem19[q]
    require(jw19 == el19[-1], "CrossGate-19: expected 1' == top")

    up_sizes: list[int] = []
    for m in max_na19:
        up_m = [x for x in el19 if (x & m) == m]
        require(all((rem19[x] & m) != 0 for x in up_m), "CrossGate-19: m must lie in D(L)")
        up_sizes.append(len(up_m))
    require(sorted(up_sizes) == [2, 4], f"CrossGate-19: expected filter sizes [2, 4], got {up_sizes}")
    verify_maximal_master_erase_bound(5, el19, rem19, "CrossGate-19")
    verify_argmin_order_lowering_matching(5, el19, rem19, "CrossGate-19")

    # 2. ChainBlowup-28: n = 9, |L| = 28, |max(J(L) \ A(L))| = 3, where {0, 2} in max(J(L) \ A(L))
    # simultaneously fails D(L) AND has |up({0, 2})| = 17 > 28/2 (sharpness of <= 2 for BOTH
    # universal conclusions of mem_dl_and_two_mul_card_upperFilter_le_of_card_maxNonAtoms_le_two).
    rules9 = [
        [0],
        [0],
        [1 << 0, 1 << 1],
        [(1 << 0) | (1 << 1)],
        [1 << 3],
        [1 << 4],
        [(1 << 1) | (1 << 2)],
        [1 << 6],
        [1 << 7],
    ]
    elems28 = generate_reachable_sets(9, rules9)
    require(elems28 is not None, "ChainBlowup-28: reachability failed")
    el28 = elems28 if elems28 is not None else []
    rem28 = verify_is_antimatroid(9, el28, "ChainBlowup-28")
    require(len(el28) == 28, f"ChainBlowup-28: expected 28 sets, got {len(el28)}")
    jis28 = [s for s in el28 if s != 0 and rem28[s].bit_count() == 1]
    na28 = [s for s in jis28 if s.bit_count() > 1]
    max_na28 = [m for m in na28 if not any(q != m and (q & m) == m for q in na28)]
    require(
        len(max_na28) == 3,
        f"ChainBlowup-28: expected |max(J(L) \\ A(L))| = 3, got {len(max_na28)}",
    )
    j_target = (1 << 0) | (1 << 2)
    require(j_target in max_na28, "ChainBlowup-28: {0, 2} must be in max(J(L) \\ A(L))")
    up_target = [x for x in el28 if (x & j_target) == j_target]
    in_dl28 = all((rem28[x] & j_target) != 0 for x in up_target)
    require(
        (not in_dl28) and len(up_target) == 17 and 2 * len(up_target) > len(el28),
        "ChainBlowup-28: expected {0, 2} to fail both D(L) and 2 * |up| <= |L| (17/28)",
    )
    _, neg28, mdef28 = verify_maximal_master_erase_bound(9, el28, rem28, "ChainBlowup-28")
    require(neg28 == 1, f"ChainBlowup-28: expected 1 negative-surplus maximal J, got {neg28}")
    total_neg_bd += neg28
    total_mdef_argmin += mdef28
    verify_argmin_order_lowering_matching(9, el28, rem28, "ChainBlowup-28")

    # 3. Locker-251: all maximum-rank join-irreducibles fail D(L), and unique argmin J* = 0b1111
    # has |deficitUpperFilter J*| = 1 (certified by two_mul_card_upperFilter_le_of_min_upperFilter_of_card_deficit_le_one).
    rules11 = [
        [0],
        [1 << 0, 1 << 4],
        [1 << 1, 1 << 5],
        [1 << 2, 1 << 6],
        [0],
        [0],
        [0],
        [(1 << 4) | (1 << 0)],
        [(1 << 4) | (1 << 1)],
        [(1 << 5) | (1 << 2)],
        [(1 << 6) | (1 << 3)],
    ]
    elems251 = generate_reachable_sets(11, rules11)
    require(elems251 is not None, "Locker-251: reachability failed")
    el251 = elems251 if elems251 is not None else []
    rem251 = verify_is_antimatroid(11, el251, "Locker-251")
    require(len(el251) == 251, f"Locker-251: expected 251 sets, got {len(el251)}")
    jis251 = [s for s in el251 if s != 0 and rem251[s].bit_count() == 1]
    max_rk = max(j.bit_count() for j in jis251)
    top_j = [j for j in jis251 if j.bit_count() == max_rk]
    require(max_rk == 4 and len(top_j) == 2, "Locker-251: expected 2 rank-4 join-irreducibles")
    for j in top_j:
        up_j = [x for x in el251 if (x & j) == j]
        def_cnt = sum(1 for x in up_j if (rem251[x] & j) == 0)
        bd_cnt = sum((rem251[x] & j).bit_count() for x in up_j)
        require(def_cnt >= 1, "Locker-251: top-rank J unexpectedly in D(L)")
        require(bd_cnt > len(up_j), "Locker-251: boundary-cover surplus failed on top-rank J")
    j_min251 = 0b1111
    ups251 = {j: [x for x in el251 if (x & j) == j] for j in jis251}
    min_up251 = min(len(ups251[j]) for j in jis251)
    argmins251 = [j for j in jis251 if len(ups251[j]) == min_up251]
    require(
        argmins251 == [j_min251],
        f"Locker-251: expected unique minimum-filter [0b1111], got {argmins251}",
    )
    def_min251 = sum(1 for x in ups251[j_min251] if (rem251[x] & j_min251) == 0)
    require(def_min251 == 1, f"Locker-251: expected |deficit(0b1111)| = 1, got {def_min251}")
    verify_maximal_master_erase_bound(11, el251, rem251, "Locker-251")
    verify_argmin_order_lowering_matching(11, el251, rem251, "Locker-251")

    # 4. Relay-186 (11-element ground set): separates global boundary surplus & the Deletion-Filter
    # Master Inequality from lower-ideal order-lowering matching.
    # On maximal join-irreducible J_chain = {a1..a5} (|up| = 20), multiple deficits share surplus
    # witnesses inside the t-avoiding lower ideal (7 boundary covers on 10 t-avoiding sets,
    # restricting global order-lowering matching to 17 < 20), yet global boundary covers total
    # 44 (+24 global surplus), the unique argmin is J* = {a1..a4, b, c1, c2} (|up| = 8, bd = 20,
    # +12 surplus), and ALL 7 maximal join-irreducibles satisfy the Master Inequality.
    rules_relay = [
        [0],
        [1 << 0, 1 << 6],
        [1 << 1, 1 << 6],
        [1 << 2, 1 << 6],
        [1 << 3, 1 << 5],
        [0],
        [0],
        [(1 << 5) | (1 << 3)],
        [1 << 7],
        [(1 << 5) | (1 << 4)],
        [1 << 9],
    ]
    elems186 = generate_reachable_sets(11, rules_relay)
    require(elems186 is not None, "Relay-186: reachability failed")
    el186 = elems186 if elems186 is not None else []
    rem186 = verify_is_antimatroid(11, el186, "Relay-186")
    require(len(el186) == 186, f"Relay-186: expected 186 sets, got {len(el186)}")
    jis186 = [s for s in el186 if s != 0 and rem186[s].bit_count() == 1]
    require(len(jis186) == 18, f"Relay-186: expected 18 join-irreducibles, got {len(jis186)}")
    max_jis186 = [j for j in jis186 if not any(q != j and (q & j) == j for q in jis186)]
    j_chain186 = 0b11111
    require(j_chain186 in max_jis186, "Relay-186: J_chain must be maximal in J(L)")
    up_chain186 = [x for x in el186 if (x & j_chain186) == j_chain186]
    t_bit186 = 1 << 6
    up_no_t186 = [x for x in up_chain186 if not (x & t_bit186)]
    bd_no_t186 = sum((rem186[x] & j_chain186).bit_count() for x in up_no_t186)
    bd_chain186 = sum((rem186[x] & j_chain186).bit_count() for x in up_chain186)
    b_nodes186: set[int] = set()
    for x in up_chain186:
        rm = rem186[x] & j_chain186
        for e in range(11):
            if (rm >> e) & 1:
                b_nodes186.add(x ^ (1 << e))
    b_list186 = sorted(b_nodes186)
    adj186 = {x: [y for y in b_list186 if (x & y) == y] for x in up_chain186}
    m_chain186 = max_bipartite_matching(adj186, up_chain186)
    require(
        len(up_chain186) == 20
        and len(up_no_t186) == 10
        and bd_no_t186 == 7
        and m_chain186 == 17
        and bd_chain186 == 44,
        f"Relay-186: unexpected J_chain stats up={len(up_chain186)} no_t={len(up_no_t186)} "
        f"bd_no_t={bd_no_t186} match={m_chain186} bd={bd_chain186}",
    )
    j_star186 = 0b01111 | (1 << 5) | (1 << 7) | (1 << 8)
    ups186 = {j: [x for x in el186 if (x & j) == j] for j in jis186}
    min_up186 = min(len(ups186[j]) for j in jis186)
    argmins186 = [j for j in jis186 if len(ups186[j]) == min_up186]
    bd_star186 = sum((rem186[x] & j_star186).bit_count() for x in ups186[j_star186])
    ok_chain186, _, dd_map_chain186 = direct_deficits_stats(j_chain186, up_chain186, rem186)
    ok_star186, max_dd_star186, _ = direct_deficits_stats(j_star186, ups186[j_star186], rem186)
    require(
        (not ok_chain186)
        and dd_map_chain186.get(0b111111, 0) == 4
        and ok_star186
        and max_dd_star186 == 0,
        f"Relay-186: expected directDeficits overflow 4 > 1 at 0b111111 on J_chain, got {dd_map_chain186.get(0b111111, 0)}",
    )
    require(
        argmins186 == [j_star186] and min_up186 == 8 and bd_star186 == 20,
        f"Relay-186: unexpected argmin stats {argmins186}, min_up={min_up186}, bd={bd_star186}",
    )
    max_cnt186, neg186, mdef186 = verify_maximal_master_erase_bound(11, el186, rem186, "Relay-186")
    require(
        max_cnt186 == 7 and neg186 == 1 and mdef186 == 0,
        f"Relay-186: unexpected summary ({max_cnt186}, {neg186}, {mdef186})",
    )
    total_neg_bd += neg186
    total_mdef_argmin += mdef186
    verify_argmin_order_lowering_matching(11, el186, rem186, "Relay-186")

    # 5. TwinLock-15 (6-element ground set, |L| = 15): establishes sharpness of |deficit(j)| <= 1
    # for the boundary-cover inequality |up(j)| <= |bd(up(j))| on max(J(L)), while nonBoundaryCompl
    # slack (2 >= |J| - 1 = 1) still certifies the half-size bound 2 * 7 = 14 <= 15 via
    # two_mul_card_upperFilter_antimatroid_le_of_maximal_of_card_deficit_le_max.
    rules_tl = [[0], [0], [1, 2], [6], [3], [8]]
    elems15 = generate_reachable_sets(6, rules_tl)
    require(elems15 is not None, "TwinLock-15: reachability failed")
    el15 = elems15 if elems15 is not None else []
    rem15 = verify_is_antimatroid(6, el15, "TwinLock-15")
    require(len(el15) == 15, f"TwinLock-15: expected 15 sets, got {len(el15)}")
    j_tl = (1 << 0) | (1 << 2)
    jis15 = [s for s in el15 if s != 0 and rem15[s].bit_count() == 1]
    max_jis15 = [j for j in jis15 if not any(q != j and (q & j) == j for q in jis15)]
    up_tl = [x for x in el15 if (x & j_tl) == j_tl]
    def_tl = sum(1 for x in up_tl if (rem15[x] & j_tl) == 0)
    bd_tl = sum((rem15[x] & j_tl).bit_count() for x in up_tl)
    non_bd_tl = sum(1 for y in el15 if (j_tl & ~y).bit_count() >= 2)
    matched_tl, total_tl = strict_descent_surplus_matching_size(j_tl, up_tl, rem15)
    defs_tl_list = [x for x in up_tl if (rem15[x] & j_tl) == 0]
    surps_tl_list = [
        (s, (rem15[s] & j_tl).bit_count() - 1)
        for s in up_tl
        if (rem15[s] & j_tl).bit_count() >= 2
    ]
    for sub_mask in range(1 << len(defs_tl_list)):
        sub_defs = [
            defs_tl_list[idx]
            for idx in range(len(defs_tl_list))
            if (sub_mask >> idx) & 1
        ]
        cap_below = sum(
            exc
            for s, exc in surps_tl_list
            if any(s != x and (x & s) == s for x in sub_defs)
        )
        require(
            len(sub_defs) <= cap_below + non_bd_tl,
            f"TwinLock-15: Hall deficiency + nonBoundaryCompl inequality failed at mask {sub_mask}",
        )
    require(
        j_tl in max_jis15
        and len(up_tl) == 7
        and bd_tl == 6
        and def_tl == 2
        and matched_tl == 1
        and total_tl == 2
        and non_bd_tl == 2
        and 2 * len(up_tl) <= len(el15),
        f"TwinLock-15: unexpected J={j_tl} stats up={len(up_tl)} bd={bd_tl} def={def_tl} matched={matched_tl}",
    )
    _, neg15, mdef15 = verify_maximal_master_erase_bound(6, el15, rem15, "TwinLock-15")
    require(neg15 == 1, f"TwinLock-15: expected 1 negative-surplus maximal J, got {neg15}")
    total_neg_bd += neg15
    total_mdef_argmin += mdef15
    verify_argmin_order_lowering_matching(6, el15, rem15, "TwinLock-15")

    # 5b. TwinLockLift-45 (8-element ground set, |L| = 45): non-vacuous instantiation of BOTH
    # two_mul_card_upperFilter_le_of_large_subset_hall_surplus_add_nonBoundaryCompl and
    # two_mul_card_upperFilter_le_of_lowerSet_hall_surplus_add_nonBoundaryCompl on J = {0, 2} in max(J(L)):
    # |up(J)| = 22 (2 * 22 = 44 <= 45), |nonBoundaryCompl(J)| = 2 (threshold 2 + |nonBoundaryCompl| = 4),
    # |deficit(J)| = 5 >= 4 (6 large subsets reduced to 2 large downward-closed deficit order ideals),
    # pure strict-descent surplus matching fails (4/5 < 5), and nonBoundaryCompl-compensated Hall routing succeeds (4 + 2 = 6 >= 5).
    rules_tll = [[0], [0], [1, 2], [6], [1, 4], [1, 4], [3 | (1 << 4)], [3 | (1 << 5)]]
    el45_opt = generate_reachable_sets(8, rules_tll)
    require(el45_opt is not None, "TwinLockLift-45: reachability failed")
    el45 = el45_opt if el45_opt is not None else []
    rem45 = verify_is_antimatroid(8, el45, "TwinLockLift-45")
    jis45 = [s for s in el45 if s != 0 and rem45[s].bit_count() == 1]
    max_jis45 = [j for j in jis45 if not any(q != j and (q & j) == j for q in jis45)]
    up_tll = [x for x in el45 if (x & j_tl) == j_tl]
    defs_tll = [x for x in up_tll if (rem45[x] & j_tl) == 0]
    surps_tll = [
        (s, (rem45[s] & j_tl).bit_count() - 1)
        for s in up_tll
        if (rem45[s] & j_tl).bit_count() >= 2
    ]
    non_bd_tll = sum(1 for y in el45 if (j_tl & ~y).bit_count() >= 2)
    matched_tll, total_tll = strict_descent_surplus_matching_size(j_tl, up_tll, rem45)
    large_tll = 0
    large_lower_tll = 0
    for sub_mask in range(1 << len(defs_tll)):
        sub_defs = [
            defs_tll[idx] for idx in range(len(defs_tll)) if (sub_mask >> idx) & 1
        ]
        cap_below = sum(
            exc
            for s, exc in surps_tll
            if any(s != x and (x & s) == s for x in sub_defs)
        )
        require(
            len(sub_defs) <= cap_below + non_bd_tll,
            f"TwinLockLift-45: Hall deficiency + nonBoundaryCompl failed at mask {sub_mask}",
        )
        if len(sub_defs) >= 2 + non_bd_tll:
            large_tll += 1
            if all(z in sub_defs for x in sub_defs for z in defs_tll if (x & z) == z):
                large_lower_tll += 1
    require(
        len(el45) == 45
        and j_tl in max_jis45
        and len(up_tll) == 22
        and 2 * len(up_tll) <= len(el45)
        and non_bd_tll == 2
        and total_tll == 5
        and matched_tll == 4
        and large_tll == 6
        and large_lower_tll == 2,
        f"TwinLockLift-45: unexpected stats |L|={len(el45)} up={len(up_tll)} matched={matched_tll}/{total_tll} "
        f"large={large_tll} lower={large_lower_tll}",
    )
    _, neg45, mdef45 = verify_maximal_master_erase_bound(8, el45, rem45, "TwinLockLift-45")
    require(neg45 == 1, f"TwinLockLift-45: expected 1 negative-surplus maximal J, got {neg45}")
    total_neg_bd += neg45
    total_mdef_argmin += mdef45
    verify_argmin_order_lowering_matching(8, el45, rem45, "TwinLockLift-45")

    # 6. TwinZ3-1513 & MeetSepZ3-1841 (12-element Z3-symmetric twin-orbit lifts of Z3-109):
    # - TwinZ3-1513 (|L| = 1513, |J(L)| = 30): J(L) intersect D(L) = empty, 1' = top, AND all 6
    #   minimum-filter elements (|up(J*)| = 190) have |deficit(J*)| = 3 >= 2 (multi-deficit beyond
    #   D(L), beyond 1', and beyond |deficit| <= 1, certified by weighted surplus excess).
    # - MeetSepZ3-1841 (|L| = 1841, |J(L)| = 33): all 6 minimum-filter elements (|up(J*)| = 200)
    #   have |deficit(J*)| = 2 with pairwise meet-separated deficits (no surplus s <= x1 & x2),
    #   directly instantiating two_mul_card_upperFilter_le_of_min_upperFilter_of_pairwise_inf_not_ge_surplus.
    base109 = [[0, 72, 144], [4, 13, 64, 328], [258, 17]]
    rules9_z3 = [
        [shift_z3_mask(cl, g, 3) for cl in base109[t]]
        for g in range(3)
        for t in range(3)
    ]
    rules_twin12: list[list[int]] = []
    for i in range(9):
        cls12: list[int] = []
        for cl in rules9_z3[i]:
            opts = [0]
            for b in range(9):
                if (cl >> b) & 1:
                    if b % 3 == 0:
                        g = b // 3
                        opts = [o | (1 << b) for o in opts] + [o | (1 << (9 + g)) for o in opts]
                    else:
                        opts = [o | (1 << b) for o in opts]
            for o in opts:
                if o not in cls12:
                    cls12.append(o)
        rules_twin12.append(cls12)
    for g in range(3):
        rules_twin12.append(list(rules_twin12[3 * g]))

    el1513_opt = generate_reachable_sets(12, rules_twin12)
    require(el1513_opt is not None, "TwinZ3-1513: reachability failed")
    el1513 = el1513_opt if el1513_opt is not None else []
    rem1513 = verify_is_antimatroid(12, el1513, "TwinZ3-1513")
    jis1513 = [s for s in el1513 if s != 0 and rem1513[s].bit_count() == 1]
    ups1513 = {q: [x for x in el1513 if (x & q) == q] for q in jis1513}
    dl1513 = sum(1 for q in jis1513 if all((rem1513[x] & q) != 0 for x in ups1513[q]))
    jw1513 = 0
    for q in jis1513:
        jw1513 |= q ^ rem1513[q]
    min_u1513 = min(len(ups1513[q]) for q in jis1513)
    argmins1513 = [q for q in jis1513 if len(ups1513[q]) == min_u1513]
    arg_rks1513 = [q.bit_count() for q in argmins1513]
    arg_defs1513 = [
        sum(1 for x in ups1513[q] if (rem1513[x] & q) == 0) for q in argmins1513
    ]
    arg_dd1513 = [
        direct_deficits_stats(q, ups1513[q], rem1513)[:2] for q in argmins1513
    ]
    require(
        len(el1513) == 1513
        and len(jis1513) == 30
        and dl1513 == 0
        and jw1513 == el1513[-1]
        and all((p | q) != el1513[-1] for p in jis1513 for q in jis1513)
        and min_u1513 == 190
        and arg_rks1513 == [4, 4, 4, 4, 4, 4]
        and arg_defs1513 == [3, 3, 3, 3, 3, 3]
        and arg_dd1513 == [(True, 1)] * 6,
        f"TwinZ3-1513: unexpected stats |L|={len(el1513)} dl={dl1513} rks={arg_rks1513} dd={arg_dd1513}",
    )
    _, neg1513, mdef1513 = verify_maximal_master_erase_bound(12, el1513, rem1513, "TwinZ3-1513")
    require(mdef1513 == 6, f"TwinZ3-1513: expected 6 multi-deficit argmins, got {mdef1513}")
    total_neg_bd += neg1513
    total_mdef_argmin += mdef1513
    verify_argmin_order_lowering_matching(12, el1513, rem1513, "TwinZ3-1513")

    rules_msep12 = [list(c) for c in rules_twin12]
    for g in range(3):
        pair_mask = (1 << (3 * g)) | (1 << (9 + g))
        tgt = ((1 + g) % 3) * 3 + 2
        rules_msep12[tgt].append(pair_mask)
    el1841_opt = generate_reachable_sets(12, rules_msep12)
    require(el1841_opt is not None, "MeetSepZ3-1841: reachability failed")
    el1841 = el1841_opt if el1841_opt is not None else []
    rem1841 = verify_is_antimatroid(12, el1841, "MeetSepZ3-1841")
    jis1841 = [s for s in el1841 if s != 0 and rem1841[s].bit_count() == 1]
    ups1841 = {q: [x for x in el1841 if (x & q) == q] for q in jis1841}
    dl1841_ups = sorted(
        len(ups1841[q])
        for q in jis1841
        if all((rem1841[x] & q) != 0 for x in ups1841[q])
    )
    jw1841 = 0
    for q in jis1841:
        jw1841 |= q ^ rem1841[q]
    min_u1841 = min(len(ups1841[q]) for q in jis1841)
    argmins1841 = [q for q in jis1841 if len(ups1841[q]) == min_u1841]
    require(
        len(el1841) == 1841
        and len(jis1841) == 33
        and jw1841 == el1841[-1]
        and dl1841_ups == [320, 320, 320]
        and min_u1841 == 200
        and len(argmins1841) == 6,
        f"MeetSepZ3-1841: unexpected stats |L|={len(el1841)} |J|={len(jis1841)} dl={dl1841_ups}",
    )
    for q in argmins1841:
        ds = [x for x in ups1841[q] if (rem1841[x] & q) == 0]
        surps = [x for x in ups1841[q] if (rem1841[x] & q).bit_count() >= 2]
        require(len(ds) == 2, f"MeetSepZ3-1841: expected 2 deficits at {q}, got {len(ds)}")
        for i1 in range(len(ds)):
            for i2 in range(i1 + 1, len(ds)):
                mt = ds[i1] & ds[i2]
                require(
                    all((mt & s) != s for s in surps),
                    f"MeetSepZ3-1841: deficits not meet-separated at {q}",
                )
    _, neg1841, mdef1841 = verify_maximal_master_erase_bound(12, el1841, rem1841, "MeetSepZ3-1841")
    require(mdef1841 == 6, f"MeetSepZ3-1841: expected 6 multi-deficit argmins, got {mdef1841}")
    total_neg_bd += neg1841
    total_mdef_argmin += mdef1841
    verify_argmin_order_lowering_matching(12, el1841, rem1841, "MeetSepZ3-1841")

    # 7. LockerBlowup-2897 (16-element ground set: m = 5, k = 3, |L| = 2897):
    # Counterexample to local pointwise directDeficits capacity (and |deficit(J*)| <= max(2, |J*|))
    # on a unique minimum-filter element J* = {a1..a5} (|J*| = 5, |up(J*)| = 459, |deficit(J*)| = 7):
    # surplus s* = J* U {b2..b5, c3..c5} has deg(s*) = 2 (excess 1) and |directDeficits(J*, s*)| = 7 > 1,
    # yet each deficit x_D also lies above an incomparable private surplus w_D = (s* \\ {c3}) U D,
    # yielding a full 7/7 strict-descent surplus assignment (two_mul_card_upperFilter_le_of_strictDescent_partial_assignment)
    # AND double-avoidance certification 7 <= 1 + 164 (two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_of_card_deficit_le_one_add_avoid_two).
    m_lb, k_lb = 5, 3
    n_lb = 3 * m_lb - 2 + k_lb
    rules_lb: list[list[int]] = [[] for _ in range(n_lb)]
    rules_lb[0] = [0]
    for i in range(2, m_lb + 1):
        b_idx = m_lb + (i - 2)
        a_idx = i - 1
        c_idx = 2 * m_lb - 1 + (i - 2)
        rules_lb[b_idx] = [0]
        rules_lb[a_idx] = [1 << (i - 2), 1 << b_idx]
        rules_lb[c_idx] = [(1 << a_idx) | (1 << b_idx)]
    for j_d in range(k_lb):
        rules_lb[3 * m_lb - 2 + j_d] = [(1 << 0) | (1 << m_lb)]
    el2897_opt = generate_reachable_sets(n_lb, rules_lb)
    require(el2897_opt is not None, "LockerBlowup-2897: reachability failed")
    el2897 = el2897_opt if el2897_opt is not None else []
    rem2897 = verify_is_antimatroid(n_lb, el2897, "LockerBlowup-2897")
    jis2897 = [s for s in el2897 if s != 0 and rem2897[s].bit_count() == 1]
    ups2897 = {q: [x for x in el2897 if (x & q) == q] for q in jis2897}
    j_lb = (1 << m_lb) - 1
    min_u2897 = min(len(ups2897[q]) for q in jis2897)
    argmins2897 = [q for q in jis2897 if len(ups2897[q]) == min_u2897]
    s_star_lb = (
        j_lb
        | sum(1 << (m_lb + i - 2) for i in range(2, m_lb + 1))
        | sum(1 << (2 * m_lb - 1 + i - 2) for i in range(3, m_lb + 1))
    )
    ok_lb, _, dd_map_lb = direct_deficits_stats(j_lb, ups2897[j_lb], rem2897)
    def_lb = sum(1 for x in ups2897[j_lb] if (rem2897[x] & j_lb) == 0)
    avoid_a1_a5 = sum(
        1 for y in el2897 if not (y & (1 << 0)) and not (y & (1 << (m_lb - 1)))
    )
    require(
        len(el2897) == 2897
        and argmins2897 == [j_lb]
        and min_u2897 == 459
        and def_lb == 7
        and (not ok_lb)
        and dd_map_lb.get(s_star_lb, 0) == 7
        and avoid_a1_a5 == 164
        and def_lb <= 1 + avoid_a1_a5,
        f"LockerBlowup-2897: unexpected stats |L|={len(el2897)} argmins={argmins2897} "
        f"def={def_lb} ok_lb={ok_lb} dd={dd_map_lb.get(s_star_lb, 0)} avoid={avoid_a1_a5}",
    )
    _, neg2897, mdef2897 = verify_maximal_master_erase_bound(
        n_lb, el2897, rem2897, "LockerBlowup-2897"
    )
    require(mdef2897 == 1, f"LockerBlowup-2897: expected 1 multi-deficit argmin, got {mdef2897}")
    # Verify subset-by-subset Hall downward surplus-capacity inequality across all 2^7 subsets of deficit(J*):
    defs_lb_list = [x for x in ups2897[j_lb] if (rem2897[x] & j_lb) == 0]
    surps_lb_list = [
        (s, (rem2897[s] & j_lb).bit_count() - 1)
        for s in ups2897[j_lb]
        if (rem2897[s] & j_lb).bit_count() >= 2
    ]
    for sub_mask in range(1 << len(defs_lb_list)):
        sub_defs = [
            defs_lb_list[idx]
            for idx in range(len(defs_lb_list))
            if (sub_mask >> idx) & 1
        ]
        cap_below = sum(
            exc
            for s, exc in surps_lb_list
            if any(s != x and (x & s) == s for x in sub_defs)
        )
        require(
            len(sub_defs) <= cap_below,
            f"LockerBlowup-2897: Hall downward surplus-capacity failed at mask {sub_mask}",
        )
    total_neg_bd += neg2897
    total_mdef_argmin += mdef2897
    verify_argmin_order_lowering_matching(n_lb, el2897, rem2897, "LockerBlowup-2897")

    # 8. TopLockZ3-729 (n = 12, |L| = 729) & TopLockZ3-5473 (n = 15, |L| = 5473):
    # Z3-symmetric top-locker twin/triple lifts of Z3-109 that simultaneously satisfy
    # J(L) intersect D(L) = empty and 1' = top while refuting BOTH pure strict-descent surplus
    # matching (1/3 < 3 and 1/7 < 7), order-lowering matching (130/132 and 970/976), AND local
    # directDeficits capacity (3 > 1 and 7 > 1) on all minimum-filter argmins (and |deficit(J*)| = 7 > 4
    # = max(2, |J*|) on TopLockZ3-5473) — proving that partial strict-descent + nonBoundaryCompl
    # slack (exists_strictDescent_partial_assignment_iff_hall_nonBoundaryCompl) and global
    # incomparable surplus / witness-cover minimality (two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_witness_cover)
    # strictly expand coverage on minimum-filter argmins beyond pure strict-descent matching.
    for copies_tl, exp_l, exp_j, exp_u, exp_def, exp_ol, exp_arg_cnt in [
        (1, 729, 30, 132, 3, 130, 12),
        (2, 5473, 51, 976, 7, 970, 27),
    ]:
        n_tz = 9 + 3 * copies_tl
        rules_tz: list[list[int]] = []
        for i in range(9):
            cls_tz: list[int] = []
            for cl in rules9_z3[i]:
                opts = [0]
                for b in range(9):
                    if (cl >> b) & 1:
                        if b % 3 == 2:
                            g = b // 3
                            new_opts = [o | (1 << b) for o in opts]
                            for c_idx in range(copies_tl):
                                new_opts += [
                                    o | (1 << (9 + 3 * c_idx + g)) for o in opts
                                ]
                            opts = new_opts
                        else:
                            opts = [o | (1 << b) for o in opts]
                for o in opts:
                    if o not in cls_tz:
                        cls_tz.append(o)
            rules_tz.append(cls_tz)
        for c_idx in range(copies_tl):
            for g in range(3):
                rules_tz.append(list(rules_tz[3 * g + 2]))
        lbl_tz = f"TopLockZ3-{exp_l}"
        el_tz_opt = generate_reachable_sets(n_tz, rules_tz, cap=10000)
        require(el_tz_opt is not None, f"{lbl_tz}: reachability failed")
        el_tz = el_tz_opt if el_tz_opt is not None else []
        rem_tz = verify_is_antimatroid(n_tz, el_tz, lbl_tz)
        jis_tz = [s for s in el_tz if s != 0 and rem_tz[s].bit_count() == 1]
        ups_tz = {q: [x for x in el_tz if (x & q) == q] for q in jis_tz}
        dl_tz = sum(
            1 for q in jis_tz if all((rem_tz[x] & q) != 0 for x in ups_tz[q])
        )
        jw_tz = 0
        for q in jis_tz:
            jw_tz |= q ^ rem_tz[q]
        min_u_tz = min(len(ups_tz[q]) for q in jis_tz)
        argmins_tz = [q for q in jis_tz if len(ups_tz[q]) == min_u_tz]
        ups_tz_sets = {q: set(ups_tz[q]) for q in jis_tz}
        el_tz_set = set(el_tz)
        # Verify explicit lattice automorphisms (Z3 block shift + top-locker twin swaps) act
        # transitively on all 12 (resp. 27) argmins, transferring order-lowering matching size
        # from argmins_tz[0] to every argmin in argmins_tz:
        aut_perms_tz: list[list[int]] = []
        z3_perm = [0] * n_tz
        for b in range(9):
            z3_perm[b] = (b + 3) % 9
        for c_idx in range(copies_tl):
            for g in range(3):
                z3_perm[9 + 3 * c_idx + g] = 9 + 3 * c_idx + ((g + 1) % 3)
        aut_perms_tz.append(z3_perm)
        for c_idx in range(copies_tl):
            for g in range(3):
                sw_perm = list(range(n_tz))
                b_orig = 3 * g + 2
                b_copy = 9 + 3 * c_idx + g
                sw_perm[b_orig], sw_perm[b_copy] = b_copy, b_orig
                aut_perms_tz.append(sw_perm)

        def apply_perm_mask(x_m: int, perm: list[int]) -> int:
            out_m = 0
            tmp_m = x_m
            while tmp_m:
                lsb_m = tmp_m & -tmp_m
                bit_m = lsb_m.bit_length() - 1
                out_m |= 1 << perm[bit_m]
                tmp_m ^= lsb_m
            return out_m

        for perm in aut_perms_tz:
            mapped_el = {apply_perm_mask(x_m, perm) for x_m in el_tz}
            require(
                mapped_el == el_tz_set,
                f"{lbl_tz}: generator {perm} is not a lattice automorphism",
            )
        orbit_tz = {argmins_tz[0]}
        queue_tz = [argmins_tz[0]]
        while queue_tz:
            cur_a = queue_tz.pop()
            for perm in aut_perms_tz:
                nxt_a = apply_perm_mask(cur_a, perm)
                if nxt_a not in orbit_tz:
                    orbit_tz.add(nxt_a)
                    queue_tz.append(nxt_a)
        require(
            orbit_tz == set(argmins_tz),
            f"{lbl_tz}: automorphism orbit size {len(orbit_tz)} != argmins {len(argmins_tz)}",
        )
        # Compute order-lowering matching on representative argmins_tz[0] (transferred to all argmins by orbit_tz == set(argmins_tz)):
        j_rep_tz = argmins_tz[0]
        b_nodes_tz: set[int] = set()
        for x in ups_tz[j_rep_tz]:
            rm_x = rem_tz[x] & j_rep_tz
            for e in range(n_tz):
                if (rm_x >> e) & 1:
                    b_nodes_tz.add(x ^ (1 << e))
        b_list_tz = sorted(b_nodes_tz)
        adj_ol_tz = {
            x: [y for y in b_list_tz if (x & y) == y] for x in ups_tz[j_rep_tz]
        }
        ol_tz = max_bipartite_matching(adj_ol_tz, ups_tz[j_rep_tz])
        require(
            len(el_tz) == exp_l
            and len(jis_tz) == exp_j
            and dl_tz == 0
            and jw_tz == el_tz[-1]
            and all((p | q) != el_tz[-1] for p in jis_tz for q in jis_tz)
            and min_u_tz == exp_u
            and len(argmins_tz) == exp_arg_cnt
            and all(q.bit_count() == 4 for q in argmins_tz)
            and ol_tz == exp_ol,
            f"{lbl_tz}: unexpected lattice stats |L|={len(el_tz)} dl={dl_tz} min_u={min_u_tz} ol={ol_tz}",
        )
        for j0_tz in argmins_tz:
            up_j0_tz = ups_tz[j0_tz]
            matched_tz, tot_d_tz = strict_descent_surplus_matching_size(
                j0_tz, up_j0_tz, rem_tz
            )
            ok_dd_tz, max_dd_tz, _ = direct_deficits_stats(j0_tz, up_j0_tz, rem_tz)
            non_bd_tz = sum(1 for y in el_tz if (j0_tz & ~y).bit_count() >= 2)
            defs_tz_list = [x for x in up_j0_tz if (rem_tz[x] & j0_tz) == 0]
            surps_tz_list = [
                (s, (rem_tz[s] & j0_tz).bit_count() - 1)
                for s in up_j0_tz
                if (rem_tz[s] & j0_tz).bit_count() >= 2
            ]
            for sub_mask in range(1 << len(defs_tz_list)):
                sub_defs = [
                    defs_tz_list[idx]
                    for idx in range(len(defs_tz_list))
                    if (sub_mask >> idx) & 1
                ]
                cap_below = sum(
                    exc
                    for s, exc in surps_tz_list
                    if any(s != x and (x & s) == s for x in sub_defs)
                )
                require(
                    len(sub_defs) <= cap_below + non_bd_tz,
                    f"{lbl_tz}: Hall deficiency + nonBoundaryCompl failed at mask {sub_mask}",
                )
            best_sq_tz = min(
                2 * len(ups_tz_sets[j0_tz] & ups_tz_sets[q])
                + sum(1 for d in defs_tz_list if (d & q) != q)
                for q in jis_tz
            )
            require(
                tot_d_tz == exp_def
                and matched_tz == 1
                and (not ok_dd_tz)
                and max_dd_tz == exp_def
                and best_sq_tz <= min_u_tz,
                f"{lbl_tz}: unexpected argmin stats at {j0_tz}: matched={matched_tz}/{tot_d_tz} "
                f"max_dd={max_dd_tz} best_sq={best_sq_tz}",
            )
        _, neg_tz, mdef_tz = verify_maximal_master_erase_bound(
            n_tz, el_tz, rem_tz, lbl_tz
        )
        require(
            mdef_tz == exp_arg_cnt,
            f"{lbl_tz}: expected {exp_arg_cnt} multi-deficit argmins, got {mdef_tz}",
        )
        total_neg_bd += neg_tz
        total_mdef_argmin += mdef_tz

    # 9. SingleWitnessRefuter-239 (14-element ground set, |L| = 239, |J(L)| = 16):
    # Explicit antimatroid with unique minimum-filter argmin J* = 0b11101111 (rank 7, |up(J*)| = 65,
    # 2 * 65 = 130 <= 239, |deficit(J*)| = 27, |nonBoundaryCompl(J*)| = 125) on which EVERY single
    # witness q in J(L) (and hence every unweighted witness set by exists_witness_cover_iff_exists_partial_witness)
    # FAILS 2 * |up(J* | q)| + |deficit(J*) \\ up(q)| <= |up(J*)| (minimum LHS = 73 > 65), and pure
    # strict-descent surplus matching ALSO fails (11 / 27 < 27), yet our multiplicity-bounded
    # multi-witness cover theorem (two_mul_card_upperFilter_antimatroid_le_of_min_upperFilter_multiplicity_witness_cover)
    # SUCCEEDS at |C| = 3, mu = 2 (246 <= 249) and at |C| = 6, mu = 4 (492 <= 498), alongside
    # nonBoundaryCompl-compensated Hall routing (11 + 125 >= 27) and first-moment avoidance.
    rules_swr = [
        [0],
        [0],
        [0],
        [0],
        [1 << 0],
        [(1 << 0) | (1 << 1)],
        [(1 << 5) | (1 << 2), (1 << 4) | (1 << 2)],
        [(1 << 6) | (1 << 3), (1 << 4) | (1 << 3)],
        [(1 << 4) | (1 << 5)],
        [(1 << 4) | (1 << 5)],
        [(1 << 4) | (1 << 6)],
        [(1 << 4) | (1 << 6)],
        [(1 << 4) | (1 << 7)],
        [(1 << 4) | (1 << 7)],
    ]
    el239_opt = generate_reachable_sets(14, rules_swr, cap=50000)
    require(el239_opt is not None, "SingleWitnessRefuter-239: reachability failed")
    el239 = el239_opt if el239_opt is not None else []
    rem239 = verify_is_antimatroid(14, el239, "SingleWitnessRefuter-239")
    jis239 = [s for s in el239 if s != 0 and rem239[s].bit_count() == 1]
    ups239 = {q: [x for x in el239 if (x & q) == q] for q in jis239}
    ups239_sets = {q: set(ups239[q]) for q in jis239}
    min_u239 = min(len(ups239[q]) for q in jis239)
    argmins239 = [q for q in jis239 if len(ups239[q]) == min_u239]
    j_swr = 0b11101111
    bd239 = sum((rem239[x] & j_swr).bit_count() for x in ups239[j_swr])
    defs239 = [x for x in ups239[j_swr] if (rem239[x] & j_swr) == 0]
    surps239 = [x for x in ups239[j_swr] if (rem239[x] & j_swr).bit_count() >= 2]
    nbc239 = [y for y in el239 if (j_swr & ~y).bit_count() >= 2]
    matched239, tot_d239 = strict_descent_surplus_matching_size(
        j_swr, ups239[j_swr], rem239
    )
    best_single239 = min(
        2 * len(ups239_sets[j_swr] & ups239_sets[q])
        + sum(1 for d in defs239 if (d & q) != q)
        for q in jis239
    )
    c3_swr = [q for q in jis239 if q & ((1 << 8) | (1 << 10) | (1 << 12))]
    mu3_swr = max(
        sum(1 for q in c3_swr if (z & q) == q) for z in surps239 + nbc239
    )
    lhs3_swr = mu3_swr * len(defs239) + 2 * sum(
        len(ups239_sets[j_swr] & ups239_sets[q]) for q in c3_swr
    )
    rhs3_swr = len(c3_swr) * min_u239 + sum(
        sum(1 for d in defs239 if (d & q) == q) for q in c3_swr
    )
    require(
        len(el239) == 239
        and len(jis239) == 16
        and argmins239 == [j_swr]
        and min_u239 == 65
        and bd239 == 49
        and bd239 < min_u239
        and len(defs239) == 27
        and len(nbc239) == 125
        and matched239 == 11
        and tot_d239 == 27
        and best_single239 == 73
        and best_single239 > min_u239
        and len(c3_swr) == 3
        and mu3_swr == 2
        and lhs3_swr == 246
        and rhs3_swr == 249
        and lhs3_swr <= rhs3_swr,
        f"SingleWitnessRefuter-239: unexpected stats |L|={len(el239)} argmins={argmins239} "
        f"bd={bd239} best_single={best_single239} mu3={mu3_swr} {lhs3_swr}<={rhs3_swr}",
    )
    _, neg239, mdef239 = verify_maximal_master_erase_bound(
        14, el239, rem239, "SingleWitnessRefuter-239"
    )
    require(
        mdef239 == 1,
        f"SingleWitnessRefuter-239: expected 1 multi-deficit argmin, got {mdef239}",
    )
    total_neg_bd += neg239
    total_mdef_argmin += mdef239

    # Also verify rank_two_dual_capture_of_mem_deficit & singleton-difference half-cone bound on TwinLockLift-45:
    for d_x in defs_tll:
        qr_ok = any(
            (q & d_x) == q and (j_tl & ~q) == (1 << 0)
            and len( [z for z in el45 if (z & q) == q] )
            + sum(1 for dz in defs_tll if (dz & q) == q)
            <= 2 * sum(1 for z in el45 if (z & (j_tl | q)) == (j_tl | q))
            for q in jis45
        )
        qa_ok = any(
            (q & d_x) == q and (j_tl & ~q) == (1 << 2)
            and len( [z for z in el45 if (z & q) == q] )
            + sum(1 for dz in defs_tll if (dz & q) == q)
            <= 2 * sum(1 for z in el45 if (z & (j_tl | q)) == (j_tl | q))
            for q in jis45
        )
        require(
            qr_ok and qa_ok,
            f"TwinLockLift-45: rank_two_dual_capture_of_mem_deficit failed at deficit {d_x}",
        )

    # 10. Closed-form block-product antimatroid family AsympRefuter(k, t) (WitnessBounds.lean):
    # Reachable sets partition into:
    #   (i)  c_0-free prefix chain: {}, {0}, {0, a_1}, ..., {0, a_1, ..., a_k} (k + 2 sets), and
    #   (ii) c_0-containing block product: {0, c_0} U union_{i=1}^k B_i, where each block B_i is
    #        independently either empty (1 choice) or {a_i} U W_i with W_i subseteq {u_{i,1}..u_{i,t}}
    #        (2^t choices), yielding (2^t + 1)^k sets (total |L| = (k + 2) + (2^t + 1)^k).
    # Hence J(L) has exact size 1 + 2*k + k*t and decomposes into 5 explicit types:
    #   (T1) {0} (|up| = |L| - 1),
    #   (T2) {0, c_0} (|up| = (2^t + 1)^k),
    #   (T3) {0, a_1, ..., a_m} for 1 <= m <= k (|up| = (k - m + 1) + 2^(m*t) * (2^t + 1)^(k - m),
    #        strictly decreasing in m down to m = k: J* = {0, a_1..a_k} with |up(J*)| = 1 + 2^(k*t),
    #        with runner-up m = k - 1 having |up| = 2 + 2^((k - 1)*t) * (2^t + 1)),
    #   (T4) {0, c_0, a_i} for 2 <= i <= k (|up| = 2^t * (2^t + 1)^(k - 1)), and
    #   (T5) {0, c_0, a_i, u_{i,s}} for 1 <= i <= k, 1 <= s <= t (|up| = 2^(t - 1) * (2^t + 1)^(k - 1)).
    # Thus min_{Q != J*} |up(Q)| = min(T3_{m=k-1}, T5) (e.g. at (6,2), T3_{m=5} = 5122 < 6250 = T5,
    # whereas at (5,2), (7,3), and (13,4), T5 < T3_{m=k-1}; in all four, J* is strictly unique argmin).
    # Symbolically for all k >= 3, t >= 1: T1..T4 have non-positive witness gain (<= 0), every T5 witness
    # Q_{i,s} has exact gain (1 + 2^(k*t)) + 2^(t-1)*(2^t - 1)^(k-1) - 2*2^(k*t - 1) = M, and Q_{i,s} lies
    # below y_r = pairFeasibleCore(E, a_r, a_{r+1}) iff i not in {r, r+1 mod k} (exactly k - 2 of k).
    # Cross-validate all 5 join-irreducible types & exact polynomials at (3,2), (4,2), (5,2), and (6,2),
    # then verify (7,3) (n=30) and (13,4) (n=67).
    def asymp_refuter_closed_form(
        k_ar: int, t_ar: int
    ) -> tuple[int, int, int, int, int, int, int, int]:
        p_ar = 1 << t_ar
        u_j_ar = 1 + (p_ar**k_ar)
        u_t3_prev = 2 + (p_ar ** (k_ar - 1)) * (p_ar + 1)
        u_t5 = (p_ar // 2) * ((p_ar + 1) ** (k_ar - 1))
        u_runner_up_ar = min(u_t3_prev, u_t5)
        l_ar = (k_ar + 2) + ((p_ar + 1) ** k_ar)
        defs_ar = (p_ar - 1) ** k_ar
        bd_ar = 1 + k_ar * (p_ar ** (k_ar - 1))
        surp_ar = bd_ar + defs_ar - u_j_ar
        nbc_ar = l_ar - u_j_ar - bd_ar
        sum_sdiff_ar = (
            (k_ar + 1)
            + sum(d_v for d_v in range(2, k_ar + 1))
            + sum(
                m_v * math.comb(k_ar, m_v) * (p_ar ** (k_ar - m_v))
                for m_v in range(2, k_ar + 1)
            )
        )
        return (
            l_ar,
            u_j_ar,
            u_runner_up_ar,
            bd_ar,
            defs_ar,
            surp_ar,
            nbc_ar,
            bd_ar + sum_sdiff_ar,
        )

    for k_cv, t_cv in [(3, 2), (4, 2), (5, 2)]:
        rl_cv = [[0], [1], [1]]
        for idx_cv in range(1, k_cv):
            rl_cv.append([1 << (1 + idx_cv), 1 << 1])
        for idx_cv in range(k_cv):
            for _ in range(t_cv):
                rl_cv.append([(1 << 1) | (1 << (2 + idx_cv))])
        n_cv = 2 + k_cv + k_cv * t_cv
        el_cv_opt = generate_reachable_sets(n_cv, rl_cv, cap=50000)
        require(el_cv_opt is not None, f"AsympRefuter({k_cv},{t_cv}): reachability failed")
        el_cv = el_cv_opt if el_cv_opt is not None else []
        rem_cv = verify_is_antimatroid(n_cv, el_cv, f"AsympRefuter({k_cv},{t_cv})")
        jis_cv = [x for x in el_cv if x != 0 and rem_cv[x].bit_count() == 1]
        ups_cv = {q: [x for x in el_cv if (x & q) == q] for q in jis_cv}
        j_cv = 1 | sum(1 << (2 + idx_cv) for idx_cv in range(k_cv))
        p_cv = 1 << t_cv
        # Verify complete 5-type join-irreducible classification & exact filter sizes:
        expected_ji_ups: dict[int, int] = {
            1: (k_cv + 1) + ((p_cv + 1) ** k_cv),
            3: (p_cv + 1) ** k_cv,
        }
        for m_p in range(1, k_cv + 1):
            mask_p = 1 | sum(1 << (2 + idx_p) for idx_p in range(m_p))
            expected_ji_ups[mask_p] = (k_cv - m_p + 1) + (p_cv**m_p) * (
                (p_cv + 1) ** (k_cv - m_p)
            )
        for idx_s in range(1, k_cv):
            expected_ji_ups[3 | (1 << (2 + idx_s))] = p_cv * ((p_cv + 1) ** (k_cv - 1))
        for idx_b in range(k_cv):
            for s_b in range(t_cv):
                mask_l = 3 | (1 << (2 + idx_b)) | (1 << (2 + k_cv + idx_b * t_cv + s_b))
                expected_ji_ups[mask_l] = (p_cv // 2) * ((p_cv + 1) ** (k_cv - 1))
        require(
            set(jis_cv) == set(expected_ji_ups.keys())
            and all(len(ups_cv[q]) == expected_ji_ups[q] for q in jis_cv),
            f"AsympRefuter({k_cv},{t_cv}): 5-type J(L) classification or filter formula mismatch",
        )
        exact_cv = (
            len(el_cv),
            len(ups_cv[j_cv]),
            min(len(ups_cv[q]) for q in jis_cv if q != j_cv),
            sum((rem_cv[x] & j_cv).bit_count() for x in ups_cv[j_cv]),
            sum(1 for x in ups_cv[j_cv] if (rem_cv[x] & j_cv) == 0),
            sum(
                (rem_cv[x] & j_cv).bit_count() - 1
                for x in ups_cv[j_cv]
                if (rem_cv[x] & j_cv).bit_count() >= 2
            ),
            sum(1 for y in el_cv if (j_cv & ~y).bit_count() >= 2),
            sum(
                sum(1 for y in el_cv if not ((y >> b_cv) & 1))
                for b_cv in range(n_cv)
                if (j_cv >> b_cv) & 1
            ),
        )
        require(
            exact_cv == asymp_refuter_closed_form(k_cv, t_cv),
            f"AsympRefuter({k_cv},{t_cv}): closed-form mismatch {exact_cv} vs {asymp_refuter_closed_form(k_cv, t_cv)}",
        )
        # Verify the k cyclic-pair test elements y_r in nonBoundaryCompl(J*) and unique positive-witness net gain M:
        m_gain_cv = 1 + (p_cv // 2) * ((p_cv - 1) ** (k_cv - 1))
        defs_cv_list = [x for x in ups_cv[j_cv] if (rem_cv[x] & j_cv) == 0]
        pos_cv = [
            q
            for q in jis_cv
            if 2 * sum(1 for z in el_cv if (z & (j_cv | q)) == (j_cv | q))
            < len(ups_cv[j_cv]) + sum(1 for dx in defs_cv_list if (dx & q) == q)
        ]
        require(
            len(pos_cv) == k_cv * t_cv
            and all(
                len(ups_cv[j_cv])
                + sum(1 for dx in defs_cv_list if (dx & q) == q)
                - 2 * sum(1 for z in el_cv if (z & (j_cv | q)) == (j_cv | q))
                == m_gain_cv
                for q in pos_cv
            ),
            f"AsympRefuter({k_cv},{t_cv}): unexpected positive-witness net gain",
        )
        y_family_cv: list[int] = []
        es_cv = set(el_cv)
        for r_idx in range(k_cv):
            r_next = (r_idx + 1) % k_cv
            ym = 1 | (1 << 1)
            for b_i in range(k_cv):
                if b_i != r_idx and b_i != r_next:
                    ym |= 1 << (2 + b_i)
                    for s_i in range(t_cv):
                        ym |= 1 << (2 + k_cv + b_i * t_cv + s_i)
            require(
                ym in es_cv and (j_cv & ~ym).bit_count() == 2,
                f"AsympRefuter({k_cv},{t_cv}): test element y_{r_idx} not in nonBoundaryCompl(J*)",
            )
            y_family_cv.append(ym)
        require(
            all(
                sum(1 for ym in y_family_cv if (ym & q) == q) == k_cv - 2
                for q in pos_cv
            ),
            f"AsympRefuter({k_cv},{t_cv}): positive witnesses not covered k-2 times by Y",
        )

    # Also cross-validate ALL 5 join-irreducible types, exact filter formulas (including J*),
    # all 8 closed-form metrics, and the 6 cyclic-pair test elements y_r in nonBoundaryCompl(J*)
    # at (k=6, t=2) (|L| = 15,633) in O(|J(L)| * |L|) time, where T3_{m=5} = 5122 < 6250 = T5
    # realizes the Type-3 runner-up branch while J* (|up| = 4097) remains strictly unique argmin:
    rl62 = [[0], [1], [1]] + [[1 << (1 + idx62), 1 << 1] for idx62 in range(1, 6)]
    for idx62 in range(6):
        for _ in range(2):
            rl62.append([(1 << 1) | (1 << (2 + idx62))])
    el62_opt = generate_reachable_sets(20, rl62, cap=20000)
    require(el62_opt is not None and len(el62_opt) == 15633, "AsympRefuter(6,2): unexpected |L|")
    el62 = el62_opt if el62_opt is not None else []
    set62 = set(el62)
    rem62 = {
        x: sum((1 << b62) for b62 in range(20) if ((x >> b62) & 1) and ((x ^ (1 << b62)) in set62))
        for x in el62
    }
    require(
        0 in set62 and all(rem62[x] != 0 for x in el62 if x != 0),
        "AsympRefuter(6,2): accessibility failed",
    )
    jis62 = [x for x in el62 if x != 0 and rem62[x].bit_count() == 1]
    ups62 = {q: [z for z in el62 if (z & q) == q] for q in jis62}
    j62 = 1 | sum(1 << (2 + idx62) for idx62 in range(6))
    p62 = 4
    expected_ji_ups62: dict[int, int] = {
        1: 7 + (5**6),
        3: 5**6,
    }
    for m_p62 in range(1, 7):
        mask_p62 = 1 | sum(1 << (2 + idx_p62) for idx_p62 in range(m_p62))
        expected_ji_ups62[mask_p62] = (6 - m_p62 + 1) + (p62**m_p62) * ((p62 + 1) ** (6 - m_p62))
    for idx_s62 in range(1, 6):
        expected_ji_ups62[3 | (1 << (2 + idx_s62))] = p62 * ((p62 + 1) ** 5)
    for idx_b62 in range(6):
        for s_b62 in range(2):
            mask_l62 = 3 | (1 << (2 + idx_b62)) | (1 << (2 + 6 + idx_b62 * 2 + s_b62))
            expected_ji_ups62[mask_l62] = (p62 // 2) * ((p62 + 1) ** 5)
    require(
        len(jis62) == 25
        and set(jis62) == set(expected_ji_ups62.keys())
        and all(len(ups62[q]) == expected_ji_ups62[q] for q in jis62),
        "AsympRefuter(6,2): 5-type J(L) classification or filter formula mismatch",
    )
    exact62 = (
        len(el62),
        len(ups62[j62]),
        min(len(ups62[q]) for q in jis62 if q != j62),
        sum((rem62[x] & j62).bit_count() for x in ups62[j62]),
        sum(1 for x in ups62[j62] if (rem62[x] & j62) == 0),
        sum(
            (rem62[x] & j62).bit_count() - 1
            for x in ups62[j62]
            if (rem62[x] & j62).bit_count() >= 2
        ),
        sum(1 for y in el62 if (j62 & ~y).bit_count() >= 2),
        sum(
            sum(1 for y in el62 if not ((y >> b62) & 1))
            for b62 in range(20)
            if (j62 >> b62) & 1
        ),
    )
    require(
        exact62 == asymp_refuter_closed_form(6, 2)
        and len(ups62[j62]) == 4097
        and exact62[2] == 5122,
        f"AsympRefuter(6,2): closed-form mismatch {exact62} vs {asymp_refuter_closed_form(6, 2)}",
    )
    m_gain62 = 1 + 2 * (3**5)
    defs62_list = [x for x in ups62[j62] if (rem62[x] & j62) == 0]
    pos62 = [
        q
        for q in jis62
        if 2 * sum(1 for z in ups62[j62] if (z & q) == q)
        < len(ups62[j62]) + sum(1 for dx in defs62_list if (dx & q) == q)
    ]
    require(
        len(pos62) == 12
        and all(
            len(ups62[j62])
            + sum(1 for dx in defs62_list if (dx & q) == q)
            - 2 * sum(1 for z in ups62[j62] if (z & q) == q)
            == m_gain62
            for q in pos62
        ),
        "AsympRefuter(6,2): unexpected positive-witness net gain",
    )
    y_family62: list[int] = []
    for r_idx62 in range(6):
        r_next62 = (r_idx62 + 1) % 6
        ym62 = 1 | (1 << 1)
        for b_i62 in range(6):
            if b_i62 != r_idx62 and b_i62 != r_next62:
                ym62 |= 1 << (2 + b_i62)
                for s_i62 in range(2):
                    ym62 |= 1 << (2 + 6 + b_i62 * 2 + s_i62)
        require(
            ym62 in set62 and (j62 & ~ym62).bit_count() == 2,
            f"AsympRefuter(6,2): test element y_{r_idx62} not in nonBoundaryCompl(J*)",
        )
        y_family62.append(ym62)
    require(
        all(sum(1 for ym62 in y_family62 if (ym62 & q) == q) == 4 for q in pos62),
        "AsympRefuter(6,2): positive witnesses not covered k-2 = 4 times by Y",
    )

    l73, uj73, uqu73, _, def73, surp73, nbc73, av73 = asymp_refuter_closed_form(7, 3)
    m73 = 1 + 4 * (7**6)
    require(
        uj73 < uqu73
        and 2 * uj73 <= l73
        and def73 <= 1 + nbc73
        and 7 * def73 + (l73 - uj73) > 7 * surp73 + av73
        and 5 * def73 > 7 * m73,
        "AsympRefuter(7,3): expected strictly unique argmin satisfying |deficit|<=1+|nbc| while refuting first-moment and multiplicity covers",
    )
    l134, uj134, uqu134, bd134, def134, surp134, nbc134, av134 = asymp_refuter_closed_form(
        13, 4
    )
    m134 = 1 + 8 * (15**12)
    require(
        uj134 < uqu134
        and 2 * uj134 <= l134
        and bd134 < uj134
        and def134 >= 2 + nbc134
        and def134 <= surp134 + nbc134
        and 13 * def134 + (l134 - uj134) > 13 * surp134 + av134
        and 11 * def134 > 13 * m134,
        "AsympRefuter(13,4): expected strictly unique argmin refuting |deficit| <= 1+|nonBoundaryCompl| and multiplicity covers",
    )

    # Verify QuotientInduction.lean fixed-atom contraction & split coatom-seesaw properties:
    # (1) Per-atom contraction distribution on TwinZ3-1513 (6 atoms, |A| = 1513, |C| = 876, |B| = 637):
    #     separately check |J(C)| = 23, half-frequent in C (18), half-frequent outside B (3),
    #     hbal-satisfying half-frequent in C (17), and converse non-atomic bijection |J(C) \ B| = 4.
    set1513 = set(el1513)
    top1513 = el1513[-1]
    atoms1513 = sorted(b for b in range(12) if (1 << b) in set1513)
    require(len(atoms1513) == 6, f"TwinZ3-1513: expected 6 atoms, got {len(atoms1513)}")
    for a_at in atoms1513:
        bit_a = 1 << a_at
        b_av = {s for s in set1513 if not (s & bit_a)}
        c_ct = {s ^ bit_a for s in set1513 if (s & bit_a)}
        d_diff = c_ct - b_av
        require(
            len(c_ct) == 876 and len(b_av) == 637 and len(d_diff) == 239 and b_av.issubset(c_ct),
            f"TwinZ3-1513: unexpected contraction/avoidance sizes at atom {a_at}",
        )
        jc_list = [
            s
            for s in c_ct
            if s != 0
            and sum(1 for k_b in range(12) if ((s >> k_b) & 1) and ((s ^ (1 << k_b)) in c_ct)) == 1
        ]
        non_atom_ja_with_a = [q for q in jis1513 if (q & bit_a) and q != bit_a]
        jc_out_b_all = [s for s in jc_list if s not in b_av]
        require(
            len(jc_list) == 23
            and len(jc_out_b_all) == 4
            and set(jc_out_b_all) == {q ^ bit_a for q in non_atom_ja_with_a},
            f"TwinZ3-1513: converse bijection supIrred_contract_erase_of_mem_atom failed at atom {a_at}",
        )
        half_c_cnt = 0
        out_b_half_cnt = 0
        bilateral_half_cnt = 0
        hbal_half_cnt = 0
        for q_p in jc_list:
            up_c_q = sum(1 for z in c_ct if (z & q_p) == q_p)
            in_b_q = q_p in b_av
            up_b_q = sum(1 for y in b_av if (y & q_p) == q_p) if in_b_q else 0
            if 2 * up_c_q <= len(c_ct):
                half_c_cnt += 1
                if not in_b_q:
                    out_b_half_cnt += 1
                if (not in_b_q) or (2 * up_b_q <= len(b_av)):
                    bilateral_half_cnt += 1
                if 2 * up_c_q + 2 * up_b_q <= len(set1513):
                    hbal_half_cnt += 1
        require(
            half_c_cnt == 18
            and out_b_half_cnt == 3
            and bilateral_half_cnt >= 1
            and hbal_half_cnt == 17,
            f"TwinZ3-1513: unexpected contraction candidate counts at atom {a_at}: "
            f"{(half_c_cnt, out_b_half_cnt, bilateral_half_cnt, hbal_half_cnt)}",
        )

    # (2) Explicit even-parity |contractDiff| = 2 witness DiffTwoEven-18 (n = 6, |A| = 18, |C| = 10, |B| = 8)
    #     where ALL half-frequent Q' in J(C) lie INSIDE B (out_b_half_cnt == 0), directly instantiating
    #     exists_supIrred_two_mul_le_of_fixed_atom_card_contractDiff_le_two:
    rules_d2e = [[0], [0], [24], [2], [10, 1], [8, 10]]
    el_d2e_opt = generate_reachable_sets(6, rules_d2e)
    require(el_d2e_opt is not None, "DiffTwoEven-18: reachability failed")
    el_d2e = el_d2e_opt if el_d2e_opt is not None else []
    verify_is_antimatroid(6, el_d2e, "DiffTwoEven-18")
    set_d2e = set(el_d2e)
    b_d2e = {s for s in set_d2e if not (s & 1)}
    c_d2e = {s ^ 1 for s in set_d2e if (s & 1)}
    jc_d2e = [
        s
        for s in c_d2e
        if s != 0
        and sum(1 for k_b in range(6) if ((s >> k_b) & 1) and ((s ^ (1 << k_b)) in c_d2e)) == 1
    ]
    half_d2e = [s for s in jc_d2e if 2 * sum(1 for z in c_d2e if (z & s) == s) <= len(c_d2e)]
    diff_d2e = sorted(c_d2e - b_d2e, key=lambda x: (x.bit_count(), x))
    min_m_d2e = diff_d2e[0]
    atoms_d2e = [b for b in range(6) if (1 << b) in set_d2e]
    require(
        len(set_d2e) == 18
        and len(c_d2e) == 10
        and len(b_d2e) == 8
        and len(diff_d2e) == 2
        and len(atoms_d2e) == 2
        and len(diff_d2e) <= (1 << len(atoms_d2e))
        and len(diff_d2e) <= 2 * sum(1 for y in c_d2e if (y & min_m_d2e) != min_m_d2e)
        and 2 * sum(1 for x in set_d2e if (x & (min_m_d2e | 1)) == (min_m_d2e | 1)) <= len(set_d2e)
        and len(half_d2e) >= 1
        and all(s in b_d2e for s in half_d2e)
        and any(
            2 * sum(1 for z in c_d2e if (z & s) == s) + 2 * sum(1 for y in b_d2e if (y & s) == s)
            <= len(set_d2e)
            for s in half_d2e
        ),
        "DiffTwoEven-18: expected even |contractDiff|=2 witness verifying both non-inductive 2^r lift and hbal",
    )

    # (2b) MultiMinDiff-10 (n = 6, |A| = 10, |B| = 2, |C| = 8, r = 2, s = |min(D)| = 2):
    #      |contractDiff| = 6 > 4 = 2^r strictly exceeds the 2^r bound while attaining tight equality
    #      |contractDiff| = 6 == 2^r + 2*(s - 1), instantiating
    #      exists_supIrred_two_mul_le_of_card_contractDiff_le_two_pow_add_two_mul_min without induction:
    rules_mmd = [[0], [0], [1], [3], [13], [31]]
    el_mmd_opt = generate_reachable_sets(6, rules_mmd)
    require(el_mmd_opt is not None, "MultiMinDiff-10: reachability failed")
    el_mmd = el_mmd_opt if el_mmd_opt is not None else []
    verify_is_antimatroid(6, el_mmd, "MultiMinDiff-10")
    set_mmd = set(el_mmd)
    b_mmd = {s for s in set_mmd if not (s & 1)}
    c_mmd = {s ^ 1 for s in set_mmd if (s & 1)}
    d_mmd = c_mmd - b_mmd
    min_d_mmd = [m for m in d_mmd if not any(y != m and (m & y) == y for y in d_mmd)]
    atoms_mmd = [b for b in range(6) if (1 << b) in set_mmd]
    require(
        len(set_mmd) == 10
        and len(b_mmd) == 2
        and len(c_mmd) == 8
        and len(atoms_mmd) == 2
        and len(d_mmd) == 6
        and len(d_mmd) > (1 << len(atoms_mmd))
        and len(min_d_mmd) == 2
        and len(d_mmd) == (1 << len(atoms_mmd)) + 2 * (len(min_d_mmd) - 1)
        and all(
            2 * sum(1 for x in set_mmd if (x & (m | 1)) == (m | 1)) <= len(set_mmd)
            for m in min_d_mmd
        ),
        "MultiMinDiff-10: expected tight |D| = 6 = 2^r + 2*(s-1) > 4 = 2^r non-inductive witness",
    )

    # (2c) Surgical non-join-prime pair (B_surg, C_surg, A_surg) at m = 6 (n = 14, |B| = 36, |C| = 303,
    #      |A| = 339): refutes unweighted Duffus-Sands superadditivity Omega(A) >= Omega(C) + Omega(B)
    #      (Omega(A) < Omega(C) via maximal non-join-prime q = 3 in J(B) cap J(C) with 2*u_B(3) = 40 > 36),
    #      while verifying Omega(A) > 0, Weighted Duffus-Sands Omega(A) >= 2^{2-b} Omega(C) + 2^{2-c} Omega(B),
    #      One-Point Antimatroid Dismantling (AntimatroidDismantling.lean), Predecessor Doubling Injection,
    #      Monotone Witness Persistence, and Maximal Join-Irreducible Averaging S_max(A_surg) = 737 > 0:
    rules_bsurg = [[0], [1, 16], [18], [1], [0], [17], [1]]
    el_bsurg_opt = generate_reachable_sets(7, rules_bsurg)
    require(el_bsurg_opt is not None, "B_surg: reachability failed")
    el_bsurg = el_bsurg_opt if el_bsurg_opt is not None else []
    rem_bsurg = verify_is_antimatroid(7, el_bsurg, "B_surg")
    set_bsurg = set(el_bsurg)
    require(
        len(el_bsurg) == 36
        and rem_bsurg[3].bit_count() == 1
        and sum(1 for x in el_bsurg if (x & 3) == 3) == 20,
        "B_surg: expected |B|=36 with heavy maximal join-irreducible q=3 (u_B=20/36)",
    )
    # Verify Predecessor Doubling Injection on all Q in J(B_surg):
    for q_bs in [x for x in el_bsurg if x != 0 and rem_bsurg[x].bit_count() == 1]:
        e_bs = (rem_bsurg[q_bs] & -rem_bsurg[q_bs]).bit_length() - 1
        qm_bs = q_bs ^ (1 << e_bs)
        require(
            qm_bs in set_bsurg
            and sum(1 for z in el_bsurg if (z & qm_bs) == qm_bs)
            <= 2 * sum(1 for z in el_bsurg if (z & q_bs) == q_bs),
            "B_surg: Predecessor Doubling Injection failed",
        )
    # Build C_surg (m = 6, n = 13) and A_surg (n = 14) by union-closure:
    c_seed = set(el_bsurg) | {20, 28, 60, 124} | {124 | (s_m << 7) for s_m in range(1, 64)}
    stk_cs = list(c_seed)
    set_csurg: set[int] = set()
    while stk_cs:
        w_cs = stk_cs.pop()
        if w_cs in set_csurg:
            continue
        set_csurg.add(w_cs)
        for y_cs in list(set_csurg):
            if (w_cs | y_cs) not in set_csurg:
                stk_cs.append(w_cs | y_cs)
    el_csurg = sorted(set_csurg)
    rem_csurg = verify_is_antimatroid(13, el_csurg, "C_surg(m=6)")
    abit_surg = 1 << 13
    el_asurg = sorted(list(set_bsurg) + [x | abit_surg for x in el_csurg])
    set_asurg = set(el_asurg)
    rem_asurg = {
        x: sum((1 << b_i) for b_i in range(14) if ((x >> b_i) & 1) and ((x ^ (1 << b_i)) in set_asurg))
        for x in el_asurg
    }
    require(
        len(el_csurg) == 303
        and len(el_asurg) == 339
        and all(rem_asurg[x] != 0 for x in el_asurg if x != 0),
        "A_surg(m=6): unexpected sizes or accessibility failure",
    )

    def _duffus_sands_omega(elems_f: list[int], rem_f: dict[int, int]) -> Fraction:
        nf = len(elems_f)
        tot_om = Fraction(0)
        for q_f in elems_f:
            if q_f != 0 and rem_f[q_f].bit_count() == 1:
                exp_f = nf - 2 * sum(1 for z_f in elems_f if (z_f & q_f) == q_f)
                term_f = (Fraction(1 << exp_f) if exp_f >= 0 else Fraction(1, 1 << (-exp_f))) - 1
                tot_om += term_f
        return tot_om

    om_bsurg = _duffus_sands_omega(el_bsurg, rem_bsurg)
    om_csurg = _duffus_sands_omega(el_csurg, rem_csurg)
    om_asurg = _duffus_sands_omega(el_asurg, rem_asurg)
    wds_rhs = Fraction(1, 1 << (len(el_bsurg) - 2)) * om_csurg + Fraction(
        1, 1 << (len(el_csurg) - 2)
    ) * om_bsurg
    j_asurg = [x for x in el_asurg if x != 0 and rem_asurg[x].bit_count() == 1]
    max_j_asurg = [q for q in j_asurg if not any(w != q and (w & q) == q for w in j_asurg)]
    s_max_asurg = sum(
        len(el_asurg) - 2 * sum(1 for z in el_asurg if (z & q) == q) for q in max_j_asurg
    )
    # Also verify full 267-step One-Point Antimatroid Dismantling from C_surg(m=6) down to B_surg:
    cur_dism = set(el_csurg)
    dism_steps = 0
    while len(cur_dism) > len(set_bsurg):
        j_dism = [
            x
            for x in cur_dism
            if x != 0
            and x not in set_bsurg
            and sum(1 for b_i in range(13) if ((x >> b_i) & 1) and ((x ^ (1 << b_i)) in cur_dism)) == 1
        ]
        require(len(j_dism) >= 1, "C_surg->B_surg dismantling: J(C') \\ B empty")
        r_del = max(j_dism, key=lambda x: (x.bit_count(), x))
        cur_dism.remove(r_del)
        dism_steps += 1
    # Explicit 4-stage persistence witness audit on (B_surg, C_surg(m=6), A_surg(m=6)):
    #   (i)   H_C: half-frequent join-irreducibles of C_surg (|H_C| = 11: 5 inner in B_surg + 6 outer leaves),
    #   (ii)  H_C \ B_surg: outer half-frequent witnesses in J_out (|H_C \ B| = 6, each 2*u_C = 256 <= 303 < 339),
    #   (iii) H_B cap {2*u_C <= |C|}: simultaneous bilateral half-frequent witnesses in J(B_surg)
    #         (|bilateral| = 5: q in {9, 18, 65, 22, 49}, including 22 in J(B_surg) \ J(C_surg)),
    #   (iv)  {J_0 in J(B_surg) : 2*(u_B + u_C) <= |B| + |C|}: relaxed sum-slack witnesses
    #         (RelaxedPersistence.lean, |relaxed| = 6: adds q = 3 where 2*u_B(3) - |B| = +4 is absorbed by
    #          |C| - 2*u_C(3) = +137, yielding 2*(u_B + u_C) = 206 <= 339).
    j_bsurg = [x for x in el_bsurg if x != 0 and rem_bsurg[x].bit_count() == 1]
    j_csurg = [x for x in el_csurg if x != 0 and rem_csurg[x].bit_count() == 1]
    hc_surg = [
        q for q in j_csurg if 2 * sum(1 for z in el_csurg if (z & q) == q) <= len(el_csurg)
    ]
    hc_out_surg = [q for q in hc_surg if q not in set_bsurg]
    bilat_surg = [
        q
        for q in j_bsurg
        if 2 * sum(1 for z in el_bsurg if (z & q) == q) <= len(el_bsurg)
        and 2 * sum(1 for z in el_csurg if (z & q) == q) <= len(el_csurg)
    ]
    relax_surg = [
        q
        for q in j_bsurg
        if 2
        * (
            sum(1 for z in el_bsurg if (z & q) == q)
            + sum(1 for z in el_csurg if (z & q) == q)
        )
        <= len(el_bsurg) + len(el_csurg)
    ]
    require(
        cur_dism == set_bsurg
        and dism_steps == 267
        and om_asurg > 0
        and om_asurg < om_csurg
        and om_asurg >= wds_rhs
        and s_max_asurg == 737
        and len(hc_surg) == 11
        and len(hc_out_surg) == 6
        and sorted(bilat_surg) == [9, 18, 22, 49, 65]
        and (22 not in set(j_csurg))
        and sorted(relax_surg) == [3, 9, 18, 22, 49, 65],
        f"A_surg(m=6): expected unweighted Omega refutation + 4-stage witness audit (11, 6, 5, 6), got {(len(hc_surg), len(hc_out_surg), bilat_surg, relax_surg)}",
    )

    # (2d) Refutations of global S_max(A) >= 0 on both sink-bearing (SmaxRefuter-16) and sink-free
    #      cyclically locked (SinkFreeSmax-22) antimatroids, plus verification of Root-Locking
    #      Predecessor Defect Identity and sharp non-inductive |J(A/a) \ A_bar| <= 2 closure
    #      (OuterWitnessClosure.lean & RelaxedPersistence.lean):
    rules_smax16 = [[0], [0], [0], [4, 3]] + [[1]] * 6 + [[14]] * 6
    el_smax16_opt = generate_reachable_sets(16, rules_smax16)
    require(el_smax16_opt is not None, "SmaxRefuter-16: reachability failed")
    el_smax16 = el_smax16_opt if el_smax16_opt is not None else []
    rem_smax16 = verify_is_antimatroid(16, el_smax16, "SmaxRefuter-16")
    j_smax16 = [x for x in el_smax16 if x != 0 and rem_smax16[x].bit_count() == 1]
    max_j_smax16 = [q for q in j_smax16 if not any(w != q and (w & q) == q for w in j_smax16)]
    s_max16_val = sum(
        len(el_smax16) - 2 * sum(1 for z in el_smax16 if (z & q) == q) for q in max_j_smax16
    )
    # Verify exact Root-Locking Predecessor Defect Identity 2*|up(Q)| = |up(Q_-)| + |lockedAbove(Q)|:
    for q16 in j_smax16:
        e16 = (rem_smax16[q16] & -rem_smax16[q16]).bit_length() - 1
        qm16 = q16 ^ (1 << e16)
        up_q16 = sum(1 for z in el_smax16 if (z & q16) == q16)
        up_qm16 = sum(1 for z in el_smax16 if (z & qm16) == qm16)
        lock16 = sum(
            1 for z in el_smax16 if (z & q16) == q16 and not ((rem_smax16[z] >> e16) & 1)
        )
        require(
            2 * up_q16 == up_qm16 + lock16,
            "SmaxRefuter-16: Root-Locking Predecessor Defect Identity failed",
        )
    require(
        len(el_smax16) == 4549
        and len(j_smax16) == 17
        and len(max_j_smax16) == 13
        and s_max16_val == -1023
        and any(2 * sum(1 for z in el_smax16 if (z & q) == q) <= len(el_smax16) for q in j_smax16),
        f"SmaxRefuter-16: expected |A|=4549, |J|=17, |max(J)|=13, S_max=-1023, got {s_max16_val}",
    )

    # Sink-free cyclically locked refutation SinkFreeSmax-22 (n = 22, |A| = 20162, 0 universal sinks,
    # |rem(E)| = 16 >= 3, |J| = 27, |max(J)| = 5, S_max = -6582 < 0):
    m_sf = 7
    zyeee_sf = (1 << 2) | (1 << 1) | (1 << 3) | (1 << 4) | (1 << 5)
    g1_sf = (1 << 0) | sum(1 << (6 + i_sf) for i_sf in range(m_sf))
    g2_sf = zyeee_sf | sum(1 << (6 + m_sf + i_sf) for i_sf in range(m_sf))
    rules_sf22: list[list[int]] = (
        [[0], [0], [0], [4, 3], [4, 3], [4, 3]]
        + [[1] for _ in range(m_sf)]
        + [[zyeee_sf] for _ in range(m_sf)]
        + [[g1_sf, 1 << 21], [g2_sf, 1 << 20]]
    )
    el_sf22_opt = generate_reachable_sets(22, rules_sf22)
    require(el_sf22_opt is not None, "SinkFreeSmax-22: reachability failed")
    el_sf22 = el_sf22_opt if el_sf22_opt is not None else []
    set_sf22 = set(el_sf22)
    rem_sf22 = {
        x: sum((1 << b_i) for b_i in range(22) if ((x >> b_i) & 1) and ((x ^ (1 << b_i)) in set_sf22))
        for x in el_sf22
    }
    sinks_sf22 = [
        u_i
        for u_i in range(22)
        if all(((x ^ (1 << u_i)) in set_sf22) for x in el_sf22 if ((x >> u_i) & 1))
    ]
    j_sf22 = [x for x in el_sf22 if x != 0 and rem_sf22[x].bit_count() == 1]
    max_j_sf22 = [q for q in j_sf22 if not any(w != q and (w & q) == q for w in j_sf22)]
    s_max_sf22 = sum(
        len(el_sf22) - 2 * sum(1 for z in el_sf22 if (z & q) == q) for q in max_j_sf22
    )
    require(
        len(el_sf22) == 20162
        and all(rem_sf22[x] != 0 for x in el_sf22 if x != 0)
        and sinks_sf22 == []
        and rem_sf22[el_sf22[-1]].bit_count() == 16
        and len(j_sf22) == 27
        and len(max_j_sf22) == 5
        and s_max_sf22 == -6582
        and any(2 * sum(1 for z in el_sf22 if (z & q) == q) <= len(el_sf22) for q in j_sf22),
        f"SinkFreeSmax-22: expected sink-free |A|=20162, S_max=-6582, got sinks={sinks_sf22}, s_max={s_max_sf22}",
    )

    # Non-inductive |J(A/a) \ A_bar| <= 2 and |max(J(A/a) \ A_bar)| <= 2 witnesses & 3-generator
    # fixed-atom outer-only sharpness:
    # (a) TwoOuterLargeDiff-9 (n = 9, atom a = 8, m = 4: |B| = 84, |C| = 121, |A| = 205, r = 3,
    #     s = 2, |D| = 37 > 10 = 2^r + 2*(s-1), |J_out| = 2 closing 2*u_C(R) = 166 < 205);
    # (b) TwoMaxOuterChain-10 (n = 10, atom a = 9: 3 free atoms x0,x1,x2 and two 3-chains
    #     3->4->5 and 6->7->8 unlocked by {x0,x1,x2} or {a}, giving |D| = 105, |J_out(a)| = 6 > 2
    #     ([8, 24, 56, 64, 192, 448]), while |max(J_out(a))| = 2 ([56, 448]) closes
    #     2*u_C(56) = 2*u_C(448) = 64 < 151 = |A| via TwoOuterCover.lean);
    # (c) ThreeOuterFixedAtom(m) on n = 13 + m elements (d = 3 blocks, k = 3 free atoms per block,
    #     m tail elements, fixed atom a = 12 + m):
    #     - Block i in {0,1,2} has bits 4*i+{0,1,2} as free atoms x_{i,0}, x_{i,1}, x_{i,2} (rule [0])
    #       and gated bit y_i = 4*i+3 unlocked by EITHER {x_{i,0}, x_{i,1}, x_{i,2}} (mask 7<<(4*i))
    #       OR fixed atom {a} (mask 1<<(12+m)). Let F_i = 15<<(4*i) denote full block i.
    #     - Each tail element t_r = 12 + r (0 <= r < m) is unlocked by F_0 OR F_1 OR F_2.
    #     - Fixed atom a = 12 + m has rule [0].
    #     Closed-form derivation:
    #     - In B_a = A_bar_a: block i has 8 subsets without F_i (missing y_i unless all 3 x_{i,*}
    #       are present) plus F_i itself (9 feasible subsets total); the m tail bits can be non-empty
    #       iff at least one block equals F_i (9^3 - 8^3 block configs with 2^m tail choices, plus
    #       8^3 block configs with empty tail), so |B_a| = (9^3 - 8^3)*2^m + 8^3.
    #     - In C_a = A / a: {a} unlocks y_0, y_1, y_2 independently, so each block is freely Boolean
    #       (16 subsets, 15 without F_i), giving |C_a| = (16^3 - 15^3)*2^m + 15^3 and exact outer
    #       contraction join-irreducibles J_out(a) = [R_0, R_1, R_2] = [1<<3, 1<<7, 1<<11] = [8, 128, 2048]
    #       (each R_i = {y_i} holding a private element outside the union of the other two).
    #     - For R_i = {y_i}: in block i, 8 subsets contain y_i (F_i unlocks tails regardless of the
    #       other two blocks: 1 * 16^2 * 2^m; the 7 proper subsets containing y_i need F_j in one of
    #       the other 2 blocks to unlock non-empty tails: 7*(16^2 - 15^2)*2^m + 7*15^2), yielding
    #       u_{C_a}(R_i) = (16^2 + 7*(16^2 - 15^2))*2^m + 7*15^2.
    #     - Inner witness J_0 = F_0 = {x_{0,0}, x_{0,1}, x_{0,2}, y_0} (mask 15) has unique removable
    #       element y_0 in B_a and in A (rem = {y_0}, so J_0 in J(B_a) \ J(C_a)) and unlocks all m
    #       tail bits directly, giving u_{B_a}(J_0) = 9^2 * 2^m and u_{C_a}(J_0) = 16^2 * 2^m.
    #       By AllAtomReduction.lean (fixed_atom_inner_witness_projects_to_other_atom), at distinct
    #       atom b = x_{0,0} (bit 0 != a), J_0 \ {b} = 14 projects into J_out(b) with
    #       2 * u_{A/b}(14) = 2 * (81 + 256) * 2^m = 674 * 2^m <= |A(m)| for all m >= 0, confirming
    #       that |max(J_out(a))| = 3 sharpness applies specifically to fixed-atom outer-only lifting
    #       (2 * u_{C_a}(R_i) <= |A(m)| for m <= 6, failing from m = 7 onward: 124238 > 123951 at m=7,
    #       245326 > 244015 at m=8) while inner / other-atom outer witnesses succeed.
    rules_b_two = [[0], [0], [1], [2]] + [[5, 10] for _ in range(4)]
    el_b_two_opt = generate_reachable_sets(8, rules_b_two)
    require(el_b_two_opt is not None, "TwoOuterLargeDiff-B: reachability failed")
    el_b_two = el_b_two_opt if el_b_two_opt is not None else []
    rules_c_two = [[0], [0], [0], [0]] + [[5, 10] for _ in range(4)]
    el_c_two_opt = generate_reachable_sets(8, rules_c_two)
    require(el_c_two_opt is not None, "TwoOuterLargeDiff-C: reachability failed")
    el_c_two = el_c_two_opt if el_c_two_opt is not None else []
    rem_c_two = verify_is_antimatroid(8, el_c_two, "TwoOuterLargeDiff-C")
    set_b_two = set(el_b_two)
    j_out_two = [
        r
        for r in el_c_two
        if r != 0 and rem_c_two[r].bit_count() == 1 and (r not in set_b_two)
    ]
    diff_two_set = [z for z in el_c_two if z not in set_b_two]
    min_diff_two = [
        m0 for m0 in diff_two_set if not any(y0 != m0 and (y0 & m0) == y0 for y0 in diff_two_set)
    ]

    a9_tmc = 1 << 9
    rules_tmc = [
        [0], [0], [0],
        [7, a9_tmc], [1 << 3], [1 << 4],
        [7, a9_tmc], [1 << 6], [1 << 7],
        [0],
    ]
    el_tmc_opt = generate_reachable_sets(10, rules_tmc)
    require(el_tmc_opt is not None, "TwoMaxOuterChain-10: reachability failed")
    el_tmc = el_tmc_opt if el_tmc_opt is not None else []
    verify_is_antimatroid(10, el_tmc, "TwoMaxOuterChain-10")
    el_b_tmc = [x for x in el_tmc if not (x & a9_tmc)]
    el_c_tmc = sorted({x ^ a9_tmc for x in el_tmc if (x & a9_tmc)})
    rem_c_tmc = verify_is_antimatroid(9, el_c_tmc, "TwoMaxOuterChain-10-C")
    set_b_tmc = set(el_b_tmc)
    j_out_tmc = [
        r for r in el_c_tmc if r != 0 and rem_c_tmc[r].bit_count() == 1 and (r not in set_b_tmc)
    ]
    max_j_out_tmc = [
        r for r in j_out_tmc if not any(w != r and (w & r) == r for w in j_out_tmc)
    ]
    require(
        len(el_tmc) == 151
        and len(el_b_tmc) == 23
        and len(el_c_tmc) == 128
        and j_out_tmc == [8, 24, 56, 64, 192, 448]
        and max_j_out_tmc == [56, 448]
        and all(
            2 * sum(1 for z in el_c_tmc if (z & r) == r) == 64 < len(el_tmc)
            for r in max_j_out_tmc
        ),
        f"TwoMaxOuterChain-10: unexpected |J_out|=6 -> |max(J_out)|=2 witness {j_out_tmc}",
    )

    def three_outer_closed_forms(m_val: int) -> tuple[int, int, int, int, int]:
        b_v = (9**3 - 8**3) * (1 << m_val) + (8**3)
        c_v = (16**3 - 15**3) * (1 << m_val) + (15**3)
        uc_r_v = (16**2 + 7 * (16**2 - 15**2)) * (1 << m_val) + 7 * (15**2)
        ub_j0_v = (9**2) * (1 << m_val)
        uc_j0_v = (16**2) * (1 << m_val)
        return b_v, c_v, uc_r_v, ub_j0_v, uc_j0_v

    for m_emp in (0, 1, 2):
        n_emp = 13 + m_emp
        a_emp_mask = 1 << (12 + m_emp)
        full_blocks_emp = [15 << (4 * idx_b) for idx_b in range(3)]
        rules_sh3: list[list[int]] = []
        for idx_b in range(3):
            rules_sh3.extend([[0], [0], [0], [7 << (4 * idx_b), a_emp_mask]])
        for _ in range(m_emp):
            rules_sh3.append(list(full_blocks_emp))
        rules_sh3.append([0])
        el_a_sh3_opt = generate_reachable_sets(n_emp, rules_sh3)
        require(el_a_sh3_opt is not None, f"ThreeOuterFixedAtom(m={m_emp}): reachability failed")
        el_a_sh3 = el_a_sh3_opt if el_a_sh3_opt is not None else []
        el_b_sh3 = [x for x in el_a_sh3 if not (x & a_emp_mask)]
        el_c_sh3 = sorted({x ^ a_emp_mask for x in el_a_sh3 if (x & a_emp_mask)})
        if m_emp == 0:
            rem_a_sh3 = verify_is_antimatroid(n_emp, el_a_sh3, "ThreeOuterFixedAtom(m=0)")
            require(
                rem_a_sh3[15] == (1 << 3),
                "ThreeOuterFixedAtom(m=0): expected J_0 = 15 to have unique removable element y_0 = 8",
            )
        if m_emp <= 1:
            rem_b_sh3 = verify_is_antimatroid(12 + m_emp, el_b_sh3, f"ThreeOuterFixedAtom-B(m={m_emp})")
            rem_c_sh3 = verify_is_antimatroid(12 + m_emp, el_c_sh3, f"ThreeOuterFixedAtom-C(m={m_emp})")
            set_b_sh3 = set(el_b_sh3)
            j_out_sh3 = [
                r for r in el_c_sh3 if r != 0 and rem_c_sh3[r].bit_count() == 1 and (r not in set_b_sh3)
            ]
            require(
                set_b_sh3.issubset(set(el_c_sh3))
                and len(el_a_sh3) == len(el_b_sh3) + len(el_c_sh3)
                and j_out_sh3 == [8, 128, 2048]
                and rem_b_sh3[15] == (1 << 3)
                and rem_c_sh3[15].bit_count() == 4,
                f"ThreeOuterFixedAtom(m={m_emp}): expected J_out=[8,128,2048] and J_0=15 in J(B)\\J(C)",
            )
        b_cf, c_cf, uc_r_cf, ub_j0_cf, uc_j0_cf = three_outer_closed_forms(m_emp)
        r_cands_sh3 = [8, 128, 2048]
        j0_sh3 = 15
        b0_mask = 1 << 0
        el_b_b0 = {x for x in el_a_sh3 if not (x & b0_mask)}
        el_c_b0 = [x ^ b0_mask for x in el_a_sh3 if (x & b0_mask)]
        r_proj_b0 = j0_sh3 ^ b0_mask  # 14 = {x_{0,1}, x_{0,2}, y_0} in J_out(x_{0,0})
        require(
            len(el_b_sh3) == b_cf
            and len(el_c_sh3) == c_cf
            and all(sum(1 for z in el_c_sh3 if (z & r) == r) == uc_r_cf for r in r_cands_sh3)
            and sum(1 for y in el_b_sh3 if (y & j0_sh3) == j0_sh3) == ub_j0_cf
            and sum(1 for z in el_c_sh3 if (z & j0_sh3) == j0_sh3) == uc_j0_cf
            and (r_proj_b0 not in el_b_b0)
            and sum(1 for z in el_c_b0 if (z & r_proj_b0) == r_proj_b0) == ub_j0_cf + uc_j0_cf,
            f"ThreeOuterFixedAtom(m={m_emp}): empirical counts diverged from closed-form derivation",
        )

    b_m6, c_m6, uc_r_m6, _, _ = three_outer_closed_forms(6)
    b_m7, c_m7, uc_r_m7, ub_j0_m7, uc_j0_m7 = three_outer_closed_forms(7)
    b_sh3, c_sh3, uc_r_sh3, ub_j0_sh3, uc_j0_sh3 = three_outer_closed_forms(8)
    require(
        len(el_b_two) == 84
        and len(el_c_two) == 121
        and len(diff_two_set) == 37
        and len(min_diff_two) == 2
        and len(diff_two_set) > (1 << 3) + 2 * (len(min_diff_two) - 1)
        and j_out_two == [4, 8]
        and all(
            2 * sum(1 for z in el_c_two if (z & r) == r) == 166 < len(el_b_two) + len(el_c_two)
            for r in j_out_two
        )
        and 2 * uc_r_m6 == 63694 <= 63919 == b_m6 + c_m6
        and 2 * uc_r_m7 == 124238 > 123951 == b_m7 + c_m7
        and 2 * (ub_j0_m7 + uc_j0_m7) == 86272 <= 123951
        and 2 * uc_r_sh3 == 245326 > 244015 == b_sh3 + c_sh3
        and 2 * ub_j0_sh3 <= b_sh3
        and 2 * uc_j0_sh3 <= c_sh3,
        "TwoOuterLargeDiff / ThreeOuterFixedAtom fixed-atom outer-only sharpness check failed",
    )

    # (2d) Edelman-Jamison Upper-Cone Dyadic Core-Measure Identity (CoreMeasure.lean),
    #      Outer-Subgenerator Dichotomy (OuterSubgenerator.lean), Three-Outer Cover Layer &
    #      Pairwise Surplus Analysis + Boolean Omega=0 (ThreeOuterCover.lean), and
    #      PartialOuterRefuter(m=7, M) (MinimalCounterexample.lean):
    for label_ej, n_ej, el_ej in [
        ("TwinZ3-1513", 12, el1513),
        ("SingleWitnessRefuter-239", 14, el239),
        ("TwoMaxOuterChain-10", 10, el_tmc),
    ]:
        set_ej = set(el_ej)
        ext_cnt_ej = {
            x: sum(1 for b in range(n_ej) if not ((x >> b) & 1) and ((x | (1 << b)) in set_ej))
            for x in el_ej
        }
        j_ej = [
            x
            for x in el_ej
            if x != 0
            and sum(1 for b in range(n_ej) if ((x >> b) & 1) and ((x ^ (1 << b)) in set_ej)) == 1
        ]
        for w_ej in [0] + j_ej:
            lhs_ej = sum(
                1 << (n_ej - x.bit_count() - ext_cnt_ej[x]) for x in el_ej if (x & w_ej) == w_ej
            )
            require(
                lhs_ej == (1 << (n_ej - w_ej.bit_count())),
                f"{label_ej}: Edelman-Jamison cone identity failed at W={w_ej}",
            )

    # Boolean-lattice Duffus-Sands zero potential check (duffusSandsPotential_eq_zero_of_all_half):
    # On 2^[n] (n >= 1), every join-irreducible is an atom with exact frequency 1/2, so Omega = 0
    # (confirming Omega >= 0, rather than strict Omega > 0, is the universal |A| >= 2 threshold).
    for n_bool in (1, 2, 3, 4):
        el_bool = list(range(1 << n_bool))
        j_bool = [1 << idx_b for idx_b in range(n_bool)]
        omega_num_bool = sum(
            (1 << len(el_bool)) - (1 << (2 * sum(1 for z in el_bool if (z & q) == q)))
            for q in j_bool
        )
        require(omega_num_bool == 0, f"Boolean 2^[{n_bool}]: expected Omega=0")

    # Three-Outer Cover Layer (N0, N1, N2, N3) & Pairwise Surplus Analysis on ThreeOuterFixedAtom(m)
    # (ThreeOuterCover.lean: three_outer_cover_pairwise_only_gt & three_outer_cover_layer_two_gt):
    # At atom a, J_out(a) = [R_0, R_1, R_2] = [8, 128, 2048] has exact subset counts
    #   n_s(m) = 8^(3-s) * ((8^s - 7^s)*2^m + 7^s)  for |S| = s in {0, 1, 2, 3},
    # giving N0 = 512, N1 = 3*n_1(m), N2 = 3*n_2(m), N3 = n_3(m) <= b = 217*2^m + 512,
    # pairwise surplus n_{i,j,~k} - (n_{~i,~j} + (b - N3)) = 10*2^m - 737, and triple excess
    # N2 - (3*N0 + N1 + 3*(b - N3)) = 30*2^m - 2211 (<= 0 for m <= 6: -225/-675 at m=6;
    # > 0 for m >= 7: +287/+861 at m=7, +1311/+3933 at m=8).
    # Switching to atom x_{0,0} (bit 0) projects inner F_0 = 15 to 14 in min(J_out(x_{0,0})) with
    # J_out(x_{0,0}) = {14} u {14 | (1<<(12+r)) : 0 <= r < m}, where at m = 3 the three maximal
    # outer candidates R'_r = 14 | (1<<(12+r)) collapse to N2 << 3*N0 + N1.
    def three_outer_layers_closed(m_val: int) -> tuple[int, int, int, int, int, int, int]:
        b_v = (9**3 - 8**3) * (1 << m_val) + (8**3)
        ns_v = [
            (8 ** (3 - s_i)) * (((8**s_i) - (7**s_i)) * (1 << m_val) + (7**s_i))
            for s_i in range(4)
        ]
        n0_v, n1_v, n2_v, n3_v = ns_v[0], 3 * ns_v[1], 3 * ns_v[2], ns_v[3]
        pair_surp_v = ns_v[2] - (ns_v[0] + ns_v[1] + (b_v - n3_v))
        trip_surp_v = n2_v - (3 * n0_v + n1_v + 3 * (b_v - n3_v))
        return b_v, n0_v, n1_v, n2_v, n3_v, pair_surp_v, trip_surp_v

    for m_chk in (0, 1, 2):
        am_chk = 1 << (12 + m_chk)
        fb_chk = [15 << (4 * idx_c) for idx_c in range(3)]
        rules_chk = (
            [[0], [0], [0], [7, am_chk]]
            + [[0], [0], [0], [7 << 4, am_chk]]
            + [[0], [0], [0], [7 << 8, am_chk]]
            + [list(fb_chk) for _ in range(m_chk)]
            + [[0]]
        )
        el_chk_opt = generate_reachable_sets(13 + m_chk, rules_chk, cap=30000)
        require(el_chk_opt is not None, f"ThreeOuterLayer(m={m_chk}): reachability failed")
        el_chk = el_chk_opt if el_chk_opt is not None else []
        el_c_chk = [x ^ am_chk for x in el_chk if (x & am_chk)]
        r_chk = [8, 128, 2048]
        emp_layers = [0, 0, 0, 0]
        for z_c in el_c_chk:
            emp_layers[sum(1 for r_i in r_chk if (z_c & r_i) == r_i)] += 1
        emp_p12 = sum(
            1
            for z_c in el_c_chk
            if (z_c & 8) == 8 and (z_c & 128) == 128 and (z_c & 2048) != 2048
        )
        emp_n12 = sum(1 for z_c in el_c_chk if (z_c & 8) != 8 and (z_c & 128) != 128)
        b_cf, n0_cf, n1_cf, n2_cf, n3_cf, ps_cf, ts_cf = three_outer_layers_closed(m_chk)
        require(
            emp_layers == [n0_cf, n1_cf, n2_cf, n3_cf]
            and n3_cf <= b_cf
            and emp_p12 - (emp_n12 + (b_cf - n3_cf)) == ps_cf == (8 << m_chk) - 737
            and ts_cf == 3 * ps_cf == (24 << m_chk) - 2211,
            f"ThreeOuterLayer(m={m_chk}): layer/pairwise identity mismatch",
        )
    require(
        three_outer_layers_closed(6)[5:] == (-225, -675)
        and three_outer_layers_closed(7)[5:] == (287, 861)
        and three_outer_layers_closed(8)[5:] == (1311, 3933),
        "ThreeOuterLayer: unexpected m=6 -> 7, 8 pairwise/triple crossover",
    )
    # Cross-atom projection at atom x_{0,0} (bit 0) for m = 3 (note: at m >= 7 where fixed atom a
    # fails outer lifting, max(J_out(x_{0,0})) = {14 | (1<<(12+r)) : 0 <= r < m} has size k = m > 3,
    # so 3-outer layer collapse applies specifically at m = 3 while minimal outer generator
    # 14 in min(J_out(x_{0,0})) directly closes 2*u_{A/x_{0,0}}(14) <= |A(m)| for all m >= 0):
    am3_x0 = 1 << 15
    rules3_x0 = (
        [[0], [0], [0], [7, am3_x0]]
        + [[0], [0], [0], [7 << 4, am3_x0]]
        + [[0], [0], [0], [7 << 8, am3_x0]]
        + [[15, 15 << 4, 15 << 8] for _ in range(3)]
        + [[0]]
    )
    el3_x0_opt = generate_reachable_sets(16, rules3_x0, cap=50000)
    require(el3_x0_opt is not None, "ThreeOuterLayer(m=3, x_00): reachability failed")
    el3_x0 = el3_x0_opt if el3_x0_opt is not None else []
    el_b0_3 = [x for x in el3_x0 if not (x & 1)]
    el_c0_3 = sorted({x ^ 1 for x in el3_x0 if (x & 1)})
    rem_c0_3 = verify_is_antimatroid(16, el_c0_3, "ThreeOuterLayer-C0-m3")
    sb0_3 = set(el_b0_3)
    jout_x0_3 = [
        r for r in el_c0_3 if r != 0 and rem_c0_3[r].bit_count() == 1 and r not in sb0_3
    ]
    max_jout_x0_3 = [14 | (1 << 12), 14 | (1 << 13), 14 | (1 << 14)]
    layers_x0_3 = [0, 0, 0, 0]
    for z_c0 in el_c0_3:
        layers_x0_3[sum(1 for r_i in max_jout_x0_3 if (z_c0 & r_i) == r_i)] += 1
    require(
        jout_x0_3 == [14] + max_jout_x0_3
        and layers_x0_3[2] <= 3 * layers_x0_3[0] + layers_x0_3[1],
        f"ThreeOuterLayer(m=3, x_00): unexpected cross-atom projection {jout_x0_3} {layers_x0_3}",
    )

    # Outer-Subgenerator Dichotomy, PartialOuterRefuter(m=7, M) at M in {0, 2, 4, 16, 17}, and
    # MaximalHCSumSlack-12 (n = 12, |B| = 137, |C| = 161, H_C <= B):
    # In PartialOuterRefuter(m=7, M), B_por = ThreeOuterFixedAtom(m=7) on 20 bits (atom a = bit 19,
    # |B_por| = 123951, all 24 elements of H_{B_por} contained in S = (1<<19)-1, while {y_0, a} in
    # J(B_por) \ H_{B_por} has 2*u_{B_por}({y_0, a}) - |B_por| = +287). In C_por(M) on 20 + M bits,
    # y_1 and y_2 become free and M new tail elements T_0..T_{M-1} are unlocked by S:
    # - Because every T_r requires S = (1<<19)-1, every set in C_por(M) with nonempty M-tail has
    #   20-bit projection equal to S or S | {a} (giving 2*(2^M - 1) nonempty-tail sets, all of
    #   which contain every J_0 <= S, and M outer generators S | {T_r} in H_{C_por(M)} \ B_por
    #   with u_{C_por(M)}(S | {T_r}) = 2^M).
    # - Evaluating C_por(0) directly (|C_por(0)| = 161975) and cross-checking at M in {2, 4}
    #   verifies both the 20-bit projection identity and S | {T_r} in H_C \ B:
    #   * At M = 16 (|C_por(16)| = 293045): H_B cap H_C = empty (max C-slack on H_B is -20295 < 0),
    #     refuting bilateral half-frequency persistence on H_B when H_C <= B is relaxed to
    #     H_C cap B != empty, whereas combined sum-slack on F_1 | {t_0} in H_B is still +60520 > 0.
    #   * At M = 17 (|C_por(17)| = 424117): EVERY J_0 in H_B also fails combined sum-slack
    #     (max combined sum-slack across all 24 elements of H_B is -70552 < 0), while outer
    #     generators S | {T_r} in H_C \ B and reverse sum-slack on {y_0, a} (+37450 > 0) close A.
    # - Independently, MaximalHCSumSlack-12 (n = 12, |B| = 137, |C| = 161) satisfies H_C <= B in
    #   full, yet M_top = {3, 4, 5} in max(J(C)) cap max(J(B)) cap H_C (2*u_C = 156 <= 161) fails
    #   even combined sum-slack 2*u_B(M_top) + 2*u_C(M_top) = 300 > 298 = |B| + |C|.
    am_por = 1 << 19
    fb_por = [15 << (4 * idx_p) for idx_p in range(3)]
    rules_b_por: list[list[int]] = []
    for idx_p in range(3):
        rules_b_por.extend([[0], [0], [0], [7 << (4 * idx_p), am_por]])
    for _ in range(7):
        rules_b_por.append(list(fb_por))
    rules_b_por.append([0])
    el_b_por_opt = generate_reachable_sets(20, rules_b_por)
    require(el_b_por_opt is not None, "PartialOuterRefuter-B: reachability failed")
    el_b_por = el_b_por_opt if el_b_por_opt is not None else []
    sb_por = set(el_b_por)
    jb_por = [
        x
        for x in el_b_por
        if x != 0 and sum(1 for b in range(20) if ((x >> b) & 1) and ((x ^ (1 << b)) in sb_por)) == 1
    ]
    ub_por_map = {q: sum(1 for y in el_b_por if (y & q) == q) for q in jb_por}
    hb_por = [q for q in jb_por if 2 * ub_por_map[q] <= len(el_b_por)]
    s_mask_por = (1 << 19) - 1
    q_ya_por = (1 << 3) | am_por
    ub_ya_por = ub_por_map[q_ya_por]
    rules_c0_por = (
        [[0], [0], [0], [7, am_por], [0], [0], [0], [0], [0], [0], [0], [0]]
        + [list(fb_por) for _ in range(7)]
        + [[0]]
    )
    el_c0_por_opt = generate_reachable_sets(20, rules_c0_por)
    require(el_c0_por_opt is not None, "PartialOuterRefuter-C(M=0): failed")
    el_c0_por = el_c0_por_opt if el_c0_por_opt is not None else []
    uc0_por_map = {q: sum(1 for z in el_c0_por if (z & q) == q) for q in hb_por}
    require(
        len(el_b_por) == 123951
        and len(el_c0_por) == 161975
        and len(hb_por) == 24
        and all((q & s_mask_por) == q for q in hb_por)
        and 2 * ub_ya_por - len(el_b_por) == 287,
        "PartialOuterRefuter-B/C0: unexpected base counts",
    )
    for m_tail_por in (2, 4):
        nc_por = 20 + m_tail_por
        rules_c_por = rules_c0_por + [[s_mask_por] for _ in range(m_tail_por)]
        el_c_por_opt = generate_reachable_sets(nc_por, rules_c_por)
        require(el_c_por_opt is not None, f"PartialOuterRefuter-C(M={m_tail_por}): failed")
        el_c_por = el_c_por_opt if el_c_por_opt is not None else []
        sc_por = set(el_c_por)
        nonempty_proj_por = {z & ((1 << 20) - 1) for z in el_c_por if (z >> 20) != 0}
        jc_por = [
            x
            for x in el_c_por
            if x != 0
            and sum(1 for b in range(nc_por) if ((x >> b) & 1) and ((x ^ (1 << b)) in sc_por)) == 1
        ]
        set_jc_por = set(jc_por)
        jout_por = [r for r in jc_por if r not in sb_por]
        s_tr_por = [s_mask_por | (1 << (20 + r_p)) for r_p in range(m_tail_por)]
        uc_ya_por = sum(1 for z in el_c_por if (z & q_ya_por) == q_ya_por)
        t_mult = (1 << m_tail_por) - 1
        max_hb_slack_por = max(
            len(el_c_por) - 2 * sum(1 for z in el_c_por if (z & j0) == j0) for j0 in hb_por
        )
        max_hb_sum_por = max(
            (len(el_b_por) + len(el_c_por))
            - 2 * (ub_por_map[j0] + sum(1 for z in el_c_por if (z & j0) == j0))
            for j0 in hb_por
        )
        require(
            sb_por.issubset(sc_por)
            and nonempty_proj_por == {s_mask_por, s_mask_por | am_por}
            and all(
                (w in set_jc_por)
                and (w not in sb_por)
                and sum(1 for z in el_c_por if (z & w) == w) == (1 << m_tail_por)
                and 2 * sum(1 for z in el_c_por if (z & w) == w) <= len(el_c_por)
                for w in s_tr_por
            )
            and all(
                (j0 in set_jc_por) or any(r != j0 and (j0 & r) == r for r in jout_por)
                for j0 in jb_por
            )
            and len(el_c_por) == len(el_c0_por) + 2 * t_mult
            and (q_ya_por in set_jc_por)
            and 2 * uc_ya_por - len(el_c_por) == -37737
            and max_hb_slack_por
            == max((len(el_c0_por) + 2 * t_mult) - 2 * (uc0_por_map[j0] + 2 * t_mult) for j0 in hb_por)
            and max_hb_sum_por
            == max(
                (len(el_b_por) - 2 * ub_por_map[j0])
                + ((len(el_c0_por) + 2 * t_mult) - 2 * (uc0_por_map[j0] + 2 * t_mult))
                for j0 in hb_por
            ),
            f"PartialOuterRefuter-C(M={m_tail_por}): empirical cross-check failed",
        )
    t_mult16 = (1 << 16) - 1
    t_mult17 = (1 << 17) - 1
    max_c_slack16 = max(
        (len(el_c0_por) + 2 * t_mult16) - 2 * (uc0_por_map[j0] + 2 * t_mult16) for j0 in hb_por
    )
    max_sum_slack16 = max(
        (len(el_b_por) - 2 * ub_por_map[j0])
        + ((len(el_c0_por) + 2 * t_mult16) - 2 * (uc0_por_map[j0] + 2 * t_mult16))
        for j0 in hb_por
    )
    max_c_slack17 = max(
        (len(el_c0_por) + 2 * t_mult17) - 2 * (uc0_por_map[j0] + 2 * t_mult17) for j0 in hb_por
    )
    max_sum_slack17 = max(
        (len(el_b_por) - 2 * ub_por_map[j0])
        + ((len(el_c0_por) + 2 * t_mult17) - 2 * (uc0_por_map[j0] + 2 * t_mult17))
        for j0 in hb_por
    )
    require(
        max_c_slack16 == -20295 < 0
        and max_sum_slack16 == 60520 > 0
        and max_c_slack17 == -151367 < 0
        and max_sum_slack17 == -70552 < 0
        and 2 * (1 << 16) <= len(el_c0_por) + 2 * t_mult16
        and 2 * (1 << 17) <= len(el_c0_por) + 2 * t_mult17
        and (-287 + 37737) == 37450 > 0,
        "PartialOuterRefuter(M=16,17): expected M=16 bilateral failure (-20295, sum +60520) and M=17 sum-slack failure (-70552)",
    )

    rules_mhc_b = [[0], [0], [3], [0], [0], [24, 7], [8]] + [[16 | 32 | 7] for _ in range(5)]
    rules_mhc_c = [[0], [0], [0], [0], [0], [24, 7], [8]] + [[16 | 32 | 7] for _ in range(5)]
    el_mhc_b_opt = generate_reachable_sets(12, rules_mhc_b)
    el_mhc_c_opt = generate_reachable_sets(12, rules_mhc_c)
    require(
        el_mhc_b_opt is not None and el_mhc_c_opt is not None,
        "MaximalHCSumSlack-12: reachability failed",
    )
    el_mhc_b = el_mhc_b_opt if el_mhc_b_opt is not None else []
    el_mhc_c = el_mhc_c_opt if el_mhc_c_opt is not None else []
    rem_mhc_b = verify_is_antimatroid(12, el_mhc_b, "MaximalHCSumSlack-12-B")
    rem_mhc_c = verify_is_antimatroid(12, el_mhc_c, "MaximalHCSumSlack-12-C")
    j_mhc_b = [x for x in el_mhc_b if x != 0 and rem_mhc_b[x].bit_count() == 1]
    j_mhc_c = [x for x in el_mhc_c if x != 0 and rem_mhc_c[x].bit_count() == 1]
    h_mhc_c = [
        x for x in j_mhc_c if 2 * sum(1 for z in el_mhc_c if (z & x) == x) <= len(el_mhc_c)
    ]
    m_top_mhc = 8 | 16 | 32
    ub_m_top = sum(1 for z in el_mhc_b if (z & m_top_mhc) == m_top_mhc)
    uc_m_top = sum(1 for z in el_mhc_c if (z & m_top_mhc) == m_top_mhc)
    require(
        len(el_mhc_b) == 137
        and len(el_mhc_c) == 161
        and set(el_mhc_b).issubset(set(el_mhc_c))
        and set(h_mhc_c).issubset(set(el_mhc_b))
        and (m_top_mhc in h_mhc_c)
        and not any(w != m_top_mhc and (w & m_top_mhc) == m_top_mhc for w in j_mhc_c)
        and not any(w != m_top_mhc and (w & m_top_mhc) == m_top_mhc for w in j_mhc_b)
        and 2 * ub_m_top == 144 > len(el_mhc_b)
        and 2 * uc_m_top == 156 <= len(el_mhc_c)
        and 2 * ub_m_top + 2 * uc_m_top == 300 > 298 == len(el_mhc_b) + len(el_mhc_c),
        "MaximalHCSumSlack-12: expected maximal H_C element to violate combined sum-slack under H_C <= B",
    )

    # (3) Coatom seesaw split verification:
    #     - On TwinZ3-1513, the 6 non-atom coatoms split into 3 first-disjunct coatoms u in {2, 5, 8}
    #       (|A_u| = 666 <= 847 = |A_bar|) and 3 second-disjunct lifted-witness coatoms u in {1, 4, 7}
    #       (|A_u| = 921 > 592 = |A_bar|, where J_0 in J(A_bar) lifts via 2 * |A_u cap up(J_0)| <= 921);
    #     - SeesawLift-52 (n = 7, |A| = 52) provides a compact standalone second-disjunct witness
    #       (|A_u| = 32 > 20 = |A_bar| at non-atom coatom u = 1).
    nonatom_rem_top1513 = [
        b for b in range(12) if ((rem1513[top1513] >> b) & 1) and (b not in set(atoms1513))
    ]
    require(
        nonatom_rem_top1513 == [1, 2, 4, 5, 7, 8],
        f"TwinZ3-1513: expected non-atom top-removable elements [1, 2, 4, 5, 7, 8], got {nonatom_rem_top1513}",
    )
    first_disj_cnt1513 = 0
    second_disj_only_cnt1513 = 0
    for u_c in nonatom_rem_top1513:
        el_u_c = [x for x in el1513 if (x >> u_c) & 1]
        el_bar_c = [x for x in el1513 if not ((x >> u_c) & 1)]
        bar_set_c = set(el_bar_c)
        j_bar_c = [
            s
            for s in el_bar_c
            if s != 0
            and sum(1 for k_b in range(12) if ((s >> k_b) & 1) and ((s ^ (1 << k_b)) in bar_set_c)) == 1
        ]
        if len(el_u_c) <= len(el_bar_c):
            require(
                len(el_u_c) == 666 and len(el_bar_c) == 847,
                f"TwinZ3-1513: unexpected first-disjunct sizes at u={u_c}",
            )
            first_disj_cnt1513 += 1
        else:
            require(
                len(el_u_c) == 921
                and len(el_bar_c) == 592
                and any(
                    2 * sum(1 for y in el_bar_c if (y & j0) == j0) <= len(el_bar_c)
                    and 2 * sum(1 for x in el_u_c if (x & j0) == j0) <= len(el_u_c)
                    for j0 in j_bar_c
                ),
                f"TwinZ3-1513: second-disjunct coatom seesaw lift failed at u={u_c}",
            )
            second_disj_only_cnt1513 += 1
    require(
        first_disj_cnt1513 == 3 and second_disj_only_cnt1513 == 3,
        f"TwinZ3-1513: expected (3, 3) coatom seesaw split, got {(first_disj_cnt1513, second_disj_only_cnt1513)}",
    )

    rules_ssl = [
        [0],
        [1 << 0],
        [(1 << 0) | (1 << 1), 1 << 5],
        [(1 << 0) | (1 << 1), 1 << 5],
        [(1 << 0) | (1 << 1), 1 << 5],
        [0],
        [(1 << 0) | (1 << 1), (1 << 5) | (1 << 2) | (1 << 3) | (1 << 4)],
    ]
    el_ssl_opt = generate_reachable_sets(7, rules_ssl)
    require(el_ssl_opt is not None, "SeesawLift-52: reachability failed")
    el_ssl = el_ssl_opt if el_ssl_opt is not None else []
    rem_ssl = verify_is_antimatroid(7, el_ssl, "SeesawLift-52")
    set_ssl = set(el_ssl)
    top_ssl = (1 << 7) - 1
    au_ssl = [x for x in el_ssl if (x >> 1) & 1]
    abar_ssl = [x for x in el_ssl if not ((x >> 1) & 1)]
    abar_set_ssl = set(abar_ssl)
    j_abar_ssl = [
        s
        for s in abar_ssl
        if s != 0
        and sum(1 for k_b in range(7) if ((s >> k_b) & 1) and ((s ^ (1 << k_b)) in abar_set_ssl)) == 1
    ]
    require(
        len(el_ssl) == 52
        and top_ssl in set_ssl
        and ((rem_ssl[top_ssl] >> 1) & 1) == 1
        and (1 << 1) not in set_ssl
        and len(au_ssl) == 32
        and len(abar_ssl) == 20
        and len(au_ssl) > len(abar_ssl)
        and any(
            2 * sum(1 for y in abar_ssl if (y & j0) == j0) <= len(abar_ssl)
            and 2 * sum(1 for x in au_ssl if (x & j0) == j0) <= len(au_ssl)
            for j0 in j_abar_ssl
        ),
        "SeesawLift-52: expected second-disjunct coatom seesaw witness with |A_u| > |A_bar|",
    )

    # Verify forall_ground_exists_locked_of_no_supIrred_in_dl on TwinZ3-1513 (every ground element locked somewhere):
    for b_g in range(12):
        require(
            any(((x_g >> b_g) & 1) and not ((rem1513[x_g] >> b_g) & 1) for x_g in el1513),
            f"TwinZ3-1513: ground element {b_g} was universally removable despite J cap D(L) = empty",
        )

    return total_neg_bd, total_mdef_argmin


def verify_exhaustive_m4_census() -> tuple[int, int, int, int, int]:
    full = 15
    families: list[list[int]] = []

    def backtrack(cand: int, chosen_mask: int) -> None:
        if cand == full:
            el = [i for i in range(full + 1) if (chosen_mask >> i) & 1]
            if len(el) >= 2:
                families.append(el)
            return
        backtrack(cand + 1, chosen_mask)
        ok = True
        tmp = chosen_mask
        while tmp:
            lsb = tmp & -tmp
            x = lsb.bit_length() - 1
            inter = x & cand
            if inter != cand and not ((chosen_mask >> inter) & 1):
                ok = False
                break
            tmp ^= lsb
        if ok:
            backtrack(cand + 1, chosen_mask | (1 << cand))

    backtrack(0, 1 << full)
    require(
        len(families) == 2479,
        f"m=4 labeled census: expected 2479 families, got {len(families)}",
    )

    usm_cnt = 0
    non_usm_cnt = 0
    non_usm_argmin_fails = 0
    empty_def_cnt = 0
    single_witness_cnt = 0
    for fam in families:
        elems = sorted(fam, key=lambda x: (x.bit_count(), x))
        n_l = len(elems)
        idx = {s: i for i, s in enumerate(elems)}
        covers: list[list[int]] = [[] for _ in range(n_l)]
        preds: list[list[int]] = [[] for _ in range(n_l)]
        for j in range(n_l):
            sj = elems[j]
            covered = [False] * j
            for i in range(j - 1, -1, -1):
                if not covered[i]:
                    si = elems[i]
                    if (si & sj) == si:
                        covers[i].append(j)
                        preds[j].append(i)
                        for k in range(i):
                            if (elems[k] & si) == elems[k]:
                                covered[k] = True
        cov_set = [set(c) for c in covers]
        is_usm = True
        for m in range(n_l):
            cm = covers[m]
            for i1 in range(len(cm)):
                a = cm[i1]
                for i2 in range(i1 + 1, len(cm)):
                    b = cm[i2]
                    u = elems[a] | elems[b]
                    jv = elems[-1]
                    for c in range(max(a, b), n_l):
                        sc = elems[c]
                        if (sc & u) == u:
                            jv &= sc
                    ji = idx[jv]
                    if ji not in cov_set[a] or ji not in cov_set[b]:
                        is_usm = False
                        break
                if not is_usm:
                    break
            if not is_usm:
                break
        if is_usm:
            usm_cnt += 1
        else:
            non_usm_cnt += 1

        j_indices = [j for j in range(n_l) if len(preds[j]) == 1]
        require(len(j_indices) >= 1, "m=4 labeled census: empty J(L) on |L| >= 2")
        # Converse UnionClosedDualLattice check on grounded union-closed complement uc_fam:
        uc_fam = [full ^ x for x in elems]
        uc_ground = 0
        for c in uc_fam:
            uc_ground |= c
        max_avoid_uc = {
            b: 0 for b in range(4) if (uc_ground >> b) & 1
        }
        for b in max_avoid_uc:
            mv = 0
            for c in uc_fam:
                if not ((c >> b) & 1):
                    mv |= c
            max_avoid_uc[b] = mv
        for j in j_indices:
            q_uc = full ^ elems[j]
            matched_ground = [
                b
                for b, mv in max_avoid_uc.items()
                if not ((q_uc >> b) & 1) and mv == q_uc
            ]
            require(
                len(matched_ground) >= 1,
                f"m=4 labeled census: exists_eq_maxAvoidingSet_of_supIrred failed at {q_uc}",
            )
        require(
            any(
                len(uc_fam) <= 2 * sum(1 for c in uc_fam if (c >> b) & 1)
                for b in max_avoid_uc
            ),
            "m=4 labeled census: grounded union-closed set-family Frankl check failed",
        )
        j_stats: list[tuple[int, int, int]] = []
        best_surplus = -n_l
        for j in j_indices:
            sj = elems[j]
            up_cnt = 0
            bd_cnt = 0
            def_cnt = 0
            excess_cnt = 0
            for x in range(j, n_l):
                if (elems[x] & sj) == sj:
                    up_cnt += 1
                    deg = sum(1 for y in preds[x] if (elems[y] & sj) != sj)
                    bd_cnt += deg
                    if deg == 0:
                        def_cnt += 1
                    elif deg >= 2:
                        excess_cnt += deg - 1
            non_bd_cnt = 0
            for y in range(n_l):
                sy = elems[y]
                if (sy & sj) != sj:
                    u = sy | sj
                    jv = elems[-1]
                    for c in range(max(y, j), n_l):
                        sc = elems[c]
                        if (sc & u) == u:
                            jv &= sc
                    if idx[jv] not in cov_set[y]:
                        non_bd_cnt += 1
            require(
                n_l + def_cnt == 2 * up_cnt + excess_cnt + non_bd_cnt,
                f"m=4 labeled census: master exact half-size identity failed at {j}",
            )
            j_stats.append((up_cnt, bd_cnt - up_cnt, j))
            best_surplus = max(best_surplus, bd_cnt - up_cnt)
        require(
            best_surplus >= 0,
            f"m=4 labeled census: boundary-cover criterion failed with surplus {best_surplus}",
        )
        min_up = min(u for u, _, _ in j_stats)
        argmin_ok = all(diff >= 0 for u, diff, _ in j_stats if u == min_up)
        if is_usm:
            require(
                argmin_ok,
                "m=4 labeled census: USM family violated argmin |up(j)| => |bd(up(j))| >= |up(j)|",
            )
            for u, _, j_i in j_stats:
                if u == min_up:
                    sjs = elems[j_i]
                    up_nodes = [x for x in range(j_i, n_l) if (elems[x] & sjs) == sjs]
                    b_nodes: set[int] = set()
                    for x in up_nodes:
                        for y in preds[x]:
                            if (elems[y] & sjs) != sjs:
                                b_nodes.add(y)
                    b_list = sorted(b_nodes)
                    adj = {
                        x: [y for y in b_list if (elems[x] & elems[y]) == elems[y]]
                        for x in up_nodes
                    }
                    require(
                        max_bipartite_matching(adj, up_nodes) == len(up_nodes),
                        "m=4 labeled census: USM order-lowering matching failed",
                    )
                    bdeg = {
                        x: sum(1 for y in preds[x] if (elems[y] & sjs) != sjs)
                        for x in up_nodes
                    }
                    defs_m4 = [x for x in up_nodes if bdeg[x] == 0]
                    surps_m4 = [s for s in up_nodes if bdeg[s] >= 2]
                    for s in surps_m4:
                        dd_m4 = [
                            x
                            for x in defs_m4
                            if x != s
                            and (elems[x] & elems[s]) == elems[s]
                            and not any(
                                s2 != s
                                and s2 != x
                                and (elems[s2] & elems[s]) == elems[s]
                                and (elems[x] & elems[s2]) == elems[s2]
                                for s2 in surps_m4
                            )
                        ]
                        require(
                            len(dd_m4) <= bdeg[s] - 1,
                            "m=4 labeled census: USM directDeficits layer bound failed",
                        )
        elif not argmin_ok:
            non_usm_argmin_fails += 1

        # Verify universal cross-filter decomposition & separate empty-deficit vs single-witness-certified families:
        def join_m4(a_i: int, b_i: int) -> int:
            u_m = elems[a_i] | elems[b_i]
            jv_m = elems[-1]
            for c_i in range(max(a_i, b_i), n_l):
                sc_m = elems[c_i]
                if (sc_m & u_m) == u_m:
                    jv_m &= sc_m
            return idx[jv_m]

        ups_m4 = {
            a_i: [x_i for x_i in range(a_i, n_l) if (elems[x_i] & elems[a_i]) == elems[a_i]]
            for a_i in range(n_l)
        }
        has_empty_def_argmin = False
        has_single_witness_argmin = False
        for u_val, _, j_i in j_stats:
            if u_val != min_up:
                continue
            sj_m = elems[j_i]
            defs_m = [
                x_i
                for x_i in ups_m4[j_i]
                if sum(1 for y_i in preds[x_i] if (elems[y_i] & sj_m) != sj_m) == 0
            ]
            if not defs_m:
                has_empty_def_argmin = True
            else:
                sq_ok = any(
                    2 * len(ups_m4[join_m4(j_i, q_i)])
                    + sum(1 for d_i in defs_m if (elems[d_i] & elems[q_i]) != elems[q_i])
                    <= u_val
                    for q_i in j_indices
                )
                require(
                    sq_ok,
                    f"m=4 labeled census: single-witness partial-deficit bound failed on argmin {j_i}",
                )
                has_single_witness_argmin = True
        if has_single_witness_argmin:
            single_witness_cnt += 1
        elif has_empty_def_argmin:
            empty_def_cnt += 1
        else:
            require(False, "m=4 labeled census: no argmin certified")

    require(usm_cnt == 693 and non_usm_cnt == 1786, "m=4 labeled census: unexpected USM split")
    require(
        non_usm_argmin_fails == 12
        and empty_def_cnt == 2467
        and single_witness_cnt == 12,
        f"m=4 labeled census: unexpected split empty_def={empty_def_cnt}, single_wit={single_witness_cnt}, fails={non_usm_argmin_fails}",
    )
    return usm_cnt, non_usm_cnt, non_usm_argmin_fails, empty_def_cnt, single_witness_cnt


def verify_reproducible_seeded_benchmark() -> tuple[int, int, int, int]:
    rng = random.Random(20261214)
    gen_checked = 0
    seeded_neg_bd = 0
    seeded_mdef_argmin = 0
    while gen_checked < 300:
        n = rng.randint(5, 9)
        rules: list[list[int]] = []
        for x in range(n):
            clauses = [0] if (x < 2 or rng.random() < 0.12) else []
            for _ in range(rng.randint(1, 3)):
                pool = [y for y in range(n) if y != x]
                m = 0
                for y in rng.sample(pool, rng.randint(1, min(3, n - 1))):
                    m |= 1 << y
                if m not in clauses:
                    clauses.append(m)
            rules.append(clauses)
        elems = generate_reachable_sets(n, rules, cap=300)
        if elems is None or len(elems) < 2:
            continue
        es = set(elems)
        rem = {
            x: sum((1 << e) for e in range(n) if ((x >> e) & 1) and (x ^ (1 << e)) in es)
            for x in elems
        }
        _, neg_c, mdef_c = verify_maximal_master_erase_bound(
            n, elems, rem, f"seeded-gen-{gen_checked}"
        )
        seeded_neg_bd += neg_c
        seeded_mdef_argmin += mdef_c
        verify_argmin_order_lowering_matching(n, elems, rem, f"seeded-gen-{gen_checked}")
        gen_checked += 1

    z3_checked = 0
    while z3_checked < 200:
        b = 3
        n = 9
        base_rules: list[list[int]] = []
        for t in range(b):
            clauses = [0] if (t == 0 and rng.random() < 0.75) else []
            for _ in range(rng.randint(1, 3)):
                pool = [y for y in range(n) if y != t]
                m = 0
                for y in rng.sample(pool, rng.randint(1, 3)):
                    m |= 1 << y
                if m not in clauses:
                    clauses.append(m)
            base_rules.append(clauses)
        rules = [
            [shift_z3_mask(cl, g, b) for cl in base_rules[t]]
            for g in range(3)
            for t in range(b)
        ]
        elems = generate_reachable_sets(n, rules, cap=250)
        if elems is None or len(elems) < 2:
            continue
        es = set(elems)
        rem = {
            x: sum((1 << e) for e in range(n) if ((x >> e) & 1) and (x ^ (1 << e)) in es)
            for x in elems
        }
        _, neg_z, mdef_z = verify_maximal_master_erase_bound(
            n, elems, rem, f"seeded-z3-{z3_checked}"
        )
        seeded_neg_bd += neg_z
        seeded_mdef_argmin += mdef_z
        verify_argmin_order_lowering_matching(n, elems, rem, f"seeded-z3-{z3_checked}")
        z3_checked += 1

    return gen_checked, z3_checked, seeded_neg_bd, seeded_mdef_argmin


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--tamper-dl-claim", action="store_true")
    parser.add_argument("--tamper-boundary-bound", action="store_true")
    parser.add_argument("--tamper-union-closure", action="store_true")
    args = parser.parse_args()

    verify_z3_dl_obstruction_and_boundary_cert(
        tamper_dl=args.tamper_dl_claim,
        tamper_boundary=args.tamper_boundary_bound,
        tamper_union=args.tamper_union_closure,
    )
    wit_neg_bd, wit_mdef_argmin = verify_universal_max_nonatom_witnesses()
    usm_cnt, non_usm_cnt, non_usm_argmin_fails, empty_def_cnt, single_wit_cnt = (
        verify_exhaustive_m4_census()
    )
    gen_cnt, z3_cnt, seed_neg_bd, seed_mdef_argmin = verify_reproducible_seeded_benchmark()
    tot_neg_bd = wit_neg_bd + seed_neg_bd
    tot_mdef_argmin = wit_mdef_argmin + seed_mdef_argmin
    require(
        tot_neg_bd >= 2 and tot_mdef_argmin >= 12,
        f"Expected substantive negative-surplus and multi-deficit argmin coverage, "
        f"got neg_bd={tot_neg_bd}, multi_def_argmin={tot_mdef_argmin}",
    )
    print(
        f"VERIFIED: Z3-109 (J intersect D(L) = 0, 1' = top, 3 argmins with |deficit| = 1, "
        f"6 rank-4 surpluses [5,5,5,8,8,8]), CrossGate-19, ChainBlowup-28 (|max(N)| = 3, 17/28), "
        f"Locker-251 (unique argmin 0b1111), Relay-186 (J_chain directDeficits 4>1 vs argmin 20/8), "
        f"TwinLock-15 (bd sharpness 6/7 at |deficit| = 2, half-size 14/15 via nonBoundaryCompl=2), "
        f"TwinLockLift-45 (|deficit| = 5 >= 4 = 2+|nonBoundaryCompl|, 6 large subsets -> 2 lower ideals, pure 4/5 vs comp 6>=5), "
        f"TwinZ3-1513 (J intersect D(L) = 0, 1' = top, 6 rank-4 argmins with |deficit| = 3 & max directDeficits = 1), "
        f"MeetSepZ3-1841 (1' = top, argmin intersect D(L) = 0, 6 meet-separated 2-deficit argmins), "
        f"LockerBlowup-2897 (unique argmin |J*| = 5 with |deficit| = 7 & directDeficits 7>1 resolved by "
        f"7/7 strict-descent matching & avoid-two 7<=165), TopLockZ3-729 & TopLockZ3-5473 (all 12 & 27 argmins verified: "
        f"J intersect D(L) = 0, 1' = top, |J*| = 4 with |deficit| = 3 (729) & |deficit| = 7 > max(2, |J*|) = 4 (5473), "
        f"strict-descent 1/3 & 1/7 and order-lowering 130/132 & 970/976 refuted while Hall+nonBoundaryCompl & single-witness pass), "
        f"SingleWitnessRefuter-239 (unique argmin |up(J*)| = 65, |bd| = 49 < 65, |deficit| = 27: single-witness refuted 73 > 65 "
        f"while multiplicity-bounded |C|=3, mu=2 passes 246 <= 249) & AsympRefuter(13,4) (closed-form argmin |deficit| >= 2 + |nonBoundaryCompl| "
        f"closed by sink removability), all 2479 labeled m=4 families ({usm_cnt} USM + {non_usm_cnt} non-USM with "
        f"{non_usm_argmin_fails} argmin bd failures: {empty_def_cnt} empty-deficit + {single_wit_cnt}/12 single-witness "
        f"verified), and {gen_cnt}+{z3_cnt} seeded antimatroids (strict Q_e compensation on {tot_neg_bd}/{tot_neg_bd} "
        f"non-argmin negative-bd maximal J + 1/1 argmin nonBoundaryCompl compensation; {tot_mdef_argmin} multi-deficit argmins verified)."
    )


if __name__ == "__main__":
    main()
