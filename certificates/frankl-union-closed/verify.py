#!/usr/bin/env python3
"""Independent verifier for boundary-cover certificates, beyond-D(L) single-deficit
witnesses, universal max-non-atom sharpness witnesses, labeled m=4 census, and
reproducible minimum-filter matching checks for Frankl's union-closed sets conjecture.

Runs under `python3 -E -B -O` without `assert` statements.
"""

from __future__ import annotations

import argparse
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


def verify_maximal_master_erase_bound(
    n: int, elems: list[int], rem_mask: dict[int, int], label: str
) -> int:
    """Verifies the exact deletion-filter identity
      |bd(up(J))| + |J| * |up(J)| = sum_{e in J} |{Z in A : J \\ {e} <= Z}|
    and the Global Deletion-Filter Master Inequality
      |up(J)| + sum_{e in J} min_{Q in Q_e U {J}} |up(Q)| <= sum_{e in J} |{Z in A : J \\ {e} <= Z}|
    across ALL maximal join-irreducibles J in max(J(A)), plus the induced global half-size bound
    |bd(up(J*))| >= |up(J*)| and 2 * |up(J*)| <= |A| on every minimum-filter J* (without assuming
    any lower-ideal order-lowering matching).
    """
    join_irreds = [s for s in elems if s != 0 and rem_mask[s].bit_count() == 1]
    require(len(join_irreds) >= 1, f"{label}: empty J(L)")
    ups = {q: [x for x in elems if (x & q) == q] for q in join_irreds}
    up_cnts = {q: len(ups[q]) for q in join_irreds}
    min_up = min(up_cnts.values())
    max_jis = [
        j for j in join_irreds if not any(q != j and (q & j) == j for q in join_irreds)
    ]
    require(len(max_jis) >= 1, f"{label}: empty max(J(L))")

    for j in max_jis:
        up_j = ups[j]
        u_j = len(up_j)
        bd_cnt = sum((rem_mask[x] & j).bit_count() for x in up_j)
        bits_j = [e for e in range(n) if (j >> e) & 1]
        sum_erase = 0
        sum_phi = 0
        for e in bits_j:
            er = j ^ (1 << e)
            sum_erase += sum(1 for z in elems if (z & er) == er)
            cands = [
                q for q in join_irreds if ((q >> e) & 1) and (q & j) != j
            ] + [j]
            sum_phi += min(up_cnts[q] for q in cands)
        require(
            bd_cnt + len(bits_j) * u_j == sum_erase,
            f"{label}: deletion-filter sum identity failed at {j}",
        )
        require(
            u_j + sum_phi <= sum_erase,
            f"{label}: global deletion-filter master inequality failed at {j} "
            f"({u_j} + {sum_phi} > {sum_erase})",
        )
        if u_j == min_up:
            require(
                bd_cnt >= u_j and 2 * u_j <= len(elems),
                f"{label}: master-bound argmin check failed at {j}",
            )
    return len(max_jis)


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

    # Verify Joshi-Waphare 1' = top on Z3-109 as well
    jw_one_prime = 0
    for q in join_irreds:
        jw_one_prime |= q ^ rem_mask[q]
    require(
        jw_one_prime == elems[-1],
        f"Z3-109: expected Joshi-Waphare 1' == top, got {jw_one_prime}",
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
    verify_maximal_master_erase_bound(n, elems, rem_mask, "Z3-109")
    verify_argmin_order_lowering_matching(n, elems, rem_mask, "Z3-109")


def verify_universal_max_nonatom_witnesses() -> None:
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
    verify_maximal_master_erase_bound(9, el28, rem28, "ChainBlowup-28")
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
    require(
        argmins186 == [j_star186] and min_up186 == 8 and bd_star186 == 20,
        f"Relay-186: unexpected argmin stats {argmins186}, min_up={min_up186}, bd={bd_star186}",
    )
    max_cnt186 = verify_maximal_master_erase_bound(11, el186, rem186, "Relay-186")
    require(max_cnt186 == 7, f"Relay-186: expected 7 maximal join-irreducibles, got {max_cnt186}")
    verify_argmin_order_lowering_matching(11, el186, rem186, "Relay-186")


def verify_exhaustive_m4_census() -> tuple[int, int, int]:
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
        j_stats: list[tuple[int, int, int]] = []
        best_surplus = -n_l
        for j in j_indices:
            sj = elems[j]
            up_cnt = 0
            bd_cnt = 0
            for x in range(j, n_l):
                if (elems[x] & sj) == sj:
                    up_cnt += 1
                    bd_cnt += sum(1 for y in preds[x] if (elems[y] & sj) != sj)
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
        elif not argmin_ok:
            non_usm_argmin_fails += 1

    require(usm_cnt == 693 and non_usm_cnt == 1786, "m=4 labeled census: unexpected USM split")
    require(
        non_usm_argmin_fails == 12,
        f"m=4 labeled census: expected 12 non-USM argmin failures, got {non_usm_argmin_fails}",
    )
    return usm_cnt, non_usm_cnt, non_usm_argmin_fails


def verify_reproducible_seeded_benchmark() -> tuple[int, int]:
    rng = random.Random(20261214)
    gen_checked = 0
    while gen_checked < 300:
        n = rng.randint(5, 8)
        rules: list[list[int]] = []
        for x in range(n):
            clauses = [0] if (x < 2 or rng.random() < 0.2) else []
            for _ in range(rng.randint(1, 3)):
                pool = [y for y in range(n) if y != x]
                m = 0
                for y in rng.sample(pool, rng.randint(1, min(3, n - 1))):
                    m |= 1 << y
                if m not in clauses:
                    clauses.append(m)
            rules.append(clauses)
        elems = generate_reachable_sets(n, rules, cap=250)
        if elems is None or len(elems) < 2:
            continue
        es = set(elems)
        rem = {
            x: sum((1 << e) for e in range(n) if ((x >> e) & 1) and (x ^ (1 << e)) in es)
            for x in elems
        }
        verify_maximal_master_erase_bound(n, elems, rem, f"seeded-gen-{gen_checked}")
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
        verify_maximal_master_erase_bound(n, elems, rem, f"seeded-z3-{z3_checked}")
        verify_argmin_order_lowering_matching(n, elems, rem, f"seeded-z3-{z3_checked}")
        z3_checked += 1

    return gen_checked, z3_checked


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
    verify_universal_max_nonatom_witnesses()
    usm_cnt, non_usm_cnt, non_usm_argmin_fails = verify_exhaustive_m4_census()
    gen_cnt, z3_cnt = verify_reproducible_seeded_benchmark()
    print(
        f"VERIFIED: Z3-109 (J intersect D(L) = 0, 1' = top, 3 argmins with |deficit| = 1, "
        f"6 rank-4 surpluses [5,5,5,8,8,8]), CrossGate-19, ChainBlowup-28 (|max(N)| = 3, 17/28), "
        f"Locker-251 (unique argmin 0b1111), Relay-186 (lower-ideal matching 17/20 vs global bd 44/20 "
        f"& unique argmin 20/8), all 2479 labeled m=4 families ({usm_cnt} USM with 0 matching failures + "
        f"{non_usm_cnt} non-USM with {non_usm_argmin_fails} argmin failures), and "
        f"{gen_cnt}+{z3_cnt} reproducible seeded antimatroids (0 master-inequality failures)."
    )


if __name__ == "__main__":
    main()
