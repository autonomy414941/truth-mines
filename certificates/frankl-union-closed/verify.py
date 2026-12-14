#!/usr/bin/env python3
"""Independent verifier for boundary-cover certificates, Joshi-Waphare 1'=top
separation witnesses, and labeled m=4 lattice census in Frankl's union-closed
sets conjecture.

Runs under `python3 -E -B -O` without `assert` statements.
"""

from __future__ import annotations

import argparse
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


def generate_reachable_sets(n: int, rules: list[list[int]]) -> list[int]:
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


def verify_argmin_filter_boundary_cover(
    elems: list[int], rem_mask: dict[int, int], label: str
) -> None:
    join_irreds = [s for s in elems if s != 0 and rem_mask[s].bit_count() == 1]
    require(len(join_irreds) >= 1, f"{label}: empty J(L)")
    stats = []
    for j in join_irreds:
        up_sets = [x for x in elems if (x & j) == j]
        bd_cnt = sum((rem_mask[x] & j).bit_count() for x in up_sets)
        stats.append((len(up_sets), bd_cnt))
    min_up = min(u for u, _ in stats)
    for u, b in stats:
        if u == min_up:
            require(
                b >= u,
                f"{label}: minimum-filter join-irreducible failed |bd| >= |up| ({b} < {u})",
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
    elems = generate_reachable_sets(n, rules)
    if tamper_union:
        elems = [x for x in elems if x != elems[-1]]
    rem_mask = verify_is_antimatroid(n, elems, "Z3-109")
    require(len(elems) == 109, f"Z3-109: expected 109 feasible sets, got {len(elems)}")

    join_irreds = [s for s in elems if s != 0 and rem_mask[s].bit_count() == 1]
    require(
        len(join_irreds) == 15,
        f"Z3-109: expected 15 join-irreducibles, got {len(join_irreds)}",
    )

    dl_count = 0
    positive_ranks: list[int] = []
    positive_surpluses: list[int] = []
    required_surplus = 9 if tamper_boundary else 8

    for j in join_irreds:
        up_sets = [x for x in elems if (x & j) == j]
        up_cnt = len(up_sets)
        bd_cnt = sum((rem_mask[x] & j).bit_count() for x in up_sets)
        in_dl = all((rem_mask[x] & j) != 0 for x in up_sets)
        if in_dl:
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

    max_surplus = max(positive_surpluses)
    require(
        max_surplus >= required_surplus,
        f"Z3-109: max boundary surplus {max_surplus} below required {required_surplus}",
    )
    verify_argmin_filter_boundary_cover(elems, rem_mask, "Z3-109")


def verify_crossgate_joshi_waphare_separation() -> None:
    # 5-element antimatroid CrossGate-19:
    # Atoms 0, 1, 4 are free (generating a 2^3 Boolean sublattice of breadth 3, hence non-planar);
    # 2 requires {0} or {3}; 3 requires {1, 4} or {2}.
    rules5 = [
        [0],
        [0],
        [1 << 0, 1 << 3],
        [(1 << 1) | (1 << 4), 1 << 2],
        [0],
    ]
    elems19 = generate_reachable_sets(5, rules5)
    rem19 = verify_is_antimatroid(5, elems19, "CrossGate-19")
    require(len(elems19) == 19, f"CrossGate-19: expected 19 sets, got {len(elems19)}")

    # Verify Boolean 2^3 atom sublattice on {0, 1, 4} (breadth >= 3, non-planar)
    atom_bits = [0, 1, 4]
    for mask3 in range(8):
        s = 0
        for idx, b in enumerate(atom_bits):
            if (mask3 >> idx) & 1:
                s |= 1 << b
        require(s in elems19, "CrossGate-19: missing 2^3 Boolean sublattice element")

    jis = [s for s in elems19 if s != 0 and rem19[s].bit_count() == 1]
    non_atoms = [s for s in jis if s.bit_count() > 1]
    max_non_atoms = [
        m for m in non_atoms if not any(q != m and (q & m) == m for q in non_atoms)
    ]
    require(
        len(non_atoms) == 4,
        f"CrossGate-19: expected |J(L) \\ A(L)| = 4 (> 3), got {len(non_atoms)}",
    )
    require(
        len(max_non_atoms) == 2,
        f"CrossGate-19: expected |max(J(L) \\ A(L))| = 2, got {len(max_non_atoms)}",
    )

    # Compute Joshi-Waphare's global predecessor join 1' = join_{q in J(L)} lowerPred(q)
    top = elems19[-1]
    jw_one_prime = 0
    for q in jis:
        lower_pred_q = q ^ rem19[q]
        jw_one_prime |= lower_pred_q
    require(
        jw_one_prime == top,
        f"CrossGate-19: expected Joshi-Waphare 1' == top ({top}), got {jw_one_prime}",
    )

    # Verify both maximal non-atoms belong to D(L) and satisfy 2 * |up(m)| <= |L|
    up_sizes: list[int] = []
    for m in max_non_atoms:
        up_m = [x for x in elems19 if (x & m) == m]
        in_dl = all((rem19[x] & m) != 0 for x in up_m)
        require(in_dl, f"CrossGate-19: maximal non-atom {m} must belong to D(L)")
        require(
            2 * len(up_m) <= len(elems19),
            f"CrossGate-19: expected 2 * |up(m)| <= 19, got {len(up_m)}",
        )
        up_sizes.append(len(up_m))
    require(
        sorted(up_sizes) == [2, 4],
        f"CrossGate-19: expected maximal non-atom filter sizes [2, 4], got {sorted(up_sizes)}",
    )
    verify_argmin_filter_boundary_cover(elems19, rem19, "CrossGate-19")

    # Sharpness at |max(J(L) \ A(L))| = 3: 5-element antimatroid Blowup-12
    rules_sharp = [
        [0],
        [0],
        [1 << 0, 1 << 1],
        [(1 << 0) | (1 << 1)],
        [(1 << 1) | (1 << 2)],
    ]
    elems12 = generate_reachable_sets(5, rules_sharp)
    rem12 = verify_is_antimatroid(5, elems12, "Blowup-12")
    require(len(elems12) == 12, f"Blowup-12: expected 12 sets, got {len(elems12)}")
    jis12 = [s for s in elems12 if s != 0 and rem12[s].bit_count() == 1]
    na12 = [s for s in jis12 if s.bit_count() > 1]
    max_na12 = [m for m in na12 if not any(q != m and (q & m) == m for q in na12)]
    require(
        len(max_na12) == 3,
        f"Blowup-12: expected |max(J(L) \\ A(L))| = 3, got {len(max_na12)}",
    )
    m_fail = (1 << 0) | (1 << 2)
    require(m_fail in max_na12, "Blowup-12: {0, 2} must be in max(J(L) \\ A(L))")
    in_dl12 = all((rem12[x] & m_fail) != 0 for x in elems12 if (x & m_fail) == m_fail)
    require(not in_dl12, "Blowup-12: {0, 2} must fail D(L) at |max(N)| = 3")
    verify_argmin_filter_boundary_cover(elems12, rem12, "Blowup-12")


def verify_maximal_and_top_rank_obstructions() -> None:
    # 1. 28-element antimatroid on 7 elements where a maximal join-irreducible has |up(J)| = 17 > 28/2
    rules7 = [
        [0],
        [0],
        [1 << 0, 1 << 1],
        [(1 << 0) | (1 << 1)],
        [(1 << 0) | (1 << 1)],
        [(1 << 1) | (1 << 2)],
        [(1 << 1) | (1 << 2)],
    ]
    elems28 = generate_reachable_sets(7, rules7)
    rem28 = verify_is_antimatroid(7, elems28, "Blowup-28")
    require(len(elems28) == 28, f"Blowup-28: expected 28 sets, got {len(elems28)}")
    j_list28 = [s for s in elems28 if s != 0 and rem28[s].bit_count() == 1]
    j_target = (1 << 0) | (1 << 2)
    require(j_target in j_list28, "Blowup-28: {0, 2} must be join-irreducible")
    is_max_ji = not any(k != j_target and (j_target & k) == j_target for k in j_list28)
    require(is_max_ji, "Blowup-28: {0, 2} must be maximal in J(L)")
    up_target = sum(1 for x in elems28 if (x & j_target) == j_target)
    require(
        up_target == 17 and 2 * up_target > len(elems28),
        f"Blowup-28: expected |up(J)| = 17 > 14, got {up_target}",
    )
    verify_argmin_filter_boundary_cover(elems28, rem28, "Blowup-28")

    # 2. 251-element 4-locker antimatroid on 11 elements where ALL maximum-rank join-irreducibles fail D(L)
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
    rem251 = verify_is_antimatroid(11, elems251, "Locker-251")
    require(len(elems251) == 251, f"Locker-251: expected 251 sets, got {len(elems251)}")
    j_list251 = [s for s in elems251 if s != 0 and rem251[s].bit_count() == 1]
    max_rk = max(j.bit_count() for j in j_list251)
    top_j = [j for j in j_list251 if j.bit_count() == max_rk]
    require(max_rk == 4 and len(top_j) == 2, "Locker-251: expected 2 rank-4 join-irreducibles")
    for j in top_j:
        in_dl = all((rem251[x] & j) != 0 for x in elems251 if (x & j) == j)
        require(not in_dl, "Locker-251: maximum-rank join-irreducible unexpectedly in D(L)")
        up_cnt = sum(1 for x in elems251 if (x & j) == j)
        bd_cnt = sum((rem251[x] & j).bit_count() for x in elems251 if (x & j) == j)
        require(bd_cnt > up_cnt, "Locker-251: boundary-cover surplus failed on top-rank J")
    verify_argmin_filter_boundary_cover(elems251, rem251, "Locker-251")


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
        j_stats: list[tuple[int, int]] = []
        best_surplus = -n_l
        for j in j_indices:
            sj = elems[j]
            up_cnt = 0
            bd_cnt = 0
            for x in range(j, n_l):
                if (elems[x] & sj) == sj:
                    up_cnt += 1
                    bd_cnt += sum(1 for y in preds[x] if (elems[y] & sj) != sj)
            j_stats.append((up_cnt, bd_cnt - up_cnt))
            best_surplus = max(best_surplus, bd_cnt - up_cnt)
        require(
            best_surplus >= 0,
            f"m=4 labeled census: boundary-cover criterion failed with surplus {best_surplus}",
        )
        min_up = min(u for u, _ in j_stats)
        argmin_ok = all(diff >= 0 for u, diff in j_stats if u == min_up)
        if is_usm:
            require(
                argmin_ok,
                "m=4 labeled census: USM family violated argmin |up(j)| => |bd(up(j))| >= |up(j)|",
            )
        elif not argmin_ok:
            non_usm_argmin_fails += 1

    require(usm_cnt == 693 and non_usm_cnt == 1786, "m=4 labeled census: unexpected USM split")
    require(
        non_usm_argmin_fails == 12,
        f"m=4 labeled census: expected 12 non-USM argmin failures, got {non_usm_argmin_fails}",
    )
    return usm_cnt, non_usm_cnt, non_usm_argmin_fails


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
    verify_crossgate_joshi_waphare_separation()
    verify_maximal_and_top_rank_obstructions()
    usm_cnt, non_usm_cnt, non_usm_argmin_fails = verify_exhaustive_m4_census()
    print(
        f"VERIFIED: Z3-109 (J intersect D(L) = 0, 6 rank-4 surpluses [5,5,5,8,8,8]), "
        f"CrossGate-19 (Joshi-Waphare 1' = top, |max(N)| = 2 in D(L)), "
        f"Blowup-12/28, Locker-251, and all 2479 labeled m=4 families "
        f"({usm_cnt} USM with 0 argmin failures + {non_usm_cnt} non-USM with {non_usm_argmin_fails} argmin failures)."
    )


if __name__ == "__main__":
    main()
