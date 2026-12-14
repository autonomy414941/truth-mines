#!/usr/bin/env python3
"""Independent verifier for boundary-cover certificates and join-distributive
extremal witnesses in Frankl's union-closed sets conjecture.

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
        # Remove one non-irredundant union element to test antimatroid gate rejection
        elems = [x for x in elems if x != elems[-1]]
    rem_mask = verify_is_antimatroid(n, elems, "Z3-109")
    require(len(elems) == 109, f"Z3-109: expected 109 feasible sets, got {len(elems)}")

    join_irreds = [s for s in elems if s != 0 and rem_mask[s].bit_count() == 1]
    require(
        len(join_irreds) == 15,
        f"Z3-109: expected 15 join-irreducibles, got {len(join_irreds)}",
    )

    dl_count = 0
    certified_boundary_count = 0
    required_surplus = 9 if tamper_boundary else 8

    for j in join_irreds:
        up_sets = [x for x in elems if (x & j) == j]
        up_cnt = len(up_sets)
        bd_cnt = sum((rem_mask[x] & j).bit_count() for x in up_sets)
        in_dl = all((rem_mask[x] & j) != 0 for x in up_sets)
        if in_dl:
            dl_count += 1
        if bd_cnt >= up_cnt:
            certified_boundary_count += 1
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
        certified_boundary_count == 6,
        f"Z3-109: expected 6 boundary-cover certified join-irreducibles, got {certified_boundary_count}",
    )

    max_surplus = max(
        sum((rem_mask[x] & j).bit_count() for x in elems if (x & j) == j)
        - sum(1 for x in elems if (x & j) == j)
        for j in join_irreds
    )
    require(
        max_surplus >= required_surplus,
        f"Z3-109: max boundary surplus {max_surplus} below required {required_surplus}",
    )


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


def verify_exhaustive_m4_census() -> tuple[int, int]:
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
    require(len(families) == 2479, f"m=4 census: expected 2479 lattices, got {len(families)}")

    usm_cnt = 0
    non_usm_cnt = 0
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
        require(len(j_indices) >= 1, "m=4 census: empty J(L) on |L| >= 2")
        best_surplus = -n_l
        for j in j_indices:
            sj = elems[j]
            up_cnt = 0
            bd_cnt = 0
            for x in range(j, n_l):
                if (elems[x] & sj) == sj:
                    up_cnt += 1
                    bd_cnt += sum(1 for y in preds[x] if (elems[y] & sj) != sj)
            best_surplus = max(best_surplus, bd_cnt - up_cnt)
        require(
            best_surplus >= 0,
            f"m=4 census: boundary-cover criterion failed with surplus {best_surplus}",
        )
    require(usm_cnt == 693 and non_usm_cnt == 1786, "m=4 census: unexpected USM split")
    return usm_cnt, non_usm_cnt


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
    verify_maximal_and_top_rank_obstructions()
    usm_cnt, non_usm_cnt = verify_exhaustive_m4_census()
    print(
        f"VERIFIED: Z3-109 (J intersect D(L) = 0, max boundary surplus = +8), "
        f"Blowup-28 (17/28), Locker-251, and all 2479 m=4 lattices "
        f"({usm_cnt} USM + {non_usm_cnt} non-USM)."
    )


if __name__ == "__main__":
    main()
