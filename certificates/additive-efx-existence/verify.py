#!/usr/bin/env python3
"""Deterministic verification suite for TruthMines.Results.AdditiveEFX.

Independent Python reimplementation auditing the finite instances and
algebraic margins matching `Basic.lean`, `MultiplicityProfile.lean`, and
`MultiplicitySharpness.lean` (does not read or parse Lean artifacts):

1. Exact equivalence between monotonicity-pruned branch-and-bound and exhaustive
   n^m brute-force enumeration of complete strong EFX0 (`IsEFX0`) allocations on
   nonnegative additive profiles (including zero-valued goods), plus explicit
   separation between `IsEFX0` and Caragiannis et al. positive-good `IsEFXPos`.
2. Exhaustive n^m brute-force (for all pairs with n^m <= 65,536, including 4^7,
   4^8, and 5^6) and exact branch-and-bound verification of the closed-form
   strictly positive integer family `sharpPosProfile(n, m)` across all 49
   parameter pairs 1 <= n <= 7 and n + 1 <= m <= n + 7, confirming strict
   positivity and exact set equality of both `IsEFX0` and `IsEFXPos` complete
   allocations with the n canonical assignments `sharpAssign(n, m, t)`.
3. Algebraic margin verification of scale-separation, sandwich, own-trophy
   dominance, and off-diagonal rank-multiset inequalities matching
   `MultiplicityProfile.lean` and `MultiplicitySharpness.lean` across all 875
   parameter pairs 1 <= n <= 25 and n + 1 <= m <= n + 35 (checks the sorted
   multiset `{1, ..., n-1}` of off-diagonal ranks, not the cyclic relation).
"""

from __future__ import annotations

import argparse
from itertools import product
import random
import sys
from typing import Sequence


def fail(msg: str) -> None:
    sys.stderr.write(f"ERROR: {msg}\n")
    raise SystemExit(1)


def require(cond: bool, msg: str) -> None:
    if not cond:
        fail(msg)


def is_efx_assign(
    v: Sequence[Sequence[int]],
    assign: Sequence[int],
    *,
    positive_goods_only: bool = False,
) -> bool:
    """Check `IsEFX0` (default) or Caragiannis et al. positive-good `IsEFXPos` (`positive_goods_only=True`)."""
    n = len(v)
    m = len(v[0])
    bundles: list[list[int]] = [[] for _ in range(n)]
    for g in range(m):
        owner = assign[g]
        require(0 <= owner < n, f"invalid owner {owner} in assignment")
        bundles[owner].append(g)
    vals = [[sum(v[i][g] for g in bundles[j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        own = vals[i][i]
        for j in range(n):
            if not bundles[j]:
                continue
            for g in bundles[j]:
                if positive_goods_only and v[i][g] <= 0:
                    continue
                if vals[i][j] - v[i][g] > own:
                    return False
    return True


def enumerate_efx_bruteforce(
    v: Sequence[Sequence[int]],
    *,
    positive_goods_only: bool = False,
) -> list[tuple[int, ...]]:
    n = len(v)
    m = len(v[0])
    out: list[tuple[int, ...]] = []
    for assign in product(range(n), repeat=m):
        if is_efx_assign(v, assign, positive_goods_only=positive_goods_only):
            out.append(assign)
    return out


def enumerate_efx0_bnb(
    v: Sequence[Sequence[int]],
    *,
    cap: int | None = None,
    positive_goods_only: bool = False,
) -> list[tuple[int, ...]]:
    """Exact monotonicity-pruned branch-and-bound enumeration of complete allocations."""
    n = len(v)
    m = len(v[0])
    for i in range(n):
        for g in range(m):
            require(v[i][g] >= 0, "branch-and-bound requires nonnegative additive valuations")

    order = sorted(
        range(m),
        key=lambda g: (-max(v[i][g] for i in range(n)), tuple(-v[i][g] for i in range(n)), g),
    )
    inv_order = [0] * m
    for pos, g in enumerate(order):
        inv_order[g] = pos
    vo = [[v[i][g] for g in order] for i in range(n)]
    rem = [[0] * (m + 1) for _ in range(n)]
    for i in range(n):
        acc = 0
        for t in range(m - 1, -1, -1):
            acc += vo[i][t]
            rem[i][t] = acc

    inf = 10**36
    cur_val = [[0] * n for _ in range(n)]
    cur_min = [[inf] * n for _ in range(n)]
    cur_cnt = [0] * n
    assign_ord = [0] * m
    sols: list[tuple[int, ...]] = []

    def dfs(t: int) -> None:
        if cap is not None and len(sols) >= cap:
            return
        if t == m:
            orig = tuple(assign_ord[inv_order[g]] for g in range(m))
            if is_efx_assign(v, orig, positive_goods_only=positive_goods_only):
                sols.append(orig)
            return

        rn = t + 1
        for j in range(n):
            old_cnt = cur_cnt[j]
            cur_cnt[j] = old_cnt + 1
            old_mins = [cur_min[i][j] for i in range(n)]
            for i in range(n):
                val = vo[i][t]
                cur_val[i][j] += val
                if (not positive_goods_only or val > 0) and val < cur_min[i][j]:
                    cur_min[i][j] = val

            feasible = True
            if cur_cnt[j] >= 2:
                for i in range(n):
                    if i != j and cur_min[i][j] < inf:
                        if cur_val[i][i] + rem[i][rn] < cur_val[i][j] - cur_min[i][j]:
                            feasible = False
                            break
            if feasible:
                for i in range(n):
                    if i == j:
                        continue
                    max_future_i = cur_val[i][i] + rem[i][rn]
                    for k in range(n):
                        if k != i and cur_cnt[k] >= 2 and cur_min[i][k] < inf:
                            if max_future_i < cur_val[i][k] - cur_min[i][k]:
                                feasible = False
                                break
                    if not feasible:
                        break
            if feasible:
                assign_ord[t] = j
                dfs(t + 1)

            cur_cnt[j] = old_cnt
            for i in range(n):
                cur_val[i][j] -= vo[i][t]
                cur_min[i][j] = old_mins[i]
            if cap is not None and len(sols) >= cap:
                return

    dfs(0)
    return sols


def cyclic_core_rank(n: int, i: int, j: int, *, linear_tamper: bool = False) -> int:
    if linear_tamper:
        return n - j
    return (n + i - j) if i < j else (i - j)


def sharp_pos_profile(n: int, m: int, *, linear_tamper: bool = False) -> list[list[int]]:
    """Exact Python mirror of `TruthMines.Results.AdditiveEFX.sharpPosProfile`."""
    k = max(0, m - (n + 1))
    scale_m = 2 * m + 4
    scale_b = (n + 2) * scale_m
    if n <= 1:
        return [[1 for _ in range(m)] for _ in range(n)]
    v = [[0 for _ in range(m)] for _ in range(n)]
    for g in range(m):
        if g == 0:
            v[0][g] = scale_b
        elif g < n:
            v[0][g] = (k + 1) * scale_b - g * scale_m
        elif g == n:
            v[0][g] = 1
        else:
            v[0][g] = scale_b
    for i in range(1, n):
        for g in range(m):
            if g == i:
                v[i][g] = (k + 2) * scale_b
            elif g < n:
                v[i][g] = cyclic_core_rank(n, i, g, linear_tamper=linear_tamper) * scale_m
            else:
                v[i][g] = 1
    return v


def sharp_assign(n: int, m: int, host: int) -> tuple[int, ...]:
    """Exact Python mirror of `TruthMines.Results.AdditiveEFX.sharpAssign`."""
    out: list[int] = []
    for g in range(m):
        if g < n:
            out.append(g)
        elif g == n:
            out.append(host)
        else:
            out.append(0)
    return tuple(out)


def check_bnb_and_is_efx_pos_separation(*, tamper_zero_good: bool) -> None:
    rng = random.Random(20261215)
    # Explicit zero-valued good separation witness (2 agents, 3 goods):
    # v_0 = [2, 3, 0], v_1 = [2, 3, 1], X_0 = {0}, X_1 = {1, 2}.
    # - Caragiannis et al. positive-good `IsEFXPos` holds because v_0(2) = 0 is skipped and
    #   removing good 1 leaves {2} of value 0 <= 2 = v_0(X_0).
    # - Strong `IsEFX0` (Neoh-Teh Definition 2.2) fails because removing
    #   zero-valued good 2 from X_1 leaves {1} of value 3 > 2 = v_0(X_0).
    v_sep = [[2, 3, 0], [2, 3, 1]]
    assign_sep = (0, 1, 1)
    efx_pos_ok = is_efx_assign(v_sep, assign_sep, positive_goods_only=True)
    efx0_ok = is_efx_assign(v_sep, assign_sep, positive_goods_only=tamper_zero_good)
    require(efx_pos_ok, "expected IsEFXPos witness to pass positive-good check")
    require(
        not efx0_ok,
        "zero-valued good deletion violated: IsEFXPos witness falsely accepted as IsEFX0",
    )

    for (n, m, trials) in [(3, 4, 8), (3, 5, 8), (4, 5, 6), (4, 6, 4)]:
        for _ in range(trials):
            v = [[rng.choice([0, 0, 1, 2, 5, 9, 14]) for _ in range(m)] for _ in range(n)]
            bf = set(enumerate_efx_bruteforce(v))
            bnb = set(enumerate_efx0_bnb(v))
            require(bf == bnb, f"BnB mismatch on {(n, m)}: bf={len(bf)} vs bnb={len(bnb)}")
            bf_pos = set(enumerate_efx_bruteforce(v, positive_goods_only=True))
            bnb_pos = set(enumerate_efx0_bnb(v, positive_goods_only=True))
            require(bf_pos == bnb_pos, f"IsEFXPos BnB mismatch on {(n, m)}")
            require(bnb.issubset(bf_pos), "IsEFX0 must be a subset of IsEFXPos")


def check_sharp_multiplicity_family(*, tamper_sharp_rank: bool) -> tuple[int, int]:
    checked_pairs = 0
    bruteforce_pairs = 0
    for n in range(1, 8):
        for m in range(n + 1, n + 8):
            v = sharp_pos_profile(n, m, linear_tamper=tamper_sharp_rank)
            for i in range(n):
                for g in range(m):
                    require(v[i][g] >= 1, f"sharpPosProfile({n},{m}) non-positive at {(i, g)}")
            expected = {sharp_assign(n, m, t) for t in range(n)}
            require(len(expected) == n, "sharpAssign failed injectivity")
            found_efx0 = set(enumerate_efx0_bnb(v))
            found_efx_pos = set(enumerate_efx0_bnb(v, positive_goods_only=True))
            require(
                found_efx0 == found_efx_pos,
                f"IsEFX0 / IsEFXPos mismatch on strictly positive sharpPosProfile({n},{m})",
            )
            if n**m <= 65536:
                found_bf = set(enumerate_efx_bruteforce(v))
                require(found_efx0 == found_bf, f"sharpPosProfile brute-force mismatch at {(n, m)}")
                bruteforce_pairs += 1
            require(
                found_efx0 == expected,
                f"exact count-n sharpness failed at (n={n}, m={m}): "
                f"got {len(found_efx0)} allocations (expected {n})",
            )
            checked_pairs += 1
    require(checked_pairs == 49, f"expected 49 checked (n, m) pairs, got {checked_pairs}")
    require(bruteforce_pairs >= 20, f"expected >= 20 full brute-force pairs, got {bruteforce_pairs}")
    return checked_pairs, bruteforce_pairs


def check_algebraic_margins_grid() -> int:
    """Verify the closed-form structural margins across 1 <= n <= 25, n+1 <= m <= n+35."""
    checked = 0
    for n in range(1, 26):
        for m in range(n + 1, n + 36):
            v = sharp_pos_profile(n, m)
            k = m - (n + 1)
            scale_m = 2 * m + 4
            scale_b = (n + 2) * scale_m
            non_core_count = k + 1
            require(non_core_count < scale_m, "non-core unit sum must be strictly below M")
            if n >= 2:
                # 1. Agent 0 values every core trophy g >= 1 strictly above k*B + 1,
                #    and at most (k+1)*B - M < (k+1)*B (native pack value).
                native_pack_val = (k + 1) * scale_b
                for g in range(1, n):
                    require(
                        k * scale_b + 1 < v[0][g] < native_pack_val,
                        f"agent 0 core sandwich failed at (n={n}, m={m}, g={g})",
                    )
                # 2. Every specialist i >= 1 has off-diagonal rank multiset {1, ..., n-1}
                #    on j != i, all strictly below B and separated by >= M > k + 1.
                for i in range(1, n):
                    ranks = sorted(
                        v[i][j] // scale_m for j in range(n) if j != i
                    )
                    require(
                        ranks == list(range(1, n)),
                        f"specialist {i} cyclic tournament ranks invalid at (n={n}, m={m})",
                    )
                    max_other = (n - 1) * scale_m + non_core_count
                    require(
                        max_other < v[i][i],
                        f"specialist {i} own trophy dominance failed at (n={n}, m={m})",
                    )
            for t in range(n):
                require(
                    is_efx_assign(v, sharp_assign(n, m, t)),
                    f"canonical sharpAssign({n},{m},{t}) failed IsEFX0",
                )
            checked += 1
    require(checked == 25 * 35, f"expected 875 algebraic grid pairs, got {checked}")
    return checked


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify TruthMines.Results.AdditiveEFX certificates.")
    parser.add_argument(
        "--tamper-zero-good",
        action="store_true",
        help="Negative test: ignore zero-valued good deletion during IsEFX0 check.",
    )
    parser.add_argument(
        "--tamper-sharp-rank",
        action="store_true",
        help="Negative test: replace cyclic tournament rank by non-cyclic rank n - j.",
    )
    args = parser.parse_args()

    check_bnb_and_is_efx_pos_separation(tamper_zero_good=args.tamper_zero_good)
    print("Verified BnB vs brute-force IsEFX0/IsEFXPos equivalence and zero-good separation.")

    pairs, bf_pairs = check_sharp_multiplicity_family(tamper_sharp_rank=args.tamper_sharp_rank)
    print(
        f"Verified exact count-n sharpPosProfile(n, m) across {pairs} pairs "
        f"(1 <= n <= 7, n+1 <= m <= n+7; {bf_pairs} pairs by full n^m brute force)."
    )

    grid_pairs = check_algebraic_margins_grid()
    print(
        f"Verified closed-form scale and off-diagonal rank margins across {grid_pairs} pairs "
        "(1 <= n <= 25, n+1 <= m <= n+35)."
    )


if __name__ == "__main__":
    main()
