#!/usr/bin/env python3
"""Exact integer verification for TruthMines/ParitySeparatedPartitions/.

Cross-checks literal partition enumeration against dynamic programming,
conjugate identities, Gauss's triangular-number identity, and all four conjectured
inequalities in Conjectures 10.1 and 10.3 of Alanazi-Kalita-Mahanta-Saikia (arXiv:2611.38934v1).
"""
from __future__ import annotations

from typing import Dict, Iterable, List, Tuple


def enumerate_partitions(n: int, max_part: int | None = None) -> List[Tuple[int, ...]]:
    """Return all integer partitions of n as weakly decreasing tuples."""
    if max_part is None:
        max_part = n
    if n == 0:
        return [()]
    res: List[Tuple[int, ...]] = []
    for first in range(min(n, max_part), 0, -1):
        for tail in enumerate_partitions(n - first, first):
            res.append((first,) + tail)
    return res


def is_separated(
    part: Tuple[int, ...],
    lower_parity: str,
    upper_distinct: bool,
    lower_distinct: bool,
    convention: str,
    non_unitary: bool,
) -> bool:
    """Literal predicate matching TruthMines.ParitySeparatedPartitions.separatedPred."""
    if non_unitary and 1 in part:
        return False
    evens = [x for x in part if x % 2 == 0]
    odds = [x for x in part if x % 2 == 1]
    if lower_parity == "even":
        lower, upper = evens, odds
    else:
        lower, upper = odds, evens
    if upper_distinct and len(set(upper)) != len(upper):
        return False
    if lower_distinct and len(set(lower)) != len(lower):
        return False
    if upper and lower and min(upper) <= max(lower):
        return False
    if convention == "andrews":
        if not (lower_parity == "even" and not lower_distinct):
            if not lower:
                return False
    return True


def count_direct(n: int) -> Dict[str, int]:
    """Direct brute-force enumeration of every relevant partition family at size n."""
    parts = enumerate_partitions(n)
    return {
        "p": len(parts),
        "p_o": sum(1 for lam in parts if all(x % 2 == 1 for x in lam)),
        "q_od_eu_bw": sum(
            1 for lam in parts if is_separated(lam, "odd", False, True, "bw", True)
        ),
        "q_od_eu_a": sum(
            1 for lam in parts if is_separated(lam, "odd", False, True, "andrews", True)
        ),
        "q_ed_ou_bw": sum(
            1 for lam in parts if is_separated(lam, "even", False, True, "bw", True)
        ),
        "q_ed_ou_a": sum(
            1 for lam in parts if is_separated(lam, "even", False, True, "andrews", True)
        ),
        "q_eu_od": sum(
            1 for lam in parts if is_separated(lam, "even", True, False, "andrews", True)
        ),
        "p_ou_ed_bw": sum(
            1 for lam in parts if is_separated(lam, "odd", True, False, "bw", False)
        ),
        "p_ou_ed_a": sum(
            1 for lam in parts if is_separated(lam, "odd", True, False, "andrews", False)
        ),
        "p_ed_ou_bw": sum(
            1 for lam in parts if is_separated(lam, "even", False, True, "bw", False)
        ),
        "p_ed_ou_a": sum(
            1 for lam in parts if is_separated(lam, "even", False, True, "andrews", False)
        ),
    }


def dp_parts_set(allowed: Iterable[int], max_n: int) -> List[int]:
    """Exact table of partitions of 0..max_n using parts in `allowed`."""
    dp = [0] * (max_n + 1)
    dp[0] = 1
    for part in allowed:
        for n in range(part, max_n + 1):
            dp[n] += dp[n - part]
    return dp


def compute_tables(max_n: int) -> Dict[str, List[int]]:
    """Compute exact DP tables up to max_n for all families in arXiv:2611.38934v1."""
    p = dp_parts_set(range(1, max_n + 1), max_n)
    p_o = dp_parts_set(range(1, max_n + 1, 2), max_n)
    p_o_ge3 = [1] + [p_o[n] - p_o[n - 1] for n in range(1, max_n + 1)]
    d_e = [0] * (max_n + 1)
    d_e[0] = 1
    for part in range(2, max_n + 1, 2):
        for n in range(max_n, part - 1, -1):
            d_e[n] += d_e[n - part]

    q_od_eu_a = [0] * (max_n + 1)
    for k in range(1, (max_n - 1) // 2 + 1):
        low = [0] * (max_n + 1)
        low[2 * k + 1] = 1
        for o in range(3, 2 * k, 2):
            for n in range(max_n, o - 1, -1):
                low[n] += low[n - o]
        for e in range(2 * k + 2, max_n + 1, 2):
            for n in range(e, max_n + 1):
                low[n] += low[n - e]
        for n in range(max_n + 1):
            q_od_eu_a[n] += low[n]
    q_od_eu_bw = [
        q_od_eu_a[n] + (p[n // 2] if n % 2 == 0 else 0) for n in range(max_n + 1)
    ]

    q_ed_ou_a = [0] * (max_n + 1)
    for k in range(1, max_n // 2 + 1):
        low = [0] * (max_n + 1)
        low[2 * k] = 1
        for e in range(2, 2 * k, 2):
            for n in range(max_n, e - 1, -1):
                low[n] += low[n - e]
        for o in range(2 * k + 1, max_n + 1, 2):
            for n in range(o, max_n + 1):
                low[n] += low[n - o]
        for n in range(max_n + 1):
            q_ed_ou_a[n] += low[n]
    q_ed_ou_bw = [q_ed_ou_a[n] + p_o_ge3[n] for n in range(max_n + 1)]

    q_eu_od = [0] * (max_n + 1)
    pure_od = [0] * (max_n + 1)
    pure_od[0] = 1
    for o in range(3, max_n + 1, 2):
        for n in range(max_n, o - 1, -1):
            pure_od[n] += pure_od[n - o]
    for n in range(max_n + 1):
        q_eu_od[n] += pure_od[n]
    for k in range(1, max_n // 2 + 1):
        low = [0] * (max_n + 1)
        low[2 * k] = 1
        for e in range(2, 2 * k + 1, 2):
            for n in range(e, max_n + 1):
                low[n] += low[n - e]
        for o in range(2 * k + 1, max_n + 1, 2):
            for n in range(max_n, o - 1, -1):
                low[n] += low[n - o]
        for n in range(max_n + 1):
            q_eu_od[n] += low[n]

    p_ou_ed_a = [0] * (max_n + 1)
    for k in range(1, (max_n + 1) // 2 + 1):
        low = [0] * (max_n + 1)
        low[2 * k - 1] = 1
        for o in range(1, 2 * k, 2):
            for n in range(o, max_n + 1):
                low[n] += low[n - o]
        for e in range(2 * k, max_n + 1, 2):
            for n in range(max_n, e - 1, -1):
                low[n] += low[n - e]
        for n in range(max_n + 1):
            p_ou_ed_a[n] += low[n]
    p_ou_ed_bw = [p_ou_ed_a[n] + d_e[n] for n in range(max_n + 1)]

    p_ed_ou_a = q_ed_ou_a[:]
    p_ed_ou_bw = [p_ed_ou_a[n] + p_o[n] for n in range(max_n + 1)]

    return {
        "p": p,
        "p_o": p_o,
        "p_o_ge3": p_o_ge3,
        "d_e": d_e,
        "q_od_eu_bw": q_od_eu_bw,
        "q_od_eu_a": q_od_eu_a,
        "q_ed_ou_bw": q_ed_ou_bw,
        "q_ed_ou_a": q_ed_ou_a,
        "q_eu_od": q_eu_od,
        "p_ou_ed_bw": p_ou_ed_bw,
        "p_ou_ed_a": p_ou_ed_a,
        "p_ed_ou_bw": p_ed_ou_bw,
        "p_ed_ou_a": p_ed_ou_a,
    }


def verify_gauss_triangular_identity(max_n: int) -> None:
    """Verify p_o(n) = sum_{T_k <= n, T_k = n (mod 2)} p((n - T_k)/2) for 0..max_n."""
    p = dp_parts_set(range(1, max_n + 1), max_n)
    p_o = dp_parts_set(range(1, max_n + 1, 2), max_n)
    for n in range(max_n + 1):
        rhs = 0
        k = 0
        while k * (k + 1) // 2 <= n:
            tri = k * (k + 1) // 2
            if (n - tri) % 2 == 0:
                rhs += p[(n - tri) // 2]
            k += 1
        assert p_o[n] == rhs, f"Gauss identity mismatch at n={n}: {p_o[n]} != {rhs}"


def verify_p_ou_ed_bijection(max_n: int, tables: Dict[str, List[int]]) -> None:
    """Verify p_ou_ed_bw(n) = sum_{j>=0} p_o^{len>=j}(n - j^2) for 1..max_n."""
    max_j = int(max_n**0.5) + 1
    po_exact = [[0] * (max_n + 1) for _ in range(max_j + 1)]
    po_exact[0][0] = 1
    for part in range(1, max_n + 1, 2):
        for j in range(1, max_j + 1):
            for n in range(part, max_n + 1):
                po_exact[j][n] += po_exact[j - 1][n - part]
    p_o = tables["p_o"]
    for n in range(1, max_n + 1):
        total = 0
        j = 0
        while j * j <= n:
            m = n - j * j
            total += p_o[m] - sum(po_exact[l][m] for l in range(j))
            j += 1
        assert (
            total == tables["p_ou_ed_bw"][n]
        ), f"Bijection mismatch at n={n}: {total} != {tables['p_ou_ed_bw'][n]}"


def verify_conjugate_identities(max_m: int, tables: Dict[str, List[int]]) -> None:
    """Verify the exact conjugate decompositions of q_ed_ou_bw and q_od_eu_a."""
    bounded = [dp_parts_set(range(1, L + 1), max_m) for L in range(max_m + 1)]
    for m in range(1, max_m + 1):
        # q_ed_ou_bw(2*m)
        even_ed = 0
        for L in range(1, m + 1):
            if L % 2 == 0 and 3 * (L // 2) <= m:
                even_ed += bounded[L][m - 3 * (L // 2)]
            for t in range(0, (L - 1) // 2 + 1):
                l = L - 2 * t
                exp = l * (L + 2 * t + 1) // 2 + t
                if exp <= m:
                    even_ed += bounded[L][m - exp]
        assert even_ed == tables["q_ed_ou_bw"][2 * m], f"even q_ed_ou_bw mismatch at m={m}"

        # q_ed_ou_bw(2*m + 1)
        odd_ed = 0
        for L in range(1, m + 1):
            if L % 2 == 1 and 3 * ((L - 1) // 2) + 1 <= m:
                odd_ed += bounded[L][m - (3 * ((L - 1) // 2) + 1)]
            for t in range(0, (L - 2) // 2 + 1):
                l = L - 2 * t - 1
                exp = l * (L + 2 * t + 2) // 2 + t
                if exp <= m:
                    odd_ed += bounded[L][m - exp]
        assert odd_ed == tables["q_ed_ou_bw"][2 * m + 1], f"odd q_ed_ou_bw mismatch at m={m}"

        # q_od_eu_a(2*m)
        even_od = 0
        for L in range(2, m + 1):
            if L % 2 == 0:
                t = L // 2
                exp = 2 * t * t + 2 * t
                if exp <= m:
                    even_od += bounded[L][m - exp]
            for t in range(1, (L - 1) // 2 + 1):
                exp = (2 * t + 1) * L - 2 * t * t
                if exp <= m:
                    even_od += bounded[L][m - exp]
        assert even_od == tables["q_od_eu_a"][2 * m], f"even q_od_eu_a mismatch at m={m}"


def main() -> None:
    # 1. Cross-check DP tables against brute-force enumeration up to n = 26.
    tables = compute_tables(400)
    for n in range(1, 27):
        direct = count_direct(n)
        for key, val in direct.items():
            assert (
                tables[key][n] == val
            ), f"Direct vs DP mismatch for {key} at n={n}: {val} != {tables[key][n]}"

    # 2. Cross-check reference tables and boundary values in arXiv:2611.38934v1.
    assert [tables["q_eu_od"][n] for n in range(1, 9)] == [0, 1, 1, 2, 2, 3, 3, 6]
    assert [tables["q_od_eu_bw"][n] for n in range(1, 9)] == [0, 1, 1, 2, 1, 3, 2, 6]
    assert [tables["q_od_eu_a"][n] for n in range(1, 9)] == [0, 0, 1, 0, 1, 0, 2, 1]
    assert [
        (
            tables["q_ed_ou_bw"][n] - tables["q_od_eu_bw"][n],
            tables["q_ed_ou_a"][n] - tables["q_od_eu_a"][n],
        )
        for n in (6, 8, 9, 11, 13, 15)
    ] == [(0, 2), (-2, 2), (2, 0), (2, 0), (4, 1), (4, -1)]

    # 3. Verify all structural identities used in the Lean proofs.
    verify_gauss_triangular_identity(400)
    verify_p_ou_ed_bijection(250, tables)
    verify_conjugate_identities(120, tables)

    # 4. Assert all four conjectured inequalities, exact boundary values, and open follow-ups up to n = 400.
    for n in range(1, 401):
        assert tables["q_ed_ou_bw"][n] <= tables["p"][n // 2]
    assert tables["q_od_eu_bw"][6] == 3 and tables["q_ed_ou_bw"][6] == 3
    for m in range(4, 201):
        assert tables["q_od_eu_bw"][2 * m] > tables["q_ed_ou_bw"][2 * m]
    assert tables["q_ed_ou_a"][15] == 7 and tables["q_od_eu_a"][15] == 8
    for n in range(17, 400, 2):
        assert tables["q_ed_ou_a"][n] > tables["q_od_eu_a"][n]
    for m in range(1, 201):
        assert tables["p"][m] > 4 * tables["q_od_eu_a"][2 * m]
        assert tables["q_eu_od"][2 * m] > 5 * tables["q_od_eu_a"][2 * m]
    assert tables["p_ou_ed_bw"][23] > 2 * tables["p_ed_ou_bw"][23]
    assert tables["p_ou_ed_bw"][24] == 320 and tables["p_ed_ou_bw"][24] == 161
    for n in range(25, 401):
        assert tables["p_ou_ed_bw"][n] > 2 * tables["p_ed_ou_bw"][n]
    # Open follow-ups noted in Remarks 10.2 and 10.6.
    for n in range(1, 60, 2):
        assert tables["q_eu_od"][n] <= 5 * tables["q_od_eu_a"][n]
    for n in range(61, 400, 2):
        assert tables["q_eu_od"][n] > 5 * tables["q_od_eu_a"][n]
    for n in range(2, 401, 2):
        assert tables["q_ed_ou_a"][n] > tables["q_od_eu_a"][n]

    print("All parity-separated partition verifications passed up to n = 400.")


if __name__ == "__main__":
    main()
