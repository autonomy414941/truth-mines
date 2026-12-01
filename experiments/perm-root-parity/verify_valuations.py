#!/usr/bin/env python3
"""Exact arithmetic verification of the signed root enumerator p-adic valuation theorem.

Computes T_k(c) = sum_{pi in S_c, pi^k = 1} sgn(pi) independently via direct enumeration
for small c and via the cycle-removal recurrence for larger c, and verifies:
  - exact agreement between direct permutation enumeration and the recurrence;
  - the Artin-Hasse p-adic valuation formula for r in {0, 1} and general remainders;
  - the sufficiency set {2, 3, 4, 5, 6, 7, 9, 10} for T_{c(c-1)}(c) = 0 up to c = 120;
  - the {2, 3}-smooth classification table;
  - absence of accidental zeros beyond the unrepresentability criterion up to c = 25.
"""
from __future__ import annotations

import itertools
import math


def permutation_sign(perm: tuple[int, ...]) -> int:
    """Return +1 for an even permutation and -1 for an odd permutation."""
    n = len(perm)
    seen = [False] * n
    even_cycles = 0
    for i in range(n):
        if seen[i]:
            continue
        length = 0
        j = i
        while not seen[j]:
            seen[j] = True
            j = perm[j]
            length += 1
        if length % 2 == 0:
            even_cycles += 1
    return -1 if even_cycles % 2 else 1


def permutation_order(perm: tuple[int, ...]) -> int:
    """Return the order of a permutation as the lcm of its cycle lengths."""
    n = len(perm)
    seen = [False] * n
    order = 1
    for i in range(n):
        if seen[i]:
            continue
        length = 0
        j = i
        while not seen[j]:
            seen[j] = True
            j = perm[j]
            length += 1
        order = math.lcm(order, length)
    return order


def signed_root_count_direct(k: int, c: int) -> int:
    """Compute T_k(c) directly by iterating over every permutation in S_c."""
    if k <= 0:
        raise ValueError("k must be positive")
    total = 0
    for perm in itertools.permutations(range(c)):
        if k % permutation_order(perm) == 0:
            total += permutation_sign(perm)
    return total


def signed_root_count_table(k: int, max_c: int) -> list[int]:
    """Compute [T_k(0), ..., T_k(max_c)] via the cycle-removal recurrence."""
    if k <= 0:
        raise ValueError("k must be positive")
    divisors = [g for g in range(1, max_c + 1) if k % g == 0]
    table = [1] + [0] * max_c
    for n in range(1, max_c + 1):
        acc = 0
        for g in divisors:
            if g > n:
                break
            falling = 1
            for j in range(n - g + 1, n):
                falling *= j
            sign = 1 if (g % 2 == 1) else -1
            acc += sign * falling * table[n - g]
        table[n] = acc
    return table


def padic_val(n: int, p: int) -> int | None:
    """Return v_p(n) for nonzero integer n, or None if n == 0."""
    if n == 0:
        return None
    m = abs(n)
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v


def padic_val_factorial(n: int, p: int) -> int:
    """Return v_p(n!) by Legendre's formula."""
    v = 0
    q = p
    while q <= n:
        v += n // q
        q *= p
    return v


def divisors_of(n: int) -> list[int]:
    """Return all positive divisors of n in sorted order."""
    ds = [1]
    m = n
    p = 2
    while p * p <= m:
        exp = 0
        while m % p == 0:
            m //= p
            exp += 1
        if exp:
            ds = [d * (p ** i) for d in ds for i in range(exp + 1)]
        p += 1
    if m > 1:
        ds = [d * q for d in ds for q in (1, m)]
    return sorted(ds)


def lcm_upto(c: int) -> int:
    """Return lcm(1, ..., c)."""
    acc = 1
    for i in range(1, c + 1):
        acc = math.lcm(acc, i)
    return acc


def missing_divisor_representable(k: int, c: int) -> bool:
    """Return True if c or c - 1 is a sum of integers in {1..c} not dividing k."""
    missing = [d for d in range(1, c + 1) if k % d != 0]
    dp = [False] * (c + 1)
    dp[0] = True
    for d in missing:
        for s in range(d, c + 1):
            if dp[s - d]:
                dp[s] = True
    return dp[c] or dp[c - 1]


def verify_valuation_grid(
    ks: list[int],
    primes: list[int],
    max_c: int,
) -> dict[str, int]:
    """Verify the exact p-adic valuation theorem on all (k, p, c) triples."""
    checked_01 = 0
    checked_general = 0
    checked_below_q = 0
    for k in ks:
        table = signed_root_count_table(k, max_c)
        for p in primes:
            v = padic_val(k, p)
            assert v is not None
            q = p ** (v + 1)
            for r in range(min(q, max_c + 1)):
                if table[r] != 0:
                    val_r = padic_val(table[r], p)
                    assert val_r is not None
                    if val_r < padic_val_factorial(r, p):
                        raise AssertionError(
                            f"Integrality failure below q: k={k}, p={p}, r={r}"
                        )
                    checked_below_q += 1
            for c in range(q, max_c + 1):
                quot, rem = divmod(c, q)
                if rem in (0, 1):
                    predicted = (
                        padic_val_factorial(c, p)
                        - quot * (v + 1)
                        - padic_val_factorial(quot, p)
                    )
                    actual = padic_val(table[c], p)
                    if actual != predicted:
                        raise AssertionError(
                            f"Valuation mismatch (rem in {{0,1}}): k={k}, p={p}, c={c}, "
                            f"predicted={predicted}, actual={actual}"
                        )
                    checked_01 += 1
                elif table[rem] != 0:
                    val_rem = padic_val(table[rem], p)
                    val_quot = padic_val(quot, p)
                    assert val_rem is not None and val_quot is not None
                    val_g = val_rem - padic_val_factorial(rem, p)
                    if val_g < v + 1 + val_quot:
                        predicted = (
                            padic_val_factorial(c, p)
                            - quot * (v + 1)
                            - padic_val_factorial(quot, p)
                            + val_g
                        )
                        actual = padic_val(table[c], p)
                        if actual != predicted:
                            raise AssertionError(
                                f"Valuation mismatch (general rem): k={k}, p={p}, c={c}, "
                                f"predicted={predicted}, actual={actual}"
                            )
                        checked_general += 1
    return {
        "checked_below_q": checked_below_q,
        "checked_01": checked_01,
        "checked_general": checked_general,
    }


def sufficiency_zeros_up_to(max_c: int) -> list[int]:
    """Return all c in [2, max_c] for which T_{c(c-1)}(c) == 0."""
    zeros = []
    for c in range(2, max_c + 1):
        table = signed_root_count_table(c * (c - 1), c)
        if table[c] == 0:
            zeros.append(c)
    return zeros


def check_unrepresentability_up_to(max_c: int) -> tuple[int, list[tuple[int, int]]]:
    """Exhaustively check all positive k for accidental zeros at 2 <= c <= max_c.

    Both T_k(c) and missing-divisor representability depend only on {d <= c : d | k},
    which equals {d <= c : d | gcd(k, lcm(1..c))}. By signedRootCount_eq_zero_dvd,
    any zero of T_k(c) satisfies c(c - 1) | k and hence c(c - 1) | gcd(k, lcm(1..c)).
    Checking all multiples of c(c - 1) dividing lcm(1..c) therefore covers every positive k.
    """
    checked = 0
    accidental: list[tuple[int, int]] = []
    for c in range(2, max_c + 1):
        lcm_c = lcm_upto(c)
        cc = c * (c - 1)
        for d in divisors_of(lcm_c):
            if d % cc != 0:
                continue
            checked += 1
            val = signed_root_count_table(d, c)[c]
            rep = missing_divisor_representable(d, c)
            if (val == 0) and rep:
                accidental.append((c, d))
            elif (val != 0) and not rep:
                raise AssertionError(f"Unrepresentability theorem violated at c={c}, d={d}")
    return checked, accidental


def main() -> None:
    for k in (1, 2, 3, 4, 6, 12, 15, 20):
        table = signed_root_count_table(k, 7)
        for c in range(0, 8):
            direct = signed_root_count_direct(k, c)
            if table[c] != direct:
                raise AssertionError(f"Direct mismatch at k={k}, c={c}: {table[c]} != {direct}")

    expected_c9 = {
        2: 28, 4: 6832, 8: -38528,
        6: -1764, 12: 5040, 24: -40320,
        18: 38556, 36: 45360, 72: 0,
    }
    for k, expected in expected_c9.items():
        actual = signed_root_count_table(k, 9)[9]
        if actual != expected:
            raise AssertionError(f"Table 1 mismatch at k={k}, c=9: {actual} != {expected}")

    ks = [1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 30, 36, 42, 56, 60, 72, 90, 120, 168]
    primes = [2, 3, 5, 7, 11, 13]
    summary = verify_valuation_grid(ks, primes, max_c=50)
    zeros = sufficiency_zeros_up_to(120)
    if zeros != [2, 3, 4, 5, 6, 7, 9, 10]:
        raise AssertionError(f"Unexpected sufficiency zeros up to 120: {zeros}")
    checked_unrep, accidental = check_unrepresentability_up_to(25)
    if accidental:
        raise AssertionError(f"Unexpected accidental zeros up to c=25: {accidental}")
    t56_8 = signed_root_count_table(56, 8)[8]
    t110_11 = signed_root_count_table(110, 11)[11]
    if t56_8 != 2688 or t110_11 != 613800:
        raise AssertionError(f"Obstruction witness mismatch: T_56(8)={t56_8}, T_110(11)={t110_11}")
    print("Direct S_c enumeration matched recurrence for c <= 7 across 8 exponents.")
    print("Rivera Table 1 ({2, 3}-smooth, c = 9) verified.")
    print(f"Valuation grid verified: {summary}")
    print(f"c in [2, 120] with T_{{c(c-1)}}(c) = 0: {zeros}")
    print(f"T_56(8) = {t56_8}, T_110(11) = {t110_11}")
    print(f"Unrepresentability check up to c = 25: checked={checked_unrep}, accidental={accidental}")


if __name__ == "__main__":
    main()
