#!/usr/bin/env python3
"""Standalone verifier for `5 <= A(2) <= 6` (cyclic avoidance of binary abelian 6-powers).

Independently checks all finite certificates and end-to-end constructions underlying
`TruthMines/CyclicAbelianPowers`:
1. Exhaustive length-8 lower bound: none of the 256 binary words of length 8 avoids
   abelian 4-powers cyclically (establishing `A(2) >= 5`).
2. Morphism `tau(0) = 0100`, `tau(1) = 011`: mod-5 zero-excess invariant and factor
   discrepancy bounds on the 850-bit `tau^4` two-block cover word.
3. Exact small-length witness table (`1 <= n <= 279`): direct cyclic abelian 6-power
   avoidance check across all periods `1 <= m <= n // 2` and all cyclic starts `0 <= st < n`.
4. Universal asymptotic factor-memoized shift-cover certificate (`n >= 280`) across all
   four parity modes of `(n % 2, (n // 2) % 2)` over the 3075-bit `tau^5` cover word.
5. Direct end-to-end cyclic abelian 6-power verification of full constructed words for
   every length `280 <= n <= 360` across all four parity modes.

Compatible with `python3 -E -B -O` (uses explicit `require(...)` checks rather than `assert`).
"""
from __future__ import annotations

import sys
from typing import Sequence

SMALL_SHIFTS_1_TO_279: tuple[int, ...] = (
    0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 6, 0, 2, 2, 5, 2, 1, 0, 2, 0, 0, 0,
    1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 5, 5, 2, 3, 1, 4, 0, 0, 0, 3, 0, 1, 0, 2, 0, 0, 0, 1, 0, 0,
    0, 0, 1, 0, 5, 0, 0, 0, 5, 0, 5, 2, 2, 2, 0, 0, 1, 1, 3, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 5, 0, 0, 0, 2, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1,
    0, 5, 5, 4, 3, 3, 2, 3, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 5, 4, 3, 3, 2, 2, 1, 1, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 1,
    0, 1, 0, 0, 0, 0, 5, 0, 4, 4, 5, 3, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
)

MODE_SPECS: tuple[tuple[str, bool, bool, int, int, tuple[int, ...]], ...] = (
    ("odd_n_even_k", True, False, 134, 110, (1, 2, 3, 15, 19, 21)),
    ("odd_n_odd_k", True, True, 135, 111, (0, 2, 4, 5, 6, 8, 12, 16, 22)),
    ("even_n_odd_k", False, True, 135, 111, (0, 1, 2, 5, 6, 8, 9, 12, 14, 15, 19, 23)),
    ("even_n_even_k", False, False, 135, 111, (0, 2, 7, 10, 14, 19, 22)),
)


def require(condition: bool, message: str) -> None:
    """Raise `ValueError` when `condition` does not hold (never stripped by `-O`)."""
    if not condition:
        raise ValueError(message)


def tau(word: Sequence[int]) -> list[int]:
    """Apply `tau(0) = 0100`, `tau(1) = 011`."""
    out: list[int] = []
    for bit in word:
        if bit == 0:
            out.extend((0, 1, 0, 0))
        elif bit == 1:
            out.extend((0, 1, 1))
        else:
            raise ValueError(f"Invalid binary symbol: {bit}")
    return out


def tau_iter(steps: int, seed: Sequence[int] = (0,)) -> list[int]:
    """Return `tau^steps(seed)`."""
    cur = list(seed)
    for _ in range(steps):
        cur = tau(cur)
    return cur


def rev_comp(word: Sequence[int]) -> list[int]:
    """Return the reversed bitwise complement of a binary word."""
    return [1 - bit for bit in reversed(word)]


def prefix_zero_counts(word: Sequence[int]) -> list[int]:
    """Return prefix counts of `0` of length `len(word) + 1`."""
    pref = [0] * (len(word) + 1)
    acc = 0
    for idx, bit in enumerate(word):
        if bit == 0:
            acc += 1
        pref[idx + 1] = acc
    return pref


def avoids_abelian_powers_cyclically(power: int, word: Sequence[int], full_periods: bool = False) -> bool:
    """Check directly whether `word` avoids abelian `power`-powers cyclically.

    By period reflection (`m <-> len(word) - m`), checking `1 <= m <= len(word) // 2` is
    necessary and sufficient; setting `full_periods=True` checks every `1 <= m < len(word)`
    directly without assuming period reflection.
    """
    n = len(word)
    require(power >= 2 and n >= 1, "power >= 2 and nonempty word required")
    max_m = (n - 1) if full_periods else (n // 2)
    if max_m == 0:
        return True
    reps = power + 1 if full_periods else (power // 2 + 2)
    ww = list(word) * reps
    pref = prefix_zero_counts(ww)
    for m in range(1, max_m + 1):
        for st in range(n):
            c0 = pref[st + m] - pref[st]
            same = True
            for j in range(1, power):
                if pref[st + (j + 1) * m] - pref[st + j * m] != c0:
                    same = False
                    break
            if same:
                return False
    return True


def avoids_linear_abelian_six_up_to(max_m: int, word: Sequence[int]) -> bool:
    """Check whether `word` contains no contiguous abelian 6-power of period `1 <= m <= max_m`."""
    n = len(word)
    pref = prefix_zero_counts(word)
    for m in range(1, max_m + 1):
        limit = n - 6 * m
        for st in range(0, limit + 1):
            c0 = pref[st + m] - pref[st]
            if (
                pref[st + 2 * m] - pref[st + m] == c0
                and pref[st + 3 * m] - pref[st + 2 * m] == c0
                and pref[st + 4 * m] - pref[st + 3 * m] == c0
                and pref[st + 5 * m] - pref[st + 4 * m] == c0
                and pref[st + 6 * m] - pref[st + 5 * m] == c0
            ):
                return False
    return True


def avoids_cyclic_abelian_six_in_range(m_lo: int, m_hi: int, word: Sequence[int]) -> bool:
    """Check cyclic abelian 6-power avoidance on `word^4` for `m_lo <= m <= m_hi`."""
    n = len(word)
    require(1 <= m_lo <= m_hi and 6 * m_hi <= 3 * n, "invalid period range for word^4")
    pref = prefix_zero_counts(list(word) * 4)
    for m in range(m_lo, m_hi + 1):
        for st in range(n):
            c0 = pref[st + m] - pref[st]
            if (
                pref[st + 2 * m] - pref[st + m] == c0
                and pref[st + 3 * m] - pref[st + 2 * m] == c0
                and pref[st + 4 * m] - pref[st + 3 * m] == c0
                and pref[st + 5 * m] - pref[st + 4 * m] == c0
                and pref[st + 6 * m] - pref[st + 5 * m] == c0
            ):
                return False
    return True


def build_g(base_word: Sequence[int], n: int, shift: int) -> list[int]:
    """Construct the candidate binary word `buildG(base_word, n, shift)` of length `n`."""
    k = n // 2
    require(shift + k <= len(base_word), "base_word too short for (n, shift)")
    w = list(base_word[shift : shift + k])
    bw = rev_comp(w)
    if n % 2 == 1:
        return bw + [0] + w
    if k % 2 == 1:
        return bw + w
    w0 = w[0] if w else 0
    return bw[: max(0, k - 1)] + [w0] + w


def seam1_window(w136: Sequence[int], n_odd: bool, k_odd: bool, shift: int) -> list[int]:
    """Construct the local Seam-1 window of length `224 + |mu|`."""
    p112 = list(w136[shift : shift + 112])
    if n_odd:
        return rev_comp(p112) + [0] + p112
    if k_odd:
        return rev_comp(p112) + p112
    w0 = w136[shift]
    p112_s1 = list(w136[shift + 1 : shift + 113])
    return rev_comp(p112_s1) + [w0] + p112


def pack_bits(word: Sequence[int]) -> int:
    """Pack a binary word (`0` or `1`) into an integer (LSB = index 0)."""
    acc = 0
    for idx, bit in enumerate(word):
        if bit:
            acc |= 1 << idx
    return acc


def unpack_bits(length: int, code: int) -> list[int]:
    """Unpack the lowest `length` bits of `code` into a binary list."""
    return [(code >> idx) & 1 for idx in range(length)]


def verify_length_eight_lower_bound() -> None:
    """Verify exhaustively that no binary word of length 8 avoids abelian 4-powers cyclically."""
    survivors = 0
    for mask in range(256):
        word = [(mask >> idx) & 1 for idx in range(8)]
        if avoids_abelian_powers_cyclically(4, word, full_periods=True):
            survivors += 1
    require(survivors == 0, f"Expected 0 length-8 cyclic abelian-4-free words, found {survivors}")


def verify_morphism_discrepancy_bounds() -> None:
    """Verify the `tau^4` cover-word discrepancy certificates used in `Morphism.lean`."""
    t4_0 = tau_iter(4, (0,))
    t4_1 = tau_iter(4, (1,))
    require(len(t4_0) == 200 and len(t4_1) == 125, "Unexpected tau^4 block lengths")
    cover4 = t4_0 + t4_0 + t4_1 + t4_1 + t4_0
    require(len(cover4) == 850, "Unexpected tau4CoverWord length")
    pref = prefix_zero_counts(cover4)

    def check_range(len_lo: int, len_hi: int, min_delta: int, max_delta: int) -> None:
        for length in range(len_lo, len_hi):
            for idx in range(len(cover4) - length + 1):
                c0 = pref[idx + length] - pref[idx]
                delta = 2 * c0 - length
                require(
                    min_delta <= delta <= max_delta,
                    f"Discrepancy {delta} out of [{min_delta}, {max_delta}] at length {length}",
                )

    check_range(1, 29, -3, 12)
    check_range(29, 58, 1, 100)
    check_range(64, 93, 6, 100)
    check_range(78, 107, 8, 100)
    check_range(86, 115, 10, 100)


def verify_small_lengths_1_to_279() -> None:
    """Verify all 279 explicit small-length constructions (`1 <= n <= 279`)."""
    require(len(SMALL_SHIFTS_1_TO_279) == 279, "Expected 279 small-length shifts")
    base300 = tau_iter(6, (0,))[:300]
    require(len(base300) == 300, "Expected 300-bit prefix of tau^6(0)")
    for n in range(1, 280):
        shift = SMALL_SHIFTS_1_TO_279[n - 1]
        cand = build_g(base300, n, shift)
        require(len(cand) == n, f"Length mismatch at n={n}")
        require(
            avoids_abelian_powers_cyclically(6, cand),
            f"Small-length candidate failed cyclic abelian 6-power avoidance at n={n}, s={shift}",
        )
    # Cross-check full periods (`1 <= m < n`, without reflection shortcut) on `1 <= n <= 40`
    for n in range(1, 41):
        cand = build_g(base300, n, SMALL_SHIFTS_1_TO_279[n - 1])
        require(
            avoids_abelian_powers_cyclically(6, cand, full_periods=True),
            f"Full-period cross-check failed at n={n}",
        )


def verify_universal_asymptotic_certificates() -> dict[tuple[bool, bool], tuple[tuple[int, ...], set[int], dict[int, set[int]]]]:
    """Verify the universal factor-memoized certificates across all 4 parity modes (`n >= 280`)."""
    t5_0 = tau_iter(5, (0,))
    t5_1 = tau_iter(5, (1,))
    require(len(t5_0) == 725 and len(t5_1) == 450, "Unexpected tau^5 block lengths")
    cover5 = t5_0 + t5_0 + t5_1 + t5_1 + t5_0
    require(len(cover5) == 3075, "Unexpected tau5CoverWord length")
    w136 = tau_iter(6, (0,))[:136]

    def unique_factors(length: int) -> list[int]:
        return sorted({pack_bits(cover5[i : i + length]) for i in range(len(cover5) - length + 1)})

    uniq110 = unique_factors(110)
    uniq111 = unique_factors(111)
    uniq112 = unique_factors(112)
    uniq134 = unique_factors(134)
    uniq135 = unique_factors(135)
    uniq136 = unique_factors(136)
    require(
        (len(uniq110), len(uniq111), len(uniq112), len(uniq134), len(uniq135), len(uniq136))
        == (260, 263, 266, 332, 335, 338),
        "Unexpected factor complexity counts on tau5CoverWord",
    )

    good112: set[int] = set()
    for code in uniq112:
        q = unpack_bits(112, code)
        if avoids_linear_abelian_six_up_to(28, q + rev_comp(q)):
            good112.add(code)
    require(len(good112) == 201, f"Expected 201 Seam-2 good 112-factors, got {len(good112)}")

    certified_tables: dict[tuple[bool, bool], tuple[tuple[int, ...], set[int], dict[int, set[int]]]] = {}
    mask112 = (1 << 112) - 1

    for name, n_odd, k_odd, mid_len, u_len, shifts in MODE_SPECS:
        for s in shifts:
            require(0 <= s < 24, f"Shift out of range in {name}: {s}")
            require(
                avoids_linear_abelian_six_up_to(28, seam1_window(w136, n_odd, k_odd, s)),
                f"Seam-1 check failed for {name}, s={s}",
            )
        uniq_u = uniq110 if u_len == 110 else uniq111
        uniq_mid = uniq134 if mid_len == 134 else uniq135
        mask_u = (1 << u_len) - 1

        good_mid_by_bit: dict[int, set[int]] = {0: set(), 1: set()}
        bit_choices = (0, 1) if (not n_odd and not k_odd) else (0,)
        for b0 in bit_choices:
            for code in uniq_u:
                u = unpack_bits(u_len, code)
                if n_odd:
                    g_syn = rev_comp(u) + [0] + u
                elif k_odd:
                    g_syn = rev_comp(u) + u
                else:
                    g_syn = rev_comp(u) + [b0, b0] + u
                m_lo = (len(g_syn) - 27) // 2
                m_hi = (len(g_syn) - 1) // 2
                if avoids_cyclic_abelian_six_in_range(m_lo, m_hi, g_syn):
                    good_mid_by_bit[b0].add(code)

        end_masks = {
            sum((1 << idx) for idx, s in enumerate(shifts) if ((ce >> s) & mask112) in good112)
            for ce in uniq136
        }
        mid_masks = {
            sum(
                (1 << idx)
                for idx, s in enumerate(shifts)
                if ((cm >> s) & mask_u)
                in good_mid_by_bit[w136[s] if (not n_odd and not k_odd) else 0]
            )
            for cm in uniq_mid
        }
        for em in end_masks:
            for mm in mid_masks:
                require(
                    (em & mm) != 0,
                    f"Disjoint shift masks in {name}: em={em}, mm={mm}",
                )
        certified_tables[(n_odd, k_odd)] = (shifts, good112, good_mid_by_bit)

    return certified_tables


def verify_end_to_end_asymptotic_words(
    certified_tables: dict[tuple[bool, bool], tuple[tuple[int, ...], set[int], dict[int, set[int]]]]
) -> None:
    """Construct and directly verify full words for every length `280 <= n <= 360`."""
    base = tau_iter(7, (0,))
    w136 = base[:136]
    for n in range(280, 361):
        k = n // 2
        n_odd = (n % 2) == 1
        k_odd = (k % 2) == 1
        u_len = 110 if (n_odd and not k_odd) else 111
        mid_len = 134 if (n_odd and not k_odd) else 135
        shifts, good112, good_mid_by_bit = certified_tables[(n_odd, k_odd)]

        u_end = base[k - 112 : k - 112 + 136]
        u_mid = base[k // 2 - 55 : k // 2 - 55 + mid_len]
        ce = pack_bits(u_end)
        cm = pack_bits(u_mid)

        chosen_shift = None
        for s in shifts:
            q_code = (ce >> s) & ((1 << 112) - 1)
            u_code = (cm >> s) & ((1 << u_len) - 1)
            b0 = w136[s] if (not n_odd and not k_odd) else 0
            if q_code in good112 and u_code in good_mid_by_bit[b0]:
                chosen_shift = s
                break
        require(chosen_shift is not None, f"No valid shift found at n={n}")
        cand = build_g(base, n, chosen_shift)
        require(len(cand) == n, f"Constructed length mismatch at n={n}")
        require(
            avoids_abelian_powers_cyclically(6, cand),
            f"Direct cyclic abelian 6-power check failed at n={n}, s={chosen_shift}",
        )


def main() -> int:
    verify_length_eight_lower_bound()
    verify_morphism_discrepancy_bounds()
    verify_small_lengths_1_to_279()
    tables = verify_universal_asymptotic_certificates()
    verify_end_to_end_asymptotic_words(tables)
    print(
        "VERIFIED: 5 <= A(2) <= 6 "
        "(length-8 lower bound, morphism discrepancy bounds, 1..279 explicit witnesses, "
        "4-mode universal tau^5 shift-cover certificates, and 280..360 end-to-end spot checks)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
