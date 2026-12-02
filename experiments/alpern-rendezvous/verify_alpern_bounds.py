#!/usr/bin/env python3
"""Independent exact-integer/Fraction verifier for TruthMines/AlpernRendezvous.

Zero floats, zero third-party dependencies, zero bare assertions.
Parses the exact certificate tables directly from:
  - TruthMines/AlpernRendezvous/UpperCertData.lean  (n = 18, K = 372 DP clique)
  - TruthMines/AlpernRendezvous/LowerCertData.lean  (n = 9,  K = 256 Z2 Cholesky)
and independently verifies every algebraic inequality in exact integer arithmetic.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import re
import sys

REPO_ROOT = Path(__file__).resolve().parents[2]
UPPER_DATA_PATH = REPO_ROOT / "TruthMines" / "AlpernRendezvous" / "UpperCertData.lean"
LOWER_DATA_PATH = REPO_ROOT / "TruthMines" / "AlpernRendezvous" / "LowerCertData.lean"


def fail(msg: str) -> None:
    raise ValueError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Part 1: Independent verification of the n = 18 Markovian upper bound
# ---------------------------------------------------------------------------


def parse_upper_entries(path: Path) -> list[tuple[int, int, int, list[int]]]:
    text = path.read_text(encoding="utf-8")
    pattern = re.compile(r"⟨(\d+),\s*(\d+),\s*(\d+),\s*\[([^\]]+)\]⟩")
    entries: list[tuple[int, int, int, list[int]]] = []
    for m in pattern.finditer(text):
        w = int(m.group(1))
        row_m = int(m.group(2))
        row_p = int(m.group(3))
        traj = [int(x.strip()) for x in m.group(4).split(",")]
        entries.append((w, row_m, row_p, traj))
    if len(entries) != 372:
        fail(f"Expected 372 upper entries, found {len(entries)}")
    return entries


def block_outcome(n: int, s1: int, s2: int, p1: list[int], p2: list[int]) -> tuple[int, int]:
    """Return (first_meeting_step_or_n, unmet_flag) for signed positions p1, p2 (1-indexed)."""
    for k in range(n):
        if s1 * p1[k] == 2 + s2 * p2[k]:
            return (k + 1, 0)
    return (n, 1)


def verify_upper_bound() -> Fraction:
    entries = parse_upper_entries(UPPER_DATA_PATH)
    n = 18
    weights: list[int] = []
    pos_lists: list[list[int]] = []

    for idx, (w, row_m, row_p, tr) in enumerate(entries):
        if w <= 0:
            fail(f"Upper entry {idx} has nonpositive weight {w}")
        if len(tr) != n:
            fail(f"Upper entry {idx} has trajectory length {len(tr)} != {n}")
        if tr[0] != 21:
            fail(f"Upper entry {idx} does not start at 21 (got {tr[0]})")
        prev = 20
        pos: list[int] = []
        for step, val in enumerate(tr, start=1):
            if abs(val - prev) != 1:
                fail(f"Upper entry {idx} step {step} invalid jump {prev} -> {val}")
            pos.append(val - 20)
            prev = val
        weights.append(w)
        pos_lists.append(pos)

    total_w = sum(weights)
    if total_w != 10000:
        fail(f"Total weight {total_w} != 10000")

    orientations = ((1, 1), (-1, -1), (1, -1), (-1, 1))
    num_m = 0
    num_p = 0
    k_cnt = len(entries)

    for i in range(k_cnt):
        pi = pos_lists[i]
        wi = weights[i]
        calc_row_m = 0
        calc_row_p = 0
        for j in range(i, k_cnt):
            pj = pos_lists[j]
            wj = weights[j]
            m4 = 0
            p4 = 0
            for s1, s2 in orientations:
                t_hit, unmet = block_outcome(n, s1, s2, pi, pj)
                m4 += t_hit
                p4 += unmet
                if unmet == 1 and s1 * pi[-1] != s2 * pj[-1]:
                    fail(
                        f"Pair ({i}, {j}) orientation ({s1}, {s2}) fails distance preservation: "
                        f"{s1 * pi[-1]} != {s2 * pj[-1]}"
                    )
            mult = wi if i == j else 2 * wj
            calc_row_m += mult * m4
            calc_row_p += mult * p4
            pair_mult = wi * wi if i == j else 2 * wi * wj
            num_m += pair_mult * m4
            num_p += pair_mult * p4

        if calc_row_m != entries[i][1] or calc_row_p != entries[i][2]:
            fail(
                f"Upper row {i} summary mismatch: computed ({calc_row_m}, {calc_row_p}), "
                f"stored ({entries[i][1]}, {entries[i][2]})"
            )

    if num_m != 1697999546:
        fail(f"numM = {num_m} != 1697999546")
    if num_p != 894828:
        fail(f"numP = {num_p} != 894828")

    denom = 4 * total_w * total_w - num_p
    if denom <= 0:
        fail(f"Nonpositive renewal denominator {denom}")

    exact_ub = Fraction(num_m, denom)
    target_ub = Fraction(425452, 100000)
    if not (exact_ub <= target_ub):
        fail(f"Exact upper bound {exact_ub} exceeds target {target_ub}")

    return exact_ub


# ---------------------------------------------------------------------------
# Part 2: Independent verification of the n = 9 Z2 Cholesky lower bound
# ---------------------------------------------------------------------------


def parse_lower_compact_rows(path: Path) -> list[tuple[int, int]]:
    text = path.read_text(encoding="utf-8")
    pattern = re.compile(r"\(0x([0-9a-fA-F]+),\s*0x([0-9a-fA-F]+)\)")
    rows = [(int(m.group(1), 16), int(m.group(2), 16)) for m in pattern.finditer(text)]
    if len(rows) != 256:
        fail(f"Expected 256 compact Cholesky rows, found {len(rows)}")
    return rows


def dir_prefix_pos(n: int, idx: int, negate: bool = False) -> list[int]:
    """Return integer positions [P(1), ..., P(n)] of prefix idx (always starting with +1, or negated)."""
    pos = 0
    out: list[int] = []
    for t in range(n):
        if t == 0:
            bit = 1
        else:
            bit = (idx >> (n - 1 - t)) & 1
        step = 1 if bit == 1 else -1
        if negate:
            step = -step
        pos += step
        out.append(pos)
    return out


def dir_half_nat(n: int, p1: list[int], p2: list[int]) -> int:
    for t in range(n):
        if p1[t] == 2 + p2[t]:
            return 2 * (t + 1)
    return 2 * n + 2 + p2[-1] - p1[-1]


def verify_lower_bound() -> Fraction:
    n = 9
    k_dim = 1 << (n - 1)  # 256
    p_num = 4199
    q_den = 1000
    b_scale = 100000
    b_sq = b_scale * b_scale
    m_bias = 1 << 19
    c_mask = (1 << 20) - 1

    if not (p_num < n * q_den):
        fail(f"Lower bound {p_num}/{q_den} must be strictly less than horizon {n}")

    compact_rows = parse_lower_compact_rows(LOWER_DATA_PATH)
    lp: list[list[int]] = []
    lm: list[list[int]] = []
    for i, (cp, cm) in enumerate(compact_rows):
        row_p: list[int] = []
        row_m: list[int] = []
        cur_p = cp
        cur_m = cm
        for _ in range(i + 1):
            row_p.append((cur_p & c_mask) - m_bias)
            row_m.append((cur_m & c_mask) - m_bias)
            cur_p >>= 20
            cur_m >>= 20
        if cur_p != 0 or cur_m != 0:
            fail(f"Row {i} has nonzero high bits beyond triangular length {i + 1}")
        lp.append(row_p)
        lm.append(row_m)

    pos_p = [dir_prefix_pos(n, i, negate=False) for i in range(k_dim)]
    pos_m = [dir_prefix_pos(n, i, negate=True) for i in range(k_dim)]

    min_slack_a: int | None = None
    min_slack_c: int | None = None

    for i in range(k_dim):
        lpi = lp[i]
        lmi = lm[i]
        ppi = pos_p[i]
        for j in range(i, k_dim):
            lpj = lp[j]
            lmj = lm[j]
            gp = sum(a * b for a, b in zip(lpi, lpj))
            gm = sum(a * b for a, b in zip(lmi, lmj))

            if i == j:
                a4 = 4 * n
                rhs_a = b_sq * (q_den * a4)
            else:
                a4 = dir_half_nat(n, ppi, pos_p[j]) + dir_half_nat(n, pos_p[j], ppi)
                rhs_a = b_sq * (q_den * a4 - 4 * p_num)

            lhs_a = 2 * q_den * (gp + gm)
            slack_a = rhs_a - lhs_a
            if slack_a < 0:
                fail(f"A-block inequality violated at ({i}, {j}): slack = {slack_a}")
            if min_slack_a is None or slack_a < min_slack_a:
                min_slack_a = slack_a

            c4 = dir_half_nat(n, ppi, pos_m[j]) + dir_half_nat(n, pos_m[j], ppi)
            c4_rev = dir_half_nat(n, pos_p[j], pos_m[i]) + dir_half_nat(n, pos_m[i], pos_p[j])
            if c4 != c4_rev:
                fail(f"C4 symmetry broken at ({i}, {j}): {c4} != {c4_rev}")

            lhs_c = 2 * q_den * (gp - gm)
            rhs_c = b_sq * (q_den * c4 - 4 * p_num)
            slack_c = rhs_c - lhs_c
            if slack_c < 0:
                fail(f"C-block inequality violated at ({i}, {j}): slack = {slack_c}")
            if min_slack_c is None or slack_c < min_slack_c:
                min_slack_c = slack_c

    print(
        f"[lower] Verified all {k_dim * (k_dim + 1) // 2} upper-triangular pairs "
        f"(and all {k_dim * k_dim} entries by symmetry): "
        f"min_slack_A = {min_slack_a}, min_slack_C = {min_slack_c}"
    )
    return Fraction(p_num, q_den)


def main() -> int:
    lb = verify_lower_bound()
    ub = verify_upper_bound()

    old_lb = Fraction(41520, 10000)
    old_ub = Fraction(42574, 10000)
    old_gap = old_ub - old_lb
    new_gap = Fraction(425452, 100000) - lb
    exact_gap = ub - lb

    if not (old_lb < lb < ub <= Fraction(425452, 100000) < old_ub):
        fail("Strict improvement over Han-Du-Vera-Zuluaga (2008) failed")

    cut_rounded = (old_gap - new_gap) / old_gap
    cut_exact = (old_gap - exact_gap) / old_gap

    cut_rounded_tenths = (cut_rounded.numerator * 1000) // cut_rounded.denominator
    cut_exact_tenths = (cut_exact.numerator * 1000) // cut_exact.denominator

    print(f"[upper] Verified all 372 generators (D = 10000, exact ratio = {ub.numerator}/{ub.denominator})")
    print(f"[bounds] Old interval (Han et al. 2008): ({old_lb}, {old_ub}), width = {old_gap}")
    print(f"[bounds] New Lean interval:              [{lb}, {Fraction(425452, 100000)}], width = {new_gap}")
    print(
        f"[bounds] Gap reduction: "
        f"{cut_rounded_tenths // 10}.{cut_rounded_tenths % 10}% (rounded), "
        f"{cut_exact_tenths // 10}.{cut_exact_tenths % 10}% (exact)"
    )
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
