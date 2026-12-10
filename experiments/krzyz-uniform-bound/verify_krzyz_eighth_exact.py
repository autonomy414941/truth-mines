#!/usr/bin/env python3
"""Independent pure-Python exact-integer certificate verifier for Krzyz's eighth coefficient.

Verifies the discrete-to-continuous certificate chain backing `TruthMines/KrzyzEighthExact`
using 100% arbitrary-precision Python `int` arithmetic (zero floating-point arithmetic in any
certificate inequality) and explicit `RuntimeError` checks that remain active under
`python3 -E -B -O`:

1. Elementary Taylor inequalities in pure integer arithmetic:
   * `ELO_BASE / 2^30 < exp(-1 / 256) < EHI_BASE / 2^30` (`ELO_BASE = 1069555701`,
     `EHI_BASE = 1069555712`), proving soundness of `2^{-30}` outward-rounded binary
     exponentiation (`pow_lo30`, `pow_hi30`).
   * `735700000 / 10^9 < 2 / e`, proving that the integer threshold `TARGET_UB_NANO = 735_700_000`
     strictly dominates `10^9 * (2 / e)`.
2. All 496 rank-3 polynomial-completion cells on `[16/128, 512/128]` plus the `x >= 4` tail for
   the directional second-derivative envelope `B_2(x)` (`contiguity`, midpoint remainder `r1`,
   `B_3` Lipschitz bound `r2`, total cell bound, and monotone upper-bound chaining).
3. All 46 rank-1 one-dimensional tail interval cells on `[7/2, 113/16)` plus the endpoint check
   `B_0(113/16) < 735 / 1000` and all 1,089 rank-1 dyadic midpoint certificates.
4. From the plain-text UTF-8 JSON certificate bundle `krzyz-eighth-certificates.json`:
   * Complete root-to-leaf dyadic branch-and-bound subdivision trees and all required Laurent SOS
     (`Qp Qp^T`, `Qm Qm^T`) corner certificates for `N = 3`, `N = 4`, and `N = 5`, strictly
     verifying full root-box partition coverage `[0, (448 - 16*N)/128]^N` for every `N in [3, 4, 5]`.
5. Optional `--full-dir <dir>` mode replaying complete `tree_N*.txt` and `sos_N*.bin` archives
   across `--n-min .. --n-max` in pure integer arithmetic.
"""
from __future__ import annotations

import argparse
from decimal import Decimal
import json
import math
from pathlib import Path
import struct
import sys
import time
from typing import Any, Sequence
import zlib

DEFAULT_JSON_NAME = "krzyz-eighth-certificates.json"
REQUIRED_FULL_TREES: tuple[int, ...] = (3, 4, 5)

FP30 = 1 << 30
ELO_BASE = 1069555701
EHI_BASE = 1069555712
TARGET_UB_NANO = 735_700_000
TAIL_1D_UB_NANO = 735_000_000
B2_TAIL_FLOOR_UB6 = 951_100

FACT_8 = 40320
PDENOM8 = FACT_8 * (128**8)
REM_DENOM8 = FP30 * PDENOM8
DK_SCALE8 = FACT_8 * (1 << 58)
Q_SCALE_SQ_28 = 1 << 28

GRAM_LIMB_BIAS = 1 << 26
GRAM_LIMB_BIAS_SQ = GRAM_LIMB_BIAS * GRAM_LIMB_BIAS
GRAM_MAX_RANK = 1024


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def _as_exact_int(val: Any, label: str = "value") -> int:
    _require(type(val) is int, f"Expected exact int for {label}, got {type(val).__name__}")
    return val


def floor_div(num: int, den: int) -> int:
    _require(den > 0, f"floor_div requires positive denominator, got {den}")
    return num // den


def ceil_div(num: int, den: int) -> int:
    _require(den > 0, f"ceil_div requires positive denominator, got {den}")
    return -((-num) // den)


def ceil_isqrt(val: int) -> int:
    _require(val >= 0, f"ceil_isqrt requires non-negative integer, got {val}")
    root = math.isqrt(val)
    return root + 1 if root * root < val else root


def verify_elementary_exp_constants(target_ub_nano: int = TARGET_UB_NANO) -> None:
    """Prove `ELO_BASE/2^30 < exp(-1/256) < EHI_BASE/2^30` and `target_ub_nano/10^9 < 2/e`."""
    _require(0 < target_ub_nano < 1_000_000_000, f"Invalid target_ub_nano: {target_ub_nano}")

    common_den = 120 * (256**5)
    s4_num = (
        common_den
        - (common_den // 256)
        + (common_den // (2 * (256**2)))
        - (common_den // (6 * (256**3)))
        + (common_den // (24 * (256**4)))
    )
    s5_num = s4_num - (common_den // (120 * (256**5)))
    _require(
        ELO_BASE * common_den < s5_num * FP30,
        "Failed lower bound ELO_BASE / 2^30 < exp(-1/256)",
    )
    _require(
        s4_num * FP30 < EHI_BASE * common_den,
        "Failed upper bound exp(-1/256) < EHI_BASE / 2^30",
    )

    fact16 = math.factorial(16)
    e_upper_num = sum(fact16 // math.factorial(k) for k in range(17)) + 1
    _require(
        target_ub_nano * e_upper_num < 2_000_000_000 * fact16,
        f"Target {target_ub_nano} / 10^9 does not satisfy strict < 2 / e bound",
    )


def mul_lo30(a: int, b: int) -> int:
    return (a * b) // FP30


def mul_hi30(a: int, b: int) -> int:
    return (a * b + (FP30 - 1)) // FP30


def pow_lo30(m: int) -> int:
    _require(0 <= m < (1 << 20), f"pow_lo30 exponent out of range: {m}")
    if m == 0:
        return FP30
    half = pow_lo30(m >> 1)
    sq = mul_lo30(half, half)
    return mul_lo30(sq, ELO_BASE) if (m & 1) else sq


def pow_hi30(m: int) -> int:
    _require(0 <= m < (1 << 20), f"pow_hi30 exponent out of range: {m}")
    if m == 0:
        return FP30
    half = pow_hi30(m >> 1)
    sq = mul_hi30(half, half)
    return mul_hi30(sq, EHI_BASE) if (m & 1) else sq


def p_int_scaled(k: int, m: int) -> int:
    if k == 0:
        return 1
    if k == 1:
        return -m
    p0 = 1
    p1 = -m
    for idx in range(k - 1):
        p2 = (256 * (idx + 1) - m) * p1 - (16384 * idx * (idx + 1)) * p0
        p0, p1 = p1, p2
    return p1


def p_int8(k: int, m: int) -> int:
    return (FACT_8 // math.factorial(k)) * (128 ** (8 - k)) * p_int_scaled(k, m)


def d_int8_vec(order: int, m: int) -> list[int]:
    cur = [p_int8(k, m) for k in range(9)]
    for _ in range(order):
        nxt = [0] * 9
        pref = 0
        for k in range(9):
            nxt[k] = -cur[k] - 2 * pref
            pref += cur[k]
        cur = nxt
    return cur


class VerifiedB2Table:
    """Exact-integer verified `B_2` rank-3 polynomial-completion table on `[16/128, 4]` + `[4, inf)`."""

    def __init__(self) -> None:
        self.tail_ub6: int = B2_TAIL_FLOOR_UB6
        self.ub6_by_k: list[int] = [0] * 512

    def verify_cells(
        self,
        raw_tail_ub6: int,
        cells: Sequence[Sequence[Any]],
    ) -> None:
        raw_tail_ub6 = _as_exact_int(raw_tail_ub6, "b2.tail_ub6")
        _require(len(cells) == 496, f"Expected 496 B2 cells, got {len(cells)}")
        _require(0 < raw_tail_ub6 <= B2_TAIL_FLOOR_UB6, f"Invalid B2 raw tail bound: {raw_tail_ub6}")
        self.tail_ub6 = max(raw_tail_ub6, B2_TAIL_FLOOR_UB6)

        d2_tail = d_int8_vec(2, 1024)
        sum_sq_tail = sum(v * v for v in d2_tail)
        lhs_tail = 1_000_000_000_000 * pow_hi30(2048) * sum_sq_tail
        rhs_tail = self.tail_ub6 * self.tail_ub6 * FP30 * PDENOM8 * PDENOM8
        _require(lhs_tail <= rhs_tail, "B2 tail check failed at x = 4")

        self.ub6_by_k = [0] * 512
        expected_k = 16
        prev_eff = 100_000_000

        for row in cells:
            _require(len(row) == 7, "Malformed B2 cell record")
            ka_raw, kb_raw, r1_raw, r2_raw, ub6_raw_in, flat_l_in, flat_m_in = row
            ka = _as_exact_int(ka_raw, "b2.ka")
            kb = _as_exact_int(kb_raw, "b2.kb")
            r1 = _as_exact_int(r1_raw, "b2.r1")
            r2 = _as_exact_int(r2_raw, "b2.r2")
            ub6_raw = _as_exact_int(ub6_raw_in, "b2.ub6")
            _require(
                r1 >= 0 and r2 >= 0 and ub6_raw >= 0,
                f"B2 remainder radii and upper bound must be non-negative at ka={ka}",
            )
            _require(
                ka == expected_k and kb == ka + 1,
                f"B2 cell contiguity failed at ka={ka}, kb={kb}, expected={expected_k}",
            )
            _require(
                len(flat_l_in) == 27 and len(flat_m_in) == 27,
                "B2 rank-3 vectors must have 27 ints",
            )
            flat_l = [_as_exact_int(v, "b2.L") for v in flat_l_in]
            flat_m = [_as_exact_int(v, "b2.M") for v in flat_m_in]
            expected_k = kb

            m_mid = ka + kb
            elo = pow_lo30(m_mid)
            ehi = pow_hi30(m_mid)
            e_int = sum(v * v for v in flat_l) + sum(v * v for v in flat_m)

            d2 = d_int8_vec(2, m_mid)
            sq_diffs = [0] * 9
            for s in range(3):
                for i in range(9):
                    li = flat_l[3 * i + s]
                    mi = flat_m[3 * i + s]
                    for j in range(9 - i):
                        sq_diffs[i + j] += li * flat_l[3 * j + s] - mi * flat_m[3 * j + s]

            rem_num_sq = 0
            for k in range(9):
                dk = DK_SCALE8 * sq_diffs[k]
                u1 = elo * d2[k] - dk
                u2 = ehi * d2[k] - dk
                rem_num_sq += max(u1 * u1, u2 * u2)

            r1_rhs = r1 * REM_DENOM8
            _require(
                1_000_000_000_000 * rem_num_sq <= r1_rhs * r1_rhs,
                f"B2 midpoint remainder check failed at ka={ka}",
            )

            d3 = d_int8_vec(3, 2 * ka)
            b3_num_sq = sum(v * v for v in d3)
            lip_lhs = 1_000_000_000_000 * (kb - ka) * (kb - ka) * pow_hi30(4 * ka) * b3_num_sq
            lip_rhs = r2 * r2 * 65536 * FP30 * PDENOM8 * PDENOM8
            _require(lip_lhs <= lip_rhs, f"B2 Lipschitz check failed at ka={ka}")

            ub6_eff = max(ub6_raw, self.tail_ub6)
            tot_lhs = 1_000_000 * e_int + Q_SCALE_SQ_28 * (r1 + r2)
            tot_rhs = ub6_eff * Q_SCALE_SQ_28
            _require(tot_lhs <= tot_rhs, f"B2 total bound check failed at ka={ka}")
            _require(ub6_eff <= prev_eff, f"B2 monotonicity failed at ka={ka}")
            prev_eff = ub6_eff
            self.ub6_by_k[ka] = ub6_eff

        _require(
            expected_k == 512 and prev_eff >= self.tail_ub6,
            "B2 chain endpoint check failed at k = 512",
        )

    def lookup_ub6(self, k0: int) -> int:
        _require(k0 >= 16, f"B2 lookup out of certified domain (k0={k0} < 16)")
        if k0 >= 512:
            return self.tail_ub6
        return self.ub6_by_k[k0]


class Verified1DTable:
    """Exact-integer verified 1D tail interval table `[7/2, 113/16)` and dyadic point certificates."""

    def __init__(self) -> None:
        self.tail_k: int = 904
        self.tail_ub_nano: int = TAIL_1D_UB_NANO
        self.cells: list[tuple[int, int, int]] = []
        self.pt_ub_nano: dict[int, int] = {}

    def verify_tail_cells(
        self,
        tail_k: int,
        tail_ub_nano: int,
        cells: Sequence[Sequence[Any]],
    ) -> None:
        tail_k = _as_exact_int(tail_k, "1d.tail_k")
        tail_ub_nano = _as_exact_int(tail_ub_nano, "1d.tail_ub_nano")
        _require(tail_k == 904, f"Expected 1D tail_k = 904, got {tail_k}")
        _require(0 < tail_ub_nano <= TAIL_1D_UB_NANO, f"Invalid 1D tail_ub_nano: {tail_ub_nano}")
        self.tail_k = tail_k
        self.tail_ub_nano = tail_ub_nano

        sum_sq = sum(p_int8(k, 2 * tail_k) ** 2 for k in range(1, 9))
        lhs_end = 1_000_000_000_000_000_000 * pow_hi30(4 * tail_k) * sum_sq
        rhs_end = tail_ub_nano * tail_ub_nano * FP30 * PDENOM8 * PDENOM8
        _require(
            lhs_end < rhs_end,
            f"1D tail endpoint B0(113/16) check failed against tail_ub_nano={tail_ub_nano}",
        )

        cur_k = 448
        verified_cells: list[tuple[int, int, int]] = []
        for row in cells:
            _require(len(row) == 7, "Malformed 1D tail cell record")
            ka_raw, kb_raw, r1_raw, r2_raw, ub_nano_raw, vec_l_in, vec_m_in = row
            ka = _as_exact_int(ka_raw, "1d.ka")
            kb = _as_exact_int(kb_raw, "1d.kb")
            r1 = _as_exact_int(r1_raw, "1d.r1")
            r2 = _as_exact_int(r2_raw, "1d.r2")
            ub_nano = _as_exact_int(ub_nano_raw, "1d.ub_nano")
            _require(
                r1 >= 0 and r2 >= 0 and ub_nano >= 0,
                f"1D tail cell radii and upper bound must be non-negative at ka={ka}",
            )
            _require(
                ka == cur_k and kb > ka and ub_nano < TAIL_1D_UB_NANO,
                f"1D tail cell contiguity/bound failed at ka={ka}, kb={kb}, ub={ub_nano}",
            )
            _require(
                len(vec_l_in) == 9 and len(vec_m_in) == 9,
                "1D rank-1 vectors must have 9 ints",
            )
            vec_l = [_as_exact_int(v, "1d.L") for v in vec_l_in]
            vec_m = [_as_exact_int(v, "1d.M") for v in vec_m_in]
            cur_k = kb

            m_mid = ka + kb
            elo = pow_lo30(m_mid)
            ehi = pow_hi30(m_mid)
            e_int = sum(v * v for v in vec_l) + sum(v * v for v in vec_m)

            sq_diffs = [0] * 9
            for i in range(9):
                for j in range(9 - i):
                    sq_diffs[i + j] += vec_l[i] * vec_l[j] - vec_m[i] * vec_m[j]

            rem_num_sq = 0
            for k in range(1, 9):
                pk = p_int8(k, m_mid)
                dk = DK_SCALE8 * sq_diffs[k]
                u1 = elo * pk - dk
                u2 = ehi * pk - dk
                rem_num_sq += max(u1 * u1, u2 * u2)

            r1_rhs = r1 * REM_DENOM8
            _require(
                1_000_000_000_000 * rem_num_sq <= r1_rhs * r1_rhs,
                f"1D tail midpoint remainder check failed at ka={ka}",
            )

            d1 = d_int8_vec(1, 2 * ka)
            b1_num_sq = sum(v * v for v in d1)
            lip_lhs = 1_000_000_000_000 * (kb - ka) * (kb - ka) * pow_hi30(4 * ka) * b1_num_sq
            lip_rhs = r2 * r2 * 65536 * FP30 * PDENOM8 * PDENOM8
            _require(lip_lhs <= lip_rhs, f"1D tail Lipschitz check failed at ka={ka}")

            tot_lhs = 1_000_000_000 * e_int + Q_SCALE_SQ_28 * 1000 * (r1 + r2)
            tot_rhs = ub_nano * Q_SCALE_SQ_28
            _require(tot_lhs <= tot_rhs, f"1D tail ub_nano check failed at ka={ka}")
            verified_cells.append((ka, kb, ub_nano))

        _require(cur_k == tail_k, f"1D tail cells end at {cur_k}, expected {tail_k}")
        self.cells = verified_cells

    def verify_point_certs(
        self,
        points: Sequence[Sequence[Any]],
    ) -> None:
        pt_map: dict[int, int] = {}
        for row in points:
            _require(len(row) == 5, "Malformed 1D point certificate record")
            t128_raw, r1_raw, ub_nano_raw, vec_l_in, vec_m_in = row
            t128 = _as_exact_int(t128_raw, "1d_pt.t128")
            r1 = _as_exact_int(r1_raw, "1d_pt.r1")
            ub_nano = _as_exact_int(ub_nano_raw, "1d_pt.ub_nano")
            _require(0 < t128 < 2048, f"1D point t128 out of range: {t128}")
            _require(
                r1 >= 0 and ub_nano >= 0,
                f"1D point remainder radius and upper bound must be non-negative at t128={t128}",
            )
            _require(
                len(vec_l_in) == 9 and len(vec_m_in) == 9,
                "1D point vectors must have 9 ints",
            )
            vec_l = [_as_exact_int(v, "1d_pt.L") for v in vec_l_in]
            vec_m = [_as_exact_int(v, "1d_pt.M") for v in vec_m_in]
            m_mid = 2 * t128
            elo = pow_lo30(m_mid)
            ehi = pow_hi30(m_mid)
            e_int = sum(v * v for v in vec_l) + sum(v * v for v in vec_m)

            sq_diffs = [0] * 9
            for i in range(9):
                for j in range(9 - i):
                    sq_diffs[i + j] += vec_l[i] * vec_l[j] - vec_m[i] * vec_m[j]

            rem_num_sq = 0
            for k in range(1, 9):
                pk = p_int8(k, m_mid)
                dk = DK_SCALE8 * sq_diffs[k]
                u1 = elo * pk - dk
                u2 = ehi * pk - dk
                rem_num_sq += max(u1 * u1, u2 * u2)

            r1_rhs = r1 * REM_DENOM8
            _require(
                1_000_000_000_000 * rem_num_sq <= r1_rhs * r1_rhs,
                f"1D point remainder check failed at t128={t128}",
            )
            tot_lhs = 1_000_000_000 * e_int + Q_SCALE_SQ_28 * 1000 * r1
            tot_rhs = ub_nano * Q_SCALE_SQ_28
            _require(tot_lhs <= tot_rhs, f"1D point ub_nano check failed at t128={t128}")
            prev = pt_map.get(t128)
            if prev is None or ub_nano < prev:
                pt_map[t128] = ub_nano
        self.pt_ub_nano = pt_map

    def exact_1d_ub_nano(self, t128: int) -> int:
        best = 1_000_000_000
        if 0 <= 4 * t128 < (1 << 20):
            plo = pow_lo30(4 * t128)
            w_nano = ((FP30 - plo) * 1_000_000_000 + FP30 - 1) // FP30
            if w_nano < best:
                best = w_nano

            sum_sq = sum(p_int8(k, 2 * t128) ** 2 for k in range(1, 9))
            num = 1_000_000_000_000_000_000 * pow_hi30(4 * t128) * sum_sq
            den = FP30 * PDENOM8 * PDENOM8
            b0_nano = ceil_isqrt(ceil_div(num, den))
            if b0_nano < best:
                best = b0_nano

        pt_val = self.pt_ub_nano.get(t128)
        if pt_val is not None and pt_val < best:
            best = pt_val

        if t128 >= self.tail_k:
            if self.tail_ub_nano < best:
                best = self.tail_ub_nano
        elif t128 >= 448:
            for ka, kb, ub_nano in self.cells:
                if ka <= t128 < kb:
                    if ub_nano < best:
                        best = ub_nano
                    break
        return best


def compute_gram_flat_exact(q_flat: Sequence[int], m: int, r: int) -> list[int]:
    """Compute flat `m * m` exact integer Gram matrix `Q @ Q^T` via 64-bit limb packing."""
    _require(m > 0 and r >= 0, f"Invalid matrix dimensions m={m}, r={r}")
    _require(len(q_flat) == m * r, f"Expected {m * r} entries in Q, got {len(q_flat)}")
    if r == 0:
        return [0] * (m * m)
    _require(r <= GRAM_MAX_RANK, f"Rank r={r} exceeds 64-bit limb-safe bound {GRAM_MAX_RANK}")

    bias = GRAM_LIMB_BIAS
    for val in q_flat:
        _require(-bias <= val < bias, f"Q entry {val} exceeds 64-bit limb-safe magnitude {bias}")

    row_sums = [sum(q_flat[i * r : (i + 1) * r]) for i in range(m)]
    pack_fmt = f"<{m}Q"
    byte_len = 8 * m

    k_cols = [
        int.from_bytes(
            struct.pack(pack_fmt, *(q_flat[i * r + c] + bias for i in range(m))),
            "little",
        )
        for c in range(r)
    ]

    out = [0] * (m * m)
    r_bias_sq = r * GRAM_LIMB_BIAS_SQ
    for i in range(m):
        base_i = i * r
        acc = 0
        for c in range(r):
            acc += (q_flat[base_i + c] + bias) * k_cols[c]
        raw_row = struct.unpack(pack_fmt, acc.to_bytes(byte_len, "little"))
        ri_bias = bias * row_sums[i] + r_bias_sq
        out_base = i * m
        for j in range(i, m):
            out[out_base + j] = raw_row[j] - (ri_bias + bias * row_sums[j])
    return out


def _gen_compositions(n_vars: int, total: int) -> list[tuple[int, ...]]:
    out: list[tuple[int, ...]] = []
    cur = [0] * n_vars

    def rec(pos: int, rem: int) -> None:
        if pos == n_vars - 1:
            cur[pos] = rem
            out.append(tuple(cur))
            return
        for deg in range(rem + 1):
            cur[pos] = deg
            rec(pos + 1, rem - deg)

    rec(0, total)
    out.sort()
    return out


class ExactNIndex:
    """Precomputed multi-index buckets and exact Laurent SOS certificate checker for `N` atoms."""

    def __init__(self, n_atoms: int) -> None:
        _require(n_atoms >= 2, f"Expected N >= 2, got {n_atoms}")
        self.n_atoms = n_atoms
        g_lcm = 1
        for k in range(2, n_atoms + 1):
            g_lcm = math.lcm(g_lcm, k)
        self.g_lcm = g_lcm
        self.denom_d = 128 * g_lcm
        self.fden = FACT_8 * (self.denom_d**8)
        qscale_sq = 1 << 48
        _require(self.fden % qscale_sq == 0, "FDEN must be divisible by 2^48")
        self.q_to_f = self.fden // qscale_sq

        self.idx4 = _gen_compositions(n_atoms, 4)
        self.idx8 = _gen_compositions(n_atoms, 8)
        self.m = len(self.idx4)
        self.n_sum = len(self.idx8)

        smap: dict[tuple[int, ...], int] = {}
        self.multinom8: list[int] = [0] * self.n_sum
        for s_idx, alpha8 in enumerate(self.idx8):
            smap[alpha8] = s_idx
            den = 1
            for deg in alpha8:
                den *= math.factorial(deg)
            self.multinom8[s_idx] = FACT_8 // den

        dmap: dict[tuple[int, ...], int] = {}
        self.diff_buckets: list[list[int]] = []
        self.sum_up: list[list[int]] = [[] for _ in range(self.n_sum)]
        self.sum_diag: list[list[int]] = [[] for _ in range(self.n_sum)]

        m = self.m
        for i in range(m):
            ai = self.idx4[i]
            diag_key = tuple(2 * x for x in ai)
            self.sum_diag[smap[diag_key]].append(i * m + i)
            for j in range(i + 1, m):
                aj = self.idx4[j]
                diff = [ai[r] - aj[r] for r in range(n_atoms)]
                for val in diff:
                    if val != 0:
                        if val < 0:
                            diff = [-y for y in diff]
                        break
                dkey = tuple(diff)
                did = dmap.get(dkey)
                if did is None:
                    did = len(self.diff_buckets)
                    dmap[dkey] = did
                    self.diff_buckets.append([])
                flat_ij = i * m + j
                self.diff_buckets[did].append(flat_ij)
                skey = tuple(ai[r] + aj[r] for r in range(n_atoms))
                self.sum_up[smap[skey]].append(flat_ij)

        self.n_diff = len(self.diff_buckets)

    def p_atom_int(self, deg: int, lam_scaled: int) -> int:
        if deg == 0:
            return 1
        total = 0
        fact_d = math.factorial(deg)
        for r in range(1, deg + 1):
            coeff = math.comb(deg - 1, r - 1) * (fact_d // math.factorial(r))
            total += coeff * ((-2 * lam_scaled) ** r) * (self.denom_d ** (deg - r))
        return total

    def verify_sos_record(
        self,
        u_grid: Sequence[int],
        rp: int,
        rm: int,
        qf: Sequence[int],
        q_shift: int = 0,
    ) -> int:
        _require(len(u_grid) == self.n_atoms, "u_grid length mismatch")
        rp = _as_exact_int(rp, "sos.rp")
        rm = _as_exact_int(rm, "sos.rm")
        q_shift = _as_exact_int(q_shift, "sos.q_shift")
        _require(rp >= 0 and rm >= 0, f"Negative SOS ranks rp={rp}, rm={rm}")
        _require(0 <= q_shift <= 24, f"Invalid SOS quantization shift q_shift={q_shift}")
        m = self.m
        _require(len(qf) == m * (rp + rm), "SOS qf length mismatch")

        split = m * rp
        pp = compute_gram_flat_exact(qf[:split], m, rp)
        pm = compute_gram_flat_exact(qf[split:], m, rm)

        r0_q = 0
        for i in range(m):
            ii = i * m + i
            r0_q += 2 * (pp[ii] + pm[ii])

        rd_abs_sum = 0
        for bucket in self.diff_buckets:
            s_val = 0
            for flat_ij in bucket:
                s_val += 2 * (pp[flat_ij] + pm[flat_ij])
            rd_abs_sum += abs(s_val)

        ls_vec = [0] * self.n_atoms
        cur_l = 16 * self.g_lcm
        for j in range(self.n_atoms):
            uj = _as_exact_int(u_grid[j], f"sos.u[{j}]")
            _require(uj >= 0, f"Negative grid coordinate U[{j}]={uj}")
            cur_l += (self.g_lcm // (self.n_atoms - j)) * uj
            ls_vec[j] = cur_l

        ptab = [[self.p_atom_int(deg, ls_vec[j]) for deg in range(9)] for j in range(self.n_atoms)]

        rs_abs_sum = 0
        q_to_f = self.q_to_f << (2 * q_shift)
        for s_idx in range(self.n_sum):
            alpha8 = self.idx8[s_idx]
            fval = self.multinom8[s_idx]
            for j in range(self.n_atoms):
                fval *= ptab[j][alpha8[j]]
            psum = 0
            for ii in self.sum_diag[s_idx]:
                psum += 2 * (pp[ii] - pm[ii])
            for flat_ij in self.sum_up[s_idx]:
                psum += 4 * (pp[flat_ij] - pm[flat_ij])
            rs_abs_sum += abs(fval + q_to_f * psum)

        ex_u = q_to_f * (r0_q + 2 * rd_abs_sum) + rs_abs_sum
        sum_u = sum(u_grid)
        ehi = pow_hi30(32 * self.n_atoms + 2 * sum_u)
        ub9 = ceil_div(1_000_000_000 * ehi * ex_u, FP30 * self.fden)
        return min(ub9, 2_000_000_000)


def decode_sos_record_entry(
    m: int,
    rec: Sequence[Any],
) -> tuple[tuple[int, ...], int, int, Sequence[int], int]:
    """Decode either `[u, rp, rm, qf_list]` or hex-packed `[u, rp, rm, q_shift, hex_q]`."""
    _require(
        isinstance(rec, (list, tuple)) and len(rec) in (4, 5),
        "Malformed SOS record entry",
    )
    u_raw, rp_raw, rm_raw = rec[0], rec[1], rec[2]
    _require(isinstance(u_raw, (list, tuple)), "SOS u_grid must be a list or tuple")
    u_tup = tuple(_as_exact_int(x, "sos.u") for x in u_raw)
    rp = _as_exact_int(rp_raw, "sos.rp")
    rm = _as_exact_int(rm_raw, "sos.rm")
    _require(rp >= 0 and rm >= 0, f"Negative SOS ranks rp={rp}, rm={rm}")
    qlen = m * (rp + rm)

    if len(rec) == 4:
        qf_raw = rec[3]
        _require(isinstance(qf_raw, (list, tuple)) and len(qf_raw) == qlen, "SOS qf length mismatch")
        qf = [_as_exact_int(x, "sos.qf") for x in qf_raw]
        return u_tup, rp, rm, qf, 0

    q_shift = _as_exact_int(rec[3], "sos.q_shift")
    _require(0 <= q_shift <= 24, f"Invalid SOS q_shift={q_shift}")
    hex_q = rec[4]
    _require(isinstance(hex_q, str), "Hex-packed SOS matrix must be a string")
    try:
        raw_bytes = bytes.fromhex(hex_q)
    except ValueError as exc:
        raise RuntimeError(f"Invalid hex string in SOS record: {exc}") from exc
    if qlen == 0:
        _require(len(raw_bytes) == 0, "Non-empty hex payload for rank-0 SOS record")
        return u_tup, rp, rm, (), q_shift
    if len(raw_bytes) == 2 * qlen:
        qf_unpacked = struct.unpack(f">{qlen}h", raw_bytes)
        return u_tup, rp, rm, qf_unpacked, q_shift
    if len(raw_bytes) == 4 * qlen:
        qf_unpacked = struct.unpack(f">{qlen}i", raw_bytes)
        return u_tup, rp, rm, qf_unpacked, q_shift
    raise RuntimeError(
        f"Hex SOS byte length {len(raw_bytes)} does not match 2*{qlen} (int16) or 4*{qlen} (int32)"
    )


def decode_packed_i16_sos_block(
    m: int,
    block: dict[str, Any],
) -> list[tuple[tuple[int, ...], int, int, Sequence[int], int]]:
    """Decode byte-plane-shuffled zlib-hex int16 SOS records `[u_list, rp, rm, q_shift]`."""
    _require(isinstance(block, dict), "Packed SOS block must be a JSON object")
    headers = block.get("i16_headers")
    zhex = block.get("i16_shuffled_zlib_hex")
    _require(isinstance(headers, list) and isinstance(zhex, str), "Malformed packed SOS block fields")
    parsed_hdrs: list[tuple[tuple[int, ...], int, int, int, int]] = []
    total_i16 = 0
    for hdr in headers:
        _require(isinstance(hdr, (list, tuple)) and len(hdr) == 4, "Malformed packed SOS header")
        u_raw, rp_raw, rm_raw, qs_raw = hdr
        _require(isinstance(u_raw, (list, tuple)), "Packed SOS u_grid must be list or tuple")
        u_tup = tuple(_as_exact_int(x, "sos.u") for x in u_raw)
        rp = _as_exact_int(rp_raw, "sos.rp")
        rm = _as_exact_int(rm_raw, "sos.rm")
        qs = _as_exact_int(qs_raw, "sos.q_shift")
        _require(rp >= 0 and rm >= 0 and 0 <= qs <= 24, "Invalid packed SOS header parameters")
        qlen = m * (rp + rm)
        parsed_hdrs.append((u_tup, rp, rm, qs, qlen))
        total_i16 += qlen

    if total_i16 == 0:
        _require(zhex == "", "Non-empty payload for empty packed SOS block")
        return []
    try:
        comp_bytes = bytes.fromhex(zhex)
        shuf_bytes = zlib.decompress(comp_bytes)
    except (ValueError, zlib.error) as exc:
        raise RuntimeError(f"Failed to decode packed SOS zlib-hex payload: {exc}") from exc

    _require(
        len(shuf_bytes) == 2 * total_i16,
        f"Packed SOS byte count {len(shuf_bytes)} != expected {2 * total_i16}",
    )
    raw = bytearray(2 * total_i16)
    raw[0::2] = shuf_bytes[:total_i16]
    raw[1::2] = shuf_bytes[total_i16:]
    all_vals = struct.unpack(f">{total_i16}h", raw)

    out: list[tuple[tuple[int, ...], int, int, Sequence[int], int]] = []
    pos = 0
    for u_tup, rp, rm, qs, qlen in parsed_hdrs:
        out.append((u_tup, rp, rm, all_vals[pos : pos + qlen], qs))
        pos += qlen
    return out


def load_tree_sos_records(
    base_dir: Path,
    n_atoms: int,
    idx_m: int,
    t_entry: dict[str, Any],
) -> list[tuple[tuple[int, ...], int, int, Sequence[int], int]]:
    """Load SOS records from inline `sos_records`, `sos_packed_block`, and/or `sos_shard_files`."""
    out: list[tuple[tuple[int, ...], int, int, Sequence[int], int]] = []
    for rec in t_entry.get("sos_records", []):
        out.append(decode_sos_record_entry(idx_m, rec))
    if "sos_packed_block" in t_entry:
        out.extend(decode_packed_i16_sos_block(idx_m, t_entry["sos_packed_block"]))
    for shard_rel in t_entry.get("sos_shard_files", []):
        _require(
            isinstance(shard_rel, str) and "/" not in shard_rel and "\\" not in shard_rel,
            f"Invalid SOS shard filename: {shard_rel!r}",
        )
        shard_path = base_dir / shard_rel
        _require(shard_path.is_file(), f"Missing SOS shard file: {shard_path}")
        sdata = json.loads(shard_path.read_text(encoding="utf-8"))
        _require(isinstance(sdata, dict), f"Shard {shard_rel} must be a JSON object")
        _require(
            _as_exact_int(sdata.get("n_atoms"), "shard.n_atoms") == n_atoms,
            f"Shard {shard_rel} n_atoms mismatch",
        )
        for rec in sdata.get("sos_records", []):
            out.append(decode_sos_record_entry(idx_m, rec))
        if "sos_packed_block" in sdata:
            out.extend(decode_packed_i16_sos_block(idx_m, sdata["sos_packed_block"]))
    return out


def t_op_int9(a: int, b: int, c: int) -> int:
    if c <= 0 or abs(a - b) >= c:
        return a if a >= b else b
    return ceil_div(2 * c * (a + b) + c * c + (a - b) * (a - b), 4 * c)


def evaluate_interp_leaf_ub9(
    idx: ExactNIndex,
    b2_tab: VerifiedB2Table,
    box_a: Sequence[int],
    box_w: Sequence[int],
    rho_q: int,
    corner_ub9: dict[tuple[int, ...], int],
) -> int:
    """Compute exact `10^{-9}` upper bound on an `.interp` dyadic box via `T`-elimination."""
    n_atoms = idx.n_atoms
    _require(len(box_a) == n_atoms and len(box_w) == n_atoms, "Box dimension mismatch")

    c9: list[int] = [0] * n_atoms
    cur_l = 16 * idx.g_lcm
    for j in range(n_atoms):
        _require(box_a[j] >= 0 and box_w[j] > 0, f"Invalid box A[{j}]={box_a[j]}, W[{j}]={box_w[j]}")
        cur_l += (idx.g_lcm // (n_atoms - j)) * box_a[j]
        k0 = ((n_atoms - j) * cur_l) // idx.g_lcm
        ub6 = b2_tab.lookup_ub6(k0)
        wj = box_w[j]
        c9[j] = (ub6 * wj * wj * 125 + 4095) // 4096

    num_corners = 1 << n_atoms
    b9: list[int] = [0] * num_corners
    for eps in range(num_corners):
        corner = tuple(box_a[j] + (box_w[j] if ((eps >> j) & 1) else 0) for j in range(n_atoms))
        val = corner_ub9.get(corner)
        _require(val is not None, f"Missing certified upper bound at corner {corner}")
        b9[eps] = val  # type: ignore[assignment]

    p_id = list(range(n_atoms))
    p_asc = sorted(p_id, key=lambda j: c9[j])
    p_desc = sorted(p_id, key=lambda j: c9[j], reverse=True)

    t0_128 = 16 * n_atoms + sum(box_a)
    if rho_q >= 0:
        r_term9 = ceil_div(rho_q * (448 - t0_128) * 1_000_000_000, 8_388_608)
    else:
        r_term9 = ceil_div(rho_q * (1024 - n_atoms * t0_128) * 1_000_000_000, 8_388_608 * n_atoms)

    best_leaf_ub9 = 10**15
    for perm in (p_id, p_asc, p_desc):
        cur = [0] * num_corners
        for mask in range(num_corners):
            eps = 0
            dot128 = 0
            for ip in range(n_atoms):
                if (mask >> ip) & 1:
                    j = perm[ip]
                    eps |= 1 << j
                    dot128 += box_w[j]
            shift = floor_div(rho_q * dot128 * 1_000_000_000, 8_388_608)
            cur[mask] = b9[eps] - shift
        for ip in range(n_atoms):
            c_val = c9[perm[ip]]
            half = num_corners >> (ip + 1)
            cur = [t_op_int9(cur[2 * i], cur[2 * i + 1], c_val) for i in range(half)]
        cand = r_term9 + cur[0]
        if cand < best_leaf_ub9:
            best_leaf_ub9 = cand

    return best_leaf_ub9


def verify_complete_tree(
    n_atoms: int,
    nodes: Sequence[tuple[int, int, int, int, int]],
    sos_records: Sequence[tuple[tuple[int, ...], int, int, Sequence[int]]],
    b2_tab: VerifiedB2Table,
    tab1d: Verified1DTable,
    target_ub_nano: int = TARGET_UB_NANO,
) -> dict[str, int]:
    """Verify full root-to-leaf partition coverage, SOS witnesses, and `< target_ub_nano`."""
    _require(3 <= n_atoms <= 7, f"Expected 3 <= N <= 7, got {n_atoms}")
    n_nodes = len(nodes)
    _require(n_nodes > 0, f"Empty subdivision tree for N={n_atoms}")

    side128 = 448 - 16 * n_atoms
    visited = [False] * n_nodes
    req_corners: set[tuple[int, ...]] = set()
    stack: list[tuple[int, list[int], list[int]]] = [(0, [0] * n_atoms, [side128] * n_atoms)]
    n_split = 0
    n_empty = 0
    n_tail = 0
    n_interp = 0

    while stack:
        nid, box_a, box_w = stack.pop()
        _require(0 <= nid < n_nodes, f"Out-of-range tree node {nid} at N={n_atoms}")
        _require(not visited[nid], f"Cycle or shared DAG node {nid} at N={n_atoms}")
        visited[nid] = True
        tp, js, left, right, _rho_q = nodes[nid]
        if tp == 0:
            n_split += 1
            _require(
                0 <= js < n_atoms and box_w[js] % 2 == 0 and box_w[js] > 0,
                f"Invalid split coordinate js={js} width={box_w[js] if 0 <= js < n_atoms else -1}",
            )
            hw = box_w[js] // 2
            wl = list(box_w)
            wl[js] = hw
            ar = list(box_a)
            ar[js] += hw
            stack.append((left, box_a, wl))
            stack.append((right, ar, wl))
        elif tp == 1:
            n_empty += 1
        elif tp == 2:
            n_tail += 1
        elif tp == 3:
            n_interp += 1
            for eps in range(1 << n_atoms):
                req_corners.add(
                    tuple(box_a[j] + (box_w[j] if ((eps >> j) & 1) else 0) for j in range(n_atoms))
                )
        else:
            raise RuntimeError(f"Unknown node type {tp} at nid={nid}")

    _require(all(visited), f"Unreachable orphan node(s) in N={n_atoms} tree")

    idx = ExactNIndex(n_atoms)
    cert_ub9: dict[tuple[int, ...], int] = {}
    verified_sos = 0
    for rec in sos_records:
        if len(rec) == 4:
            u_tup, rp, rm, qf = rec  # type: ignore[misc]
            q_shift = 0
        elif len(rec) == 5:
            u_tup, rp, rm, qf, q_shift = rec  # type: ignore[misc]
        else:
            raise RuntimeError("Malformed SOS record tuple in verify_complete_tree")
        if u_tup not in req_corners:
            continue
        ub9 = idx.verify_sos_record(u_tup, rp, rm, qf, q_shift=q_shift)
        prev = cert_ub9.get(u_tup)
        if prev is None or ub9 < prev:
            cert_ub9[u_tup] = ub9
        verified_sos += 1

    scalar_only = 0
    for u_tup in req_corners:
        t128 = 16 * n_atoms + sum(u_tup)
        sc9 = tab1d.exact_1d_ub_nano(t128)
        prev = cert_ub9.get(u_tup)
        if prev is None:
            cert_ub9[u_tup] = sc9
            scalar_only += 1
        elif sc9 < prev:
            cert_ub9[u_tup] = sc9

    worst_ub9 = 0
    stack.append((0, [0] * n_atoms, [side128] * n_atoms))
    while stack:
        nid, box_a, box_w = stack.pop()
        tp, js, left, right, rho_q = nodes[nid]
        t0_128 = 16 * n_atoms + sum(box_a)
        sum_w = sum(box_w)
        if tp == 0:
            hw = box_w[js] // 2
            wl = list(box_w)
            wl[js] = hw
            ar = list(box_a)
            ar[js] += hw
            stack.append((left, box_a, wl))
            stack.append((right, ar, wl))
        elif tp == 1:
            _require(
                n_atoms * (t0_128 + sum_w) < 1024,
                f"Empty leaf check failed at N={n_atoms}, nid={nid}",
            )
        elif tp == 2:
            _require(t0_128 >= 448, f"Tail leaf check failed at N={n_atoms}, nid={nid}")
        elif tp == 3:
            leaf_ub9 = evaluate_interp_leaf_ub9(idx, b2_tab, box_a, box_w, rho_q, cert_ub9)
            _require(
                leaf_ub9 < target_ub_nano,
                f"Leaf bound {leaf_ub9} >= {target_ub_nano} at N={n_atoms}, nid={nid}",
            )
            if leaf_ub9 > worst_ub9:
                worst_ub9 = leaf_ub9

    return {
        "n_atoms": n_atoms,
        "nodes": n_nodes,
        "splits": n_split,
        "empty": n_empty,
        "tail": n_tail,
        "interp": n_interp,
        "req_vertices": len(req_corners),
        "sos_verified": verified_sos,
        "scalar_only": scalar_only,
        "max_ub9": worst_ub9,
    }


def verify_leaf_spot_witness(
    witness: dict[str, Any],
    b2_tab: VerifiedB2Table,
    tab1d: Verified1DTable,
    target_ub_nano: int = TARGET_UB_NANO,
) -> int:
    """Verify a self-contained `.interp` leaf box witness (`2^N` corners + `T`-elimination)."""
    n_atoms = _as_exact_int(witness["n_atoms"], "leaf.n_atoms")
    box_a = [_as_exact_int(x, "leaf.box_a") for x in witness["box_a"]]
    box_w = [_as_exact_int(x, "leaf.box_w") for x in witness["box_w"]]
    rho_q = _as_exact_int(witness["rho_q"], "leaf.rho_q")
    expected_max_ub9 = _as_exact_int(witness["expected_ub9"], "leaf.expected_ub9")

    idx = ExactNIndex(n_atoms)
    corner_ub9: dict[tuple[int, ...], int] = {}
    for rec in witness["sos_corners"]:
        u_tup, rp, rm, qf, q_shift = decode_sos_record_entry(idx.m, rec)
        ub9 = idx.verify_sos_record(u_tup, rp, rm, qf, q_shift=q_shift)
        prev = corner_ub9.get(u_tup)
        if prev is None or ub9 < prev:
            corner_ub9[u_tup] = ub9

    for eps in range(1 << n_atoms):
        u_tup = tuple(box_a[j] + (box_w[j] if ((eps >> j) & 1) else 0) for j in range(n_atoms))
        t128 = 16 * n_atoms + sum(u_tup)
        sc9 = tab1d.exact_1d_ub_nano(t128)
        prev = corner_ub9.get(u_tup)
        if prev is None or sc9 < prev:
            corner_ub9[u_tup] = sc9

    leaf_ub9 = evaluate_interp_leaf_ub9(idx, b2_tab, box_a, box_w, rho_q, corner_ub9)
    _require(
        leaf_ub9 <= expected_max_ub9 and leaf_ub9 < target_ub_nano,
        f"Spot-check leaf N={n_atoms} gave ub9={leaf_ub9} (expected <= {expected_max_ub9} < {target_ub_nano})",
    )
    return leaf_ub9


def verify_json_bundle(
    bundle_path: Path,
    *,
    required_full_trees: Sequence[int] = REQUIRED_FULL_TREES,
    target_ub_nano: int = TARGET_UB_NANO,
    quiet: bool = False,
) -> dict[str, Any]:
    """Verify the plain-text JSON certificate bundle from end to end in exact integer arithmetic."""
    t0 = time.monotonic()
    verify_elementary_exp_constants(target_ub_nano)

    _require(bundle_path.is_file(), f"Certificate JSON file not found: {bundle_path}")
    data = json.loads(bundle_path.read_text(encoding="utf-8"))
    _require(isinstance(data, dict), "Top-level JSON certificate must be an object")

    b2_sec = data["b2_table"]
    b2_tab = VerifiedB2Table()
    b2_tab.verify_cells(b2_sec["tail_ub6"], b2_sec["cells"])

    t1d_sec = data["one_dim_table"]
    tab1d = Verified1DTable()
    tab1d.verify_tail_cells(
        t1d_sec["tail_k"],
        t1d_sec["tail_ub_nano"],
        t1d_sec["tail_cells"],
    )
    tab1d.verify_point_certs(t1d_sec["point_certs"])

    _require(
        not data.get("near_extremal_leaves"),
        "Partial single-leaf claims are disallowed in certificate bundle; require full root-box trees",
    )

    tree_summaries: list[dict[str, int]] = []
    for t_entry in data.get("full_trees", []):
        n_atoms = _as_exact_int(t_entry["n_atoms"], "tree.n_atoms")
        idx_m = math.comb(n_atoms + 3, 4)
        nodes: list[tuple[int, int, int, int, int]] = []
        for r in t_entry["nodes"]:
            _require(isinstance(r, (list, tuple)) and len(r) == 5, "Malformed tree node tuple")
            nodes.append(
                (
                    _as_exact_int(r[0], "node.tp"),
                    _as_exact_int(r[1], "node.js"),
                    _as_exact_int(r[2], "node.left"),
                    _as_exact_int(r[3], "node.right"),
                    _as_exact_int(r[4], "node.rho_q"),
                )
            )
        sos_recs = load_tree_sos_records(bundle_path.parent, n_atoms, idx_m, t_entry)
        summary = verify_complete_tree(n_atoms, nodes, sos_recs, b2_tab, tab1d, target_ub_nano)
        tree_summaries.append(summary)

    expected_ns = [_as_exact_int(n, "required_n") for n in required_full_trees]
    actual_ns = [s["n_atoms"] for s in tree_summaries]
    _require(
        actual_ns == expected_ns,
        f"Expected complete root-box trees for N={expected_ns}, got N={actual_ns}",
    )

    elapsed = time.monotonic() - t0
    if not quiet:
        print(
            f"[PASS EXP] Verified ELO_BASE/EHI_BASE exp(-1/256) bounds and "
            f"{target_ub_nano}/10^9 < 2/e in pure integer arithmetic."
        )
        print(
            f"[PASS B2] Verified all {len(b2_sec['cells'])} rank-3 B2 cells [16/128, 4] + tail x >= 4."
        )
        print(
            f"[PASS 1D] Verified {len(t1d_sec['tail_cells'])} rank-1 tail cells [7/2, 113/16), "
            f"endpoint B0(113/16), and {len(t1d_sec['point_certs'])} dyadic point certs."
        )
        for s in tree_summaries:
            print(
                f"[PASS TREE N={s['n_atoms']}] nodes={s['nodes']} (interp={s['interp']}) "
                f"vertices={s['req_vertices']} (sos={s['sos_verified']}, 1d={s['scalar_only']}) "
                f"max_ub9={s['max_ub9']} < {target_ub_nano}"
            )
        print(f"All exact-integer Krzyz eighth-coefficient checks passed in {elapsed:.2f}s.")

    return {
        "b2_cells": len(b2_sec["cells"]),
        "tail_1d_cells": len(t1d_sec["tail_cells"]),
        "point_1d_certs": len(t1d_sec["point_certs"]),
        "full_trees": tree_summaries,
    }


def _parse_dyadic128_from_ieee_double(val: float) -> int:
    num, den = val.as_integer_ratio()
    _require(128 % den == 0, f"Non-dyadic vertex coordinate {val} (ratio {num}/{den})")
    return num * (128 // den)


def _load_flat_b2(path: Path) -> tuple[int, list[list[Any]]]:
    toks = [int(t) for t in path.read_text(encoding="utf-8").split()]
    n_cells, tail_ub6 = toks[0], toks[1]
    pos = 2
    cells: list[list[Any]] = []
    for _ in range(n_cells):
        ka, kb, r1, r2, ub6 = toks[pos : pos + 5]
        pos += 5
        flat_l = toks[pos : pos + 27]
        pos += 27
        flat_m = toks[pos : pos + 27]
        pos += 27
        cells.append([ka, kb, r1, r2, ub6, flat_l, flat_m])
    return tail_ub6, cells


def _load_flat_1d_tail(path: Path) -> tuple[int, int, list[list[Any]]]:
    toks = [int(t) for t in path.read_text(encoding="utf-8").split()]
    n_cells, tail_k, tail_ub = toks[0], toks[1], toks[2]
    pos = 3
    cells: list[list[Any]] = []
    for _ in range(n_cells):
        ka, kb, r1, r2, ub_nano = toks[pos : pos + 5]
        pos += 5
        vec_l = toks[pos : pos + 9]
        pos += 9
        vec_m = toks[pos : pos + 9]
        pos += 9
        cells.append([ka, kb, r1, r2, ub_nano, vec_l, vec_m])
    return tail_k, tail_ub, cells


def _load_flat_1d_pts(path: Path) -> list[list[Any]]:
    toks = [int(t) for t in path.read_text(encoding="utf-8").split()]
    n_pts = toks[0]
    pos = 1
    pts: list[list[Any]] = []
    for _ in range(n_pts):
        t128, r1, ub_nano = toks[pos : pos + 3]
        pos += 3
        vec_l = toks[pos : pos + 9]
        pos += 9
        vec_m = toks[pos : pos + 9]
        pos += 9
        pts.append([t128, r1, ub_nano, vec_l, vec_m])
    return pts


def verify_raw_archive_dir(
    archive_dir: Path,
    n_min: int,
    n_max: int,
    *,
    target_ub_nano: int = TARGET_UB_NANO,
) -> list[dict[str, int]]:
    """Replay complete `tree_N*.txt` + `sos_N*.bin` archives in pure integer arithmetic."""
    verify_elementary_exp_constants(target_ub_nano)

    tail_ub6, b2_cells = _load_flat_b2(archive_dir / "exact_b2_r3_flat.txt")
    b2_tab = VerifiedB2Table()
    b2_tab.verify_cells(tail_ub6, b2_cells)

    tail_k, tail_ub, c1d = _load_flat_1d_tail(archive_dir / "exact_1d_tail_flat.txt")
    pts1d = _load_flat_1d_pts(archive_dir / "exact_1d_pts_flat.txt")
    tab1d = Verified1DTable()
    tab1d.verify_tail_cells(tail_k, tail_ub, c1d)
    tab1d.verify_point_certs(pts1d)

    summaries: list[dict[str, int]] = []
    for n_atoms in range(n_min, n_max + 1):
        tree_lines = (archive_dir / f"tree_N{n_atoms}.txt").read_text(encoding="utf-8").splitlines()
        hdr = tree_lines[0].split()
        _require(int(hdr[0]) == n_atoms, f"Tree header N mismatch for N={n_atoms}")
        n_nodes = int(hdr[1])
        nodes: list[tuple[int, int, int, int, int]] = []
        for idx_line in range(n_nodes):
            parts = tree_lines[1 + idx_line].split()
            _require(int(parts[0]) == idx_line, "Tree node index mismatch")
            rho_q = int((Decimal(parts[5]) * Decimal(65536)).to_integral_value())
            nodes.append((int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4]), rho_q))

        # Collect required corners before scanning binary SOS archive
        side128 = 448 - 16 * n_atoms
        req: set[tuple[int, ...]] = set()
        st = [(0, [0] * n_atoms, [side128] * n_atoms)]
        while st:
            nid, box_a, box_w = st.pop()
            tp, js, left, right, _rq = nodes[nid]
            if tp == 0:
                hw = box_w[js] // 2
                wl = list(box_w)
                wl[js] = hw
                ar = list(box_a)
                ar[js] += hw
                st.append((left, box_a, wl))
                st.append((right, ar, wl))
            elif tp == 3:
                for eps in range(1 << n_atoms):
                    req.add(
                        tuple(
                            box_a[j] + (box_w[j] if ((eps >> j) & 1) else 0)
                            for j in range(n_atoms)
                        )
                    )

        idx = ExactNIndex(n_atoms)
        sos_records: list[tuple[tuple[int, ...], int, int, Sequence[int]]] = []
        with (archive_dir / f"sos_N{n_atoms}.bin").open("rb") as sf:
            nh, mh, _ch = struct.unpack("<iii", sf.read(12))
            _require(nh == n_atoms and mh == idx.m, f"SOS header mismatch for N={n_atoms}")
            rec_hdr_len = 8 * n_atoms + 16
            while True:
                buf = sf.read(rec_hdr_len)
                if len(buf) < rec_hdr_len:
                    break
                uv = struct.unpack(f"<{n_atoms}d", buf[: 8 * n_atoms])
                rp, rm, _ub_f = struct.unpack("<iid", buf[8 * n_atoms :])
                u_tup = tuple(_parse_dyadic128_from_ieee_double(v) for v in uv)
                qlen = idx.m * (rp + rm)
                if u_tup in req:
                    qbytes = sf.read(4 * qlen)
                    _require(len(qbytes) == 4 * qlen, f"Truncated SOS record at N={n_atoms}")
                    qf = struct.unpack(f"<{qlen}i", qbytes)
                    sos_records.append((u_tup, rp, rm, qf))
                else:
                    sf.seek(4 * qlen, 1)

        summary = verify_complete_tree(n_atoms, nodes, sos_records, b2_tab, tab1d, target_ub_nano)
        print(
            f"[PASS FULL N={n_atoms}] nodes={summary['nodes']} (interp={summary['interp']}) "
            f"vertices={summary['req_vertices']} (sos={summary['sos_verified']}, "
            f"1d={summary['scalar_only']}) max_ub9={summary['max_ub9']}"
        )
        summaries.append(summary)
    return summaries


def build_arg_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Exact-integer certificate verifier for Krzyz's eighth Taylor coefficient."
    )
    parser.add_argument(
        "--bundle",
        type=Path,
        default=Path(__file__).resolve().with_name(DEFAULT_JSON_NAME),
        help="Path to plain-text JSON certificate bundle (default: krzyz-eighth-certificates.json).",
    )
    parser.add_argument(
        "--full-dir",
        type=Path,
        default=None,
        help="Optional directory containing complete tree_N*.txt and sos_N*.bin archives.",
    )
    parser.add_argument("--n-min", type=int, default=3, help="Minimum N in --full-dir mode.")
    parser.add_argument("--n-max", type=int, default=7, help="Maximum N in --full-dir mode.")
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = build_arg_parser().parse_args(argv)
    if args.full_dir is not None:
        verify_raw_archive_dir(args.full_dir, args.n_min, args.n_max)
    else:
        verify_json_bundle(args.bundle)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
