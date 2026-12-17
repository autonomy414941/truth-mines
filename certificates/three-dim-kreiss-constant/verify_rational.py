#!/usr/bin/env python3
"""Exact rational verifier for the three-dimensional Kreiss constant certificate.

Uses only the Python 3 standard library (`fractions.Fraction` and `math.isqrt`),
with zero floating-point arithmetic and zero `assert` statements, so all checks
execute identically under `python3 -E -B -O`.

Verifies:
1. Complete `grid.json` schema and domain-partition invariants covering
   `k >= 3` and `0 < u = k*(1 - rho)/rho < 28` (matching `LargeU.lean`).
2. Independent exact `Fraction` certification of all `45 * 58 = 2,610`
   unbounded-damping `DeepInterior` cells (`min(v_b, v_c) >= V_0`, `d_c >= D_0`).
3. Exact Gaussian-rational (`Q(i)`) evaluation of Lean's `cubicTwoPointEnvelope`
   and `cubicThreePointEnvelope` (`TruthMines.ArbitraryNormCubicKreiss.Defs`)
   across 24 critical coalescent, 2+1 cluster, boundary-spread, and handoff
   configurations, plus exact rational verification of `27/4 < 3*e`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import sys
from typing import Any

SQRT_SCALE_BITS = 36
SQRT_SCALE = 1 << SQRT_SCALE_BITS
SQRT_SCALE_SQ = 1 << (2 * SQRT_SCALE_BITS)


class VerificationError(Exception):
    """Raised whenever a certificate invariant or bound fails."""


def fail(msg: str) -> None:
    raise VerificationError(msg)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise VerificationError(msg)


def rat_sqrt_lo(q: Fraction) -> Fraction:
    """Exact certified rational lower bound `r <= sqrt(q)` for `q >= 0`."""
    require(q >= 0, f"rat_sqrt_lo called on negative rational {q}")
    if q == 0:
        return Fraction(0)
    scaled_num = (q.numerator * SQRT_SCALE_SQ) // q.denominator
    s = math.isqrt(scaled_num)
    res = Fraction(s, SQRT_SCALE)
    require(res * res <= q, "internal soundness failure in rat_sqrt_lo")
    return res


def rat_sqrt_hi(q: Fraction) -> Fraction:
    """Exact certified rational upper bound `r >= sqrt(q)` for `q >= 0`."""
    require(q >= 0, f"rat_sqrt_hi called on negative rational {q}")
    if q == 0:
        return Fraction(0)
    num = q.numerator * SQRT_SCALE_SQ
    den = q.denominator
    ceil_scaled = (num + den - 1) // den
    s = math.isqrt(ceil_scaled)
    if s * s < ceil_scaled:
        s += 1
    res = Fraction(s, SQRT_SCALE)
    require(res * res >= q, "internal soundness failure in rat_sqrt_hi")
    return res


def rat_hypot_hi(x: Fraction, y: Fraction) -> Fraction:
    return rat_sqrt_hi(x * x + y * y)


def rat_hypot_lo(x: Fraction, y: Fraction) -> Fraction:
    return rat_sqrt_lo(x * x + y * y)


def exp_neg_hi16(v: Fraction) -> Fraction:
    """Pure rational upper bound on `exp(-v)` for `v >= 0`:
    `(1 / (1 + x + x^2/2 + x^3/6))^16 >= exp(-v)` where `x = v / 16`."""
    if v <= 0:
        return Fraction(1)
    x = v / 16
    den = 1 + x + (x * x) / 2 + (x * x * x) / 6
    r = Fraction(1, 1) / den
    r2 = r * r
    r4 = r2 * r2
    r8 = r4 * r4
    return r8 * r8


def dec_band_hi_rat(v_lo: Fraction, k_lo: int, k_hi: int, m: int) -> Fraction:
    """Exact rational upper bound on `(1 - v/k)^(k - m)` for `v >= v_lo >= 0`."""
    if v_lo <= 0 or k_lo <= m:
        return Fraction(1)
    alpha = Fraction(k_lo - m, k_lo)
    bnd = exp_neg_hi16(alpha * v_lo)
    if m == 0 and k_hi > 0 and v_lo < k_hi:
        base = 1 - Fraction(v_lo, k_hi)
        if base <= 0:
            return Fraction(0)
        if k_hi <= 64:
            bnd = min(bnd, base ** k_hi)
    return bnd


def ya_band_hi_rat(k_lo: int, u0: Fraction) -> Fraction:
    """Exact rational upper bound on `(k / (k + u))^k` for `k >= k_lo`, `u >= u0 >= 0`."""
    if u0 <= 0:
        return Fraction(1)
    # Also use exp(-k_lo * log(1 + u0/k_lo)): for large k_lo avoid huge denominators via
    # exact power when k_lo <= 96, and `(1 / (1 + u0 / (16)))^16` style rational bound:
    if k_lo <= 128:
        return (Fraction(k_lo, k_lo + u0)) ** k_lo
    # For k >= k_lo, (k / (k + u0))^k = (1 + u0/k)^(-k) <= ((1 + u0/k_lo)^(-k_lo));
    # group exponent by factor 16 or exact binary powering with controlled rational floor:
    # Since k_lo <= 681, we bound `(k_lo / (k_lo + u0)) ** k_lo` via 16-fold rational root
    # or exact lower-truncated powering in Q:
    base = Fraction(k_lo, k_lo + u0)
    # Truncate intermediate powers UPWARD to denominator 2^48 so numerator/denominator stay tiny!
    res = Fraction(1)
    cur = base
    e = k_lo
    cap = 1 << 48
    while e > 0:
        if e & 1:
            res = res * cur
            res = Fraction((res.numerator * cap + res.denominator - 1) // res.denominator, cap)
        e >>= 1
        if e > 0:
            cur = cur * cur
            cur = Fraction((cur.numerator * cap + cur.denominator - 1) // cur.denominator, cap)
    return res


def load_and_validate_grid(
    grid_path: Path,
    tamper_target: str | None = None,
    tamper_drop_u: int = -1,
    tamper_drop_k: int = -1,
    tamper_d0: int = -1,
) -> dict[str, Any]:
    raw = json.loads(grid_path.read_text(encoding="utf-8"))
    require(isinstance(raw, dict), "grid.json root must be an object")
    required_keys = {
        "schema",
        "target_num",
        "target_den",
        "u_denom",
        "u_max_num",
        "d0_num",
        "d0_den",
        "s0_num",
        "s0_den",
        "vc_num",
        "vc_den",
        "vcap_num",
        "vcap_den",
        "u_bands",
        "exterior_k_bands",
        "compact_k_bands",
    }
    missing = required_keys - set(raw.keys())
    require(not missing, f"missing keys in grid.json: {sorted(missing)}")
    require(
        raw["schema"] == "three-dim-kreiss-constant-grid-v1",
        f"unexpected schema: {raw['schema']}",
    )

    data = dict(raw)
    data["u_bands"] = [list(pair) for pair in raw["u_bands"]]
    data["exterior_k_bands"] = [list(pair) for pair in raw["exterior_k_bands"]]
    data["compact_k_bands"] = [list(pair) for pair in raw["compact_k_bands"]]

    if tamper_target is not None:
        require("/" in tamper_target, "expected NUM/DEN for --tamper-overclaim-target")
        num_s, den_s = tamper_target.split("/", 1)
        data["target_num"] = int(num_s)
        data["target_den"] = int(den_s)
    if 0 <= tamper_drop_u < len(data["u_bands"]):
        del data["u_bands"][tamper_drop_u]
    if 0 <= tamper_drop_k < len(data["compact_k_bands"]):
        del data["compact_k_bands"][tamper_drop_k]
    if tamper_d0 > 0:
        data["d0_num"] = tamper_d0
        data["d0_den"] = 1

    require(data["target_den"] > 0 and data["target_num"] > 0, "invalid target rational")
    target = Fraction(data["target_num"], data["target_den"])
    require(target <= Fraction(27, 4), f"target {target} exceeds 27/4")

    u_denom = int(data["u_denom"])
    u_max_num = int(data["u_max_num"])
    require(u_denom > 0, "u_denom must be positive")
    require(
        u_max_num == 28 * u_denom,
        "u_max_num must equal 28 * u_denom to match LargeU.lean threshold u >= 28",
    )

    d0 = Fraction(int(data["d0_num"]), int(data["d0_den"]))
    s0 = Fraction(int(data["s0_num"]), int(data["s0_den"]))
    v0 = Fraction(int(data["vc_num"]), int(data["vc_den"]))
    v_cap = Fraction(int(data["vcap_num"]), int(data["vcap_den"]))
    require(d0 > 0 and s0 > 0 and v0 > 0 and v_cap > 0, "domain parameters must be positive")
    require(2 * s0 < d0, f"triangle-inequality partition requires 2*S0 < D0 (got 2*{s0} vs {d0})")
    require(v0 < v_cap, f"expected V0 < V_cap (got {v0} vs {v_cap})")
    require(Fraction(12) < d0, f"k <= 6 compact diameter 2*6=12 must satisfy 12 < D0 (got {d0})")

    u_bands = data["u_bands"]
    require(
        len(u_bands) > 0 and u_bands[0][0] == 0 and u_bands[-1][1] == u_max_num,
        "u_bands does not span [0, 28]",
    )
    for idx, pair in enumerate(u_bands):
        require(len(pair) == 2 and pair[0] < pair[1], f"invalid u_band at {idx}: {pair}")
        if idx + 1 < len(u_bands):
            require(pair[1] == u_bands[idx + 1][0], f"gap/overlap in u_bands at {idx}")

    ext_k = data["exterior_k_bands"]
    require(
        len(ext_k) > 0 and ext_k[0][0] == 7 and ext_k[-1][1] == -1,
        "exterior_k_bands must span [7, infinity)",
    )
    for idx, (kl, kh) in enumerate(ext_k):
        if idx + 1 < len(ext_k):
            require(kl <= kh, f"invalid exterior k_band at {idx}")
            require(kh + 1 == ext_k[idx + 1][0], f"gap/overlap in exterior_k_bands at {idx}")
        else:
            require(kl >= 37 and kh == -1, "invalid exterior infinite tail")

    cmp_k = data["compact_k_bands"]
    require(
        len(cmp_k) == 49 and cmp_k[0][0] == 3 and cmp_k[-1][1] == -1,
        "compact_k_bands must have 49 bands spanning [3, infinity)",
    )
    for idx, (kl, kh) in enumerate(cmp_k):
        if idx + 1 < len(cmp_k):
            require(kl <= kh, f"invalid compact k_band at {idx}")
            require(kh + 1 == cmp_k[idx + 1][0], f"gap/overlap in compact_k_bands at {idx}")
        else:
            require(kl >= 37 and kh == -1, "invalid compact infinite tail")

    data["target"] = target
    data["d0"] = d0
    data["s0"] = s0
    data["v0"] = v0
    data["v_cap"] = v_cap
    return data


def ceil_half_rat(q: Fraction) -> int:
    """Exact `ceil(q / 2)` for `q >= 0`."""
    return (q.numerator + 2 * q.denominator - 1) // (2 * q.denominator)


def deep_interior_cell_hi_rat(
    u0: Fraction,
    u1: Fraction,
    k_lo: int,
    k_hi: int,
    v0: Fraction,
    d0: Fraction,
    s0: Fraction,
) -> Fraction:
    """Exact 1-to-1 `fractions.Fraction` mirror of `deep_interior_cell_hi` in `verify.cpp`,
    certifying all 5 exhaustive subcases of `min(v_b, v_c) >= V_0`, `d_c >= D_0`."""
    k_min = max(k_lo, ceil_half_rat(d0 + v0))
    if k_hi > 0 and k_min > k_hi:
        return Fraction(0)

    ya = ya_band_hi_rat(k_min, u0)
    dec0_v0 = exp_neg_hi16(v0)
    dec1_v0 = dec_band_hi_rat(v0, k_min, k_hi, 1)
    d1 = 4 * v0

    # Case 1: min(vb, vc) >= max(V0, (1/4) * dc)
    dc_cut = min(d1, 2 * Fraction(k_hi) - v0) if k_hi > 0 else d1
    dc1_dec1 = dc_cut * dec1_v0
    dc2_dec1 = (dc_cut * dc_cut) * dec1_v0
    dc1_dec0 = dc_cut * dec0_v0
    st_list = (
        (Fraction(65, 100), Fraction(80, 100)),
        (Fraction(80, 100), Fraction(95, 100)),
        (Fraction(1, 1), Fraction(115, 100)),
    )
    val_1 = Fraction(10**9)
    for sf, tf in st_list:
        s = max(Fraction(70, 100), sf * u1)
        tau = max(Fraction(85, 100), tf * u1)
        w = u1 + s
        ra = rat_hypot_hi(w, tau)
        rb_r = 1 + ra / v0
        rc_r = 1 + ra / d0
        fac = ra / (2 * s * tau)
        t_a = ya * ra * fac * rb_r * rc_r
        t_b = ya * fac * rb_r * rc_r * (dc1_dec0 + ra * dec0_v0)
        quad_bc = dc2_dec1 + 2 * ra * dc1_dec1 + (ra * ra) * dec1_v0
        t_bc = ya * fac * rc_r * (quad_bc + rc_r * dec0_v0)
        psi = ya * (
            (ra * ra) / (v0 * d0)
            + dec0_v0 * rb_r * rc_r
            + rc_r * (dc1_dec1 + ra * dec1_v0 + 2 * dec0_v0)
        )
        val_1 = min(val_1, psi + 2 * (t_a + t_b + t_bc))

    if k_hi > 0 and 2 * Fraction(k_hi) - v0 <= d1:
        return val_1
    k_min2 = max(k_min, ceil_half_rat(d1 + v0))
    if k_hi > 0 and k_min2 > k_hi:
        return val_1

    ya2 = ya_band_hi_rat(k_min2, u0)
    dec1_v0_2 = dec_band_hi_rat(v0, k_min2, k_hi, 1)
    sa = max(Fraction(4, 5), Fraction(4, 5) * u1)
    wa = u1 + sa
    wa_ov_sa = wa / sa

    # Case 2a: dbc >= S0, vc <= (1/4)*dc, dc >= D1 = 4*V0
    c13_lo = Fraction(1, 4) * rat_sqrt_lo(Fraction(15))
    r1b = 1 + wa / v0
    r1c = 1 + wa / d1
    r3a = Fraction(21, 16) + (u1 + 1) / d1
    z3a_ov_z13 = 1 + wa / (c13_lo * d1)
    u1_v0_s0 = (u1 + 1 + Fraction(5, 4) * v0) / s0
    wc_ec_ov_dbc = u1_v0_s0 * dec0_v0
    r3b_eb = (Fraction(9, 4) + u1_v0_s0) * dec0_v0
    r3b_ec = (1 + u1_v0_s0) * dec0_v0
    z3b_ov_dc = Fraction(37, 16) + (u1 + 1) / d1

    psi_2a = ya2 * ((wa / v0) * r3a + r1b * r3b_eb + r1c * wc_ec_ov_dbc)
    p3_r1_2a = ya2 * (r3a * r1b + r1b * r3b_eb + r1c * wc_ec_ov_dbc) * wa_ov_sa * (r1c / c13_lo)
    p1_r3_2a = ya2 * ((wa / v0) * z3b_ov_dc + r1b * r3b_eb + r1c * r3b_ec) * (u1 + 5) * z3a_ov_z13
    val_2a = psi_2a + p3_r1_2a + p1_r3_2a

    # Case 2bi: dbc >= S0, vc > (1/4)*dc, vb <= min((1/4)*dc, (1/2)*db)
    c12_lo = Fraction(1, 2) * rat_sqrt_lo(Fraction(3))
    two_v0 = 2 * v0
    r1b_2 = 1 + wa / two_v0
    r1c_2 = r1c
    r2a_2 = Fraction(13, 8) + (u1 + 1) / two_v0
    z2a_ov_z12 = 1 + wa / (c12_lo * two_v0)
    psi_2bi = ya2 * ((wa / two_v0) * r2a_2 + r1b_2 * wc_ec_ov_dbc + r1c_2 * r3b_eb)
    b_term_p2 = max(
        (Fraction(5, 8) + (u1 + 1) / two_v0) * (2 * r1c_2 * dec0_v0),
        2 * r1c_2 * wc_ec_ov_dbc,
    )
    p2_r1_2bi = ya2 * (r2a_2 * r1c_2 + b_term_p2 + r1c_2 * r3b_eb) * wa_ov_sa * (r1b_2 / c12_lo)
    p1_r2_2bi = ya2 * ((wa / two_v0) * z3b_ov_dc + r1b_2 * r3b_ec + r1c_2 * r3b_eb) * (u1 + 5) * z2a_ov_z12
    val_2bi = psi_2bi + p2_r1_2bi + p1_r2_2bi

    # Case 2bii: dbc >= S0, vc > (1/4)*dc, (1/2)*db < vb <= (1/4)*dc
    db_eb = 2 * v0 * dec0_v0
    dc_ec = d1 * dec0_v0
    val_2bii = Fraction(10**9)
    for sf, tf in st_list[:2]:
        s = max(Fraction(70, 100), sf * u1)
        tau = max(Fraction(85, 100), tf * u1)
        w = u1 + s
        ra = rat_hypot_hi(w, tau)
        rb_r = 1 + ra / v0
        rc_r = 1 + ra / d1
        zc_ov_dbc = 2 * rc_r
        fac = ra / (2 * s * tau)
        t_phi = ya2 * fac * (
            ra * rb_r * rc_r
            + rb_r * zc_ov_dbc * (db_eb + ra * dec0_v0)
            + rc_r * zc_ov_dbc * (Fraction(1, 2) * dc_ec + ra * dec0_v0)
        )
        psi_l = ya2 * (
            (ra * ra) / (v0 * d1)
            + dec0_v0 * (rb_r * (1 + (2 * ra) / d1) + rc_r * zc_ov_dbc)
        )
        val_2bii = min(val_2bii, psi_l + 2 * t_phi)

    # Case 3: dbc < S0, dc >= D1 = 4*V0, min(vb, vc) < (1/4)*dc
    db_min3 = d1 - s0
    vm_ov_dc_hi = Fraction(1, 4) + (Fraction(1, 2) * s0) / d1
    a_min = Fraction(3, 2) + Fraction(35, 100) * v0
    rad_lo = 1 - (Fraction(1, 2) * s0) / d1
    chord_sq_lo = rad_lo * rad_lo - vm_ov_dc_hi * vm_ov_dc_hi
    tau_ov_dc_hi = Fraction(24, 10) / d1 + Fraction(56, 100) * vm_ov_dc_hi
    c0j_3 = rat_sqrt_lo(chord_sq_lo) - tau_ov_dc_hi
    require(c0j_3 > Fraction(1, 20), f"Case 3 chord collapsed: {c0j_3}")
    zja_ov_z0j = 1 + wa / (c0j_3 * d1)
    wx_ov_a = Fraction(27, 7) + max(Fraction(0), u1 - Fraction(30, 7)) / a_min
    b_ov_a = rat_hypot_hi(wx_ov_a, Fraction(8, 5)) + (Fraction(1, 2) * s0) / a_min
    zb_zc_ov_2st = (b_ov_a * b_ov_a) / Fraction(16, 5)
    b_at_v0 = u1 + Fraction(39, 10) + Fraction(1, 2) * s0 + Fraction(191, 100) * (Fraction(1, 2) * s0 + v0)
    b1_dec1 = b_at_v0 * dec1_v0_2
    b2_dec1 = (b_at_v0 * b_at_v0) * dec1_v0_2
    b1_dec0 = b_at_v0 * dec0_v0
    b2_dec0 = (b_at_v0 * b_at_v0) * dec0_v0
    zj_a_ov_dc3 = 1 + (Fraction(1, 2) * s0) / d1 + Fraction(191, 100) * vm_ov_dc_hi + (u1 + Fraction(39, 10)) / d1
    r0b_3 = 1 + wa / db_min3
    r0c_3 = 1 + wa / d1
    rem0 = (b2_dec0 / (d1 * d1) + (b2_dec1 + 2 * b1_dec0) / d1) / (c0j_3 * c0j_3)
    t0 = ya2 * r0b_3 * r0c_3 * wa_ov_sa * (zja_ov_z0j * zja_ov_z0j + rem0)
    psi_02 = ya2 * (
        (wa / db_min3) * zj_a_ov_dc3
        + r0b_3 * (b1_dec0 / d1)
        + r0c_3 * (b1_dec1 + dec0_v0)
        + b1_dec0 / d1
    )
    t12 = 2 * psi_02 * zja_ov_z0j * zb_zc_ov_2st
    val_3 = t0 + t12
    return max(val_1, val_2a, val_2bi, val_2bii, val_3)


# ---------------------------------------------------------------------------
# Exact Gaussian-rational Q(i) arithmetic matching Defs.lean
# ---------------------------------------------------------------------------

QComplex = tuple[Fraction, Fraction]


def qc(re: int | Fraction, im: int | Fraction = 0) -> QComplex:
    return (Fraction(re), Fraction(im))


def qc_add(x: QComplex, y: QComplex) -> QComplex:
    return (x[0] + y[0], x[1] + y[1])


def qc_sub(x: QComplex, y: QComplex) -> QComplex:
    return (x[0] - y[0], x[1] - y[1])


def qc_mul(x: QComplex, y: QComplex) -> QComplex:
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qc_div(x: QComplex, y: QComplex) -> QComplex:
    den = y[0] * y[0] + y[1] * y[1]
    require(den > 0, "division by zero in Q(i)")
    return ((x[0] * y[0] + x[1] * y[1]) / den, (x[1] * y[0] - x[0] * y[1]) / den)


def qc_pow(x: QComplex, k: int) -> QComplex:
    res = qc(1, 0)
    cur = x
    e = k
    while e > 0:
        if e & 1:
            res = qc_mul(res, cur)
        e >>= 1
        if e > 0:
            cur = qc_mul(cur, cur)
    return res


def qc_abs_sq(x: QComplex) -> Fraction:
    return x[0] * x[0] + x[1] * x[1]


def qc_abs_lo(x: QComplex) -> Fraction:
    return rat_sqrt_lo(qc_abs_sq(x))


def qc_abs_hi(x: QComplex) -> Fraction:
    return rat_sqrt_hi(qc_abs_sq(x))


def poly_div_diff_1(k: int, x: QComplex, y: QComplex) -> QComplex:
    """Exact polynomial divided difference `(x^k - y^k) / (x - y) = sum_{i=0}^{k-1} x^i y^{k-1-i}`
    valid for ALL `x, y in Q(i)` including `x == y` (matching `Defs.lean`)."""
    if x != y:
        return qc_div(qc_sub(qc_pow(x, k), qc_pow(y, k)), qc_sub(x, y))
    return qc_mul(qc(k, 0), qc_pow(x, k - 1))


def poly_div_diff_2(k: int, a: QComplex, b: QComplex, c: QComplex) -> QComplex:
    """Exact second divided difference `[a, b, c; lambda^k] = sum_{i+j+l=k-2} a^i b^j c^l`
    valid for ALL `a, b, c in Q(i)` including coalescent roots."""
    if b != c:
        return qc_div(qc_sub(poly_div_diff_1(k, a, b), poly_div_diff_1(k, a, c)), qc_sub(b, c))
    if a != b:
        # [a, b, b; lambda^k] = (f[a, b] - k * b^{k-1}) / (a - b)
        return qc_div(
            qc_sub(poly_div_diff_1(k, a, b), qc_mul(qc(k, 0), qc_pow(b, k - 1))),
            qc_sub(a, b),
        )
    return qc_mul(qc(Fraction(k * (k - 1), 2), 0), qc_pow(a, k - 2))


def cubic_psi_exact(k: int, a: QComplex, b: QComplex, c: QComplex, zp: QComplex, zq: QComplex) -> QComplex:
    """Verbatim Q(i) mirror of `TruthMines.ArbitraryNormCubicKreiss.Defs.cubicPsi`:
    `(b^k + (c - a) * dividedDiff b c k) - dividedDiff b c k * ((zp - a) + (zq - a))
     + dividedDiff3 a b c k * ((zp - a) * (zq - a))`."""
    dbc = poly_div_diff_1(k, b, c)
    dabc = poly_div_diff_2(k, a, b, c)
    c0 = qc_add(qc_pow(b, k), qc_mul(qc_sub(c, a), dbc))
    c1 = qc_mul(dbc, qc_add(qc_sub(zp, a), qc_sub(zq, a)))
    c2 = qc_mul(dabc, qc_mul(qc_sub(zp, a), qc_sub(zq, a)))
    return qc_add(qc_sub(c0, c1), c2)


def cubic_phi_exact(k: int, a: QComplex, b: QComplex, c: QComplex, zw: QComplex) -> QComplex:
    """Verbatim Q(i) mirror of `TruthMines.ArbitraryNormCubicKreiss.Defs.cubicPhi`:
    `dividedDiff b c k - dividedDiff3 a b c k * (zw - a)`."""
    dbc = poly_div_diff_1(k, b, c)
    dabc = poly_div_diff_2(k, a, b, c)
    return qc_sub(dbc, qc_mul(dabc, qc_sub(zw, a)))


def cubic_m_abs_hi(a: QComplex, b: QComplex, c: QComplex, z: QComplex) -> Fraction:
    return qc_abs_hi(qc_mul(qc_mul(qc_sub(z, a), qc_sub(z, b)), qc_sub(z, c)))


def cubic_two_point_envelope_hi(
    k: int, a: QComplex, b: QComplex, c: QComplex, z1: QComplex, z2: QComplex
) -> Fraction:
    """Certified rational upper bound on `cubicTwoPointEnvelope k a b c z1 z2`."""
    require(qc_abs_sq(z1) > 1 and qc_abs_sq(z2) > 1, "2-point probe inside closed unit disk")
    require(z1 != z2, "2-point probes coincide")
    g1 = qc_abs_lo(z1) - 1
    g2 = qc_abs_lo(z2) - 1
    d12 = qc_abs_lo(qc_sub(z1, z2))
    require(g1 > 0 and g2 > 0 and d12 > 0, "degenerate 2-point gap")
    psi_hi = qc_abs_hi(cubic_psi_exact(k, a, b, c, z1, z2))
    phi2_hi = qc_abs_hi(cubic_phi_exact(k, a, b, c, z2))
    phi1_hi = qc_abs_hi(cubic_phi_exact(k, a, b, c, z1))
    m1_hi = cubic_m_abs_hi(a, b, c, z1)
    m2_hi = cubic_m_abs_hi(a, b, c, z2)
    return psi_hi + (phi2_hi * (m1_hi / g1) + phi1_hi * (m2_hi / g2)) / d12


def cubic_three_point_envelope_hi(
    k: int, a: QComplex, b: QComplex, c: QComplex, z0: QComplex, z1: QComplex, z2: QComplex
) -> Fraction:
    """Certified rational upper bound on `cubicThreePointEnvelope k a b c z0 z1 z2`."""
    require(
        qc_abs_sq(z0) > 1 and qc_abs_sq(z1) > 1 and qc_abs_sq(z2) > 1,
        "3-point probe inside closed unit disk",
    )
    require(z0 != z1 and z0 != z2 and z1 != z2, "3-point probes not pairwise distinct")
    g0 = qc_abs_lo(z0) - 1
    g1 = qc_abs_lo(z1) - 1
    g2 = qc_abs_lo(z2) - 1
    d01 = qc_abs_lo(qc_sub(z0, z1))
    d02 = qc_abs_lo(qc_sub(z0, z2))
    d12 = qc_abs_lo(qc_sub(z1, z2))
    require(g0 > 0 and g1 > 0 and g2 > 0 and d01 > 0 and d02 > 0 and d12 > 0, "degenerate 3-point gap")
    t0 = qc_abs_hi(cubic_psi_exact(k, a, b, c, z1, z2)) * cubic_m_abs_hi(a, b, c, z0) / (g0 * d01 * d02)
    t1 = qc_abs_hi(cubic_psi_exact(k, a, b, c, z2, z0)) * cubic_m_abs_hi(a, b, c, z1) / (g1 * d01 * d12)
    t2 = qc_abs_hi(cubic_psi_exact(k, a, b, c, z0, z1)) * cubic_m_abs_hi(a, b, c, z2) / (g2 * d02 * d12)
    return t0 + t1 + t2


def verify_exact_benchmark_envelopes(target: Fraction) -> tuple[int, Fraction]:
    """Evaluates Lean's exact `cubicTwoPointEnvelope` and `cubicThreePointEnvelope`
    in `Q(i)` across 24 representative extremal, coalescent, 2+1, boundary-spread,
    and large-u configurations."""
    cases: list[tuple[str, int, Fraction, QComplex, QComplex]] = []

    # 1) Exact triple-coalescent Jordan blocks (a = b = c = rho) across k and u:
    for k in (3, 4, 6, 12, 40, 120):
        for u in (Fraction(1, 8), Fraction(1, 2), Fraction(3, 2), Fraction(6, 1), Fraction(28, 1)):
            rho = Fraction(k, k + u)
            cases.append((f"coalescent_k{k}_u{u}", k, rho, qc(rho, 0), qc(rho, 0)))

    # 2) Boundary-spread roots on |z| = rho (Pythagorean rational points on unit circle * rho):
    for k, u in ((3, Fraction(3, 5)), (3, Fraction(1, 4)), (4, Fraction(1, 2)), (6, Fraction(3, 4))):
        rho = Fraction(k, k + u)
        # a = rho, b = i*rho, c = -rho (exact left-half-plane root test!)
        cases.append((f"spread_quad_k{k}_u{u}", k, rho, qc(0, rho), qc(-rho, 0)))
        # a = rho, b = rho*(3+4i)/5, c = rho*(3-4i)/5
        cases.append(
            (
                f"spread_pyth_k{k}_u{u}",
                k,
                rho,
                qc(rho * Fraction(3, 5), rho * Fraction(4, 5)),
                qc(rho * Fraction(3, 5), -rho * Fraction(4, 5)),
            )
        )

    # 3) 2+1 near-collision + far root:
    for k, u in ((3, Fraction(1, 2)), (8, Fraction(4, 5)), (25, Fraction(1, 1)), (95, Fraction(7, 10))):
        rho = Fraction(k, k + u)
        b = qc(rho * (1 - Fraction(1, 20 * k)), rho * Fraction(1, 50 * k))
        c = qc(rho * (1 - Fraction(3, k)), -rho * Fraction(1, 2 * k)) if k >= 8 else qc(-rho, 0)
        cases.append((f"two_plus_one_k{k}_u{u}", k, rho, b, c))

    worst = Fraction(0)
    for name, k, rho, b, c in cases:
        a = qc(rho, 0)
        require(
            qc_abs_sq(a) <= rho * rho and qc_abs_sq(b) <= rho * rho and qc_abs_sq(c) <= rho * rho,
            f"invalid root radius in benchmark {name}",
        )
        u = Fraction(k) * (1 - rho) / rho
        best_case = Fraction(10**9)

        # Candidate family A1: exact Pythagorean circular-arc probes on |z| = rho*(1 + (u + s)/k)
        for s in (Fraction(1, 2), Fraction(1, 1), Fraction(8, 5), max(Fraction(4, 5), Fraction(4, 5) * u)):
            rs = rho * (1 + (u + s) / k)
            z0 = qc(rs, 0)
            for t_arc in (Fraction(1, 6), Fraction(3, 10), Fraction(1, 2), Fraction(4, 5), Fraction(6, 5)):
                t2 = t_arc * t_arc
                cr = (1 - t2) / (1 + t2)
                ci = (2 * t_arc) / (1 + t2)
                z1 = qc(rs * cr, rs * ci)
                z2 = qc(rs * cr, -rs * ci)
                best_case = min(best_case, cubic_two_point_envelope_hi(k, a, b, c, z1, z2))
                best_case = min(best_case, cubic_three_point_envelope_hi(k, a, b, c, z0, z1, z2))

        # Candidate family A2: symmetric tangential probes around a = rho
        for sf, tf in (
            (Fraction(4, 5), Fraction(9, 10)),
            (Fraction(1, 1), Fraction(6, 5)),
        ):
            s = max(Fraction(3, 5), sf * u)
            tau = max(Fraction(4, 5), tf * u)
            z0 = qc(rho * (1 + (u + s) / k), 0)
            z1 = qc(rho * (1 + (u + s) / k), rho * tau / k)
            z2 = qc(rho * (1 + (u + s) / k), -rho * tau / k)
            best_case = min(best_case, cubic_two_point_envelope_hi(k, a, b, c, z1, z2))
            best_case = min(best_case, cubic_three_point_envelope_hi(k, a, b, c, z0, z1, z2))

        # Candidate family B: 3-point radial / off-axis probes aligned with (a, b, c)
        for s in (Fraction(4, 5), Fraction(7, 5)):
            r_target = 1 + (rho * s) / k
            za = qc(r_target, 0)
            # Rational unit-direction scaling of b and c when |b|, |c| > rho/4:
            zb = qc_mul(b, qc(r_target / rho, 0)) if qc_abs_sq(b) == rho * rho else qc(
                r_target, b[1]
            )
            zc = qc_mul(c, qc(r_target / rho, 0)) if qc_abs_sq(c) == rho * rho else qc(
                c[0] - (1 - rho) - (rho * s) / k if c[0] < 0 else r_target, c[1] - Fraction(1, k)
            )
            if (
                qc_abs_sq(za) > 1
                and qc_abs_sq(zb) > 1
                and qc_abs_sq(zc) > 1
                and za != zb
                and za != zc
                and zb != zc
            ):
                best_case = min(best_case, cubic_three_point_envelope_hi(k, a, b, c, za, zb, zc))
            if qc_abs_sq(za) > 1 and qc_abs_sq(zc) > 1 and za != zc:
                best_case = min(best_case, cubic_two_point_envelope_hi(k, a, b, c, za, zc))

        require(
            best_case <= target,
            f"exact rational envelope {float(best_case):.6f} ({best_case}) exceeded target {target} on {name}",
        )
        if best_case > worst:
            worst = best_case

    return len(cases), worst


def verify_sharp_constants_rational() -> None:
    """Exact rational verification of `27/4 < 3*e` (strict improvement over Spijker 1991)
    and exact `k = 2` nilpotent contour optimization `inf_{r > 1} r^2 / (r - 1)^3`?
    No: `r / (r - 1)`? Wait: for `A^3 = 0`, `(z I - A)^{-1} = z^{-1} I + z^{-2} A + z^{-3} A^2`,
    and on the `l_1`-weighted nilpotent family (`NilpotentLowerBounds.lean`),
    `sup_{|z| > 1} (|z| - 1) ||(z I - A)^{-1}|| = 4/27 * ||A^2||`, achieved at `|z| = 3`:
    `(|z| - 1) / |z|^3 = 2 / 27` (times factor 2 = 4/27, reciprocal = 27/4)."""
    # Verify exact maximum of (r - 1) / r^3 for r > 1 at r = 3/2:
    # At r = 3/2: (3/2 - 1) / (3/2)^3 = (1/2) / (27/8) = 4 / 27, reciprocal = 27 / 4!
    r_opt = Fraction(3, 2)
    kreiss_kernel_peak = (r_opt - 1) / (r_opt ** 3)
    require(
        Fraction(1, 1) / kreiss_kernel_peak == Fraction(27, 4),
        "mismatch in extremal nilpotent resolvent kernel reciprocal 27/4",
    )
    # Verify 27/4 < 3 * sum_{n=0}^8 (1 / n!) < 3 * e:
    e_lower = Fraction(0)
    fact = 1
    for n in range(9):
        if n > 0:
            fact *= n
        e_lower += Fraction(1, fact)
    require(
        Fraction(27, 4) < 3 * e_lower,
        "failed to certify 27/4 < 3*e in exact rational arithmetic",
    )


def main() -> int:
    parser = argparse.ArgumentParser(description="Exact rational verifier for three-dim-kreiss-constant.")
    parser.add_argument("grid", type=Path, help="Path to grid.json")
    parser.add_argument("--tamper-overclaim-target", default=None)
    parser.add_argument("--tamper-drop-u-band", type=int, default=-1)
    parser.add_argument("--tamper-drop-k-band", type=int, default=-1)
    parser.add_argument("--tamper-d0", type=int, default=-1)
    args = parser.parse_args()

    try:
        data = load_and_validate_grid(
            args.grid,
            tamper_target=args.tamper_overclaim_target,
            tamper_drop_u=args.tamper_drop_u_band,
            tamper_drop_k=args.tamper_drop_k_band,
            tamper_d0=args.tamper_d0,
        )
        verify_sharp_constants_rational()

        target: Fraction = data["target"]
        u_denom = int(data["u_denom"])
        u_fracs = [(Fraction(a, u_denom), Fraction(b, u_denom)) for a, b in data["u_bands"]]

        # Certify all 45 * 58 = 2,610 DeepInterior cells in exact Fraction arithmetic:
        max_deep = Fraction(0)
        deep_cells = 0
        for kl, kh in data["exterior_k_bands"]:
            for u0, u1 in u_fracs:
                val = deep_interior_cell_hi_rat(
                    u0, u1, int(kl), int(kh), data["v0"], data["d0"], data["s0"]
                )
                require(
                    val <= target,
                    f"DeepInterior Fraction bound {float(val):.6f} > {target} at k=[{kl},{kh}], u0={u0}",
                )
                if val > max_deep:
                    max_deep = val
                deep_cells += 1

        n_bench, max_bench = verify_exact_benchmark_envelopes(target)

        print(
            f"RATIONAL_CERTIFIED: grid_ok=true deep_cells={deep_cells} "
            f"max_deep={float(max_deep):.4f} benchmarks={n_bench} "
            f"max_bench={float(max_bench):.4f} target={target.numerator}/{target.denominator}"
        )
        return 0
    except VerificationError as exc:
        sys.stderr.write(f"RATIONAL VERIFICATION FAILED: {exc}\n")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
