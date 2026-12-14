#!/usr/bin/env python3
"""Independent standalone verifier for Turan's pure power-sum lower bound C_42, R_n >= 101/200.

Performs three independent, zero-`assert` checks (safe under `python3 -E -B -O`):
1. Exact rational (`fractions.Fraction`) verification of all analytical threshold gates
   (coherence floor, escape-ratio cap, linear/sublinear 1/k growth, discrete Gronwall).
2. Full independent replay of all 16 committed Lean certificate shards (`CertShard00`..`CertShard15`)
   and the 4 `v`-complement root-pruning intervals using Python's built-in `math.isqrt`,
   verifying contiguous gap-free partition of `[0, 1]^4` and strict positivity of every leaf margin.
3. Direct finite-`n` power-sum sanity checks on exact/near-extremal configurations for `1 <= n <= 16`.
"""

from __future__ import annotations

import cmath
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
import math
import os
from pathlib import Path
import random
import re
import sys
import time

SC: int = 1 << 36  # 68_719_476_736


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Verification failed: {msg}")


def fdiv(a: int, b: int) -> int:
    return a // b


def cdiv(a: int, b: int) -> int:
    return -((-a) // b)


def isqrt_lo(n: int) -> int:
    return 0 if n <= 0 else math.isqrt(n)


def isqrt_hi(n: int) -> int:
    return 0 if n <= 0 else math.isqrt(n - 1) + 1


def iv_const(num: int, den: int) -> tuple[int, int]:
    return (fdiv(num * SC, den), cdiv(num * SC, den))


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a: tuple[int, int]) -> tuple[int, int]:
    return (-a[1], -a[0])


def iv_scale_int(a: tuple[int, int], k: int) -> tuple[int, int]:
    return (a[0] * k, a[1] * k) if k >= 0 else (a[1] * k, a[0] * k)


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    al, ah = a
    bl, bh = b
    if al >= 0:
        if bl >= 0:
            return ((al * bl) // SC, -((-ah * bh) // SC))
        if bh <= 0:
            return ((ah * bl) // SC, -((-al * bh) // SC))
        return ((ah * bl) // SC, -((-ah * bh) // SC))
    if ah <= 0:
        if bl >= 0:
            return ((al * bh) // SC, -((-ah * bl) // SC))
        if bh <= 0:
            return ((ah * bh) // SC, -((-al * bl) // SC))
        return ((al * bh) // SC, -((-al * bl) // SC))
    p1, p2, p3, p4 = al * bl, al * bh, ah * bl, ah * bh
    return (min(p1, p2, p3, p4) // SC, -((-max(p1, p2, p3, p4)) // SC))


def iv_sq(a: tuple[int, int]) -> tuple[int, int]:
    al, ah = a
    if al >= 0:
        return ((al * al) // SC, -((-ah * ah) // SC))
    if ah <= 0:
        return ((ah * ah) // SC, -((-al * al) // SC))
    m = max(-al, ah)
    return (0, -((-m * m) // SC))


def iv_div_pos(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    al, ah = a
    bl, bh = b
    lo = (al * SC) // bh if al >= 0 else (al * SC) // bl
    hi = -((-ah * SC) // bl) if ah >= 0 else -((-ah * SC) // bh)
    return (lo, hi)


def iv_clamp_nn(a: tuple[int, int]) -> tuple[int, int]:
    return (max(0, a[0]), max(0, a[1]))


def iv_sqrt_nn(a: tuple[int, int]) -> tuple[int, int]:
    lo = isqrt_lo(a[0] * SC) if a[0] > 0 else 0
    hi = isqrt_hi(a[1] * SC) if a[1] > 0 else 0
    return (lo, hi)


def cmul(
    ar: tuple[int, int], ai: tuple[int, int], br: tuple[int, int], bi: tuple[int, int]
) -> tuple[tuple[int, int], tuple[int, int]]:
    return (
        iv_sub(iv_mul(ar, br), iv_mul(ai, bi)),
        iv_add(iv_mul(ar, bi), iv_mul(ai, br)),
    )


def arc_one_side_hi(br: int, t0: int, t1: int, bi: int) -> int:
    sc2 = SC * SC
    r0 = max(0, sc2 - t0 * t0)
    r1 = max(0, sc2 - t1 * t1)
    x0_lo, x0_hi = isqrt_lo(r0), isqrt_hi(r0)
    x1_lo, x1_hi = isqrt_lo(r1), isqrt_hi(r1)

    def f_hi(x_lo: int, x_hi: int, t: int) -> int:
        t_term = cdiv(-bi * t, SC)
        x_term = cdiv(br * x_hi, SC) if br >= 0 else cdiv(br * x_lo, SC)
        return x_term + t_term

    if br <= 0:
        return max(f_hi(x0_lo, x0_hi, t0), f_hi(x1_lo, x1_hi, t1))
    g0_lo = br * t0 + (bi * x0_lo if bi >= 0 else bi * x0_hi)
    if g0_lo >= 0 and x0_lo > 0:
        return f_hi(x0_lo, x0_hi, t0)
    g1_hi = br * t1 + (bi * x1_hi if bi >= 0 else bi * x1_lo)
    if g1_hi <= 0 and x1_lo > 0:
        return f_hi(x1_lo, x1_hi, t1)
    return isqrt_hi(br * br + bi * bi)


def arc_dot_hi(by_re: tuple[int, int], by_im: tuple[int, int], t_iv: tuple[int, int]) -> int:
    br = by_re[1]
    t_lo = max(-SC, t_iv[0])
    t_hi = min(SC, t_iv[1])
    if t_hi <= 0:
        if t_lo < 0:
            return arc_one_side_hi(br, t_lo, t_hi, by_im[1])
        return br
    if t_lo < 0:
        return max(
            arc_one_side_hi(br, t_lo, 0, by_im[1]),
            arc_one_side_hi(br, 0, t_hi, by_im[0]),
        )
    return arc_one_side_hi(br, t_lo, t_hi, by_im[0])


def build_eval_ctx() -> dict:
    qn, qd = 101, 200
    rn, rd = 139, 200
    q_iv = iv_const(qn, qd)
    q2_iv = iv_const(qn * qn, qd * qd)
    omq_iv = iv_const(qd - qn, qd)
    r_iv = iv_const(rn, rd)
    r2_iv = iv_const(rn * rn, rd * rd)
    omr_iv = iv_const(rd - rn, rd)
    omr2_iv = iv_const(rd * rd - rn * rn, rd * rd)
    rpi_iv = iv_const(rn * rn + rd * rd, rn * rd)
    invr_iv = iv_const(rd, rn)
    rd2 = rd * rd
    rd4 = rd2 * rd2
    qn2, qd2, rn2 = qn * qn, qd * qd, rn * rn
    xi_iv = iv_const(qn2 * rd4 - qd2 * rn2 * (rd2 - rn2), 2 * qd2 * rn2 * rd2)
    kap_iv = iv_const(qn2 * rd * (rd + rn), qd2 * rn2)
    c_iv = iv_const(193, 200)
    tmax_iv = iv_const(1839, 250000)
    min_m = iv_sqrt_nn(iv_mul((2 * SC, 2 * SC), xi_iv))[1]

    amgm1 = []
    for mug in (0, 2, 6, 16, 36):
        for nug in (1, 3, 8, 18):
            m0 = max(min_m, cdiv(3 * SC, mug * 2 + nug * 3))
            p0 = cdiv(xi_iv[1] * SC, m0) + cdiv(m0, 2)
            m1 = max(m0, cdiv(17 * SC, mug * 3 + nug * 17))
            p1 = max(p0, cdiv(xi_iv[1] * SC, m1) + cdiv(m1, 2))
            m2 = max(m1, cdiv(19 * SC, mug * 1 + nug * 19))
            p2 = max(p1, cdiv(xi_iv[1] * SC, m2) + cdiv(m2, 2))
            m3 = max(m2, cdiv(1 * SC, mug * 0 + nug * 1))
            p3 = max(p2, cdiv(xi_iv[1] * SC, m3) + cdiv(m3, 2))
            amgm1.append((mug, nug, p0, p1 - p0, p2 - p1, p3 - p2, fdiv(kap_iv[0] * SC, 2 * m3)))

    amgm2 = []
    for mug in (0, 2, 8, 20):
        for nug in (1, 4, 10):
            m0 = max(min_m, cdiv(169 * SC, 20 * (mug * 7 + nug * 13)))
            p0 = cdiv(xi_iv[1] * SC, m0) + cdiv(m0, 2)
            m1 = max(m0, cdiv(484 * SC, 25 * (mug * 3 + nug * 22)))
            p1 = max(p0, cdiv(xi_iv[1] * SC, m1) + cdiv(m1, 2))
            m2 = max(m1, cdiv(1 * SC, mug * 0 + nug * 1))
            p2 = max(p1, cdiv(xi_iv[1] * SC, m2) + cdiv(m2, 2))
            amgm2.append((mug, nug, p0, p1 - p0, p2 - p1))

    cm2_iv = iv_const(2 * rd2, 2 * rd2 + rn2)
    bm2_iv = iv_const(rn2, 2 * rd2 + rn2)
    rbase_iv = iv_const(rd2 + rn2, rd2)
    c1g_iv = iv_const(1, 6)
    c0g_iv = iv_add(
        iv_add(iv_sub(iv_mul(rbase_iv, c1g_iv), (SC, SC)), iv_const(25, 36)),
        iv_const(qn2, 4 * qd2),
    )
    coefx_iv = iv_div_pos(c0g_iv, rbase_iv)
    coefsb_iv = iv_sub(c1g_iv, coefx_iv)
    return {
        "qIv": q_iv,
        "q2Iv": q2_iv,
        "omqIv": omq_iv,
        "rIv": r_iv,
        "r2Iv": r2_iv,
        "omrIv": omr_iv,
        "omr2Iv": omr2_iv,
        "rPlusInvr": rpi_iv,
        "invRIv": invr_iv,
        "xiIv": xi_iv,
        "kapIv": kap_iv,
        "cIv": c_iv,
        "tMaxIv": tmax_iv,
        "c100_61": iv_const(100, 61),
        "c397_65": iv_const(397, 65),
        "c3_2": iv_const(3, 2),
        "c60_13": iv_const(60, 13),
        "omTh1": (iv_const(2, 5)[1], iv_const(3, 20)[1], iv_const(1, 20)[1]),
        "omTh2": (iv_const(7, 20)[1], iv_const(3, 25)[1]),
        "cm2Iv": cm2_iv,
        "bm2Iv": bm2_iv,
        "termXHi": cdiv(5 * coefx_iv[1], 3),
        "coefSBHi": coefsb_iv[1],
        "amgm1": amgm1,
        "amgm2": amgm2,
    }


def get_bstar_hi(
    ctx: dict,
    t_iv: tuple[int, int],
    s_iv: tuple[int, int],
    dv_iv: tuple[int, int],
    dveff_iv: tuple[int, int],
    emdv_iv: tuple[int, int],
    invk_hi: int,
    vh: int,
) -> tuple[int, int]:
    dvsh_lo = max(0, dv_iv[0] - cdiv(t_iv[1] * invk_hi, SC))
    remn_hi = max(
        0,
        cdiv(2 * ctx["xiIv"][1] * vh, SC) + 2 * emdv_iv[1] - fdiv(ctx["kapIv"][0] * dvsh_lo, SC),
    )
    base = cdiv(ctx["rIv"][1] * invk_hi, SC)
    best = base + isqrt_hi(cdiv(vh * remn_hi, SC) * SC)
    th0, th1, th2 = ctx["omTh1"]
    m1 = min(vh, cdiv(th0 * s_iv[1], SC))
    m2 = min(vh, cdiv(th1 * s_iv[1], SC))
    m3 = min(vh, cdiv(th2 * s_iv[1], SC))
    dveff_hi = dveff_iv[1]
    emdv_hi = emdv_iv[1]
    for mug, nug, p0, dp1, dp2, dp3, kd in ctx["amgm1"]:
        val = (
            base
            + mug * dveff_hi
            + nug * emdv_hi
            + cdiv(p0 * vh, SC)
            + cdiv(dp1 * m1, SC)
            + cdiv(dp2 * m2, SC)
            + cdiv(dp3 * m3, SC)
            - fdiv(kd * dvsh_lo, SC)
        )
        if val < best:
            best = val
    return best, remn_hi


def get_b2_hi(
    ctx: dict,
    s_iv: tuple[int, int],
    dveff_iv: tuple[int, int],
    emdv_iv: tuple[int, int],
    sv_hi: int,
    invk_hi: int,
    v1_hi: int,
) -> int:
    base = cdiv(cdiv(ctx["rIv"][1] * sv_hi, SC) * invk_hi, SC)
    best = base + isqrt_hi(
        cdiv(v1_hi * (cdiv(2 * ctx["xiIv"][1] * v1_hi, SC) + 2 * emdv_iv[1]), SC) * SC
    )
    th0, th1 = ctx["omTh2"]
    m1 = min(v1_hi, cdiv(th0 * s_iv[1], SC))
    m2 = min(v1_hi, cdiv(th1 * s_iv[1], SC))
    dveff_hi = dveff_iv[1]
    emdv_hi = emdv_iv[1]
    for mug, nug, p0, dp1, dp2 in ctx["amgm2"]:
        val = (
            base
            + mug * dveff_hi
            + nug * emdv_hi
            + cdiv(p0 * v1_hi, SC)
            + cdiv(dp1 * m1, SC)
            + cdiv(dp2 * m2, SC)
        )
        if val < best:
            best = val
    return best


def eval_outer(
    ctx: dict,
    u_iv: tuple[int, int],
    w_iv: tuple[int, int],
    rho_iv: tuple[int, int],
    v_raw_iv: tuple[int, int],
) -> tuple[str, dict | None]:
    t_iv = iv_mul(u_iv, ctx["tMaxIv"])
    s_iv = iv_add(ctx["rIv"], t_iv)
    rs_iv = iv_mul(ctx["rIv"], s_iv)
    omr2_s2 = iv_mul(ctx["omr2Iv"], iv_sq(s_iv))
    if ctx["q2Iv"][1] < omr2_s2[0]:
        return ("pruned", None)
    p_iv = iv_clamp_nn(iv_sub(ctx["q2Iv"], omr2_s2))
    sqrt_p_iv = iv_sqrt_nn(p_iv)
    e_iv = iv_mul(w_iv, t_iv)
    dveff_iv = iv_mul(rho_iv, e_iv)
    omrho_iv = iv_sub((SC, SC), rho_iv)
    emdv_iv = iv_mul(omrho_iv, e_iv)
    dv_iv = iv_mul(iv_sub((SC, SC), iv_mul(w_iv, omrho_iv)), t_iv)
    omw_iv = iv_sub((SC, SC), w_iv)
    invk_c_hi = iv_add(iv_div_pos(iv_mul(omw_iv, t_iv), ctx["omrIv"]), iv_mul(ctx["c100_61"], e_iv))[1]
    denom_sub_lo = SC - iv_mul(ctx["c397_65"], e_iv)[1]
    if denom_sub_lo > 0:
        num_sub_hi = iv_add(
            iv_add(
                iv_div_pos(iv_mul(omw_iv, t_iv), ctx["omrIv"]),
                iv_mul(iv_mul(ctx["c3_2"], ctx["rIv"]), t_iv),
            ),
            iv_mul(ctx["c60_13"], dveff_iv),
        )[1]
        qup_hi = cdiv(num_sub_hi * SC, denom_sub_lo)
        x43_hi = cdiv(4 * qup_hi, 3)
        invk_sub_hi = cdiv(x43_hi * isqrt_hi(x43_hi * SC), SC)
        invk_hi = min(invk_c_hi, invk_sub_hi)
    else:
        invk_hi = invk_c_hi

    vlo, vhi = 0, s_iv[1]
    for _ in range(5):
        bh, _ = get_bstar_hi(ctx, t_iv, s_iv, dv_iv, dveff_iv, emdv_iv, invk_hi, vhi)
        num_lo = SC + fdiv(dv_iv[0] * SC, ctx["rIv"][1]) - bh
        num_hi = SC + cdiv(dv_iv[1] * SC, ctx["rIv"][0]) + bh
        vlo = max(vlo, fdiv(num_lo * SC, ctx["rPlusInvr"][1]))
        vhi = min(vhi, cdiv(num_hi * SC, ctx["rPlusInvr"][0]))

    v_lo = max(v_raw_iv[0], vlo)
    v_hi = min(v_raw_iv[1], vhi)
    if v_lo > v_hi:
        return ("pruned", None)
    v_iv = (v_lo, v_hi)
    if v_iv[0] <= 0:
        return ("failed", None)
    bst_hi, remn_hi = get_bstar_hi(ctx, t_iv, s_iv, dv_iv, dveff_iv, emdv_iv, invk_hi, v_iv[1])
    tau_iv = iv_sub(
        iv_add((SC, SC), iv_div_pos(dv_iv, ctx["rIv"])),
        iv_mul(ctx["rPlusInvr"], v_iv),
    )
    if tau_iv[0] > bst_hi or tau_iv[1] < -bst_hi:
        return ("pruned", None)
    sinvk_hi = cdiv(s_iv[1] * invk_hi, SC)
    vm_lo = v_iv[0] - sinvk_hi
    denom_c1s = iv_sub(iv_add(ctx["rIv"], dv_iv), v_iv)
    gam_iv = iv_sub(
        iv_div_pos(iv_add((SC, SC), iv_div_pos(dv_iv, ctx["rIv"])), v_iv),
        ctx["invRIv"],
    )
    if denom_c1s[0] <= 0 or vm_lo <= 0 or gam_iv[0] <= 0:
        return ("failed", None)
    rbig_iv = iv_div_pos(s_iv, v_iv)
    m1_exact = iv_div_pos(denom_c1s, ctx["rIv"])
    m1_lo = max(0, max(m1_exact[0], fdiv(ctx["rIv"][0] * v_iv[0], SC) - bst_hi))
    m1_hi = min(m1_exact[1], cdiv(ctx["rIv"][1] * v_iv[1], SC) + bst_hi)
    dv1_hi = min(cdiv(t_iv[1], 2), dv_iv[1])
    m2_lo0 = fdiv(m1_lo * m1_lo, SC)
    sv_hi = max(0, s_iv[1] - v_iv[0])
    v1_hi1 = cdiv(ctx["rIv"][1] * (SC - m2_lo0), 2 * SC) + dv1_hi
    b2_hi1 = get_b2_hi(ctx, s_iv, dveff_iv, emdv_iv, sv_hi, invk_hi, v1_hi1)
    m2_lo1 = max(
        m2_lo0,
        fdiv(ctx["bm2Iv"][0] * (SC - invk_hi), SC) - cdiv(ctx["cm2Iv"][1] * b2_hi1, SC),
    )
    v1_hi2 = cdiv(ctx["rIv"][1] * (SC - m2_lo1), 2 * SC) + dv1_hi
    b2_hi2 = get_b2_hi(ctx, s_iv, dveff_iv, emdv_iv, sv_hi, invk_hi, v1_hi2)
    m2_hi = min(
        m1_hi,
        ctx["bm2Iv"][1] + cdiv(ctx["cm2Iv"][1] * (cdiv(ctx["rIv"][1] * dv1_hi, SC) + b2_hi2), SC),
    )
    veff_hi = cdiv(5 * v_iv[1], 3)
    bw_hi = isqrt_hi(
        cdiv(2 * veff_hi * (cdiv(ctx["xiIv"][1] * veff_hi, SC) + dveff_iv[1]), SC) * SC
    )
    terme_hi = cdiv(ctx["coefSBHi"] * (dveff_iv[1] + cdiv(ctx["rIv"][1] * bw_hi, SC)), v_iv[0])
    hroot_lo = max(ctx["cIv"][0], SC - (ctx["termXHi"] + terme_hi))
    if hroot_lo > SC:
        return ("pruned", None)
    rgratio_hi = iv_div_pos(ctx["rIv"], gam_iv)[1]
    l_hi = cdiv(cdiv((rs_iv[1] + sqrt_p_iv[1]) * invk_hi, SC) * SC, v_iv[0])
    rsinvk_iv = (0, cdiv(rs_iv[1] * invk_hi, SC))
    pyth_sub_lo = fdiv(iv_sq(iv_add(tau_iv, rsinvk_iv))[0] * SC, v_iv[1])
    remnum_hi = max(0, remn_hi - pyth_sub_lo)
    remvar_hi = cdiv(remnum_hi * SC, v_iv[0])
    k1s_hi = cdiv(isqrt_hi(remvar_hi * SC) * SC, gam_iv[0])
    rv_lo = iv_mul(ctx["rIv"], v_iv)[0]
    b1u_base_hi = cdiv(cdiv(ctx["qIv"][1] * bst_hi, SC) * SC, rv_lo)
    epsvm_hi = cdiv(sinvk_hi * SC, v_iv[0])
    b1s_base_hi = cdiv(epsvm_hi * ctx["qIv"][1], SC)
    rhsy_hi = ctx["qIv"][1] + cdiv(cdiv(ctx["omqIv"][1] * rbig_iv[1], SC) * invk_hi, SC)
    r2sd = iv_mul(ctx["r2Iv"], iv_div_pos(s_iv, denom_c1s))
    r2vd = iv_mul(ctx["r2Iv"], iv_div_pos(v_iv, denom_c1s))
    omr2s = iv_mul(ctx["omr2Iv"], s_iv)
    vsq_lo = iv_sq(v_iv)[0]
    return (
        "ok",
        {
            "sIv": s_iv,
            "rsIv": rs_iv,
            "pIv": p_iv,
            "sqrtPIv": sqrt_p_iv,
            "omr2S": omr2s,
            "rBigIv": rbig_iv,
            "hRootLo": hroot_lo,
            "rhsYHi": rhsy_hi,
            "m2Hi": m2_hi,
            "vSqLo": vsq_lo,
            "rgRatioHi": rgratio_hi,
            "epsVmHi": epsvm_hi,
            "rvLo": rv_lo,
            "lHi": l_hi,
            "k1sHi": k1s_hi,
            "b1uBaseHi": b1u_base_hi,
            "b1sBaseHi": b1s_base_hi,
            "r2SD": r2sd,
            "r2VD": r2vd,
        },
    )


def eval_inner_y_empty(odata: dict, h_raw: tuple[int, int], y_raw: tuple[int, int]) -> bool:
    h_lo = max(h_raw[0], odata["hRootLo"])
    h_hi = min(h_raw[1], SC)
    if h_lo > h_hi:
        return True
    h_iv = (h_lo, h_hi)
    hsq_lo = iv_sq(h_iv)[0]
    rsq_lo = iv_sq(odata["rBigIv"])[0]
    num_rey_lo = 4 * hsq_lo + rsq_lo - cdiv(odata["rhsYHi"] * odata["rhsYHi"], SC)
    if num_rey_lo <= 0:
        return False
    den_rey_hi = 4 * iv_mul(h_iv, odata["rBigIv"])[1]
    rey_min_lo = fdiv(num_rey_lo * SC, den_rey_hi)
    if rey_min_lo > SC:
        return True
    yim_max_hi = isqrt_hi(max(0, SC - fdiv(rey_min_lo * rey_min_lo, SC)) * SC)
    return max(y_raw[0], -yim_max_hi) > min(y_raw[1], yim_max_hi)


def eval_inner_cs3(
    ctx: dict,
    odata: dict,
    zeta_iv: tuple[int, int],
    ure_iv: tuple[int, int],
    h_raw: tuple[int, int],
    y_raw: tuple[int, int],
    w: tuple[int, int, int, int, int, int],
) -> bool:
    h_lo = max(h_raw[0], odata["hRootLo"])
    h_hi = min(h_raw[1], SC)
    if h_lo > h_hi:
        return True
    h_iv = (h_lo, h_hi)
    hsq_lo = iv_sq(h_iv)[0]
    rsq_lo = iv_sq(odata["rBigIv"])[0]
    num_rey_lo = 4 * hsq_lo + rsq_lo - cdiv(odata["rhsYHi"] * odata["rhsYHi"], SC)
    if num_rey_lo <= 0:
        return False
    den_rey_hi = 4 * iv_mul(h_iv, odata["rBigIv"])[1]
    rey_min_lo = fdiv(num_rey_lo * SC, den_rey_hi)
    if rey_min_lo > SC:
        return True
    yim_max_hi = isqrt_hi(max(0, SC - fdiv(rey_min_lo * rey_min_lo, SC)) * SC)
    y_lo = max(y_raw[0], -yim_max_hi)
    y_hi = min(y_raw[1], yim_max_hi)
    if y_lo > y_hi:
        return True
    yim_iv = (y_lo, y_hi)
    yre_iv = iv_sqrt_nn(iv_clamp_nn(iv_sub((SC, SC), iv_sq(yim_iv))))
    zetasq_iv = iv_sq(zeta_iv)
    sig2_hi = iv_mul(iv_sub((SC, SC), zetasq_iv), odata["pIv"])[1]
    zeta_sqrtp = iv_mul(zeta_iv, odata["sqrtPIv"])
    red_iv = iv_add(odata["omr2S"], iv_mul(ure_iv, iv_mul(ctx["rIv"], zeta_sqrtp)))
    terma = iv_mul(ctx["omr2Iv"], iv_sq(iv_sub(odata["rsIv"], iv_mul(ure_iv, zeta_sqrtp))))
    om_uresq = iv_clamp_nn(iv_sub((SC, SC), iv_sq(ure_iv)))
    termb = iv_mul(om_uresq, iv_mul(zetasq_iv, odata["pIv"]))
    imd_iv = iv_sqrt_nn(iv_add(terma, termb))
    mure_iv = iv_div_pos(red_iv, ctx["rIv"])
    muim_iv = iv_div_pos(imd_iv, ctx["rIv"])
    rh_yre = iv_mul(iv_mul(odata["rBigIv"], h_iv), yre_iv)
    zsq_lo = max(0, rsq_lo + hsq_lo - 2 * rh_yre[1])
    rh_iv = iv_div_pos(odata["rBigIv"], h_iv)
    t2u_num_hi = isqrt_hi(
        cdiv(sig2_hi * max(0, odata["m2Hi"] - fdiv(odata["vSqLo"] * zsq_lo, SC)), SC) * SC
    )
    t2u_hi = cdiv(t2u_num_hi * SC, odata["rvLo"])
    b1u_hi = t2u_hi + odata["b1uBaseHi"]
    b1s_hi = cdiv(odata["rgRatioHi"] * t2u_hi, SC) + odata["b1sBaseHi"]
    b2_hi = cdiv(odata["lHi"] * SC, h_iv[0])
    k2_hi = cdiv(isqrt_hi(max(0, SC - hsq_lo) * SC) * SC, h_iv[0])
    hy_re = iv_mul(h_iv, yre_iv)
    hy_im = iv_mul(h_iv, yim_iv)
    m0_r = (mure_iv[0] + mure_iv[1]) // 2
    m0_i = (muim_iv[0] + muim_iv[1]) // 2
    mu0_re = (m0_r, m0_r)
    mu0_im = (m0_i, m0_i)
    dmu_re = iv_sub(mure_iv, mu0_re)
    dmu_im = iv_sub(muim_iv, mu0_im)
    w1r, w1i, w2r, w2i, w3r, w3i = w
    q1_re = iv_scale_int(odata["r2SD"], w1r)
    q1_im = iv_scale_int(odata["r2SD"], -w1i)
    p1_re = iv_add(q1_re, iv_scale_int(odata["rBigIv"], w3r))
    p1_im = iv_add(q1_im, iv_scale_int(odata["rBigIv"], -w3i))
    q2_re = iv_scale_int(odata["r2VD"], w1r)
    q2_im = iv_scale_int(odata["r2VD"], -w1i)
    p2_re = iv_add(q2_re, (w3r * SC, w3r * SC))
    p2_im = iv_add(q2_im, (-w3i * SC, -w3i * SC))
    hyp2_re, hyp2_im = cmul(hy_re, hy_im, p2_re, p2_im)
    diffp_re = iv_sub(p1_re, hyp2_re)
    diffp_im = iv_sub(p1_im, hyp2_im)
    dmdiffp_re, _ = cmul(dmu_re, dmu_im, diffp_re, diffp_im)
    m0p1_re, _ = cmul(mu0_re, mu0_im, p1_re, p1_im)
    are_lo = 2 * w2r * SC + m0p1_re[0] + dmdiffp_re[0]
    hm0_re = iv_mul(h_iv, mu0_re)
    hm0_im = iv_mul(h_iv, mu0_im)
    hm0p2_re, hm0p2_im = cmul(hm0_re, hm0_im, p2_re, p2_im)
    by_re = iv_add(hm0p2_re, iv_scale_int(rh_iv, w2r))
    by_im = iv_add(hm0p2_im, iv_scale_int(rh_iv, -w2i))
    hyq2_re, hyq2_im = cmul(hy_re, hy_im, q2_re, q2_im)
    diffq_re = iv_sub(q1_re, hyq2_re)
    diffq_im = iv_sub(q1_im, hyq2_im)
    dmdiffq_re, _ = cmul(dmu_re, dmu_im, diffq_re, diffq_im)
    m0q1_re, _ = cmul(mu0_re, mu0_im, q1_re, q1_im)
    hm0q2_re, hm0q2_im = cmul(hm0_re, hm0_im, q2_re, q2_im)
    c1s_dot_hi = (
        m0q1_re[1]
        + dmdiffq_re[1]
        + arc_dot_hi(iv_neg(hm0q2_re), iv_neg(hm0q2_im), yim_iv)
    )
    shift_loss_hi = cdiv(odata["epsVmHi"] * max(0, c1s_dot_hi), SC)
    lhs_lo = are_lo - arc_dot_hi(by_re, by_im, yim_iv) - shift_loss_hi
    if lhs_lo <= 0:
        return False
    n1_hi = isqrt_hi(w1r * w1r + w1i * w1i)
    n2_hi = isqrt_hi(w2r * w2r + w2i * w2i)
    n3_hi = isqrt_hi(w3r * w3r + w3i * w3i)
    wsr = w1r + w2r + w3r
    wsi = w1i + w2i + w3i
    kw_hi = n1_hi * odata["k1sHi"] + n2_hi * k2_hi
    rad_hi = isqrt_hi((wsr * wsr + wsi * wsi) * (SC * SC) + kw_hi * kw_hi)
    rhs_hi = (
        n1_hi * b1s_hi
        + n2_hi * b2_hi
        + n3_hi * b1u_hi
        + cdiv(ctx["qIv"][1] * rad_hi, SC)
    )
    return lhs_lo > rhs_hi


def split_mid(a: tuple[int, int]) -> tuple[tuple[int, int], tuple[int, int]]:
    m = (a[0] + a[1]) // 2
    return ((a[0], m), (m, a[1]))


def verify_rational_gates() -> None:
    q = Fraction(101, 200)
    r = Fraction(139, 200)
    c = Fraction(193, 200)
    t_max = Fraction(1839, 250000)

    p0 = q * q - r * r * (1 - r * r)
    xi = p0 / (2 * r * r)
    kap = q * q * (1 + r) / (r * r)
    coef_x = Fraction(1, 6) - (Fraction(11, 36) - q * q / 4) / (1 + r * r)
    coef_sb = Fraction(1, 6) - coef_x

    require(p0 > 0 and xi > 0 and kap > 0, "P0, xi, kap must be strictly positive")
    require(q * q < 4 * c * c * (1 - c * c), "Gate 1 (coherence floor c=193/200) failed")
    require(q * q < (r + t_max) ** 2 * (1 - r * r), "Escape-ratio cap t_max=1839/250000 failed")
    require(p0 <= (1 - r) ** 2, "Gate 2 (coarse linear 1/k growth) failed")
    m_sub = Fraction(2, 3) - r * r
    require(m_sub == Fraction(22037, 120000) and m_sub > Fraction(2, 11), "Sublinear M constant mismatch")
    require(p0 <= m_sub * m_sub, "Gate 3 (sublinear O(t^{3/2}) growth) failed")
    require(Fraction(11, 36) + q * q / (4 * c) <= Fraction(2, 5), "Gate 4 (Gronwall exponent 2/5) failed")
    require(coef_x > 0 and coef_sb > 0, "Gronwall coefficients coefX, coefSB must be positive")
    require(q > Fraction(12583, 25000), "Target 101/200 must strictly exceed prior record 12583/25000")


_CHUNK_RE = re.compile(r"def\s+(\w+_c\d+)\s*:\s*List\s+Nat\s*:=\s*\[([^\]]*)\]", re.S)
_WLIST_RE = re.compile(r"def\s+(\w+)\s*:\s*List\s+Nat\s*:=\s*([^\n]+)")
_THM_RE = re.compile(
    r"theorem\s+(\w+)\s*:\s*∃\s+words\s*:\s*List\s+Nat,\s*"
    r"checkShard\s+(\d+)\s+(\d+)\s+"
    r"⟨(\d+),\s*(\d+)⟩\s+"
    r"⟨(\d+),\s*(SC|\d+)⟩\s+"
    r"⟨(\d+),\s*(SC|\d+)⟩\s+"
    r"⟨(\d+),\s*(\d+)⟩\s+words\s*=\s*true\s*:=\s*⟨(\w+),",
    re.S,
)
_HEX_RE = re.compile(r"0x[0-9a-fA-F]+")


def _parse_bound(tok: str) -> int:
    return SC if tok == "SC" else int(tok)


def _replay_file_batch(
    paths_str: list[str],
) -> tuple[list[tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]]], int, int, int]:
    sys.setrecursionlimit(20000)
    ctx = build_eval_ctx()
    unit_iv = (0, SC)
    sym_iv = (-SC, SC)
    boxes: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]]] = []
    batch_outer_ok = 0
    batch_outer_pruned = 0
    batch_inner_leaves = 0

    for p_str in paths_str:
        shard_path = Path(p_str)
        text = shard_path.read_text(encoding="utf-8")
        chunks: dict[str, list[int]] = {}
        for cm in _CHUNK_RE.finditer(text):
            chunks[cm.group(1)] = [int(tok, 16) for tok in _HEX_RE.findall(cm.group(2))]
        wlists: dict[str, list[int]] = {}
        for wm in _WLIST_RE.finditer(text):
            wname = wm.group(1)
            if wname in chunks:
                continue
            refs = re.findall(r"\b\w+_c\d+\b", wm.group(2))
            acc: list[int] = []
            for rname in refs:
                require(rname in chunks, f"Missing chunk {rname} in {shard_path.name}")
                acc.extend(chunks[rname])
            wlists[wname] = acc

        thms = list(_THM_RE.finditer(text))
        require(len(thms) > 0, f"No checkShard theorems found in {shard_path.name}")

        for tm in thms:
            tname = tm.group(1)
            ofuel = int(tm.group(2))
            ifuel = int(tm.group(3))
            u_box = (int(tm.group(4)), int(tm.group(5)))
            w_box = (int(tm.group(6)), _parse_bound(tm.group(7)))
            r_box = (int(tm.group(8)), _parse_bound(tm.group(9)))
            v_box = (int(tm.group(10)), int(tm.group(11)))
            wname = tm.group(12)
            require(wname in wlists, f"Missing word list {wname} for {tname} in {shard_path.name}")
            box4 = (u_box, w_box, r_box, v_box)

            buf = bytearray()
            for w in wlists[wname]:
                buf.extend(w.to_bytes(32, "little"))
            pos = 0
            nbytes = len(buf)

            def read_byte() -> int:
                nonlocal pos
                require(pos < nbytes, f"Unexpected EOF in {tname} ({shard_path.name})")
                b = buf[pos]
                pos += 1
                return b

            def read_witness6() -> tuple[int, int, int, int, int, int]:
                nonlocal pos
                require(pos + 6 <= nbytes, f"Unexpected EOF reading witness6 in {tname}")
                w6 = (
                    buf[pos] - 128,
                    buf[pos + 1] - 128,
                    buf[pos + 2] - 128,
                    buf[pos + 3] - 128,
                    buf[pos + 4] - 128,
                    buf[pos + 5] - 128,
                )
                pos += 6
                return w6

            def check_inner(
                odata: dict,
                cur_w: tuple[int, int, int, int, int, int],
                fuel: int,
                z_iv: tuple[int, int],
                u_iv: tuple[int, int],
                h_iv: tuple[int, int],
                y_iv: tuple[int, int],
            ) -> None:
                nonlocal batch_inner_leaves
                require(fuel > 0, f"Inner fuel exhausted in {tname}")
                tag = read_byte()
                if tag == 0:
                    require(eval_inner_y_empty(odata, h_iv, y_iv), f"evalInnerYEmpty false in {tname}")
                    batch_inner_leaves += 1
                elif tag == 1:
                    zl, zr = split_mid(z_iv)
                    check_inner(odata, cur_w, fuel - 1, zl, u_iv, h_iv, y_iv)
                    check_inner(odata, cur_w, fuel - 1, zr, u_iv, h_iv, y_iv)
                elif tag == 2:
                    ul, ur = split_mid(u_iv)
                    check_inner(odata, cur_w, fuel - 1, z_iv, ul, h_iv, y_iv)
                    check_inner(odata, cur_w, fuel - 1, z_iv, ur, h_iv, y_iv)
                elif tag == 3:
                    hl, hr = split_mid(h_iv)
                    check_inner(odata, cur_w, fuel - 1, z_iv, u_iv, hl, y_iv)
                    check_inner(odata, cur_w, fuel - 1, z_iv, u_iv, hr, y_iv)
                elif tag == 4:
                    yl, yr = split_mid(y_iv)
                    check_inner(odata, cur_w, fuel - 1, z_iv, u_iv, h_iv, yl)
                    check_inner(odata, cur_w, fuel - 1, z_iv, u_iv, h_iv, yr)
                elif tag == 5:
                    w6 = read_witness6()
                    require(
                        eval_inner_cs3(ctx, odata, z_iv, u_iv, h_iv, y_iv, w6),
                        f"evalInnerCs3 (tag 5) false in {tname}",
                    )
                    batch_inner_leaves += 1
                elif tag == 6:
                    new_w = read_witness6()
                    check_inner(odata, new_w, fuel - 1, z_iv, u_iv, h_iv, y_iv)
                elif tag == 7:
                    require(
                        eval_inner_cs3(ctx, odata, z_iv, u_iv, h_iv, y_iv, cur_w),
                        f"evalInnerCs3 (tag 7) false in {tname}",
                    )
                    batch_inner_leaves += 1
                else:
                    raise RuntimeError(f"Invalid inner tag {tag} in {tname}")

            def check_outer(
                fuel: int,
                u_iv: tuple[int, int],
                w_iv: tuple[int, int],
                rho_iv: tuple[int, int],
                vf_iv: tuple[int, int],
            ) -> None:
                nonlocal batch_outer_ok, batch_outer_pruned
                require(fuel > 0, f"Outer fuel exhausted in {tname}")
                tag = read_byte()
                if tag == 0:
                    status, _ = eval_outer(ctx, u_iv, w_iv, rho_iv, vf_iv)
                    require(status == "pruned", f"Expected outer pruned in {tname}, got {status}")
                    batch_outer_pruned += 1
                elif tag == 1:
                    ul, ur = split_mid(u_iv)
                    check_outer(fuel - 1, ul, w_iv, rho_iv, vf_iv)
                    check_outer(fuel - 1, ur, w_iv, rho_iv, vf_iv)
                elif tag == 2:
                    wl, wr = split_mid(w_iv)
                    check_outer(fuel - 1, u_iv, wl, rho_iv, vf_iv)
                    check_outer(fuel - 1, u_iv, wr, rho_iv, vf_iv)
                elif tag == 3:
                    rl, rr = split_mid(rho_iv)
                    check_outer(fuel - 1, u_iv, w_iv, rl, vf_iv)
                    check_outer(fuel - 1, u_iv, w_iv, rr, vf_iv)
                elif tag == 4:
                    vl, vr = split_mid(vf_iv)
                    check_outer(fuel - 1, u_iv, w_iv, rho_iv, vl)
                    check_outer(fuel - 1, u_iv, w_iv, rho_iv, vr)
                elif tag == 5:
                    status, odata = eval_outer(ctx, u_iv, w_iv, rho_iv, vf_iv)
                    require(
                        status == "ok" and odata is not None,
                        f"Expected outer ok in {tname}, got {status}",
                    )
                    batch_outer_ok += 1
                    h_init = (odata["hRootLo"], SC)
                    hsq0 = iv_sq(h_init)[0]
                    rsq0 = iv_sq(odata["rBigIv"])[0]
                    num_rey0 = 4 * hsq0 + rsq0 - cdiv(odata["rhsYHi"] * odata["rhsYHi"], SC)
                    if num_rey0 <= 0:
                        y_init_hi = SC
                    else:
                        den0 = 4 * iv_mul(h_init, odata["rBigIv"])[1]
                        rey0 = fdiv(num_rey0 * SC, den0)
                        if rey0 > SC:
                            y_init_hi = 0
                        else:
                            y_init_hi = min(SC, isqrt_hi(max(0, SC - fdiv(rey0 * rey0, SC)) * SC))
                    check_inner(
                        odata,
                        (0, 0, 0, 0, 0, 0),
                        ifuel,
                        unit_iv,
                        sym_iv,
                        h_init,
                        (-y_init_hi, y_init_hi),
                    )
                else:
                    raise RuntimeError(f"Invalid outer tag {tag} in {tname}")

            check_outer(ofuel, u_box, w_box, r_box, v_box)
            require(
                all(b == 0 for b in buf[pos:]),
                f"Non-zero trailing bytes after certificate end in {tname}",
            )
            boxes.append(box4)

    return boxes, batch_outer_ok, batch_outer_pruned, batch_inner_leaves


def replay_certificates(repo_root: Path) -> tuple[int, int, int]:
    ctx = build_eval_ctx()
    unit_iv = (0, SC)

    v_active = (3 * SC // 8, 5 * SC // 8)
    v_comps = [
        (0, SC // 4),
        (SC // 4, 3 * SC // 8),
        (5 * SC // 8, 3 * SC // 4),
        (3 * SC // 4, SC),
    ]
    all_v = sorted(v_comps + [v_active])
    require(all_v[0][0] == 0 and all_v[-1][1] == SC, "v-partition must span [0, SC]")
    for i in range(len(all_v) - 1):
        require(all_v[i][1] == all_v[i + 1][0], f"v-partition gap at index {i}")
    for vc in v_comps:
        status, _ = eval_outer(ctx, unit_iv, unit_iv, unit_iv, vc)
        require(status == "pruned", f"v-complement interval {vc} failed to prune: {status}")

    pkg_dir = repo_root / "TruthMines" / "TuranPowerSum"
    shard_files = [str(p) for p in sorted(pkg_dir.glob("CertShard*.lean"))]
    require(len(shard_files) >= 16, f"Expected >= 16 CertShard files, found {len(shard_files)}")

    workers = max(1, min(4, os.cpu_count() or 1))
    # Interleave files across batches so large middle shards distribute evenly across workers
    num_batches = workers * 4
    batches = [shard_files[i::num_batches] for i in range(num_batches) if shard_files[i::num_batches]]

    verified_boxes: set[tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]]] = set()
    total_outer_ok = 0
    total_outer_pruned = 0
    total_inner_leaves = 0

    if workers > 1:
        with ProcessPoolExecutor(max_workers=workers) as ex:
            results = list(ex.map(_replay_file_batch, batches))
    else:
        results = [_replay_file_batch(b) for b in batches]

    for boxes, ok_c, pr_c, in_c in results:
        for b in boxes:
            require(b not in verified_boxes, f"Duplicate 4D box {b}")
            verified_boxes.add(b)
        total_outer_ok += ok_c
        total_outer_pruned += pr_c
        total_inner_leaves += in_c

    def verify_partition(
        target: tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]],
        pool: set[tuple[tuple[int, int], tuple[int, int], tuple[int, int], tuple[int, int]]],
    ) -> None:
        if target in pool:
            require(len(pool) == 1, f"Overlapping boxes inside {target}")
            pool.clear()
            return
        require(len(pool) > 0, f"Uncovered 4D sub-box {target}")
        split_dim = -1
        for d in range(4):
            mid = (target[d][0] + target[d][1]) // 2
            if all(b[d][1] <= mid or b[d][0] >= mid for b in pool):
                split_dim = d
                break
        require(split_dim >= 0, f"Non-bisectable cover on {target} (remaining={len(pool)})")
        lo, hi = target[split_dim]
        mid = (lo + hi) // 2
        left_t = target[:split_dim] + ((lo, mid),) + target[split_dim + 1 :]
        right_t = target[:split_dim] + ((mid, hi),) + target[split_dim + 1 :]
        left_pool = {b for b in pool if b[split_dim][1] <= mid}
        right_pool = {b for b in pool if b[split_dim][0] >= mid}
        require(len(left_pool) + len(right_pool) == len(pool), f"Overlapping split on {target}")
        verify_partition(left_t, left_pool)
        verify_partition(right_t, right_pool)
        require(len(left_pool) == 0 and len(right_pool) == 0, f"Unconsumed boxes in {target}")
        pool.clear()

    for m in range(16):
        u_shard = (m * (SC // 16), (m + 1) * (SC // 16))
        shard_pool = {b for b in verified_boxes if u_shard[0] <= b[0][0] and b[0][1] <= u_shard[1]}
        verified_boxes -= shard_pool
        verify_partition((u_shard, unit_iv, unit_iv, v_active), shard_pool)
        require(len(shard_pool) == 0, f"Unconsumed sub-boxes in shard {m}")

    require(len(verified_boxes) == 0, f"Stray verified boxes outside [0, SC]: {len(verified_boxes)}")
    return total_outer_ok, total_outer_pruned, total_inner_leaves


def verify_small_n_instances() -> float:
    target = 101.0 / 200.0  # 0.505
    rng = random.Random(519042)
    min_observed = 1.0
    for n in range(1, 17):
        candidates: list[list[complex]] = []
        candidates.append([cmath.exp(2j * math.pi * j / n) for j in range(n)])
        for rad in (0.72, 0.78, 0.85):
            for theta in (2.08, 2.15, 2.22):
                tup = [1.0 + 0.0j]
                for j in range(1, n):
                    sign = 1.0 if (j % 2 == 1) else -1.0
                    tup.append(cmath.rect(rad, sign * theta))
                candidates.append(tup)
        for theta in (0.55 * math.pi, 0.68 * math.pi, 0.78 * math.pi, 0.88 * math.pi):
            tup = [1.0 + 0.0j]
            for j in range(1, n):
                sign = 1.0 if (j % 2 == 1) else -1.0
                ang = sign * (theta + 0.15 * math.pi * ((j - 1) // 2) / max(1, n))
                tup.append(cmath.rect(0.85, ang))
            candidates.append(tup)
        for _ in range(40):
            tup = [1.0 + 0.0j] + [
                cmath.rect(rng.uniform(0.65, 1.0), rng.uniform(-math.pi, math.pi))
                for _ in range(n - 1)
            ]
            candidates.append(tup)

        for tup in candidates:
            max_ps = max(abs(sum(z**k for z in tup)) for k in range(1, n + 1))
            require(
                max_ps > target,
                f"Normalized {n}-tuple violated strict bound 0.505: max_k |s_k| = {max_ps}",
            )
            if max_ps < min_observed:
                min_observed = max_ps
    return min_observed


def main() -> int:
    t0 = time.monotonic()
    repo_root = Path(__file__).resolve().parents[2]
    sys.setrecursionlimit(20000)

    verify_rational_gates()
    outer_ok, outer_pruned, inner_leaves = replay_certificates(repo_root)
    min_obs = verify_small_n_instances()
    dt = time.monotonic() - t0

    print(
        f"PASS: Turan power-sum bound R_n, C_42 >= 101/200 = 0.505 verified in {dt:.2f}s "
        f"(16 shards + 4 v-complements: outer_ok={outer_ok}, outer_pruned={outer_pruned}, "
        f"inner_leaves={inner_leaves}; small-n min observed={min_obs:.6f} > 0.505)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
