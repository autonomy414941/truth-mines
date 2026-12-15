#!/usr/bin/env python3
"""Independent pure-Python stdlib 136-bit integer fixed-point verifier for Claim 2:
MultiBody53EnergyCert -> standardMaynardConstant 52 > 39968 / 10000 (M_53 > 3.9968).

Zero floating-point arithmetic is used anywhere in the proof: every interval endpoint,
transcendental series (pi, log, exp, sin, cos), Filon moment, complex Euclidean disk power,
and self-certified 16-point Gauss-Legendre Cauchy-disk remainder is computed in exact Python
big-integer fixed-point arithmetic (SCALE = 2^80) with explicit outward floor/ceil rounding.
Compatible with `python3 -E -B -O` (no `assert`, no third-party packages).
"""

from __future__ import annotations

import json
import math
import operator
import sys

SHIFT = 80
SCALE = 1 << SHIFT
MASK_ROUND = SCALE - 1


def fail(msg: str) -> None:
    sys.stderr.write(f"FAIL: {msg}\n")
    sys.exit(1)


def mul_dn(a: int, b: int) -> int:
    return (a * b) >> SHIFT


def mul_up(a: int, b: int) -> int:
    p = a * b
    return -((-p) >> SHIFT)


def div_dn(a: int, b: int) -> int:
    if b <= 0:
        fail("div_dn non-positive denominator")
    return (a << SHIFT) // b


def div_up(a: int, b: int) -> int:
    if b <= 0:
        fail("div_up non-positive denominator")
    return -((-(a << SHIFT)) // b)


def isqrt_up(n: int) -> int:
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def hypot_up(x: int, y: int) -> int:
    return isqrt_up(x * x + y * y)


def iv_int(n: int) -> tuple[int, int]:
    v = n << SHIFT
    return (v, v)


def iv_rat(num: int, den: int) -> tuple[int, int]:
    if den <= 0:
        fail("iv_rat non-positive denominator")
    lo = (num << SHIFT) // den
    hi = -((-(num << SHIFT)) // den)
    return (lo, hi)


def iv_add(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a: tuple[int, int]) -> tuple[int, int]:
    return (-a[1], -a[0])


def iv_mul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    a0, a1 = a
    b0, b1 = b
    p1 = a0 * b0
    p2 = a0 * b1
    p3 = a1 * b0
    p4 = a1 * b1
    lo = min(p1, p2, p3, p4) >> SHIFT
    hi = -((-max(p1, p2, p3, p4)) >> SHIFT)
    return (lo, hi)


def iv_div(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    b0, b1 = b
    if b0 <= 0 <= b1:
        fail("interval division by zero-straddling interval")
    if b0 < 0:
        a = (-a[1], -a[0])
        b0, b1 = -b1, -b0
    a0, a1 = a
    lo = div_dn(a0, b1) if a0 >= 0 else div_dn(a0, b0)
    hi = div_up(a1, b0) if a1 >= 0 else div_up(a1, b1)
    return (lo, hi)


def iv_abs_hi(a: tuple[int, int]) -> int:
    return -a[0] if -a[0] >= a[1] else a[1]


def iv_ball(rad: int) -> tuple[int, int]:
    if rad < 0:
        fail("negative ball radius")
    return (-rad, rad)


def pow_up(base: int, exp: int) -> int:
    res = SCALE
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = mul_up(res, b)
        e >>= 1
        if e > 0:
            b = mul_up(b, b)
    return res


# Exact dyadic 2^-52 quantized 16-point Gauss-Legendre nodes/weights (exact integer sum == 2)
XG_DY52 = (-4455865682148415, -4253987721936088, -3898456360514114, -3402039011981622, -2782667224052828, -2062724189186524, -1268229646355679, -427898303900320, 427898303900320, 1268229646355679, 2062724189186524, 2782667224052828, 3402039011981622, 3898456360514114, 4253987721936088, 4455865682148415)
WG_DY52 = (122283806088969, 280364947212595, 428555837754404, 561278988505991, 673720439490456, 761813237714623, 822372671952898, 853209698650560, 853209698650560, 822372671952898, 761813237714623, 673720439490456, 561278988505991, 428555837754404, 280364947212595, 122283806088969)
N_GAUSS = 16
XG_FP = tuple(v << (SHIFT - 52) for v in XG_DY52)
WG_FP = tuple(v << (SHIFT - 52) for v in WG_DY52)


def build_constants() -> tuple[tuple[int, int], tuple[int, int], list[int]]:
    def atan_inv(q: int) -> tuple[int, int]:
        x = iv_rat(1, q)
        x2 = iv_mul(x, x)
        cur = x
        acc = (0, 0)
        for m in range(22):
            term = iv_div(cur, iv_int(2 * m + 1))
            acc = iv_add(acc, term) if (m % 2 == 0) else iv_sub(acc, term)
            cur = iv_mul(cur, x2)
        return iv_add(acc, iv_ball(iv_abs_hi(cur)))

    pi_iv = iv_mul(iv_int(4), iv_sub(iv_mul(iv_int(4), atan_inv(5)), atan_inv(239)))

    u = iv_rat(1, 3)
    u2 = iv_mul(u, u)
    cur = u
    acc = (0, 0)
    for m in range(30):
        acc = iv_add(acc, iv_div(cur, iv_int(2 * m + 1)))
        cur = iv_mul(cur, u2)
    rem = iv_div(iv_mul(iv_int(2), cur), iv_mul(iv_int(61), iv_sub(iv_int(1), u2)))
    log2_iv = iv_add(iv_mul(iv_int(2), acc), (0, rem[1]))

    scale52 = 1 << 52
    if sum(WG_DY52[8:]) != scale52:
        fail("WG_DY52 half-sum != 2^52")
    for g in range(8):
        if XG_DY52[g] != -XG_DY52[15 - g] or WG_DY52[g] != WG_DY52[15 - g]:
            fail("XG_DY52 / WG_DY52 symmetry violated")
        if not (-scale52 < XG_DY52[g] < scale52 and WG_DY52[g] > 0):
            fail("quadrature node/weight out of bounds")

    defects = [0] * (2 * N_GAUSS)
    for m in range(2, 2 * N_GAUSS, 2):
        denom = (m + 1) * (scale52 ** (m + 1))
        num_exact = 2 * (scale52 ** (m + 1))
        num_quad = 2 * (m + 1) * sum(WG_DY52[8 + g] * (XG_DY52[8 + g] ** m) for g in range(8))
        diff = abs(num_exact - num_quad)
        defects[m] = -((-(diff << SHIFT)) // denom)
    return pi_iv, log2_iv, defects


PI_IV, LOG2_IV, GAUSS_DEFECT = build_constants()
HALF_PI_IV = (PI_IV[0] >> 1, -((-PI_IV[1]) >> 1))


def iv_exp_fp(x_fp: int) -> tuple[int, int]:
    log2_mid = (LOG2_IV[0] + LOG2_IV[1]) >> 1
    k = (x_fp + (log2_mid >> 1)) // log2_mid
    r = iv_sub((x_fp, x_fp), iv_mul(iv_int(k), LOG2_IV))
    cur = (SCALE, SCALE)
    acc = (SCALE, SCALE)
    for n in range(1, 23):
        cur = iv_div(iv_mul(cur, r), iv_int(n))
        acc = iv_add(acc, cur)
    rad = 2 * iv_abs_hi(iv_div(iv_mul(cur, r), iv_int(23)))
    res = iv_add(acc, iv_ball(rad))
    if k >= 0:
        return (res[0] << k, res[1] << k)
    sh = -k
    return (res[0] >> sh, -((-res[1]) >> sh))


def iv_log_1p_fp(ax_fp: int) -> tuple[int, int]:
    if ax_fp < 0:
        fail("iv_log_1p_fp negative")
    if ax_fp == 0:
        return (0, 0)
    z = SCALE + ax_fp
    k = 0
    thresh = (141421356237 * SCALE) // 100000000000
    tmp = z
    while tmp > thresh:
        tmp >>= 1
        k += 1
    w_lo = z >> k
    w_hi = -((-z) >> k)
    w = (w_lo, w_hi)
    u = iv_div(iv_sub(w, (SCALE, SCALE)), iv_add(w, (SCALE, SCALE)))
    u2 = iv_mul(u, u)
    cur = u
    acc = (0, 0)
    for m in range(19):
        acc = iv_add(acc, iv_div(cur, iv_int(2 * m + 1)))
        cur = iv_mul(cur, u2)
    um = iv_abs_hi(u)
    denom = iv_sub((SCALE, SCALE), iv_mul((um, um), (um, um)))
    rem = iv_div(iv_mul(iv_int(2), (0, iv_abs_hi(cur))), iv_mul(iv_int(39), denom))
    return iv_add(iv_add(iv_mul(iv_int(k), LOG2_IV), iv_mul(iv_int(2), acc)), iv_ball(rem[1]))


def iv_sincos_fp(x_fp: int) -> tuple[tuple[int, int], tuple[int, int]]:
    hpi_mid = (HALF_PI_IV[0] + HALF_PI_IV[1]) >> 1
    q = (x_fp + (hpi_mid >> 1)) // hpi_mid
    r = iv_sub((x_fp, x_fp), iv_mul(iv_int(q), HALF_PI_IV))
    if iv_abs_hi(r) > (9 * SCALE) // 10:
        fail("sincos range reduction exceeded 0.9")
    r2 = iv_mul(r, r)
    s_cur = r
    s_acc = r
    c_cur = (SCALE, SCALE)
    c_acc = (SCALE, SCALE)
    for m in range(1, 13):
        s_cur = iv_neg(iv_div(iv_mul(s_cur, r2), iv_int((2 * m) * (2 * m + 1))))
        s_acc = iv_add(s_acc, s_cur)
        c_cur = iv_neg(iv_div(iv_mul(c_cur, r2), iv_int((2 * m - 1) * (2 * m))))
        c_acc = iv_add(c_acc, c_cur)
    sr = iv_add(s_acc, iv_ball(iv_abs_hi(s_cur)))
    cr = iv_add(c_acc, iv_ball(iv_abs_hi(c_cur)))
    mod = q & 3
    if mod == 0:
        return sr, cr
    if mod == 1:
        return cr, iv_neg(sr)
    if mod == 2:
        return iv_neg(sr), iv_neg(cr)
    return iv_neg(cr), sr


def civ_add(a, b):
    return (iv_add(a[0], b[0]), iv_add(a[1], b[1]))


def civ_sub(a, b):
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]))


def civ_mul(a, b):
    return (
        iv_sub(iv_mul(a[0], b[0]), iv_mul(a[1], b[1])),
        iv_add(iv_mul(a[0], b[1]), iv_mul(a[1], b[0])),
    )


def civ_scale(a, s):
    return (iv_mul(a[0], s), iv_mul(a[1], s))


def cdisk_from_civ(a) -> tuple[int, int, int]:
    cre = (a[0][0] + a[0][1]) >> 1
    cim = (a[1][0] + a[1][1]) >> 1
    dre = max(cre - a[0][0], a[0][1] - cre)
    dim = max(cim - a[1][0], a[1][1] - cim)
    return (cre, cim, hypot_up(dre, dim))


def civ_from_cdisk(d: tuple[int, int, int]):
    cre, cim, rad = d
    return ((cre - rad, cre + rad), (cim - rad, cim + rad))


def cdisk_mul(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
    are, aim, ar = a
    bre, bim, br = b
    pre = iv_sub(iv_mul((are, are), (bre, bre)), iv_mul((aim, aim), (bim, bim)))
    pim = iv_add(iv_mul((are, are), (bim, bim)), iv_mul((aim, aim), (bre, bre)))
    cre, cim, brad = cdisk_from_civ((pre, pim))
    ma = hypot_up(abs(are), abs(aim))
    mb = hypot_up(abs(bre), abs(bim))
    extra = mul_up(ma, br) + mul_up(mb, ar) + mul_up(ar, br)
    return (cre, cim, brad + extra)


def cdisk_pow(base: tuple[int, int, int], exp: int) -> tuple[int, int, int]:
    res = (SCALE, 0, 0)
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = cdisk_mul(res, b)
        e >>= 1
        if e > 0:
            b = cdisk_mul(b, b)
    return res


P_T = 16


def tjet_zero():
    return ([(0, 0)] * P_T, 0)


def tjet_add(a, b):
    return ([iv_add(x, y) for x, y in zip(a[0], b[0])], a[1] + b[1])


def tjet_sub(a, b):
    return ([iv_sub(x, y) for x, y in zip(a[0], b[0])], a[1] + b[1])


def tjet_scale(a, s):
    sa = iv_abs_hi(s)
    return ([iv_mul(x, s) for x in a[0]], mul_up(a[1], sa))


def tjet_mul(a, b):
    ac, ar = a
    bc, br = b
    am = [(x[0] + x[1]) >> 1 for x in ac]
    bm = [(x[0] + x[1]) >> 1 for x in bc]
    arad = [m - x[0] if m - x[0] >= x[1] - m else x[1] - m for m, x in zip(am, ac)]
    brad = [m - x[0] if m - x[0] >= x[1] - m else x[1] - m for m, x in zip(bm, bc)]
    aam = [abs(m) for m in am]
    ca = [m + r for m, r in zip(aam, arad)]
    cb = [abs(m) + r for m, r in zip(bm, brad)]
    nz_a = [p for p in range(P_T) if ca[p]]
    nz_b = [q for q in range(P_T) if cb[q]]
    s_mid = [0] * P_T
    s_err = [0] * P_T
    trunc_raw = 0
    for p in nz_a:
        amp = am[p]
        aamp = aam[p]
        arp = arad[p]
        cap = ca[p]
        lim = P_T - p
        for q in nz_b:
            if q < lim:
                pq = p + q
                s_mid[pq] += amp * bm[q]
                s_err[pq] += aamp * brad[q] + arp * cb[q]
            else:
                trunc_raw += cap * cb[q]
    out = [((s_mid[k] - s_err[k]) >> SHIFT, -((-(s_mid[k] + s_err[k])) >> SHIFT)) for k in range(P_T)]
    na = sum(ca)
    nb = sum(cb)
    rad = (-((-trunc_raw) >> SHIFT)) + mul_up(ar, nb + br) + mul_up(br, na)
    return (out, rad)


def tjet_integrate_from_left(f, ht_fp: int, val_left):
    fc, fr = f
    out = [(0, 0)] * P_T
    ht_iv = (ht_fp, ht_fp)
    const_acc = val_left
    extra_rad = 0
    for p in range(P_T):
        coeff = iv_div(iv_mul(ht_iv, fc[p]), iv_int(p + 1))
        if (p + 1) % 2 == 0:
            const_acc = iv_sub(const_acc, coeff)
        else:
            const_acc = iv_add(const_acc, coeff)
        if p + 1 < P_T:
            out[p + 1] = coeff
        else:
            extra_rad += iv_abs_hi(coeff)
    out[0] = const_acc
    rem_int = 2 * mul_up(ht_fp, fr)
    val_right = val_left
    for m in range(0, P_T, 2):
        val_right = iv_add(val_right, iv_mul(iv_mul(ht_iv, fc[m]), iv_rat(2, m + 1)))
    val_right = iv_add(val_right, iv_ball(rem_int))
    return (out, extra_rad + rem_int), val_right


def filon_moments_fp(theta_fp: int):
    thresh = (350 * SCALE) // 100
    if abs(theta_fp) <= thresh:
        th_iv = (theta_fp, theta_fp)
        th_pf = [(SCALE, SCALE)] * 39
        for n in range(1, 39):
            th_pf[n] = iv_div(iv_mul(th_pf[n - 1], th_iv), iv_int(n))
        rem_b = 2 * iv_abs_hi(th_pf[38])
        M = []
        for p in range(P_T):
            re = (0, 0)
            im = (0, 0)
            for n in range(p & 1, 38, 2):
                term = iv_mul(th_pf[n], iv_rat(2, p + n + 1))
                mod = n & 3
                if mod == 0:
                    re = iv_add(re, term)
                elif mod == 1:
                    im = iv_sub(im, term)
                elif mod == 2:
                    re = iv_sub(re, term)
                else:
                    im = iv_add(im, term)
            M.append((iv_add(re, iv_ball(rem_b)), iv_add(im, iv_ball(rem_b))))
        return M
    s_th, c_th = iv_sincos_fp(theta_fp)
    inv_th = iv_div((SCALE, SCALE), (theta_fp, theta_fp))
    e_minus = (c_th, iv_neg(s_th))
    e_plus = (c_th, s_th)
    M = [(iv_mul(iv_mul(iv_int(2), s_th), inv_th), (0, 0))]
    for p in range(1, P_T):
        bnd = civ_sub(e_minus, e_plus) if (p % 2 == 0) else civ_add(e_minus, e_plus)
        inside = civ_sub(bnd, civ_scale(M[p - 1], iv_int(p)))
        M.append((iv_mul(iv_neg(inside[1]), inv_th), iv_mul(inside[0], inv_th)))
    return M


def set_partitions_blocks(modes: tuple[int, ...]) -> dict[tuple[int, tuple[tuple[int, ...], ...]], int]:
    R = len(modes)
    if R == 0:
        return {(0, ()): 1}
    res: dict[tuple[int, tuple[tuple[int, ...], ...]], int] = {}
    blocks: list[list[int]] = []

    def rec(idx: int) -> None:
        if idx == R:
            sb = tuple(sorted(tuple(sorted(b)) for b in blocks))
            key = (len(sb), sb)
            res[key] = res.get(key, 0) + 1
            return
        v = modes[idx]
        for b in blocks:
            b.append(v)
            rec(idx + 1)
            b.pop()
        blocks.append([v])
        rec(idx + 1)
        blocks.pop()

    rec(0)
    return res


def enclose_bromwich_fp(
    k: int,
    A_int: int,
    coeff_den: int,
    mu_map: dict[int, int],
    cterms: list[tuple[int, tuple[int, ...], int]],
    sigma_q4: int,
    S_int: int,
) -> tuple[tuple[int, int], tuple[int, int]]:
    sigma_fp = (sigma_q4 << SHIFT) // 4
    R_disk_fp = (39 << SHIFT) // 16
    sigma_min_fp = sigma_fp - R_disk_fp
    if sigma_min_fp < (3 << (SHIFT - 1)):
        fail("sigma_min < 1.5")
    S2_int = S_int * S_int
    S2_fp = S2_int << SHIFT
    S2_iv = (S2_fp, S2_fp)
    A_iv = iv_int(A_int)
    T_max_int = 22
    T_max_fp = T_max_int << SHIFT
    for mv in mu_map.values():
        if mv < 0 or mv > k:
            fail("mu_map entry outside [0, k]")
    Y_max_int = 445 if k >= 20 else 160

    max_d = max(t[0] for t in cterms)
    max_sum_m = max((sum(t[1]) for t in cterms), default=0)
    max_R = max((len(t[1]) for t in cterms), default=0)
    max_q = 2 + 2 * max_sum_m
    max_q_K = 1 + max_sum_m

    F2_groups: dict[tuple[int, tuple[int, ...]], int] = {}
    for i, ti in enumerate(cterms):
        for j in range(i, len(cterms)):
            tj = cterms[j]
            w = ti[2] * tj[2] * (1 if i == j else 2)
            mc = tuple(sorted(ti[1] + tj[1]))
            key = (ti[0] + tj[0], mc)
            F2_groups[key] = F2_groups.get(key, 0) + w

    M0_by_rem: dict[tuple[int, ...], dict[tuple[int, tuple[int, ...]], int]] = {}
    for d, modes, num in cterms:
        R = len(modes)
        for mask in range(1 << R):
            b0 = []
            rem = []
            for r in range(R):
                if (mask >> r) & 1:
                    b0.append(modes[r])
                else:
                    rem.append(modes[r])
            b0_t = tuple(sorted(b0))
            rem_t = tuple(sorted(rem))
            sub = M0_by_rem.setdefault(rem_t, {})
            sub[(d, b0_t)] = sub.get((d, b0_t), 0) + num

    rem_list = sorted(M0_by_rem.keys())
    n_rem = len(rem_list)

    rem_pair_groups: dict[tuple[int, ...], list[tuple[int, int, int]]] = {}
    for a in range(n_rem):
        for b in range(a, n_rem):
            mc = tuple(sorted(rem_list[a] + rem_list[b]))
            rem_pair_groups.setdefault(mc, []).append((a, b, 1 if a == b else 2))
    J_mc_list = sorted(rem_pair_groups.keys())
    n_Jmc = len(J_mc_list)

    block_set: set[tuple[int, ...]] = {()}
    Rk_parts = {}
    Rkm1_parts = {}
    for (_, mc) in F2_groups:
        if mc not in Rk_parts:
            sp = set_partitions_blocks(mc)
            for (_, sb) in sp:
                for b in sb:
                    block_set.add(b)
            Rk_parts[mc] = sp
    for mc in J_mc_list:
        if mc not in Rkm1_parts:
            sp = set_partitions_blocks(mc)
            for (_, sb) in sp:
                for b in sb:
                    block_set.add(b)
            Rkm1_parts[mc] = sp

    blocks_vec = sorted(block_set)
    block_id = {b: i for i, b in enumerate(blocks_vec)}

    block_u_poly = []
    for b in blocks_vec:
        poly: dict[int, tuple[int, int]] = {2: (SCALE, SCALE)}
        for m in b:
            alpha = iv_rat(mu_map.get(m, 0), k)
            nxt: dict[int, tuple[int, int]] = {}
            for deg, c in poly.items():
                nxt[deg + m] = iv_add(nxt.get(deg + m, (0, 0)), c)
                nxt[deg] = iv_sub(nxt.get(deg, (0, 0)), iv_mul(c, alpha))
            poly = nxt
        block_u_poly.append(sorted(poly.items()))

    inv_cden = iv_rat(1, coeff_den)
    inv_cden2 = iv_mul(inv_cden, inv_cden)
    Ka_expansion = []
    for a in range(n_rem):
        dq_map: dict[tuple[int, int], tuple[int, int]] = {}
        for (d, b0), num in M0_by_rem[rem_list[a]].items():
            base_c = iv_rat(num, coeff_den)
            poly = {1: base_c}
            for m in b0:
                alpha = iv_rat(mu_map.get(m, 0), k)
                nxt = {}
                for deg, c in poly.items():
                    nxt[deg + m] = iv_add(nxt.get(deg + m, (0, 0)), c)
                    nxt[deg] = iv_sub(nxt.get(deg, (0, 0)), iv_mul(c, alpha))
                poly = nxt
            for q, c in poly.items():
                dq_map[(d, q)] = iv_add(dq_map.get((d, q), (0, 0)), c)
        Ka_expansion.append([(d, q, c) for (d, q), c in sorted(dq_map.items())])

    t_panels: list[tuple[int, int]] = []
    cur_fp = 0
    inv_A_approx = SCALE // A_int
    lim_sig = ((60 * SCALE) // 100) * SCALE // sigma_fp
    lim_cap = (16 * SCALE) // 100
    min_ht_fp = 1 << (SHIFT - 14)
    while cur_fp < T_max_fp:
        rem_fp = T_max_fp - cur_fp
        w1 = (21 * (cur_fp + inv_A_approx)) // 100
        max_ht = min(w1, lim_sig, lim_cap, rem_fp) >> 1
        if max_ht < min_ht_fp:
            ht_fp = rem_fp >> 1
        else:
            b = max_ht.bit_length() - 1
            ht_fp = 1 << b
            while ht_fp > min_ht_fp and cur_fp + (ht_fp << 1) > T_max_fp:
                ht_fp >>= 1
        if ht_fp <= 0:
            fail("non-positive ht_fp")
        t_panels.append((cur_fp + ht_fp, ht_fp))
        cur_fp += ht_fp << 1
    Nt = len(t_panels)

    n_phi = max_q - 1
    n_funcs = n_phi + n_Jmc
    Ntot = Nt * P_T
    t_coeffs = [[(0, 0)] * Ntot for _ in range(n_funcs)]
    t_err_sum = [0] * n_funcs
    block_disk_bound = [0] * len(blocks_vec)
    Wmc_disk_bound = [0] * n_Jmc

    K_left = [[(0, 0)] * (max_q_K + 1) for _ in range(max_d + 1)]
    top_q = max(max_q, max_q_K)

    for m_idx, (t0_fp, ht_fp) in enumerate(t_panels):
        t0_iv = (t0_fp, t0_fp)
        ht_iv = (ht_fp, ht_fp)
        tL_fp = t0_fp - ht_fp
        tR_fp = t0_fp + ht_fp

        jet_t_c = [(0, 0)] * P_T
        jet_t_c[0] = t0_iv
        jet_t_c[1] = ht_iv
        jet_t = (jet_t_c, 0)

        if ((sigma_fp * t0_fp) & MASK_ROUND) != 0 or ((sigma_fp * ht_fp) & MASK_ROUND) != 0:
            fail("non-exact dyadic sigma*t0 or sigma*ht")
        e_base = iv_exp_fp(-((sigma_fp * t0_fp) >> SHIFT))
        neg_sh_fp = -((sigma_fp * ht_fp) >> SHIFT)
        neg_sh = (neg_sh_fp, neg_sh_fp)
        jet_exp_c = [(0, 0)] * P_T
        sh_pow = (SCALE, SCALE)
        for p in range(P_T):
            jet_exp_c[p] = iv_mul(e_base, sh_pow)
            sh_pow = iv_div(iv_mul(sh_pow, neg_sh), iv_int(p + 1))
        jet_exp_rad = mul_up(iv_abs_hi(iv_mul(e_base, sh_pow)), iv_exp_fp(-neg_sh_fp)[1])
        jet_exp = (jet_exp_c, jet_exp_rad)

        u0 = iv_div((SCALE, SCALE), (SCALE + A_int * t0_fp, SCALE + A_int * t0_fp))
        ratio = iv_neg(iv_mul((A_int * ht_fp, A_int * ht_fp), u0))
        r_abs = iv_abs_hi(ratio)
        if r_abs >= (SCALE >> 1):
            fail("t-panel ratio >= 0.5")
        jet_u_c = [(0, 0)] * P_T
        r_pow = (SCALE, SCALE)
        for p in range(P_T):
            jet_u_c[p] = iv_mul(u0, r_pow)
            r_pow = iv_mul(r_pow, ratio)
        jet_u_rad = div_up(iv_abs_hi(iv_mul(u0, r_pow)), SCALE - r_abs)
        jet_u = (jet_u_c, jet_u_rad)

        jet_u_pow = [tjet_zero()] * (top_q + 1)
        jet_u_pow[1] = jet_u
        for q in range(2, top_q + 1):
            jet_u_pow[q] = tjet_mul(jet_u_pow[q - 1], jet_u)

        jet_K = [[tjet_zero() for _ in range(max_q_K + 1)] for _ in range(max_d + 1)]
        if A_int * tL_fp < (4 * SCALE) // 5:
            for q in range(1, max_q_K + 1):
                k0_jet, k0_r = tjet_integrate_from_left(jet_u_pow[q], ht_fp, K_left[0][q])
                jet_K[0][q] = k0_jet
                K_left[0][q] = k0_r
                for d in range(1, max_d + 1):
                    sp = tjet_scale(jet_K[d - 1][q], iv_int(d))
                    kd_jet, kd_r = tjet_integrate_from_left(sp, ht_fp, K_left[d][q])
                    jet_K[d][q] = kd_jet
                    K_left[d][q] = kd_r
        else:
            j1_c = [(0, 0)] * P_T
            j1_c[0] = (SCALE + A_int * t0_fp, SCALE + A_int * t0_fp)
            j1_c[1] = (A_int * ht_fp, A_int * ht_fp)
            jet_1_At = (j1_c, 0)
            t_pow = jet_t
            for d in range(max_d + 1):
                jet_K[d][0] = tjet_scale(t_pow, iv_rat(1, d + 1))
                if d < max_d:
                    t_pow = tjet_mul(t_pow, jet_t)
            jlog_c = [(0, 0)] * P_T
            jlog_c[0] = iv_log_1p_fp(A_int * t0_fp)
            rp = ratio
            for p in range(1, P_T):
                jlog_c[p] = iv_neg(iv_div(rp, iv_int(p)))
                rp = iv_mul(rp, ratio)
            jlog_rad = div_up(iv_abs_hi(rp), P_T * (SCALE - r_abs))
            inv_A = iv_rat(1, A_int)
            jet_K[0][1] = tjet_scale((jlog_c, jlog_rad), inv_A)
            one_c = [(0, 0)] * P_T
            one_c[0] = (SCALE, SCALE)
            one_jet = (one_c, 0)
            for q in range(2, max_q_K + 1):
                jet_K[0][q] = tjet_scale(tjet_sub(one_jet, jet_u_pow[q - 1]), iv_rat(1, (q - 1) * A_int))
            for d in range(1, max_d + 1):
                for q in range(1, max_q_K + 1):
                    jet_K[d][q] = tjet_scale(
                        tjet_sub(tjet_mul(jet_1_At, jet_K[d - 1][q]), jet_K[d - 1][q - 1]),
                        inv_A,
                    )

        w0 = tjet_scale(jet_exp, S2_iv)
        base_off = m_idx * P_T
        for q in range(2, max_q + 1):
            fid = q - 2
            fj = tjet_mul(w0, jet_u_pow[q])
            tc = t_coeffs[fid]
            for p in range(P_T):
                tc[base_off + p] = fj[0][p]
            t_err_sum[fid] += 2 * mul_up(ht_fp, fj[1])

        jet_Ka = [tjet_zero() for _ in range(n_rem)]
        for a in range(n_rem):
            acc = jet_Ka[a]
            for d, q, c in Ka_expansion[a]:
                acc = tjet_add(acc, tjet_scale(jet_K[d][q], c))
            jet_Ka[a] = acc

        e_smin_hi = iv_exp_fp(-((sigma_min_fp * tL_fp) >> SHIFT))[1]
        u_box = iv_div((SCALE, SCALE), (SCALE + A_int * tL_fp, SCALE + A_int * tR_fp))
        u2_int = iv_div(
            (2 * ht_fp, 2 * ht_fp),
            iv_mul((SCALE + A_int * tL_fp, SCALE + A_int * tL_fp), (SCALE + A_int * tR_fp, SCALE + A_int * tR_fp)),
        )
        for bi, blk in enumerate(blocks_vec):
            prod_hi = u2_int[1]
            for mm in blk:
                um = u_box
                for _ in range(1, mm):
                    um = iv_mul(um, u_box)
                diff = iv_sub(um, iv_rat(mu_map.get(mm, 0), k))
                prod_hi = mul_up(prod_hi, iv_abs_hi(diff))
            block_disk_bound[bi] += mul_up(S2_int * e_smin_hi, prod_hi)

        for mc_i, mc_key in enumerate(J_mc_list):
            w_mc = tjet_zero()
            for a, b, mult in rem_pair_groups[mc_key]:
                prod = tjet_mul(jet_Ka[a], jet_Ka[b])
                if mult == 2:
                    prod = tjet_scale(prod, iv_int(2))
                w_mc = tjet_add(w_mc, prod)
            fid = n_phi + mc_i
            fj = tjet_mul(w0, w_mc)
            tc = t_coeffs[fid]
            for p in range(P_T):
                tc[base_off + p] = fj[0][p]
            t_err_sum[fid] += 2 * mul_up(ht_fp, fj[1])

            wmc_sup = w_mc[1] + sum(iv_abs_hi(x) for x in w_mc[0])
            Wmc_disk_bound[mc_i] += 2 * mul_up(ht_fp, mul_up(S2_int * e_smin_hi, wmc_sup))

    e_tail_q = iv_exp_fp(-((sigma_fp * (T_max_fp >> 2)) >> SHIFT))[1]
    e_tail_h = mul_up(e_tail_q, e_tail_q)
    e_tail = mul_up(e_tail_h, e_tail_h)
    e_tail_min_q = iv_exp_fp(-((sigma_min_fp * (T_max_fp >> 2)) >> SHIFT))[1]
    e_tail_min = mul_up(mul_up(e_tail_min_q, e_tail_min_q), mul_up(e_tail_min_q, e_tail_min_q))
    one_p_AT = 1 + A_int * T_max_int
    for q in range(2, max_q + 1):
        t_err_sum[q - 2] += div_up(S2_int * e_tail, sigma_fp * (one_p_AT ** q))
    for bi in range(len(blocks_vec)):
        block_disk_bound[bi] += div_up(S2_int * e_tail_min, sigma_min_fp * (one_p_AT ** 2))

    Ka_by_d = [[0] * (max_d + 1) for _ in range(n_rem)]
    dKa_by_d = [[0] * (max_d + 1) for _ in range(n_rem)]
    for a in range(n_rem):
        for d, q, c in Ka_expansion[a]:
            ca = iv_abs_hi(c)
            Ka_by_d[a][d] += -((-ca) // (d + 1))
            dKa_by_d[a][d] += ca
    M_deg = 2 * max_d + 2
    if M_deg > 10 or T_max_int < M_deg:
        fail("M_deg > 10 or T_max < M_deg")
    e_minus_M_hi = iv_exp_fp(-(M_deg << SHIFT))[1]
    max_LM_ehalf = ((2 * M_deg) ** M_deg) * e_minus_M_hi
    smin_m_half = sigma_min_fp - (SCALE >> 1)
    e_smin_q = iv_exp_fp(-((smin_m_half * (T_max_fp >> 2)) >> SHIFT))[1]
    TM_e_tail = mul_up(mul_up((T_max_int ** M_deg) * e_tail_q, e_tail_q), e_tail_h)
    LM_e_smin = mul_up(mul_up(mul_up(max_LM_ehalf, e_smin_q), e_smin_q), mul_up(e_smin_q, e_smin_q))
    for mc_i, mc_key in enumerate(J_mc_list):
        s_fp = 0
        for a, b, mult in rem_pair_groups[mc_key]:
            ca = sum(Ka_by_d[a])
            cb = sum(Ka_by_d[b])
            s_fp += mult * mul_up(ca, cb)
        t_err_sum[n_phi + mc_i] += div_up(S2_int * mul_up(s_fp, TM_e_tail), sigma_fp - SCALE)
        Wmc_disk_bound[mc_i] += div_up(S2_int * mul_up(s_fp, LM_e_smin), smin_m_half)

    Wmc_ibp_const = [0] * n_Jmc
    Wmc_ibp_disk = [0] * n_Jmc
    for mc_i, mc_key in enumerate(J_mc_list):
        c_ibp = 0
        c_disk = 0
        for a, b, mult in rem_pair_groups[mc_key]:
            for d1 in range(max_d + 1):
                for d2 in range(max_d + 1):
                    degL = d1 + d2 + 1
                    coeffL = mult * (
                        mul_up(dKa_by_d[a][d1], Ka_by_d[b][d2]) + mul_up(Ka_by_d[a][d1], dKa_by_d[b][d2])
                    )
                    fact = math.factorial(degL)
                    num_fp = S2_int * fact * coeffL
                    c_ibp += div_up(num_fp, (sigma_fp ** (degL + 1)) >> (SHIFT * degL))
                    c_disk += div_up(num_fp, (sigma_min_fp ** (degL + 1)) >> (SHIFT * degL))
        Wmc_ibp_const[mc_i] = c_ibp
        Wmc_ibp_disk[mc_i] = c_disk

    def ffact(n: int, p: int) -> int:
        v = 1
        for i in range(p):
            v *= (n - i)
        return v

    Rk_mc_id = {}
    Rk_compiled = []
    for mc, sp in sorted(Rk_parts.items()):
        Rk_mc_id[mc] = len(Rk_compiled)
        tsp = []
        for (p, sb), mult in sorted(sp.items()):
            if p <= k:
                tsp.append((p, mult * ffact(k, p), tuple(block_id[b] for b in sb)))
        Rk_compiled.append(tsp)
    n_Rk = len(Rk_compiled)

    Rkm1_compiled = []
    for mc in J_mc_list:
        tsp = []
        for (p, sb), mult in sorted(Rkm1_parts[mc].items()):
            if p <= k - 1:
                tsp.append((p, mult * ffact(k - 1, p), tuple(block_id[b] for b in sb)))
        Rkm1_compiled.append(tsp)

    F2_compiled = []
    for (D, mc), w_int in sorted(F2_groups.items()):
        F2_compiled.append((D, Rk_mc_id[mc], iv_mul(iv_int(w_int), inv_cden2)))

    bids_to_uid: dict[tuple[int, ...], int] = {(): 0}
    uid_dag: list[tuple[int, int]] = [(-1, -1)]

    def intern_bids(bids: tuple[int, ...]) -> int:
        uid = bids_to_uid.get(bids)
        if uid is not None:
            return uid
        p_uid = intern_bids(bids[:-1])
        uid = len(uid_dag)
        uid_dag.append((p_uid, bids[-1]))
        bids_to_uid[bids] = uid
        return uid

    Rk_fast = []
    for tsp in Rk_compiled:
        Rk_fast.append([(p, c_int, intern_bids(bids)) for p, c_int, bids in tsp])
    Rkm1_fast = []
    for tsp in Rkm1_compiled:
        Rkm1_fast.append([(p, c_int, intern_bids(bids)) for p, c_int, bids in tsp])
    n_uids = len(uid_dag)

    block_l1 = [sum(iv_abs_hi(c) for _, c in poly) for poly in block_u_poly]

    PRUNE_PHI = 1 << (SHIFT - 52)
    PRUNE_WMC = 1 << (SHIFT - 46)
    sparse_funcs = []
    for fid in range(n_funcs):
        thresh = PRUNE_PHI if fid < n_phi else PRUNE_WMC
        idxs = []
        mids = []
        sum_2ht_rad = 0
        sum_cabs = 0
        tc = t_coeffs[fid]
        for m_idx, (_, ht_fp) in enumerate(t_panels):
            bo = m_idx * P_T
            for p in range(P_T):
                idx = bo + p
                lo, hi = tc[idx]
                if lo == 0 and hi == 0:
                    continue
                ah = -lo if -lo >= hi else hi
                if ah <= thresh:
                    t_err_sum[fid] += 3 * mul_up(ht_fp, ah)
                    continue
                mid = (lo + hi) >> 1
                rad = max(mid - lo, hi - mid)
                idxs.append(idx)
                mids.append(mid)
                sum_2ht_rad += 3 * mul_up(ht_fp, rad)
                sum_cabs += abs(mid) + rad
        ig = operator.itemgetter(*idxs) if len(idxs) > 1 else (idxs[0] if len(idxs) == 1 else None)
        sparse_funcs.append((len(idxs), ig, tuple(mids), sum_2ht_rad, sum_cabs))

    y_panels: list[tuple[int, int]] = []
    if k >= 20:
        for i in range(140):
            y_panels.append((((10 * i + 5) << SHIFT) // 8, (5 << SHIFT) // 8))
        for i in range(40):
            y_panels.append(((175 << SHIFT) + ((6 * i + 3) << SHIFT) // 4, (3 << SHIFT) // 4))
        for i in range(105):
            y_panels.append(((235 + 2 * i + 1) << SHIFT, SCALE))
    else:
        for i in range(64):
            y_panels.append((((10 * i + 5) << SHIFT) // 4, (5 << SHIFT) // 4))

    e_sigma = iv_exp_fp(sigma_fp)
    e_sigma_plus_R_hi = iv_exp_fp(sigma_fp + R_disk_fp)[1]
    max_p = 2 * max_R

    total_I = (0, 0)
    total_J0 = (0, 0)

    f_re_mid = [0] * Ntot
    f_im_mid = [0] * Ntot

    empty_bid = block_id[()]
    _mul = operator.mul

    for y0_fp, hy_fp in y_panels:
        hr_hi = div_up(hy_fp, R_disk_fp)
        if hr_hi >= (9 * SCALE) // 10:
            fail("hy / R_disk >= 0.9")
        cauchy_factor = 0
        hr_p = SCALE
        for m in range(2 * N_GAUSS):
            if GAUSS_DEFECT[m] > 0:
                cauchy_factor += mul_up(GAUSS_DEFECT[m], hr_p)
            hr_p = mul_up(hr_p, hr_hi)
        hr_sq = mul_up(hr_hi, hr_hi)
        cauchy_factor += div_up(4 * hr_p, SCALE - hr_sq)

        y_disk_min = max(0, y0_fp - R_disk_fp)
        z_disk_min_lo = math.isqrt(sigma_min_fp * sigma_min_fp + y_disk_min * y_disk_min)
        if z_disk_min_lo <= 0:
            fail("z_disk_min_lo <= 0")

        blk_M = [0] * len(blocks_vec)
        for bi in range(len(blocks_vec)):
            bnd = block_disk_bound[bi]
            if y_disk_min > SCALE:
                cand = mul_up(block_l1[bi], div_up(S2_fp, y_disk_min))
                if cand < bnd:
                    bnd = cand
            blk_M[bi] = bnd

        p2_M = blk_M[empty_bid]
        p2k_M = [pow_up(p2_M, k - p) if k - p >= 0 else 0 for p in range(max_p + 1)]
        p2km1_M = [pow_up(p2_M, k - 1 - p) if k - 1 - p >= 0 else 0 for p in range(max_p + 1)]

        Rk_M = [0] * n_Rk
        for rid, tsp in enumerate(Rk_compiled):
            acc = 0
            for p, c_int, bids in tsp:
                t_val = c_int * p2k_M[p]
                for bid in bids:
                    t_val = mul_up(t_val, blk_M[bid])
                acc += t_val
            Rk_M[rid] = acc

        GI_M = 0
        for D, rid, wt in F2_compiled:
            df = math.factorial(D)
            z_pow_lo = (z_disk_min_lo ** (D + 1)) >> (SHIFT * D)
            term = mul_up(iv_abs_hi(wt), mul_up(div_up(df << SHIFT, z_pow_lo), Rk_M[rid]))
            GI_M += term

        GJ_M = 0
        for mc_i, tsp in enumerate(Rkm1_compiled):
            acc = 0
            for p, c_int, bids in tsp:
                t_val = c_int * p2km1_M[p]
                for bid in bids:
                    t_val = mul_up(t_val, blk_M[bid])
                acc += t_val
            wb = Wmc_disk_bound[mc_i]
            if y_disk_min > SCALE:
                cand = div_up(Wmc_ibp_disk[mc_i], y_disk_min)
                if cand < wb:
                    wb = cand
            GJ_M += mul_up(wb, acc)

        panel_rem_I = mul_up(mul_up(hy_fp, cauchy_factor), mul_up(e_sigma_plus_R_hi, GI_M))
        panel_rem_J0 = mul_up(mul_up(hy_fp, cauchy_factor), mul_up(e_sigma_plus_R_hi, GJ_M))

        panel_I = (0, 0)
        panel_J0 = (0, 0)

        for g in range(N_GAUSS):
            if ((hy_fp * XG_FP[g]) & MASK_ROUND) != 0:
                fail("non-exact dyadic yg_fp")
            yg_fp = y0_fp + ((hy_fp * XG_FP[g]) >> SHIFT)
            max_fr_rad = 0
            max_fi_rad = 0
            fm_cache = {}
            step_cache = {}
            prev_t0 = None
            prev_ht = None
            cur_phase = None
            step_cnt = 0
            for m_idx, (t0_fp, ht_fp) in enumerate(t_panels):
                fm_entry = fm_cache.get(ht_fp)
                if fm_entry is None:
                    yh_prod = yg_fp * ht_fp
                    yh_fp = yh_prod >> SHIFT
                    fm_raw = filon_moments_fp(yh_fp)
                    yh_slack = 2 if (yh_prod & MASK_ROUND) != 0 else 0
                    if yh_slack:
                        fm_raw = [((a[0] - yh_slack, a[1] + yh_slack), (b[0] - yh_slack, b[1] + yh_slack)) for (a, b) in fm_raw]
                    fm_rm = []
                    fm_im = []
                    fm_mrad = 0
                    fm_mabs = 0
                    for (ra, rb) in fm_raw:
                        r0 = mul_dn(ra[0], ht_fp); r1 = mul_up(ra[1], ht_fp)
                        i0 = mul_dn(rb[0], ht_fp); i1 = mul_up(rb[1], ht_fp)
                        rm = (r0 + r1) >> 1; rr_ = max(rm - r0, r1 - rm)
                        im_ = (i0 + i1) >> 1; ir_ = max(im_ - i0, i1 - im_)
                        fm_rm.append(rm); fm_im.append(im_)
                        if rr_ > fm_mrad: fm_mrad = rr_
                        if ir_ > fm_mrad: fm_mrad = ir_
                        ab = abs(rm) + abs(im_) + rr_ + ir_
                        if ab > fm_mabs: fm_mabs = ab
                    fm_entry = (tuple(fm_rm), tuple(fm_im), fm_mrad, fm_mabs)
                    fm_cache[ht_fp] = fm_entry
                    d_prod = yg_fp * (ht_fp << 1)
                    d_fp = d_prod >> SHIFT
                    sd, cd = iv_sincos_fp(d_fp)
                    if (d_prod & MASK_ROUND) != 0:
                        sd = (sd[0] - 1, sd[1] + 1)
                        cd = (cd[0] - 1, cd[1] + 1)
                    step_cache[ht_fp] = (cd, iv_neg(sd))

                if prev_ht == ht_fp and prev_t0 + (ht_fp << 1) == t0_fp and step_cnt < 16:
                    cur_phase = civ_mul(cur_phase, step_cache[ht_fp])
                    step_cnt += 1
                else:
                    yt_prod = yg_fp * t0_fp
                    yt_fp = yt_prod >> SHIFT
                    s_yt, c_yt = iv_sincos_fp(yt_fp)
                    if (yt_prod & MASK_ROUND) != 0:
                        s_yt = (s_yt[0] - 1, s_yt[1] + 1)
                        c_yt = (c_yt[0] - 1, c_yt[1] + 1)
                    cur_phase = (c_yt, iv_neg(s_yt))
                    step_cnt = 0
                prev_t0 = t0_fp
                prev_ht = ht_fp

                c_re_iv, c_im_iv = cur_phase
                cre = (c_re_iv[0] + c_re_iv[1]) >> 1
                cim = (c_im_iv[0] + c_im_iv[1]) >> 1
                crad = max(cre - c_re_iv[0], c_re_iv[1] - cre, cim - c_im_iv[0], c_im_iv[1] - cim)
                cabs_sum = abs(cre) + abs(cim)
                fm_rm, fm_im, fm_mrad, fm_mabs = fm_entry
                panel_rad = mul_up(cabs_sum, fm_mrad) + mul_up(crad, fm_mabs) + 2
                if panel_rad > ht_fp:
                    fail("panel_rad > ht_fp")
                if panel_rad > max_fr_rad:
                    max_fr_rad = panel_rad
                if panel_rad > max_fi_rad:
                    max_fi_rad = panel_rad
                bo = m_idx * P_T
                for p in range(P_T):
                    frm = fm_rm[p]
                    fim = fm_im[p]
                    f_re_mid[bo + p] = (cre * frm - cim * fim) >> SHIFT
                    f_im_mid[bo + p] = (cre * fim + cim * frm) >> SHIFT

            def eval_func(fid: int):
                cnt, ig, mids, sum_2ht_rad, sum_cabs = sparse_funcs[fid]
                if cnt == 0:
                    eb = t_err_sum[fid]
                    return ((-eb, eb), (-eb, eb))
                if cnt == 1:
                    sre_raw = f_re_mid[ig] * mids[0]
                    sim_raw = f_im_mid[ig] * mids[0]
                else:
                    sre_raw = sum(map(_mul, ig(f_re_mid), mids))
                    sim_raw = sum(map(_mul, ig(f_im_mid), mids))
                sre_lo = sre_raw >> SHIFT
                sre_hi = -((-sre_raw) >> SHIFT)
                sim_lo = sim_raw >> SHIFT
                sim_hi = -((-sim_raw) >> SHIFT)
                err_re = t_err_sum[fid] + sum_2ht_rad + mul_up(sum_cabs, max_fr_rad)
                err_im = t_err_sum[fid] + sum_2ht_rad + mul_up(sum_cabs, max_fi_rad)
                return ((sre_lo - err_re, sre_hi + err_re), (sim_lo - err_im, sim_hi + err_im))

            phi_val = [((0, 0), (0, 0))] * (max_q + 1)
            for q in range(2, max_q + 1):
                phi_val[q] = eval_func(q - 2)

            block_val = []
            for poly in block_u_poly:
                acc = ((0, 0), (0, 0))
                for deg, c in poly:
                    acc = civ_add(acc, civ_scale(phi_val[deg], c))
                block_val.append(acc)

            phi2_disk = cdisk_from_civ(phi_val[2])
            bv_disk = [cdisk_from_civ(bv) for bv in block_val]
            uid_disk = [(SCALE, 0, 0)] * n_uids
            for uid in range(1, n_uids):
                p_uid, bid = uid_dag[uid]
                uid_disk[uid] = cdisk_mul(uid_disk[p_uid], bv_disk[bid])

            p2k_disk = [cdisk_pow(phi2_disk, k - p) if k - p >= 0 else (0, 0, 0) for p in range(max_p + 1)]
            p2km1_disk = [cdisk_pow(phi2_disk, k - 1 - p) if k - 1 - p >= 0 else (0, 0, 0) for p in range(max_p + 1)]
            uid_mod = [hypot_up(abs(d[0]), abs(d[1])) for d in uid_disk]
            p2k_mod = [hypot_up(abs(d[0]), abs(d[1])) for d in p2k_disk]
            p2km1_mod = [hypot_up(abs(d[0]), abs(d[1])) for d in p2km1_disk]

            Rk_val = []
            for tsp in Rk_fast:
                are = 0; aim = 0; arad = 0
                for p, c_int, uid in tsp:
                    ar_, ai_, arad_ = p2k_disk[p]
                    br_, bi_, brad_ = uid_disk[uid]
                    d_re = (ar_ * br_ - ai_ * bi_) >> SHIFT
                    d_im = (ar_ * bi_ + ai_ * br_) >> SHIFT
                    d_rad = (-((-(p2k_mod[p] * brad_ + uid_mod[uid] * arad_ + arad_ * brad_)) >> SHIFT)) + 3
                    are += c_int * d_re
                    aim += c_int * d_im
                    arad += c_int * d_rad
                Rk_val.append(((are - arad, are + arad), (aim - arad, aim + arad)))

            Rkm1_val = []
            for tsp in Rkm1_fast:
                are = 0; aim = 0; arad = 0
                for p, c_int, uid in tsp:
                    ar_, ai_, arad_ = p2km1_disk[p]
                    br_, bi_, brad_ = uid_disk[uid]
                    d_re = (ar_ * br_ - ai_ * bi_) >> SHIFT
                    d_im = (ar_ * bi_ + ai_ * br_) >> SHIFT
                    d_rad = (-((-(p2km1_mod[p] * brad_ + uid_mod[uid] * arad_ + arad_ * brad_)) >> SHIFT)) + 3
                    are += c_int * d_re
                    aim += c_int * d_im
                    arad += c_int * d_rad
                Rkm1_val.append(((are - arad, are + arad), (aim - arad, aim + arad)))

            z = ((sigma_fp, sigma_fp), (yg_fp, yg_fp))
            zn2 = iv_add(iv_mul(z[0], z[0]), iv_mul(z[1], z[1]))
            zinv = (iv_div(z[0], zn2), iv_neg(iv_div(z[1], zn2)))
            zD = [zinv]
            for D in range(1, 2 * max_d + 1):
                zD.append(civ_scale(civ_mul(zD[-1], zinv), iv_int(D)))

            GI_v = ((0, 0), (0, 0))
            for D, rid, wt in F2_compiled:
                GI_v = civ_add(GI_v, civ_scale(civ_mul(zD[D], Rk_val[rid]), wt))

            GJ_v = ((0, 0), (0, 0))
            for mc_i in range(n_Jmc):
                W_v = eval_func(n_phi + mc_i)
                GJ_v = civ_add(GJ_v, civ_mul(W_v, Rkm1_val[mc_i]))

            sy, cy = iv_sincos_fp(yg_fp)
            ez = (iv_mul(e_sigma, cy), iv_mul(e_sigma, sy))
            wg_hy_fp = (hy_fp * WG_FP[g]) >> SHIFT
            wg_hy = (wg_hy_fp, wg_hy_fp + 1)
            panel_I = iv_add(panel_I, iv_mul(wg_hy, civ_mul(ez, GI_v)[0]))
            panel_J0 = iv_add(panel_J0, iv_mul(wg_hy, civ_mul(ez, GJ_v)[0]))

        total_I = iv_add(iv_add(total_I, panel_I), iv_ball(panel_rem_I))
        total_J0 = iv_add(iv_add(total_J0, panel_J0), iv_ball(panel_rem_J0))

    base_r = div_up(S2_fp, Y_max_int << SHIFT)
    if k >= 10 and base_r >= (95 * SCALE) // 100:
        fail("Y_max too small")
    base_r_k = pow_up(base_r, k)
    base_r_km1 = pow_up(base_r, k - 1)

    tail_I = 0
    for D, rid, wt in F2_compiled:
        df = math.factorial(D)
        denom_int = (k + D) * (Y_max_int ** D)
        for p, c_int, bids in Rk_compiled[rid]:
            cp = c_int << SHIFT
            for bid in bids:
                cp = mul_up(cp, block_l1[bid])
            num_fp = mul_up(mul_up(e_sigma[1], iv_abs_hi(wt)), mul_up(df * cp, base_r_k))
            tail_I += -((-num_fp) // denom_int)

    tail_J0 = 0
    for mc_i, tsp in enumerate(Rkm1_compiled):
        cw = Wmc_ibp_const[mc_i]
        for p, c_int, bids in tsp:
            cp = c_int << SHIFT
            for bid in bids:
                cp = mul_up(cp, block_l1[bid])
            num_fp = mul_up(mul_up(e_sigma[1], cw), mul_up(cp, base_r_km1))
            tail_J0 += -((-num_fp) // (k - 1))

    inv_pi = iv_div((SCALE, SCALE), PI_IV)
    return (
        iv_mul(iv_add(total_I, iv_ball(tail_I)), inv_pi),
        iv_mul(iv_add(total_J0, iv_ball(tail_J0)), inv_pi),
    )


def run_small_k2_control() -> None:
    I_iv, J_iv = enclose_bromwich_fp(2, 3, 1, {}, [(1, (2,), 1)], 19, 1)
    i_ref = (2939286741 * SCALE) // 100000000000
    j_ref = (1159682618 * SCALE) // 100000000000
    if not (I_iv[0] <= i_ref <= I_iv[1] and (I_iv[1] - I_iv[0]) < (SCALE // 50000)):
        fail("k=2 control I2 outside certified interval")
    if not (J_iv[0] <= j_ref <= J_iv[1] and J_iv[0] > 0):
        fail("k=2 control J0 outside certified interval")
    print(
        f"PY K2 CONTROL PASSED: I2 in [{I_iv[0]/SCALE:.8e}, {I_iv[1]/SCALE:.8e}], "
        f"J0 in [{J_iv[0]/SCALE:.8e}, {J_iv[1]/SCALE:.8e}]"
    )


def verify_algebra_and_k2(path: str, tamper: bool = False) -> None:
    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh)
    k = int(data["k"])
    N = int(data["N"])
    if k != 53 or N != 52:
        fail("expected k=53, N=52")
    mu_map = {int(mk): int(mv) for mk, mv in data["centered_mu"].items()}
    cterms = [
        (int(t["collarDeg"]), tuple(sorted(int(m) for m in t["modes"])), int(t["num"]))
        for t in data["centered_terms"]
    ]
    raw_terms = [
        (int(t["collarDeg"]), tuple(sorted(int(m) for m in t["modes"])), int(t["num"]))
        for t in data["terms"]
    ]
    if tamper and raw_terms:
        d0, m0, n0 = raw_terms[0]
        raw_terms[0] = (d0, m0, n0 + 1)
    expanded: dict[tuple[int, tuple[int, ...]], int] = {}
    for d, modes, num in cterms:
        R = len(modes)
        for mask in range(1 << R):
            sub = []
            pneg = 1
            for r in range(R):
                if (mask >> r) & 1:
                    sub.append(modes[r])
                else:
                    pneg *= -mu_map[modes[r]]
            key = (d, tuple(sorted(sub)))
            expanded[key] = expanded.get(key, 0) + num * pneg
    raw_map: dict[tuple[int, tuple[int, ...]], int] = {}
    for d, modes, num in raw_terms:
        raw_map[(d, modes)] = raw_map.get((d, modes), 0) + num
    for key in set(expanded.keys()) | set(raw_map.keys()):
        if expanded.get(key, 0) != raw_map.get(key, 0):
            fail(f"exact integer centered-to-raw mismatch at {key}")
    run_small_k2_control()
    print(f"PY ALGEBRA+K2 CERTIFIED: centered={len(cterms)} raw={len(raw_terms)} exact expansion verified")


def main() -> None:
    args = sys.argv[1:]
    if len(args) >= 1 and args[0] == "--small-k2-control":
        run_small_k2_control()
        return
    if len(args) == 2 and args[1] == "--verify-algebra-and-k2":
        verify_algebra_and_k2(args[0], tamper=False)
        return
    if len(args) == 2 and args[1] == "--tamper-algebra":
        verify_algebra_and_k2(args[0], tamper=True)
        return
    if not args:
        fail("usage: independent_multibody53.py <witness.json> [--verify-algebra-and-k2|--tamper-algebra|--use-single-channel-control] [--override-target NUM DEN]")

    path = args[0]
    use_1ch = False
    has_ov = False
    ov_num = 0
    ov_den = 1
    i = 1
    while i < len(args):
        if args[i] == "--use-single-channel-control":
            use_1ch = True
            i += 1
        elif args[i] == "--override-target" and i + 2 < len(args):
            has_ov = True
            ov_num = int(args[i + 1])
            ov_den = int(args[i + 2])
            i += 3
        else:
            fail(f"unknown flag: {args[i]}")

    with open(path, "r", encoding="utf-8") as fh:
        data = json.load(fh)

    k = int(data["k"])
    N = int(data["N"])
    if k != N + 1 or k < 2:
        fail("invalid k / N")
    A_num = int(data["A_num"])
    A_den = int(data["A_den"])
    if A_num <= 0 or A_den != 1:
        fail("expected integer A_num > 0 and A_den == 1")
    coeff_den = int(data["coeff_den"])
    t_num = ov_num if has_ov else int(data["target_num"])
    t_den = ov_den if has_ov else int(data["target_den"])
    if t_den <= 0:
        fail("non-positive target_den")

    mu_map: dict[int, int] = {}
    if use_1ch:
        cterms = [
            (int(t["collarDeg"]), tuple(sorted(int(m) for m in t["modes"])), int(t["num"]))
            for t in data["single_channel_control_terms"]
        ]
    else:
        for mk, mv in data["centered_mu"].items():
            mu_map[int(mk)] = int(mv)
        cterms = [
            (int(t["collarDeg"]), tuple(sorted(int(m) for m in t["modes"])), int(t["num"]))
            for t in data["centered_terms"]
        ]
        raw_terms = [
            (int(t["collarDeg"]), tuple(sorted(int(m) for m in t["modes"])), int(t["num"]))
            for t in data["terms"]
        ]
        expanded: dict[tuple[int, tuple[int, ...]], int] = {}
        for d, modes, num in cterms:
            R = len(modes)
            for mask in range(1 << R):
                sub = []
                pneg = 1
                for r in range(R):
                    if (mask >> r) & 1:
                        sub.append(modes[r])
                    else:
                        pneg *= -mu_map[modes[r]]
                key = (d, tuple(sorted(sub)))
                expanded[key] = expanded.get(key, 0) + num * pneg
        raw_map: dict[tuple[int, tuple[int, ...]], int] = {}
        for d, modes, num in raw_terms:
            raw_map[(d, modes)] = raw_map.get((d, modes), 0) + num
        all_keys = set(expanded.keys()) | set(raw_map.keys())
        for key in all_keys:
            if expanded.get(key, 0) != raw_map.get(key, 0):
                fail(f"exact integer centered-to-raw mismatch at {key}")

    I_iv, J_iv = enclose_bromwich_fp(k, A_num, coeff_den, mu_map, cterms, 19, 13)
    if I_iv[0] <= 0:
        fail("certified energy I_lo is not strictly positive")

    lhs = t_den * k * J_iv[0]
    rhs = t_num * I_iv[1]
    ratio_lo = (k * J_iv[0]) / I_iv[1]
    ratio_hi = (k * J_iv[1]) / I_iv[0]
    if lhs <= rhs:
        fail(f"target {t_num}/{t_den} not met: certified ratio(4.75) in [{ratio_lo:.7f}, {ratio_hi:.7f}]")

    print(f"PY_SCALED_13_106_ENCLOSURE_4.75: I=[{I_iv[0]/SCALE:.8e}, {I_iv[1]/SCALE:.8e}] J0=[{J_iv[0]/SCALE:.8e}, {J_iv[1]/SCALE:.8e}]")
    print(
        f"PY MULTIBODY CERTIFIED: M_{k} > {t_num}/{t_den} | "
        f"ratio_4.75=[{ratio_lo:.7f}, {ratio_hi:.7f}] terms={len(cterms)}"
    )


if __name__ == "__main__":
    main()
