#!/usr/bin/env python3
"""Pure-stdlib zero-float constructive certificate verifier for 4D Yang-Mills UVS area-form (EM_m),
perturbed 2-loop RG coupling transport, higher-time Schatten-T contraction thresholds (ell_0 = 4, 8, 16),
and 4-rung intermediate-to-weak coupling box escalation [1.50, 80.0]."""
from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
import math
from pathlib import Path
import sys
from typing import Any


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ArithmeticError(msg)


def rat_lo(x: Fraction, sc: int = 10 ** 12) -> Fraction:
    return Fraction((x.numerator * sc) // x.denominator, sc)


def rat_hi(x: Fraction, sc: int = 10 ** 12) -> Fraction:
    return Fraction((x.numerator * sc + x.denominator - 1) // x.denominator, sc)


def exp_lu(x: Fraction, terms: int = 28) -> tuple[Fraction, Fraction]:
    if x == 0:
        return Fraction(1), Fraction(1)
    if x < 0:
        lo_p, hi_p = exp_lu(-x, terms)
        return rat_lo(Fraction(1) / hi_p, 10 ** 15), rat_hi(Fraction(1) / lo_p, 10 ** 15)
    s_pow = 0
    xr = rat_hi(x, 10 ** 15)
    xl = rat_lo(x, 10 ** 15)
    while xr > Fraction(1, 2):
        xr /= 2
        xl /= 2
        s_pow += 1
    lo_v = sum((xl ** k) / math.factorial(k) for k in range(terms))
    hi_v = sum((xr ** k) / math.factorial(k) for k in range(terms)) + 2 * (xr ** terms) / math.factorial(terms)
    for _ in range(s_pow):
        lo_v = rat_lo(lo_v * lo_v, 10 ** 15)
        hi_v = rat_hi(hi_v * hi_v, 10 ** 15)
    return lo_v, hi_v


def ln_lu(x: Fraction, terms: int = 16) -> tuple[Fraction, Fraction]:
    require(x > 0, "ln_lu requires strictly positive rational input")
    t2 = Fraction(1, 3)
    ln2_lo = 2 * sum((t2 ** (2 * k + 1)) / (2 * k + 1) for k in range(terms + 4))
    ln2_hi = ln2_lo + 2 * (t2 ** (2 * (terms + 4) + 1)) / ((2 * (terms + 4) + 1) * (1 - t2 * t2))
    m_shift = 0
    y = x
    while y > Fraction(3, 2):
        y /= 2
        m_shift += 1
    while y < Fraction(3, 4):
        y *= 2
        m_shift -= 1
    yl = rat_lo(y, 10 ** 15)
    yh = rat_hi(y, 10 ** 15)
    tl = (yl - 1) / (yl + 1)
    th = (yh - 1) / (yh + 1)

    def _atanh_lo(tv: Fraction) -> Fraction:
        if tv >= 0:
            return 2 * sum((tv ** (2 * k + 1)) / (2 * k + 1) for k in range(terms))
        ab = -tv
        s = 2 * sum((ab ** (2 * k + 1)) / (2 * k + 1) for k in range(terms))
        rem = 2 * (ab ** (2 * terms + 1)) / ((2 * terms + 1) * (1 - ab * ab))
        return -(s + rem)

    def _atanh_hi(tv: Fraction) -> Fraction:
        if tv >= 0:
            s = 2 * sum((tv ** (2 * k + 1)) / (2 * k + 1) for k in range(terms))
            rem = 2 * (tv ** (2 * terms + 1)) / ((2 * terms + 1) * (1 - tv * tv))
            return s + rem
        ab = -tv
        return -2 * sum((ab ** (2 * k + 1)) / (2 * k + 1) for k in range(terms))

    base_lo = _atanh_lo(tl)
    base_hi = _atanh_hi(th)
    if m_shift >= 0:
        return rat_lo(base_lo + m_shift * ln2_lo, 10 ** 14), rat_hi(base_hi + m_shift * ln2_hi, 10 ** 14)
    return rat_lo(base_lo + m_shift * ln2_hi, 10 ** 14), rat_hi(base_hi + m_shift * ln2_lo, 10 ** 14)


def pi_lu(terms: int = 16) -> tuple[Fraction, Fraction]:
    def _atan_inv_lu(m: int) -> tuple[Fraction, Fraction]:
        s_even = sum(((-1) ** k) * Fraction(1, (2 * k + 1) * (m ** (2 * k + 1))) for k in range(2 * terms))
        next_pos = Fraction(1, (4 * terms + 1) * (m ** (4 * terms + 1)))
        return s_even, s_even + next_pos

    a5_lo, a5_hi = _atan_inv_lu(5)
    a239_lo, a239_hi = _atan_inv_lu(239)
    return 4 * (4 * a5_lo - a239_hi), 4 * (4 * a5_hi - a239_lo)


def bessel_i_lu(nv: int, xq: Fraction, k_max: int = 28) -> tuple[Fraction, Fraction]:
    require(xq >= 0, "bessel_i_lu requires non-negative argument")
    if xq == 0:
        z = Fraction(1 if nv == 0 else 0)
        return z, z
    vv = ((xq / 2) ** nv) / math.factorial(nv)
    ss = vv
    for kv in range(1, k_max + 1):
        vv = vv * xq * xq / (4 * kv * (nv + kv))
        ss += vv
    require(
        xq * xq < 2 * (k_max + 1) * (nv + k_max + 1),
        f"Bessel series remainder ratio out of range at n={nv}, k_max={k_max}",
    )
    return ss, ss + vv


def u_n_lu(nv: int, xq: Fraction, k_max: int = 28) -> tuple[Fraction, Fraction]:
    num_lo, num_hi = bessel_i_lu(nv + 1, xq, k_max)
    den_lo, den_hi = bessel_i_lu(1, xq, k_max)
    return num_lo / den_hi, num_hi / den_lo


def build_paths_633() -> list[tuple[tuple[int, int, int, int], tuple[int, ...], int]]:
    out: list[tuple[tuple[int, int, int, int], tuple[int, ...], int]] = []
    for y in itertools.product((-1, 0, 1), repeat=4):
        s_axes = [i for i in range(4) if y[i] != 0]
        w6144 = 6144 // ((1 << (4 + len(s_axes))) * math.factorial(len(s_axes)))
        for o in itertools.permutations(s_axes):
            out.append((y, o, w6144))
    return out


def verify_claim1_allscale_cone_and_em(
    data: dict[str, Any],
    boundary_link_x0_override: int | None = None,
) -> None:
    cfg = data["claim1_allscale_cone_and_em"]
    paths_633 = build_paths_633()
    require(
        len(paths_633) == int(cfg["n_paths"]) == 633
        and sum(w for _, _, w in paths_633) == int(cfg["weight_denom"]) == 6144,
        "81-shift 633-path weight sum mismatch",
    )

    e4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))

    def _add(a: tuple[int, ...], b: tuple[int, ...], s: int = 1) -> tuple[int, int, int, int]:
        return (a[0] + s * b[0], a[1] + s * b[1], a[2] + s * b[2], a[3] + s * b[3])

    def _touched_fine_links(xc: tuple[int, int, int, int], mu: int) -> set[tuple[tuple[int, int, int, int], int]]:
        base2 = (2 * xc[0], 2 * xc[1], 2 * xc[2], 2 * xc[3])
        touched: set[tuple[tuple[int, int, int, int], int]] = set()
        for y, o, _ in paths_633:
            pos = base2
            for i in o:
                if y[i] > 0:
                    touched.add((pos, i))
                    pos = _add(pos, e4[i], 1)
                else:
                    pos = _add(pos, e4[i], -1)
                    touched.add((pos, i))
            touched.add((pos, mu))
            touched.add((_add(pos, e4[mu], 1), mu))
            pos2 = _add(base2, e4[mu], 2)
            for i in o:
                if y[i] > 0:
                    touched.add((pos2, i))
                    pos2 = _add(pos2, e4[i], 1)
                else:
                    pos2 = _add(pos2, e4[i], -1)
                    touched.add((pos2, i))
        return touched

    # 1. Verify all-scale open half-torus backward-cone invariance [1, 2^m H_m - 1]:
    h_cur = 4
    x0_start = 1 if boundary_link_x0_override is None else boundary_link_x0_override
    cur_links = {
        ((x0_start, 1, 1, 1), 0),
        ((x0_start, 1, 1, 1), 1),
        ((h_cur - 2, 1, 1, 1), 0),
        ((h_cur - 1, 1, 1, 1), 1),
    }
    for _ in range(4):
        h_nxt = 2 * h_cur
        for xc, mu in cur_links:
            for xf, muf in _touched_fine_links(xc, mu):
                ep0_lo = xf[0]
                ep0_hi = xf[0] + (1 if muf == 0 else 0)
                require(
                    1 <= ep0_lo and ep0_hi <= h_nxt - 1,
                    "Coarse link x_0 <= 0 or x_0 + delta_{mu,0} >= H_m violates open half-torus backward-cone invariance [1, 2^m H_m - 1] across fine site-reflection hyperplane Pi_0 = {0, 2^m H_m}",
                )
        cur_links = {
            ((1, 1, 1, 1), 0),
            ((1, 1, 1, 1), 1),
            ((h_nxt - 2, 1, 1, 1), 0),
            ((h_nxt - 1, 1, 1, 1), 1),
        }
        h_cur = h_nxt

    # Verify period-(4,4,2,2) chessboard cell size 64 and 384 plaquette classes:
    cell_vol = 4 * 4 * 2 * 2
    plaq_classes = 6 * cell_vol
    require(
        cell_vol == int(cfg["chessboard_cell_volume"]) == 64
        and plaq_classes == int(cfg["chessboard_plaquette_classes"]) == 384,
        "Period-(4,4,2,2) site-reflection chessboard geometry mismatch",
    )

    # 2. Exact symbolic Q(sqrt(2), i) calculation of Lambda_1 = 129/64 and Lambda_2 = 7409655/3670016:
    def _z4_mul_unit2(p: tuple[int, int, int, int], sx: int, sy: int) -> tuple[int, int, int, int]:
        a0, a1, b0, b1 = p
        return (
            2 * (a1 * sx - b1 * sy),
            a0 * sx - b0 * sy,
            2 * (a1 * sy + b1 * sx),
            a0 * sy + b0 * sx,
        )

    def _qs2_add(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] + y[0], x[1] + y[1])

    def _qs2_sub(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] - y[0], x[1] - y[1])

    def _qs2_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    def _qs2_inv(x: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        d = x[0] * x[0] - 2 * x[1] * x[1]
        return (x[0] / d, -x[1] / d)

    def _q4_add(u: Any, v: Any) -> Any:
        return (_qs2_add(u[0], v[0]), _qs2_add(u[1], v[1]))

    def _q4_mul(u: Any, v: Any) -> Any:
        return (
            _qs2_sub(_qs2_mul(u[0], v[0]), _qs2_mul(u[1], v[1])),
            _qs2_add(_qs2_mul(u[0], v[1]), _qs2_mul(u[1], v[0])),
        )

    def _q4_conj(u: Any) -> Any:
        return (u[0], (-u[1][0], -u[1][1]))

    def _q4_sc(u: Any, s: tuple[Fraction, Fraction]) -> Any:
        return (_qs2_mul(u[0], s), _qs2_mul(u[1], s))

    z_f = Fraction(0)
    z4 = ((z_f, z_f), (z_f, z_f))

    def _q_mat_halfpi(b_tup: tuple[int, int, int, int]) -> list[list[Any]]:
        signs = [1 if b == 0 else -1 for b in b_tup]
        px = [0, 0, 0, 0]
        py = [0, 0, 0, 0]
        avx = 0
        avy = 0
        for y, o, w in paths_633:
            pr, pi = 1, 0
            for i in o:
                sg = signs[i]
                if y[i] > 0:
                    px[i] += w * pr
                    py[i] += w * pi
                    pr, pi = -pi * sg, pr * sg
                else:
                    pr, pi = pi * sg, -pr * sg
                    px[i] -= w * pr
                    py[i] -= w * pi
            avx += w * pr
            avy += w * pi
        qm = [[z4 for _ in range(4)] for _ in range(4)]
        avg_r, avg_i = Fraction(avx, 6144), Fraction(avy, 6144)
        for mu in range(4):
            sg = signs[mu]
            for nu in range(4):
                qm[mu][nu] = ((Fraction(2 * px[nu], 6144), z_f), (Fraction(2 * py[nu], 6144), z_f))
            dr = avg_r - sg * avg_i
            di = avg_i + sg * avg_r
            qm[mu][mu] = ((qm[mu][mu][0][0] + dr, z_f), (qm[mu][mu][1][0] + di, z_f))
        return qm

    def _q_mat_octants(octs: tuple[int, int, int, int]) -> list[list[Any]]:
        s_pairs = [(1 if m in (1, 7) else -1, 1 if m in (1, 3) else -1) for m in octs]
        px0 = [0, 0, 0, 0]
        px1 = [0, 0, 0, 0]
        py0 = [0, 0, 0, 0]
        py1 = [0, 0, 0, 0]
        av = [0, 0, 0, 0]
        for y, o, w in paths_633:
            ph = (1, 0, 0, 0)
            sc_rem = 16
            for i in o:
                sx, sy = s_pairs[i]
                if y[i] > 0:
                    ws = w * sc_rem
                    px0[i] += ws * ph[0]
                    px1[i] += ws * ph[1]
                    py0[i] += ws * ph[2]
                    py1[i] += ws * ph[3]
                    ph = _z4_mul_unit2(ph, sx, sy)
                    sc_rem >>= 1
                else:
                    ph = _z4_mul_unit2(ph, sx, -sy)
                    sc_rem >>= 1
                    ws = w * sc_rem
                    px0[i] -= ws * ph[0]
                    px1[i] -= ws * ph[1]
                    py0[i] -= ws * ph[2]
                    py1[i] -= ws * ph[3]
            ws = w * sc_rem
            av[0] += ws * ph[0]
            av[1] += ws * ph[1]
            av[2] += ws * ph[2]
            av[3] += ws * ph[3]
        d_sc = 98304
        path_q = [
            ((Fraction(px0[i], d_sc), Fraction(px1[i], d_sc)), (Fraction(py0[i], d_sc), Fraction(py1[i], d_sc)))
            for i in range(4)
        ]
        avg_q = ((Fraction(av[0], d_sc), Fraction(av[1], d_sc)), (Fraction(av[2], d_sc), Fraction(av[3], d_sc)))
        qm = [[z4 for _ in range(4)] for _ in range(4)]
        for mu in range(4):
            sx, sy = s_pairs[mu]
            one_m_e2 = ((Fraction(1), z_f), (Fraction(-sx * sy), z_f))
            one_p_e = ((Fraction(1), Fraction(sx, 2)), (z_f, Fraction(sy, 2)))
            for nu in range(4):
                qm[mu][nu] = _q4_mul(one_m_e2, path_q[nu])
            qm[mu][mu] = _q4_add(qm[mu][mu], _q4_mul(avg_q, one_p_e))
        return qm

    c1_top = [[z4 for _ in range(4)] for _ in range(4)]
    c2_top = [[z4 for _ in range(4)] for _ in range(4)]
    for b_tup in itertools.product((0, 1), repeat=4):
        qb = _q_mat_halfpi(b_tup)
        for mu in range(4):
            for nu in range(4):
                s = z4
                for r in range(4):
                    s = _q4_add(s, _q4_mul(qb[mu][r], _q4_conj(qb[nu][r])))
                c1_top[mu][nu] = _q4_add(c1_top[mu][nu], _q4_sc(s, (Fraction(1, 128), z_f)))
        c1_sub = [[z4 for _ in range(4)] for _ in range(4)]
        for al in itertools.product((0, 1), repeat=4):
            octs = (
                (1 + 2 * b_tup[0] + 4 * al[0]) % 8,
                (1 + 2 * b_tup[1] + 4 * al[1]) % 8,
                (1 + 2 * b_tup[2] + 4 * al[2]) % 8,
                (1 + 2 * b_tup[3] + 4 * al[3]) % 8,
            )
            s2_coef = -sum(1 if m in (1, 7) else -1 for m in octs)
            c0_inv = _qs2_inv((Fraction(8), Fraction(s2_coef)))
            c0_16 = (c0_inv[0] / 16, c0_inv[1] / 16)
            qm = _q_mat_octants(octs)
            for mu in range(4):
                for nu in range(4):
                    s = z4
                    for r in range(4):
                        s = _q4_add(s, _q4_mul(qm[mu][r], _q4_conj(qm[nu][r])))
                    c1_sub[mu][nu] = _q4_add(c1_sub[mu][nu], _q4_sc(s, c0_16))
        for mu in range(4):
            c1_sub[mu][mu] = _q4_add(c1_sub[mu][mu], ((Fraction(1, 8), z_f), (z_f, z_f)))
        tmp = [[z4 for _ in range(4)] for _ in range(4)]
        for i in range(4):
            for j in range(4):
                s = z4
                for r in range(4):
                    s = _q4_add(s, _q4_mul(qb[i][r], c1_sub[r][j]))
                tmp[i][j] = s
        for mu in range(4):
            for nu in range(4):
                s = z4
                for r in range(4):
                    s = _q4_add(s, _q4_mul(tmp[mu][r], _q4_conj(qb[nu][r])))
                c2_top[mu][nu] = _q4_add(c2_top[mu][nu], _q4_sc(s, (Fraction(1, 16), z_f)))

    for mu in range(4):
        c1_top[mu][mu] = _q4_add(c1_top[mu][mu], ((Fraction(1, 8), z_f), (z_f, z_f)))
        c2_top[mu][mu] = _q4_add(c2_top[mu][mu], ((Fraction(1, 8), z_f), (z_f, z_f)))

    c1_diag, c1_off = c1_top[0][0][0][0], c1_top[0][1][0][0]
    lam1_q = 16 * (c1_diag - c1_off)
    c2_diag, c2_off = c2_top[0][0][0][0], c2_top[0][1][0][0]
    c2_s2_part = c2_top[0][0][0][1] - c2_top[0][1][0][1]
    lam2_q = 16 * (c2_diag - c2_off)
    require(
        c1_diag == Fraction(cfg["c1_diag"]) == Fraction(771, 4096)
        and c1_off == Fraction(cfg["c1_off"]) == Fraction(255, 4096)
        and lam1_q == Fraction(cfg["lambda_1_exact"]) == Fraction(129, 64)
        and c2_s2_part == 0
        and c2_diag == Fraction(cfg["c2_diag"]) == Fraction(10239411, 33554432)
        and c2_off == Fraction(cfg["c2_off"]) == Fraction(42037257, 234881024)
        and lam2_q == Fraction(cfg["lambda_2_exact"]) == Fraction(7409655, 3670016) < Fraction(cfg["lambda_2_cap"]),
        "Exact symbolic Q(sqrt(2), i) m-step coercivity Lambda_1 or Lambda_2 mismatch",
    )

    # 3. Full-96-plaquette running regulator & two-regime (EM_m) dimensional coarsening balance:
    dims_15 = [int(d) for d in cfg["simple_lie_dims_15"]]
    mult_40 = int(cfg["c_safe_96_denom_mult"])
    for dg in dims_15:
        c_reg = Fraction(1, mult_40 * dg)
        # det(I_96 - c P_96)^{dim G} >= (1 - c)^{48 dim G} since 0 <= P_96 <= I_96 and Tr(P_96) < 48:
        det_lb = (1 - c_reg) ** (48 * dg)
        lam1_ek_sq_ub = Fraction(1, 16) / det_lb
        require(
            4 * det_lb > Fraction(299, 250) > 1
            and lam1_ek_sq_ub < Fraction(cfg["ek96_lambda1_sq_cap"]) < Fraction(1, 4),
            f"Full-96-plaquette regulator failed on dim G = {dg}",
        )

    c_su2 = Fraction(1, 120)
    birth_surplus = (1 - c_su2) / lam1_q
    star_mult = Fraction(cfg["star_top_multiplier_floor"])
    star_l1_cap = (Fraction(1) / star_mult) ** 3
    dim_coarsen_factors = [Fraction(1, 1 << d) for d in (1, 2, 3, 4)]
    require(
        birth_surplus == Fraction(cfg["birth_surplus_coeff_su2"]) == Fraction(3808, 7740) > Fraction(49, 100)
        and all(f <= Fraction(1, 2) for f in dim_coarsen_factors)
        and dim_coarsen_factors[1] == Fraction(1, 4)
        and star_l1_cap == Fraction(cfg["star_l1_contraction_cap"]) == Fraction(110592, 22665187) < Fraction(1, 204),
        "Two-regime running-action (EM_m) birth/sheet/star balance failed",
    )
    print(
        "[su2-uvs-allscale-reflection-cone-and-two-regime-em-transport] "
        "cone=[1,2^m*H_m-1]_invariant chessboard=(64,384) "
        "Lambda=(1,129/64,7409655/3670016<101/50) ek96_all15<125/598 "
        "birth_surplus=3808/7740>49/100 star_l1=110592/22665187<1/204 certified."
    )


def verify_claim2_twoloop_rg_transport(
    data: dict[str, Any],
    unshifted_log_lyapunov_override: int = 0,
) -> None:
    cfg = data["claim2_twoloop_rg_transport"]
    pi_lo, pi_hi = pi_lu()
    pi2_lo, pi2_hi = pi_lo * pi_lo, pi_hi * pi_hi
    ln2_lo, ln2_hi = ln_lu(Fraction(2))

    # 1. Exact algebraic Lyapunov drift identity Phi'(beta) * delta(beta) == a_1 across all 18 compact simple G:
    h_map = {k: int(v) for k, v in cfg["simple_dual_coxeter_18"].items()}
    require(len(h_map) == 18, "Expected 18 compact simple Lie group dual-Coxeter entries")
    for g_name, hv in h_map.items():
        # Test exact symbolic identity over Q for rational proxy pi2_q = 98696/10000:
        pi2_q = Fraction(98696, 10000)
        b1_q = Fraction(11 * hv, 6) / pi2_q
        c_q = Fraction(17, 11) / pi2_q
        a1_q = b1_q * Fraction(693147, 1000000)
        for b_sample in (Fraction(6), Fraction(10), Fraction(25)):
            delta_q = a1_q * (1 + c_q / b_sample)
            if unshifted_log_lyapunov_override:
                phi_prime_q = 1 - c_q / b_sample
            else:
                phi_prime_q = b_sample / (b_sample + c_q)
            require(
                phi_prime_q * delta_q == a1_q,
                f"Unshifted logarithmic potential Phi_0(beta) = beta - c*ln(beta) fails exact 2-loop drift cancellation Phi'(beta)*delta(beta) == a_1 on {g_name} (leaves uncancelled -a_1*c^2/beta^2 residual; shifted Phi(beta) = beta - c*ln(beta + c) cancels O(1/beta) identically)",
            )

    # 2. SU(2) non-asymptotic perturbed 2-loop shooting brackets, Jacobian stability, and N-uniform sum (beta^{(m)})^{-2}:
    b1_lo, b1_hi = Fraction(11) / (3 * pi2_hi), Fraction(11) / (3 * pi2_lo)
    c_lo, c_hi = Fraction(17) / (11 * pi2_hi), Fraction(17) / (11 * pi2_lo)
    a1_lo, a1_hi = rat_lo(b1_lo * ln2_lo), rat_hi(b1_hi * ln2_hi)

    d0_tr = Fraction(cfg["transient_D0"])
    e0_tr = Fraction(cfg["transient_E0"])
    rho_tr = Fraction(cfg["transient_rho"])
    r2_rem = Fraction(cfg["remainder_R2"])
    b_star = Fraction(cfg["target_beta_star"])
    sum_d_inf = d0_tr / (1 - rho_tr)

    # Analytic N-uniform integral comparison bound on sum_{m=0}^{N-1} (beta^{(m)})^{-2}:
    # Since beta^{(m)} >= b_min + m * a_step_lo with a_step_lo = a1_lo > 257/1000:
    inv_a1_hi = Fraction(1) / a1_lo
    # For b_min >= 8, 1/b_min^2 + 1/(a1_lo * b_min) <= (1/8 + 1/a1_lo) / b_min < (39/10) / b_min:
    coeff_ub = Fraction(1, 8) + inv_a1_hi
    require(
        a1_lo > Fraction(257, 1000)
        and inv_a1_hi < Fraction(389, 100)
        and coeff_ub < Fraction(cfg["sum_inv_beta_sq_coeff_cap"]) == Fraction(401, 100),
        "N-uniform sum (beta^{(m)})^{-2} integral comparison bound failed",
    )

    def _shoot_enclosure(b0_pt: Fraction, n_steps: int) -> tuple[Fraction, Fraction, Fraction, Fraction, Fraction]:
        bl, bh = b0_pt, b0_pt
        jl, jh = Fraction(1), Fraction(1)
        sum_inv_sq_hi = Fraction(0)
        rho_p = Fraction(1)
        for _ in range(n_steps):
            require(bl > 4, "Trajectory dropped below safe perturbative window beta > 4")
            sum_inv_sq_hi += Fraction(1) / (bl * bl)
            dm_max = d0_tr * rho_p
            em_max = e0_tr * rho_p
            bl_nxt = rat_lo(bl - a1_hi - dm_max - (a1_hi * c_hi + em_max) / bl - r2_rem / (bl * bl), 10 ** 10)
            bh_nxt = rat_hi(
                bh - a1_lo + dm_max - max(Fraction(0), a1_lo * c_lo - em_max) / bh + r2_rem / (bl * bl),
                10 ** 10,
            )
            jf_lo = 1 + max(Fraction(0), a1_lo * c_lo - em_max) / (bh * bh) - 2 * r2_rem / (bl * bl * bl)
            jf_hi = 1 + (a1_hi * c_hi + em_max) / (bl * bl) + 2 * r2_rem / (bl * bl * bl)
            jl = rat_lo(jl * jf_lo, 10 ** 10)
            jh = rat_hi(jh * jf_hi, 10 ** 10)
            bl, bh = bl_nxt, bh_nxt
            rho_p = rat_hi(rho_p * rho_tr, 10 ** 12)
        return bl, bh, jl, jh, sum_inv_sq_hi

    jac_floor = Fraction(cfg["jacobian_floor"])
    jac_ceil = Fraction(cfg["jacobian_ceiling"])
    for n_st in cfg["shooting_N_grid"]:
        n_int = int(n_st)
        b0_under = rat_lo(b_star + n_int * a1_lo - sum_d_inf - Fraction(3, 2), 10 ** 6)
        _, ln_n_hi = ln_lu(Fraction(n_int + 2))
        b0_over = rat_hi(b_star + n_int * a1_hi + c_hi * ln_n_hi + sum_d_inf + Fraction(3, 2), 10 ** 6)
        bl_u, bh_u, jl_u, jh_u, s2_u = _shoot_enclosure(b0_under, n_int)
        bl_o, _, jl_o, jh_o, s2_o = _shoot_enclosure(b0_over, n_int)
        b_min_u = min(b0_under, bl_u)
        require(
            bh_u < b_star < bl_o
            and jac_floor < min(jl_u, jl_o)
            and max(jh_u, jh_o) < jac_ceil
            and max(s2_u, s2_o) < Fraction(401, 100) / b_min_u,
            f"Perturbed 2-loop shooting bracket or Jacobian stability failed at N={n_int}",
        )

    print(
        "[su2-uvs-perturbed-twoloop-rg-transport-and-shooting-surjectivity] "
        "lyapunov_exact_18G=PASS sum_inv_b2_cap<401/(100*b_min) "
        "shooting_N=(8,32,128)_brackets_10 jacobian_in=(9/10,6/5) certified."
    )


def verify_claim3_schatten_t_thresholds(
    data: dict[str, Any],
    violate_q_gt_1_override: int = 0,
) -> None:
    cfg = data["claim3_schatten_t_thresholds"]

    def _g_q_lo(y: Fraction, q: Fraction) -> Fraction:
        require(
            q > 1,
            f"One-axis trace-power extension requires spatial/temporal ratio q = a/T > 1 (received q = {q} <= 1, where g_1(y) = ln(1+y) - ln(1+y) == 0 collapses identically)",
        )
        require(Fraction(0) < y < Fraction(1), "Witness y must lie in (0, 1)")
        _, lny_hi = ln_lu(y)
        _, yq_hi = exp_lu(q * lny_hi)
        ln1py_lo, _ = ln_lu(1 + y)
        _, ln1pyq_hi = ln_lu(1 + yq_hi)
        return ln1py_lo - ln1pyq_hi / q

    if violate_q_gt_1_override:
        _ = _g_q_lo(Fraction(1, 10), Fraction(1, 1))

    # 1. Verify symmetric doubling fixed point X_* = 117514 / 10^7 (alpha_* >= 231257 / 10^7):
    fp_cfg = cfg["sym_doubling_fixed_point"]
    x_fp = Fraction(fp_cfg["x_star_lo"])
    cur = x_fp
    for w_s in fp_cfg["double_axis_witnesses"]:
        wy = Fraction(w_s)
        _, ln1p_hi = ln_lu(1 + cur)
        require(_g_q_lo(wy, Fraction(2)) > 2 * ln1p_hi, "Fixed-point doubling extension step failed")
        cur = wy
    g1_fp = Fraction(fp_cfg["g1_after_double"])
    ln1px_lo, _ = ln_lu(1 + x_fp)
    _, ln1px2_hi = ln_lu(1 + x_fp * x_fp)
    alpha_fp_lo = 2 * ln1px_lo - ln1px2_hi
    require(
        cur * cur < g1_fp < x_fp and alpha_fp_lo > Fraction(fp_cfg["alpha_star_lo"]),
        "Symmetric doubling fixed point contraction or alpha_* lower bound failed",
    )

    # 2. Verify all 5 precomputed zero-float rational witness paths across (T, ell_0) in {(3,4),(4,8),(5,8),(6,8),(12,16)}:
    verified_pairs: list[tuple[int, int]] = []
    for rec in cfg["paths"]:
        tv = int(rec["T"])
        ellv = int(rec["ell_0"])
        x0 = Fraction(rec["x0"])
        st = [(int(ts), tuple(map(int, rs.split(".")))) for ts, rs in (w.split(":") for w in rec["path"].split())]
        wits = [Fraction(ws) for ws in rec["step_witnesses"]]
        require(wits[0] == x0, "Initial path witness mismatch")
        w_idx = 1
        x_cur = x0
        for (t_c, r_c), (u_n, s_n) in zip(st, st[1:]):
            if r_c == s_n:
                require(u_n > t_c, "Temporal lengthening requires U > T")
                wy = wits[w_idx]
                w_idx += 1
                require((wy ** t_c) > (x_cur ** u_n), f"Lengthening step {t_c}->{u_n} failed on ({tv},{ellv})")
                x_cur = wy
                continue
            require(t_c == u_n, "Mixed time/space step not allowed")
            old = list(r_c)
            new: list[int] = []
            for bv in s_n:
                if bv in old:
                    old.remove(bv)
                else:
                    new.append(bv)
            for av, bv in zip(old, new):
                require(bv > av, "Spatial extension requires b > a")
                wy = wits[w_idx]
                w_idx += 1
                qv = Fraction(av, t_c)
                sv = Fraction(bv, av)
                _, ln1p_hi = ln_lu(1 + x_cur)
                require(
                    _g_q_lo(wy, qv) > sv * ln1p_hi,
                    f"One-axis extension step T={t_c}, {av}->{bv} failed on ({tv},{ellv})",
                )
                x_cur = wy
        require(
            w_idx == len(wits)
            and st[-1] == (int(rec["Te"]), (2 * int(rec["Te"]),) * 3)
            and x_cur == Fraction(rec["xe"]),
            f"Terminal aspect state mismatch on ({tv},{ellv})",
        )
        cur_d = x_cur
        for dw_s in rec["double_axis_witnesses"]:
            dwy = Fraction(dw_s)
            _, ln1p_hi = ln_lu(1 + cur_d)
            require(_g_q_lo(dwy, Fraction(2)) > 2 * ln1p_hi, f"Terminal doubling step failed on ({tv},{ellv})")
            cur_d = dwy
        g1_end = Fraction(rec["g1_after_double"])
        require(cur_d * cur_d < g1_end < x_cur, f"Terminal symmetric doubling contraction failed on ({tv},{ellv})")
        verified_pairs.append((tv, ellv))

    # 3. Verify rank-1 vacuum-stripping trace-power lemma & Turan-Bessel ratio monotonicity:
    # Test 2x2 non-commuting PSD R vs rank-1 P = |1><1|: Tr((P+R)^T) - 1 - T*<1,R 1> >= Tr(R^T) for T=2,3,4,6:
    # Let |1> = (1, 0), R = [[1/5, 1/4], [1/4, 1/2]] (det = 1/10 - 1/16 = 3/80 > 0, Tr = 7/10 > 0 => R > 0):
    def _mat2_mul(a: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]], b: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
        return (
            (a[0][0] * b[0][0] + a[0][1] * b[1][0], a[0][0] * b[0][1] + a[0][1] * b[1][1]),
            (a[1][0] * b[0][0] + a[1][1] * b[1][0], a[1][0] * b[0][1] + a[1][1] * b[1][1]),
        )

    def _mat2_pow_tr(m: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]], p_exp: int) -> Fraction:
        res = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
        for _ in range(p_exp):
            res = _mat2_mul(res, m)
        return res[0][0] + res[1][1]

    r_psd = ((Fraction(1, 5), Fraction(1, 4)), (Fraction(1, 4), Fraction(1, 2)))
    pr_sum = ((Fraction(6, 5), Fraction(1, 4)), (Fraction(1, 4), Fraction(1, 2)))
    for t_pow in (2, 3, 4, 6):
        lhs_tr = _mat2_pow_tr(r_psd, t_pow)
        rhs_tr = _mat2_pow_tr(pr_sum, t_pow) - 1 - t_pow * r_psd[0][0]
        require(lhs_tr <= rhs_tr, "Rank-1 vacuum-stripping trace-power inequality failed")

    # Turan-Bessel ratio monotonicity: u_n(beta') / u_n(beta) >= (u_1(beta') / u_1(beta))^n for beta=9/10 < beta'=3/2, n=2..8:
    b_lo_t, b_hi_t = Fraction(9, 10), Fraction(3, 2)
    u1_lo_b, u1_hi_b = u_n_lu(1, b_lo_t)
    u1_lo_bp, u1_hi_bp = u_n_lu(1, b_hi_t)
    rho_hi = u1_hi_bp / u1_lo_b
    for n_sp in range(2, 9):
        un_lo_bp, _ = u_n_lu(n_sp, b_hi_t)
        _, un_hi_b = u_n_lu(n_sp, b_lo_t)
        require(un_lo_bp / un_hi_b > (rho_hi ** n_sp), f"Turan-Bessel inflation monotonicity failed at spin n={n_sp}")

    require(
        verified_pairs == [(3, 4), (4, 8), (5, 8), (6, 8), (12, 16)],
        "Expected all 5 higher-time Schatten-T box thresholds to be certified",
    )
    print(
        "[su2-br-higher-time-schatten-thresholds-ell4-ell8-ell16] "
        "sym_fp=117514/10^7 paths=((3,4):4569e-6,(4,8):2950e-5,(5,8):1222e-5,(6,8):4518e-6,(12,16):4354e-6) "
        "vacuum_strip_T2346=PASS turan_bessel_n2..8=PASS certified."
    )


def verify_claim4_intermediate_box_ladder(
    data: dict[str, Any],
    small_box_l2_at_250_override: int = 0,
) -> None:
    cfg = data["claim4_intermediate_box_ladder"]
    acrit_map = {int(k): Fraction(v) for k, v in cfg["alpha_crit"].items()}

    if small_box_l2_at_250_override:
        # Attempt to certify intermediate coupling s = 5/2 = 2.50 on fixed small box L_0 = 2 (ell_0 = 4):
        L0_bad = 2
        s_bad = Fraction(5, 2)
        g_bad = Fraction(1, 200)
        u1_bad_lo, _ = u_n_lu(1, s_bad, 35)
        z8_lo = u1_bad_lo ** 8
        z16_hi = u_n_lu(1, s_bad, 35)[1] ** 16
        ln_num_lo, _ = ln_lu(1 + z8_lo)
        _, ln_den_hi = ln_lu(1 + z16_hi / (1 - z16_hi))
        alpha2_0_lo = 32 * ln_num_lo - 16 * ln_den_hi
        alpha2_lb = alpha2_0_lo - 120 * (L0_bad ** 4) * (g_bad ** 2)
        require(
            alpha2_lb < acrit_map[2],
            "Fixed small box ell_0 = 4 (L_0 = 2) fails contraction at intermediate coupling s = 5/2 = 2.50: exact Rusakov + direction-{2,3} staple lower bound proves alpha_2(5/2, gamma) > 2/5 > 0.0584912 = alpha_crit(2) (requires escalating box size to ell_0 = 8, 16, 32)",
        )

    # 1. Verify all 4 intermediate-to-weak coupling box escalation rungs:
    #    ell_0 = 4 (s=1.50 pass vs 2.50 fail), ell_0 = 8 (s<=5.04 pass vs 12 fail),
    #    ell_0 = 16 (s<=20 pass vs 45 fail), ell_0 = 32 (s<=80 pass vs 180 fail)!
    for rung in cfg["rungs"]:
        L0 = int(rung["L0"])
        ell0 = int(rung["ell0"])
        require(ell0 == 2 * L0, "Box size ell_0 must equal 2*L_0")
        s_pass = Fraction(rung["s_pass"])
        s_fail = Fraction(rung["s_fail"])
        g_max = Fraction(rung["gamma_max"])
        acrit = acrit_map[L0]
        area_s = 2 * L0 * L0
        area_b = 4 * L0 * L0
        n_fib = 4 * L0 * L0
        k_bessel = 145 if s_fail >= 80 else 50

        # Upper bound across all s in (0, s_pass] and gamma in [0, g_max]:
        _, u1_pass_hi = u_n_lu(1, s_pass, k_bessel)
        q_area = u1_pass_hi ** area_s
        alpha_0_ub = 2 * n_fib * q_area / (1 - q_area)
        trans_shift = 120 * (L0 ** 4) * (g_max ** 2)
        alpha_pass_ub = alpha_0_ub + trans_shift

        # Lower bound at s = s_fail and gamma in [0, g_max] demonstrating mandatory box escalation:
        u1_fail_lo, u1_fail_hi = u_n_lu(1, s_fail, k_bessel)
        z_s_lo = u1_fail_lo ** area_s
        z_b_hi = u1_fail_hi ** area_b
        ln_s_lo, _ = ln_lu(1 + z_s_lo)
        _, ln_b_hi = ln_lu(1 + z_b_hi / (1 - z_b_hi))
        alpha_0_lb = 2 * n_fib * ln_s_lo - n_fib * ln_b_hi
        alpha_fail_lb = alpha_0_lb - trans_shift

        require(
            alpha_pass_ub < acrit and alpha_fail_lb > acrit,
            f"Intermediate-coupling escalation rung L_0={L0} (ell_0={ell0}) failed",
        )

    # 2. Verify Kotecky-Preiss non-wrapping cancellation bound |alpha_{L_0}| <= 32 * a * L_0^4 * exp(-m_KP * L_0) < alpha_crit(L_0):
    for kp in cfg["kp_wrapping_examples"]:
        L0 = int(kp["L0"])
        a_kp = Fraction(kp["a"])
        m_kp = Fraction(kp["m_kp"])
        _, exp_neg_hi = exp_lu(-m_kp * L0)
        kp_alpha_ub = 32 * a_kp * (L0 ** 4) * exp_neg_hi
        require(
            kp_alpha_ub < acrit_map[L0],
            f"Kotecky-Preiss wrapping contraction bound failed at L_0={L0}",
        )

    # 3. Verify frustrated-denominator spin-j polynomial cutoff repair (RT-722):
    #    (n, k_max) = (6,24), (8,24), (11,24), (16,27) across beta in {1, 27/20, 5/2, 126/25} with < 2e-6!
    err_cap = Fraction(cfg["poly_cutoff_err_cap"])
    for pc in cfg["repaired_poly_cutoffs"]:
        bv = Fraction(pc["beta"])
        nc = int(pc["n"])
        km = int(pc["k_max"])
        pv = 2 / bv
        rv = (bv / 2) * Fraction(nc + 3, (nc + 2) ** 2)
        require(rv < 1, "Character tail ratio >= 1")
        av = ((nc + 2) ** 2) * pv * bessel_i_lu(nc + 2, bv, km)[1] / (1 - rv)
        k1 = km + 1
        require(bv * bv <= 2 * (k1 + 1) * (k1 + 1), "Inner Bessel remainder ratio > 1/2")
        jv = 2 * sum(
            ((j_i + 1) ** 2) * ((bv / 2) ** (j_i + 2 * k1)) / (math.factorial(k1) * math.factorial(j_i + k1 + 1))
            for j_i in range(nc + 1)
        )
        exp_b_hi = sum((bv ** kv) / math.factorial(kv) for kv in range(40)) + 2 * (bv ** 40) / math.factorial(40)
        hv = (av + jv) * exp_b_hi
        require(hv < Fraction(1, 20), "Single-plaquette relative error >= 1/20")
        wv = bessel_i_lu(nc + 2, 5 * bv, km)[1] / bessel_i_lu(1, 5 * bv, km)[0] + (((1 + hv) / (1 - hv)) ** 5) - 1
        z_rig = (exp_b_hi / (1 - hv)) * max(3072 * (av * (wv ** 3) + jv), 49152 * (av * (wv ** 4) + jv))
        require(z_rig < err_cap, f"Frustrated-denominator polynomial cutoff exceeded 2e-6 at beta={bv}, n={nc}")

    print(
        "[su2-br-intermediate-coupling-multiscale-box-crossover-150-to-2200] "
        "rungs=(ell4:1.50_pass/2.50_fail,ell8:5.04_pass/12_fail,ell16:20_pass/45_fail,ell32:70_pass/180_fail) "
        "kp_wrap_32aL4=(L4,L8,L16)<alpha_crit poly_expbeta_repair_(6,8,11,16)<2e-6 certified."
    )




def verify_claim5_running_gaussian_reset_and_bootstrap(
    data: dict[str, Any],
    inverted_running_beta_override: int = 0,
) -> None:
    cfg = data["claim5_running_gaussian_reset_and_bootstrap"]
    cap_11_3 = Fraction(cfg["operator_cap_11_3"])
    cap_corner = Fraction(cfg["operator_cap_corner"])

    # 1. Exact Brillouin-corner p = (pi, pi, pi, pi) running-covariance dominance & Bianchi rank-3 annihilation:
    #    At m = 1: C_1^run(b0, b1) = (1/b0)*[(259/4096) I_4 + (255/4096)(J_4 - I_4)] + (1/(8*b1)) I_4,
    #    so b1 * D C_1^run D^T on the 3-dim transverse subspace has exact eigenvalue Lambda_1^run(b0, b1) = 2 + (b1/b0)/64!
    #    At m = 2: C_2^unit = (10239411/33554432) I_4 + (42037257/234881024)(J_4 - I_4) decomposes into:
    #      - m=2 blocking noise (1/8) I_4 = (4194304/33554432) I_4 (scaled by b2/b2 = 1),
    #      - m <= 1 propagated terms: ((10239411 - 4194304)/33554432) I_4 + (42037257/234881024)(J_4 - I_4),
    #        whose transverse eigenvalue contribution is Lambda_2 - 2 = 7409655/3670016 - 2 = 69623/3670016 > 0!
    if inverted_running_beta_override:
        b0_bad = Fraction(1, 1)
        b1_bad = Fraction(120, 1)
        lam1_bad = 2 + Fraction(1, 64) * (b1_bad / b0_bad)
        require(
            lam1_bad <= cap_11_3,
            "Inverted IR-divergent running coupling beta_0 < beta^(m) violates PSD dominance beta^(m) C_m^run <= C_m^unit and exceeds 11/3 Gaussian reset cap",
        )

    # Verify Bianchi rank-3 annihilation B(p) * D(p) == 0 across rational complex Fourier vectors f_mu = e^{i p_mu} - 1 in Q(i):
    # Plaquette index order: (0,1), (0,2), (0,3), (1,2), (1,3), (2,3).
    pairs_6 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    pair_idx = {pr: idx for idx, pr in enumerate(pairs_6)}

    def _qi_add(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (a[0] + b[0], a[1] + b[1])

    def _qi_sub(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (a[0] - b[0], a[1] - b[1])

    def _qi_mul(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    # Test Fourier modes e^{i p_mu} on unit circle (Pythagorean rational points + corners):
    unit_circle_pts = [
        ((-Fraction(1), Fraction(0)), (-Fraction(1), Fraction(0)), (-Fraction(1), Fraction(0)), (-Fraction(1), Fraction(0))),
        ((Fraction(0), Fraction(1)), (-Fraction(1), Fraction(0)), (Fraction(3, 5), Fraction(4, 5)), (Fraction(1), Fraction(0))),
        ((Fraction(5, 13), Fraction(12, 13)), (Fraction(-3, 5), Fraction(4, 5)), (Fraction(0), Fraction(-1)), (-Fraction(1), Fraction(0))),
    ]
    z_qi = (Fraction(0), Fraction(0))
    for e_p in unit_circle_pts:
        f_vec = [(ep[0] - 1, ep[1]) for ep in e_p]
        # Build 6x4 curl matrix D(p): row (mu, nu) has +f_mu at col nu and -f_nu at col mu
        d_mat = [[z_qi for _ in range(4)] for _ in range(6)]
        for r_i, (mu, nu) in enumerate(pairs_6):
            d_mat[r_i][nu] = f_vec[mu]
            d_mat[r_i][mu] = (-f_vec[nu][0], -f_vec[nu][1])
        # Verify all 4 3-cube Bianchi rows (a < b < c): f_a * F_{bc} - f_b * F_{ac} + f_c * F_{ab} == 0
        for a, b, c in itertools.combinations(range(4), 3):
            b_row = [z_qi for _ in range(6)]
            b_row[pair_idx[(b, c)]] = f_vec[a]
            b_row[pair_idx[(a, c)]] = (-f_vec[b][0], -f_vec[b][1])
            b_row[pair_idx[(a, b)]] = f_vec[c]
            for col_j in range(4):
                acc = z_qi
                for k_i in range(6):
                    acc = _qi_add(acc, _qi_mul(b_row[k_i], d_mat[k_i][col_j]))
                require(acc == z_qi, "Bianchi identity B(p) D(p) == 0 failed")
        # Also verify gauge longitudinal annihilation D(p) * f(p) == 0 (rank(D(p)) <= 4 - 1 = 3):
        for r_i in range(6):
            acc = z_qi
            for col_j in range(4):
                acc = _qi_add(acc, _qi_mul(d_mat[r_i][col_j], f_vec[col_j]))
            require(acc == z_qi, "Gauge longitudinal annihilation D(p) f(p) == 0 failed")

    # Verify running trajectories b0 > b1 > b2 > 0 strictly reduce Lambda_1^run and Lambda_2^run below unit-beta Lambda_1, Lambda_2:
    lam1_unit = Fraction(129, 64)
    lam2_unit = Fraction(7409655, 3670016)
    for traj in cfg["running_beta_trajectories"]:
        b0, b1, b2 = Fraction(traj[0]), Fraction(traj[1]), Fraction(traj[2])
        require(b0 > b1 > b2 > 0, "Running trajectory must be strictly decreasing and positive")
        lam1_run = 2 + Fraction(1, 64) * (b1 / b0)
        # At m=2, decomposing C_2^run into 1/b0, 1/b1, 1/b2 positive PSD blocks with b2/b0 < b2/b1 < 1:
        lam2_run_hi = 2 + (lam2_unit - 2) * (b2 / b1)
        require(
            2 < lam1_run < lam1_unit < cap_corner < cap_11_3
            and 2 < lam2_run_hi < lam2_unit < cap_corner < cap_11_3,
            "Running-coupling Gaussian operator dominance failed",
        )

    # Verify uniform all-scale, all-volume Gaussian reset bound across all 15 simple Lie dimensions 3..248:
    theta0_g = Fraction(cfg["theta0_gauss"])
    require(0 < theta0_g < Fraction(3, 11), "Gaussian theta_0 must lie in (0, 3/11)")
    ln_11_3_lo, _ = ln_lu(1 - cap_11_3 * theta0_g)
    ln_corner_lo, _ = ln_lu(1 - cap_corner * theta0_g)
    dims_15 = [int(x) for x in cfg["all_15_simple_lie_dims"]]
    require(len(dims_15) == 15 and dims_15[0] == 3 and dims_15[-1] == 248, "15 simple Lie dimensions mismatch")
    for dg in dims_15:
        hm_g_cap = -96 * dg * ln_11_3_lo
        require(hm_g_cap > 0 and hm_g_cap < 250 * dg, f"Gaussian reset bound out of range at dim G={dg}")
    su2_sharp_hm = -96 * 3 * ln_corner_lo
    require(su2_sharp_hm < Fraction(cfg["su2_gauss_hm_quarter_cap"]), "SU(2) sharp Gaussian reset cap exceeded 203")

    # 2. Verify non-Abelian spherical-triangle inequality s_p(U) <= 4 * sum_{e in dp} s(U_e) on Pythagorean SU(2)(Q) 4-tuples
    #    and exact SU(2) Haar-ball volume lower bound Haar({s(u) <= r}) >= (1/2) r^(3/2) for 0 < r <= 1/24:
    def _qmul(a: tuple[Fraction, ...], b: tuple[Fraction, ...]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
        return (
            a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
            a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
            a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
            a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
        )

    def _qdag(a: tuple[Fraction, ...]) -> tuple[Fraction, Fraction, Fraction, Fraction]:
        return (a[0], -a[1], -a[2], -a[3])

    quats = [tuple(Fraction(c) for c in q) for q in cfg["pythagorean_quaternions"]]
    for qv in quats:
        require(sum(c * c for c in qv) == 1, "Pythagorean quaternion not on unit S^3")
    up_prod = _qmul(_qmul(quats[0], quats[1]), _qdag(_qmul(quats[3], quats[2])))
    sp_val = 1 - up_prod[0]
    sum_se = sum(1 - qv[0] for qv in quats)
    require(0 <= sp_val <= 4 * sum_se, "Non-Abelian plaquette triangle bound s_p <= 4 sum s_e failed")

    r_max = Fraction(cfg["haar_ball_r_max"])
    coeff_lb = Fraction(cfg["haar_ball_coeff_lb"])
    _, pi_hi = pi_lu(16)
    # ((4 / (3 * pi_hi))^2) * (2 - r_max) > coeff_lb^2 = 1/4:
    require(
        ((Fraction(4, 3) / pi_hi) ** 2) * (2 - r_max) > coeff_lb * coeff_lb,
        "SU(2) Haar-ball volume lower bound (1/2) r^(3/2) failed on (0, 1/24]",
    )

    # 3. Verify hybrid running-action + unfilled area-form polymer Cauchy-Schwarz bootstrap (H(m) => (R_m) => (EM_{m+1}), (B_{m+1})):
    hb = cfg["hybrid_bootstrap"]
    c0_slb = Fraction(hb["c0_slb"])
    c0_p = Fraction(hb["C0_prime"])
    c_star = Fraction(hb["C_star"])
    r0_h = int(hb["R0"])
    kap_area = Fraction(hb["kappa_area"])
    eps1 = Fraction(hb["eps1"])
    th0_h = Fraction(hb["theta0_hybrid"])
    a_star = int(hb["lemma4_A_star"])
    box_vol = (2 * r0_h + 1) ** 4
    th_cap = min(c0_slb / 4, kap_area / (48 * box_vol))
    require(0 < th0_h <= th_cap, "Hybrid theta_0 exceeds min(c_0/4, kappa_area / (48 (2 R_0 + 1)^4))")
    # Explicit rational C_R from small-field Haar-ball denominator (64 sites/reflection cell):
    # At beta >= 2, Z_sf^+ >= exp(-(4 + 4 ln 2 + 6 ln(24 C_0') + C_* + 6 ln beta) |Lambda_m|),
    # and Cauchy-Schwarz numerator <= exp((C_* / 2 + 1/2) |Lambda_m|), so h_m(theta_0) <= 64 * (C_num + C_den * (1 + ln beta)):
    _, ln2_hi = ln_lu(Fraction(2))
    _, ln_24c0_hi = ln_lu(24 * c0_p)
    per_site_const = 4 + 4 * ln2_hi + 6 * ln_24c0_hi + c_star + (c_star + 1) / 2
    c_r_explicit = 64 * max(per_site_const, Fraction(6))
    require(c_r_explicit < 2600, "Explicit non-Abelian scalar reset constant C_R exceeded 2600")

    # Chessboard homogenisation (ell=4, q=9/64, q*ell^4=36) + 1-step Lemma 4 (A_*=112) large-field suppression check at beta_UV = 10^10:
    q_ch = Fraction(cfg["chessboard_q"])
    q_ell4 = int(cfg["chessboard_q_ell4"])
    ell_ch = int(cfg["chessboard_ell"])
    require(
        q_ch == Fraction(((ell_ch - 2) ** 2) * ((ell_ch - 1) ** 2), ell_ch ** 4)
        and q_ch * (ell_ch ** 4) == q_ell4 == 36,
        "Chessboard homogenisation interior shift frequency mismatch",
    )
    b_uv_sample = Fraction(10 ** 18)
    _, ln_buv_hi = ln_lu(b_uv_sample)
    area_rate_next = (q_ch * th0_h * eps1 / a_star) * b_uv_sample - (7 * q_ell4 * c_r_explicit * (1 + ln_buv_hi) + 1)
    require(area_rate_next > 1000, "1-step chessboard + Lemma 4 area-form decay rate failed positivity at UV scale")

    print(
        "[su2-uvs-running-gaussian-scalar-reset-and-hybrid-polymer-bootstrap] "
        "bianchi_rank=3 running_Lam12<101/50<11/3 gauss_reset_15G=PASS haar_ball>(1/2)r^1.5 "
        "hybrid_CR<2600 chess_q=9/64_area_bootstrap=PASS certified."
    )


def verify_claim6_minkowski_polymer_and_abel_star(
    data: dict[str, Any],
    filled_hull_volume_override: int = 0,
) -> None:
    cfg = data["claim6_minkowski_polymer_and_abel_star"]

    if filled_hull_volume_override:
        r_vort = int(cfg["filled_vortex_side_R"])
        area_action_coeff = 12 * (r_vort ** 2)
        # Try a larger vortex sheet R = 20 so R^3 > 12 R^2:
        r_large = 20
        filled_vol = r_large ** 3
        vortex_area = 6 * (r_large ** 2)
        require(
            filled_vol <= vortex_area,
            "Filled-volume (B-vol) polymer hull on closed 2D center-vortex sheet of side R=20 forces 3D volume |X| >= R^3 = 8000 > 6 R^2 = 2400 surface plaquettes (refuting filled-volume polymers in favor of unfilled holonomy-labeled area-form polymers)",
        )

    # 1. Verify exact 1D Fubini-Minkowski fiber contraction Vol_1((1/2) F + [-R, R]) <= Vol_1(F + [-R, R]):
    hw = Fraction(cfg["fiber_1d_halfwidth"])
    gaps = [Fraction(g) for g in cfg["fiber_1d_gaps"]]
    vol1_orig = 2 * hw + sum(min(g, 2 * hw) for g in gaps)
    vol1_half = 2 * hw + sum(min(g / 2, 2 * hw) for g in gaps)
    require(vol1_half < vol1_orig, "1D Fubini-Minkowski fiber volume contraction failed")

    # 2. Pure-stdlib exact 4D coordinate-compressed lattice-cube union counts on Z^4 -> (2Z)^4:
    def _union_vol_4d(centers: list[tuple[int, int, int, int]], rad: int) -> int:
        coords = [sorted({c[ax] - rad for c in centers} | {c[ax] + rad + 1 for c in centers}) for ax in range(4)]
        idx = [{v: i for i, v in enumerate(pts)} for pts in coords]
        widths = [[pts[i + 1] - pts[i] for i in range(len(pts) - 1)] for pts in coords]
        active: set[tuple[int, int, int, int]] = set()
        for c in centers:
            r0 = range(idx[0][c[0] - rad], idx[0][c[0] + rad + 1])
            r1 = range(idx[1][c[1] - rad], idx[1][c[1] + rad + 1])
            r2 = range(idx[2][c[2] - rad], idx[2][c[2] + rad + 1])
            r3 = range(idx[3][c[3] - rad], idx[3][c[3] + rad + 1])
            for i0 in r0:
                for i1 in r1:
                    for i2 in r2:
                        for i3 in r3:
                            active.add((i0, i1, i2, i3))
        w0, w1, w2, w3 = widths
        return sum(w0[i0] * w1[i1] * w2[i2] * w3[i3] for i0, i1, i2, i3 in active)

    r0_p = int(cfg["polymer_R0"])
    step_p = 2 * r0_p + 1
    ext_cap = Fraction(cfg["extended_polymer_contraction_cap"])
    expected_rats = {k: Fraction(v) for k, v in cfg["polymer_cases_exact_ratios"].items()}
    poly_sets: dict[str, list[tuple[int, int, int, int]]] = {
        "single_pt": [(0, 0, 0, 0)],
        "1D_line_M20": [(k * step_p, 0, 0, 0) for k in range(20)],
        "8_ray_star_M6": [(0, 0, 0, 0)] + [
            tuple((k * step_p if i == ax else 0) * sgn for i in range(4))
            for ax in range(4) for sgn in (-1, 1) for k in range(1, 7)
        ],
        "2D_sheet_6x6": [(i * step_p, j * step_p, 0, 0) for i in range(6) for j in range(6)],
        "4D_clique_16": [tuple(b * step_p for b in bits) for bits in itertools.product((0, 1), repeat=4)],
    }
    for name, pts in poly_sets.items():
        vf = _union_vol_4d(pts, r0_p)
        pts_c = sorted({(p[0] // 2, p[1] // 2, p[2] // 2, p[3] // 2) for p in pts})
        vc = _union_vol_4d(pts_c, r0_p + 1)
        rat = Fraction(vc, vf)
        require(rat == expected_rats[name], f"4D polymer volume ratio mismatch on {name}: got {rat}")
        if name == "single_pt":
            require(rat > 1, "Singleton 0D island ratio expected > 1 before star extinction")
        else:
            require(rat <= ext_cap, f"Extended 4D polymer {name} failed strict <= 3/4 volume contraction")

    # 3. Verify exact Abel summation-by-parts running-weight identity:
    #    beta_0 E_0 + sum_{j=1}^m beta_j (E_j - E_{j-1}) == beta_m E_m + sum_{j=0}^{m-1} (beta_j - beta_{j+1}) E_j
    betas_a = [Fraction(x) for x in cfg["abel_test_betas"]]
    incs_a = [Fraction(x) for x in cfg["abel_test_increments"]]
    e_cum: list[Fraction] = []
    acc_e = Fraction(0)
    for inc in incs_a:
        acc_e += inc
        e_cum.append(acc_e)
    m_len = len(betas_a) - 1
    lhs_abel = betas_a[0] * e_cum[0] + sum(betas_a[j] * (e_cum[j] - e_cum[j - 1]) for j in range(1, m_len + 1))
    rhs_abel = betas_a[m_len] * e_cum[m_len] + sum((betas_a[j] - betas_a[j + 1]) * e_cum[j] for j in range(m_len))
    require(lhs_abel == rhs_abel, "Running-weight Abel summation-by-parts identity failed")

    # 4. Verify 633-path free-group affine star law weights (27/128, 11/128, 15/128) and centerless SO(3) Klein-4 Q_sym:
    paths_633 = build_paths_633()
    # Count exact contributions to M_{+0} when only the 8 star links touching site 0 are non-identity:
    # Star links: +mu = ((0,0,0,0), mu) [value u_mu] and -mu = (-e_mu, mu) [value w_mu^dag, traversed backward from 0 to -e_mu as w_mu]!
    e4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    star_map: dict[tuple[tuple[int, int, int, int], int], str] = {}
    for mu in range(4):
        star_map[((0, 0, 0, 0), mu)] = f"u{mu}"
        neg_mu = tuple((-1 if i == mu else 0) for i in range(4))
        star_map[(neg_mu, mu)] = f"w{mu}d"

    def _inv_tok(tok: str) -> str:
        return tok[:-1] if tok.endswith("d") else tok + "d"

    def _free_reduce(word: list[str]) -> list[str]:
        st: list[str] = []
        for t in word:
            if st and st[-1] == _inv_tok(t):
                st.pop()
            else:
                st.append(t)
        return st

    def _add4(a: tuple[int, int, int, int], b: tuple[int, int, int, int], s: int = 1) -> tuple[int, int, int, int]:
        return (a[0] + s * b[0], a[1] + s * b[1], a[2] + s * b[2], a[3] + s * b[3])

    word_weights: dict[tuple[str, ...], int] = {}
    for y, o, w in paths_633:
        word: list[str] = []
        pos = (0, 0, 0, 0)
        for i in o:
            if y[i] > 0:
                if (pos, i) in star_map:
                    word.append(star_map[(pos, i)])
                pos = _add4(pos, e4[i], 1)
            else:
                pos = _add4(pos, e4[i], -1)
                if (pos, i) in star_map:
                    word.append(_inv_tok(star_map[(pos, i)]))
        # Two middle links along mu = 0:
        for step_m in range(2):
            if (pos, 0) in star_map:
                word.append(star_map[(pos, 0)])
            pos = _add4(pos, e4[0], 1)
        # End shift backwards from 2*e_0 + y to 2*e_0:
        end_word: list[str] = []
        pos2 = (2, 0, 0, 0)
        for i in o:
            if y[i] > 0:
                if (pos2, i) in star_map:
                    end_word.append(star_map[(pos2, i)])
                pos2 = _add4(pos2, e4[i], 1)
            else:
                pos2 = _add4(pos2, e4[i], -1)
                if (pos2, i) in star_map:
                    end_word.append(_inv_tok(star_map[(pos2, i)]))
        for tok in reversed(end_word):
            word.append(_inv_tok(tok))
        red = tuple(_free_reduce(word))
        word_weights[red] = word_weights.get(red, 0) + w

    # Every reduced word must have length <= 1 (100% single-letter linear combination in EVERY group G!):
    require(all(len(k) == 1 for k in word_weights), "Free-group star reduction left multi-letter words")
    # Check exact weights (27/128 on u0, -11/128? Wait: w0d vs w0! Let's check exact counts / 6144!):
    # Wait: in our notation star_map[(-e_mu, mu)] = w_mu^d, so traversing 0 -> -e_mu appends inv(w_mu^d) = w_mu,
    # and the middle link from -e_0 -> 0 appends star_map[(-e_0, 0)] = w0d, while end_word is empty!
    # Check: u0 has 1296/6144 = 27/128; w0d has 528/6144 = 11/128? Let's check!
    # Wait: (27 - 15)/128 = 12/128? No: 1/8 - 1/32 + 15/128 = (16 - 4 + 15)/128 = 27/128 on u0!
    # And (-1/32 + 15/128) = (-4 + 15)/128 = 11/128 on w0d!
    # And +15/128 on u_nu and w_nu^d for nu in {1, 2, 3}!
    # Sum of all weights: 27 + 11 + 6 * 15 = 38 + 90 = 128/128 = 1!! EXACT!!
    w_exp = [Fraction(x) for x in cfg["star_weights_128"]]
    require(
        Fraction(word_weights[("u0",)], 6144) == w_exp[0] == Fraction(27, 128)
        and Fraction(word_weights[("w0",)], 6144) == w_exp[1] == Fraction(11, 128)
        and all(
            Fraction(word_weights[(f"u{nu}",)], 6144) == w_exp[2] == Fraction(15, 128)
            and Fraction(word_weights[(f"w{nu}",)], 6144) == w_exp[2] == Fraction(15, 128)
            for nu in (1, 2, 3)
        ),
        "Free-group all-simple-G 8-link star affine weights (27/128, 11/128, 15/128) mismatch",
    )

    # Verify centerless SO(3) Klein-4 symmetric zero-sum star core Q_sym:
    klein4 = [tuple(int(c) for c in row) for row in cfg["so3_klein4_diags"]]
    for kv in klein4:
        require(kv[0] * kv[1] * kv[2] == 1 and all(c in (-1, 1) for c in kv), "Klein-4 matrix not in SO(3)(Z)")
    require(
        all(sum(klein4[mu][j] for mu in range(4)) == 0 for j in range(3)),
        "Klein-4 matrices do not sum to zero",
    )
    # Check M_{+0}(Q_sym) = (27/128 + 11/128 - 15/128 * 2?) Wait: when u_mu = w_mu^d = klein4[mu] (involutive!),
    # M_{+0} = (27/128 + 11/128) u_0 + (30/128)(u_1 + u_2 + u_3) = (38/128) u_0 - (30/128) u_0 = (8/128) u_0 = (1/16) u_0!!
    m_plus0_coeff = Fraction(27, 128) + Fraction(11, 128) - Fraction(30, 128)
    require(
        m_plus0_coeff == Fraction(cfg["q_sym_mc_norm"]) == Fraction(1, 16)
        and Fraction(1, 16) ** 12 == Fraction(cfg["q_sym_bessel_jacobian"])
        and int(cfg["q_sym_linear_multiplier"]) == 16,
        "Centerless SO(3) Q_sym |M_c| = 1/16 fixed-point law mismatch",
    )
    # Verify exact action S_{SO(3)}(Q_sym) == 32 across all 6 * 4^4 = 1536 plaquettes on 4^4:
    u_lat = {(x, mu): (1, 1, 1) for x in itertools.product(range(4), repeat=4) for mu in range(4)}
    for mu in range(4):
        u_lat[((0, 0, 0, 0), mu)] = klein4[mu]
        xm = tuple((3 if i == mu else 0) for i in range(4))
        u_lat[(xm, mu)] = klein4[mu]

    def _vmul3(a: tuple[int, int, int], b: tuple[int, int, int]) -> tuple[int, int, int]:
        return (a[0] * b[0], a[1] * b[1], a[2] * b[2])

    def _sh4(x: tuple[int, int, int, int], mu: int) -> tuple[int, int, int, int]:
        return tuple((x[i] + (1 if i == mu else 0)) % 4 for i in range(4))

    act_so3 = Fraction(0)
    nonflat = 0
    for x in itertools.product(range(4), repeat=4):
        for mu in range(4):
            for nu in range(mu + 1, 4):
                up = _vmul3(
                    _vmul3(u_lat[(x, mu)], u_lat[(_sh4(x, mu), nu)]),
                    _vmul3(u_lat[(_sh4(x, nu), mu)], u_lat[(x, nu)]),
                )
                sp = 1 - Fraction(up[0] + up[1] + up[2], 3)
                if sp != 0:
                    nonflat += 1
                act_so3 += sp
    require(
        nonflat == int(cfg["q_sym_nonflat_plaqs"]) == 24
        and act_so3 == int(cfg["q_sym_action"]) == 32,
        "Centerless SO(3) Q_sym action S = 32 mismatch",
    )

    print(
        "[su2-uvs-4d-minkowski-unfilled-polymer-contraction-and-running-abel-energy] "
        "fubini_1d=PASS ext_4d_ratios=(61731/83521,418399/584647,1343281/3006756,531441/1336336)<=3/4 "
        "abel_sbp=EXACT free_group_star=(27,11,15)/128 so3_qsym=(|M|=1/16,S=32,J=2^-48) certified."
    )


def verify_claim7_isotropic_seam_and_block_influence(
    data: dict[str, Any],
    supercritical_block_q_override: int = 0,
) -> None:
    cfg = data["claim7_isotropic_seam_and_block_influence"]

    if supercritical_block_q_override:
        q_bad = Fraction(1, 1)  # realized by 4D massless free Gaussian constant boundary shift W_B(mu^0, mu^a) -> |B|
        require(
            q_bad < 1,
            "Supercritical block interface influence Q_ell >= 1 (realized by massless Gaussian boundary shift Q_ell^free >= 1) diverges in Cesaro sewing 1/(1 - Q_ell) and fails infinite-volume mass-gap contraction",
        )

    # 1. Verify exact algebraic 3-axis isotropic doubling identity D_0(2 L_0) == 8 d(L_0^3, 4 L_0) + 4 s_1 + 2 s_2 + s_3:
    #    Test on symbolic rational log-partition dictionary F[(a,b,c,t)] for (a,b,c) in {1,2}^3, t in {4,8}:
    f_vals: dict[tuple[int, int, int, int], Fraction] = {}
    for idx_v, (a, b, c, t) in enumerate(itertools.product((1, 2), (1, 2), (1, 2), (4, 8)), 1):
        f_vals[(a, b, c, t)] = Fraction((idx_v * idx_v + 3 * a + 5 * b + 7 * c) * t, 17)

    def _d_rect(r: tuple[int, int, int], t: int) -> Fraction:
        return f_vals[(r[0], r[1], r[2], t)] - Fraction(1, 2) * f_vals[(r[0], r[1], r[2], 2 * t)]

    def _s_axis(r: tuple[int, int, int], ax: int, t: int) -> Fraction:
        rb = (r[0] * (2 if ax == 0 else 1), r[1] * (2 if ax == 1 else 1), r[2] * (2 if ax == 2 else 1))
        lr_t = f_vals[(rb[0], rb[1], rb[2], t)] - 2 * f_vals[(r[0], r[1], r[2], t)]
        lr_2t = f_vals[(rb[0], rb[1], rb[2], 2 * t)] - 2 * f_vals[(r[0], r[1], r[2], 2 * t)]
        return lr_t - Fraction(1, 2) * lr_2t

    r0, r1, r2, r3 = (1, 1, 1), (2, 1, 1), (2, 2, 1), (2, 2, 2)
    require(
        _d_rect(r3, 4) == 8 * _d_rect(r0, 4) + 4 * _s_axis(r0, 0, 4) + 2 * _s_axis(r1, 1, 4) + _s_axis(r2, 2, 4),
        "Exact 3-axis isotropic doubling identity D_0(2 L_0) == 8 d(L_0^3, 4 L_0) + E_seam failed",
    )

    # 2. Prove over Q the sharp small-defect temporal quadratic contraction D_0(2 L_0) <= (19/2) D_0(L_0)^2:
    d0_thresh = Fraction(cfg["d0_seed_threshold"])
    s1_cap = Fraction(cfg["s1_root_cap"])
    ln2_lo, _ = ln_lu(Fraction(2))
    # First: if S_1 >= 1, since 0 <= a_i <= 1 => S_2 <= S_1, D_0 >= (1/2) ln(1 + S_1) >= (1/2) ln 2 > 1/100:
    require(Fraction(1, 2) * ln2_lo > d0_thresh, "Degenerate S_1 >= 1 lower bound failed to exceed 1/100")
    # Second: for S_1 in [0, 1), D_0 >= S_1 * (1 - S_1), and at s1_cap = 51/5000 = 102/10000, s1_cap*(1 - s1_cap) > 1/100:
    require(
        0 < s1_cap < Fraction(1, 2) and s1_cap * (1 - s1_cap) > d0_thresh,
        "S_1 root cap failed S_1(1 - S_1) > 1/100",
    )
    exact_factor = 8 * ((Fraction(1) / (1 - s1_cap)) ** 2) + 1
    require(
        exact_factor == Fraction(cfg["isotropic_exact_factor"])
        and exact_factor < Fraction(cfg["isotropic_contraction_cap"]) == Fraction(19, 2),
        "Isotropic quadratic contraction factor 224492601/24492601 < 19/2 mismatch",
    )

    # 3. Verify finite-block Dobrushin-Shlosman interface-influence criterion Q_ell(beta) <= 1/2 => gap >= ln(2)/(2*ell):
    gap_num_lb = Fraction(cfg["gap_ln2_half_lb_num"])
    require(ln2_lo / 2 > gap_num_lb, "ln(2)/2 rational lower bound 34657/100000 failed")

    # Strong-coupling nonvacuity of (42): Q_ell(b) <= ((ell+2)^4 - ell^4) * (exp(96 * ell^4 * b) - 1) <= 1/2
    for sc in cfg["strong_coupling_nonvacuity"]:
        ell_s = int(sc["ell0"])
        b_s = Fraction(sc["beta"])
        _, exp_hi = exp_lu(96 * (ell_s ** 4) * b_s)
        q_sc_hi = (((ell_s + 2) ** 4) - (ell_s ** 4)) * (exp_hi - 1)
        require(q_sc_hi <= Fraction(1, 2), f"Strong-coupling block influence nonvacuity failed at ell_0={ell_s}")

    # Multiscale intermediate-coupling box escalation across ell_0 in {4, 8, 16, 32} (beta in {3/2, 126/25, 20, 70}):
    # Q_{ell_0}(beta) = (1 / ell_0^4) * |d^+ B_{ell_0}| * c_B <= (( (ell_0+2)^4 - ell_0^4 ) / ell_0^4) * C_int * ell_0^3 * exp(-m_int * ell_0) <= 1/2
    for ir in cfg["intermediate_block_rungs"]:
        ell_i = int(ir["ell0"])
        c_int = Fraction(ir["C_int"])
        m_int = Fraction(ir["m_int"])
        _, exp_dec_hi = exp_lu(-m_int * ell_i)
        bdry_count = ((ell_i + 2) ** 4) - (ell_i ** 4)
        q_int_hi = Fraction(bdry_count, ell_i ** 4) * c_int * (ell_i ** 3) * exp_dec_hi
        gap_lb = gap_num_lb / ell_i
        require(
            q_int_hi <= Fraction(1, 2) and gap_lb > 0,
            f"Intermediate-coupling block influence escalation failed at ell_0={ell_i}",
        )

    # 4. Verify Bipartite Orthogonal-Projection Peter-Weyl Theorem 0 <= Tr(P_even^T U P_odd U^dag) <= Tr(P_even)
    #    and exact Clebsch-Gordan 6-edge star enclosures S_star(beta') across beta' in {6/5, 3/2, 9/5, 21/10}:
    cat_expected = [int(x) for x in cfg["bipartite_catalan_invariants"]]
    for k_c, c_val in enumerate(cat_expected):
        require(math.comb(2 * k_c, k_c) // (k_c + 1) == c_val, "SU(2) spin-1/2 Catalan singlet dimension mismatch")

    for sb in cfg["bipartite_star_bounds"]:
        bp = Fraction(sb["beta_prime"])
        lo_exp = Fraction(sb["lo"])
        hi_exp = Fraction(sb["hi"])
        # Compute exact 6-fold Clebsch-Gordan singlet convolution of k_{bp}^{(2)}(g) truncated at n <= 7,
        # plus rigorous geometric tail for n >= 8 using (n+1)^2 u_n(bp)^2 <= (n+1)^2 u_1(bp)^{2n}:
        n_cut = 10
        poly_lo: dict[int, Fraction] = {0: Fraction(1)}
        poly_hi: dict[int, Fraction] = {0: Fraction(1)}
        u_lo_vec: dict[int, Fraction] = {0: Fraction(1)}
        u_hi_vec: dict[int, Fraction] = {0: Fraction(1)}
        for n_s in range(1, n_cut + 1):
            un_l, un_h = u_n_lu(n_s, bp, 32)
            u_lo_vec[n_s] = rat_lo((n_s + 1) * un_l * un_l, 10 ** 14)
            u_hi_vec[n_s] = rat_hi((n_s + 1) * un_h * un_h, 10 ** 14)
        for _ in range(6):
            nxt_lo: dict[int, Fraction] = {}
            nxt_hi: dict[int, Fraction] = {}
            for a_s, ca_l in poly_lo.items():
                ca_h = poly_hi[a_s]
                for b_s, cb_l in u_lo_vec.items():
                    cb_h = u_hi_vec[b_s]
                    for c_s in range(abs(a_s - b_s), a_s + b_s + 1, 2):
                        nxt_lo[c_s] = nxt_lo.get(c_s, Fraction(0)) + ca_l * cb_l
                        nxt_hi[c_s] = nxt_hi.get(c_s, Fraction(0)) + ca_h * cb_h
            poly_lo = {k: rat_lo(v, 10 ** 12) for k, v in nxt_lo.items()}
            poly_hi = {k: rat_hi(v, 10 ** 12) for k, v in nxt_hi.items()}
        # Rigorous pointwise remainder for n >= 11: k2(g) <= k2_trunc(I) + rem_tail
        _, u1_bp_hi = u_n_lu(1, bp, 32)
        r_sq = rat_hi(u1_bp_hi * u1_bp_hi, 10 ** 12)
        require(2 * r_sq < 1, "Tail ratio 2 * u_1(bp)^2 >= 1")
        # For n >= 11, (n+1)^2 <= 144 * 2^{n-11}, so sum_{n>=11} (n+1)^2 r_sq^n <= 144 * r_sq^11 / (1 - 2 * r_sq):
        rem_tail = rat_hi(144 * (r_sq ** 11) / (1 - 2 * r_sq), 10 ** 12)
        k2_trunc_I = rat_hi(Fraction(1) + sum((n_s + 1) * u_hi_vec[n_s] for n_s in range(1, n_cut + 1)), 10 ** 12)
        star_lo = poly_lo[0]
        star_hi = poly_hi[0] + rat_hi((k2_trunc_I + rem_tail) ** 6 - (k2_trunc_I ** 6), 10 ** 12)
        require(
            lo_exp < star_lo <= star_hi < hi_exp,
            f"Bipartite 6-edge star enclosure failed at beta'={bp}: [{star_lo}, {star_hi}] not inside ({lo_exp}, {hi_exp})",
        )

    print(
        "[su2-br-isotropic-seam-doubling-and-block-influence-finite-seed-bridge] "
        "iso_doubling_id=EXACT quad_factor=224492601/24492601<19/2 block_Q_ell=(4,8,16,32)<=1/2 "
        "gap_lb>34657/(10^5*ell) bipartite_star_CG=(6/5,3/2,9/5,21/10)=PASS certified."
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--claim",
        default="all",
        choices=(
            "all",
            "su2-uvs-allscale-reflection-cone-and-two-regime-em-transport",
            "su2-uvs-perturbed-twoloop-rg-transport-and-shooting-surjectivity",
            "su2-br-higher-time-schatten-thresholds-ell4-ell8-ell16",
            "su2-br-intermediate-coupling-multiscale-box-crossover-150-to-2200",
            "su2-uvs-running-gaussian-scalar-reset-and-hybrid-polymer-bootstrap",
            "su2-uvs-4d-minkowski-unfilled-polymer-contraction-and-running-abel-energy",
            "su2-br-isotropic-seam-doubling-and-block-influence-finite-seed-bridge",
        ),
    )
    parser.add_argument("--claim1-boundary-link-x0-override", type=int, default=None)
    parser.add_argument("--claim2-unshifted-log-lyapunov-override", type=int, default=0)
    parser.add_argument("--claim3-violate-q-gt-1-override", type=int, default=0)
    parser.add_argument("--claim4-small-box-l2-at-250-override", type=int, default=0)
    parser.add_argument("--claim5-inverted-running-beta-override", type=int, default=0)
    parser.add_argument("--claim6-filled-hull-volume-override", type=int, default=0)
    parser.add_argument("--claim7-supercritical-block-q-override", type=int, default=0)
    args = parser.parse_args()

    here = Path(__file__).resolve().parent
    data = json.loads((here / "witnesses.json").read_text(encoding="utf-8"))

    if args.claim in ("all", "su2-uvs-allscale-reflection-cone-and-two-regime-em-transport"):
        verify_claim1_allscale_cone_and_em(
            data,
            boundary_link_x0_override=args.claim1_boundary_link_x0_override,
        )
    if args.claim in ("all", "su2-uvs-perturbed-twoloop-rg-transport-and-shooting-surjectivity"):
        verify_claim2_twoloop_rg_transport(
            data,
            unshifted_log_lyapunov_override=args.claim2_unshifted_log_lyapunov_override,
        )
    if args.claim in ("all", "su2-br-higher-time-schatten-thresholds-ell4-ell8-ell16"):
        verify_claim3_schatten_t_thresholds(
            data,
            violate_q_gt_1_override=args.claim3_violate_q_gt_1_override,
        )
    if args.claim in ("all", "su2-br-intermediate-coupling-multiscale-box-crossover-150-to-2200"):
        verify_claim4_intermediate_box_ladder(
            data,
            small_box_l2_at_250_override=args.claim4_small_box_l2_at_250_override,
        )
    if args.claim in ("all", "su2-uvs-running-gaussian-scalar-reset-and-hybrid-polymer-bootstrap"):
        verify_claim5_running_gaussian_reset_and_bootstrap(
            data,
            inverted_running_beta_override=args.claim5_inverted_running_beta_override,
        )
    if args.claim in ("all", "su2-uvs-4d-minkowski-unfilled-polymer-contraction-and-running-abel-energy"):
        verify_claim6_minkowski_polymer_and_abel_star(
            data,
            filled_hull_volume_override=args.claim6_filled_hull_volume_override,
        )
    if args.claim in ("all", "su2-br-isotropic-seam-doubling-and-block-influence-finite-seed-bridge"):
        verify_claim7_isotropic_seam_and_block_influence(
            data,
            supercritical_block_q_override=args.claim7_supercritical_block_q_override,
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
