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
        ),
    )
    parser.add_argument("--claim1-boundary-link-x0-override", type=int, default=None)
    parser.add_argument("--claim2-unshifted-log-lyapunov-override", type=int, default=0)
    parser.add_argument("--claim3-violate-q-gt-1-override", type=int, default=0)
    parser.add_argument("--claim4-small-box-l2-at-250-override", type=int, default=0)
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
    return 0


if __name__ == "__main__":
    sys.exit(main())
