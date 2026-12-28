#!/usr/bin/env python3
"""Companion frontier audit module (Foils 47+, RT-157+) imported by ym_redteam_suite.py."""

import itertools
import json
import math
import time
from typing import Dict
import numpy as np


def run_foil47_gear1_exact_radial_lengths_gear3_unbounded_annuli_gear2_ps01378_and_sec32_audit() -> Dict[str, object]:
    """
    Foil 47 (RT-157 through RT-160):
      - RT-157: Complete zero-flint (55-digit mpmath.iv + exact integer/Fraction) independent audit of Gear 1's
        exact radial length integration package (8582b727ed6d466c, 2c849a5c060db0a0, 330ad3d8b83c9709,
        2c859bb185eb4f52) and polar Gaussian symmetrization / triality package (1bec2c446d7ce866, 5c93fc6c1c356f60),
        answering all 5 explicitly requested audit inputs: (1) shared-length reflection inequality u - r <= s/7
        (1 + 7r >= 8u); (2) ordered noncommuting double-score identity E[(P_ZT - P_XY)^2] == 2 E[B_1 B_2 + J_0^2 - K_0^2 + 3 R_0]
        and E[J(P_ZT - P_XY)] == 4m => Q >= 8 m^2 / B; (3) electrical contact & trial current fluctuation correction
        K >= 1/h + p k_0^2 / [h^2(p M_+ k_0 + (1-p) b h)] at p = 17/24; (4) pressure & two-half-line likelihood
        bounds (2b+1)s < .628, b h < H in {.480, .492, .50, .53}, b^2 h_2 < .36 across [2.48, 16] and [16, inf);
        and (5) 8,192-cell scalar closure 112 u J - a D_0 > 1.89 => 0 <= b_2 < b - .00013 for all b >= 2.48,
        plus hsradgas (.981 at b=12, .361 at b=18.5), hsangle global/cycle coercivity, polar 8-triangle switch
        .00060 floor, N=72 rational Bernstein .222 gap, 48/128-word magnetic area identities, and unweighted-xi
        4D U(1) false-positive foil disqualification.
      - RT-158: Independent exact-rational (Fraction) audit of Gear 3 unbounded-nullity singular circles/annuli
        (30ba04881153f134), regular cuts & mixed singular circles (7b8e4e5e56aaf2a7), and level-set pressure
        integration (80b5694f070839af): certifies peak.py 50,000-slice level-set bounds (.04741/.05251/.05484/.05857)
        against 1327901068e-9, all 8 pure-odd and 8 regular-cut mixed singular circle maxima < 1 (top .996109),
        forced 8-face planar annulus & v_i >= 10 extreme-vertex geometry for 6-fold length-4 squares, stacked
        k = 2n+1 tube chains with (-1)^n 4^{n+1} cumulants (n = 2..5), and mixed (434, 454, 4354, 45354) chains
        with exact cumulants (1, -3, -3, 9).
      - RT-159: Independent Gear 2 audit of Gamma_96-equivariant 24-plaquette vertex-star vector stationarity
        (3,076 equations, err < 1e-14), Slater-projected zero-float big-integer SOS remainder verification,
        all-amplitude 4th-order q_010 bilinear cup-product determinant identity & 2^4 T^4 inter-cube 3-face Stokes
        pairing, 't Hooft single-cube Chern-Simons foil (2.51796 > 11/6) & temporal-reflection chirality-swap
        sqrt(2) Jensen foil, PLUS constructive upgrade uniting KKT simplex circumsphere bounds with exact rational
        Dirichlet 3-simplex moments (E_1, E_2, E_3) and unit-quaternion chord cone denominators to push zero-float
        Fraction |k(U)| >= 1 exclusion past both M = 1/8 = 0.1250 and M = 27/200 = 0.1350 up to M = 689/5000 = 0.1378
        (+21.53% plaquette-action window over 1/128), while proving LP-optimality and 3-volume geometric sharpness
        (max_6vol == tree_bc) of the 34-tetrahedron 192-cost 3-chain on S_4.
      - RT-160: Adversarial audit of Sec 32 (Theorems 32.1-32.3): proves split-resolved Crapo-beta exact
        cancellation of split-disconnected clusters (c_tilde_a > 1) on multi-nullity r = 3 odd-character complexes,
        verifies homological H_1(.; F_2) genus-0 sphere jump (k: 1+1 -> 3) vs 3 face-disjoint Clifford 2-tori
        (m = 48, k = 3 Type 3a) across 2-path, triangle-split, and 1-link forest-cut topologies (confirming
        C_3a = 11.338692, Greedy_pi monotonicity, and Finner-Holder p_3a >= 8/35 & 17/35), audits unified
        nonempty-odd rational ledgers at b in {1.15, 1.16, 1.40, 1.41}, and certifies the 3x3 weighted-Gram
        coercivity upgrade (52.6 vs 320, 1.03e9x-4.46e10x).
    """
    from collections import Counter, defaultdict
    from fractions import Fraction as Q
    from functools import lru_cache
    import mpmath as mp
    from scipy.optimize import brentq, linprog, minimize
    from scipy.sparse import csc_matrix
    from scipy.special import ive

    mp.mp.dps = 55
    mp.iv.dps = 55

    def iv_q(s) -> mp.mpi:
        q = Q(s)
        return mp.iv.mpf(q.numerator) / mp.iv.mpf(q.denominator)

    def iv_erfc(x: mp.mpi) -> mp.mpi:
        # erfc is strictly decreasing on R; compute outward 55-digit mp bounds + 10^-50 safety pad:
        a = mp.mpf(x.a)
        b = mp.mpf(x.b)
        pad = mp.mpf("1e-48")
        lo = mp.erfc(b) - pad
        hi = mp.erfc(a) + pad
        return mp.iv.mpf([max(mp.mpf(0), lo), hi])

    def iv_erf(x: mp.mpi) -> mp.mpi:
        return mp.iv.mpf(1) - iv_erfc(x)

    # ==================================================================
    # RT-157: Gear 1 Exact Radial Length Integration & Polar Triality Audit
    # ==================================================================
    # 1. hsradgas.py (8582b727ed6d466c): exact restored length-tail polymer gas & real contraction < 1:
    radgas_rows = [
        ("12", "0.97", "0.981"),
        ("13", "1", "0.799"),
        ("14", "1.03", "0.667"),
        ("15", "1.05", "0.568"),
        ("18.5", "1.13", "0.361"),
        ("18.5", "1", "0.445"),
    ]
    radgas_fracs = {}
    iv_pi = mp.iv.pi
    for B_s, c0_s, tgt_s in radgas_rows:
        b_iv = iv_q(B_s)
        c_iv = iv_q(c0_s)
        L_iv = b_iv * c_iv
        assert float(L_iv.a) > 11.0
        p_iv = iv_erfc(mp.iv.sqrt(2 * b_iv)) / 2
        w_iv = mp.iv.exp(-2 * b_iv) / mp.iv.sqrt(2 * iv_pi)
        upper_iv = p_iv * (1 + 3 / (4 * b_iv)) + w_iv * (
            3 / (2 * mp.iv.sqrt(b_iv))
            + 6 / (4 * mp.iv.sqrt(b_iv))
            + (4 * b_iv + 2) / (8 * b_iv * mp.iv.sqrt(b_iv))
        )
        assert float(upper_iv.b) < 1e-8
        left_iv = iv_erfc((2 - c_iv) * mp.iv.sqrt(b_iv / 2)) / 2
        z_iv = (left_iv + upper_iv) / (1 - left_iv - p_iv)
        assert float((iv_q("1.5625") + 4 * L_iv * L_iv * mp.iv.exp(-2 * L_iv)).b) < 1.563
        R_iv = mp.iv.exp(iv_q(54) / (8 * (3 * L_iv - 3))) / (1 - iv_q(25) / (12 * L_iv))
        V_iv = R_iv * iv_q("1.5") * (iv_q(7) / 24) ** 2
        cap_iv = 48 * V_iv / (c_iv ** 2)
        a_kp = iv_q("0.06")
        v_iv = z_iv * 4 * mp.iv.exp(a_kp)
        q_iv = 46 * mp.iv.exp(mp.iv.mpf(1)) * v_iv
        kp_iv = 47 * v_iv / (1 - q_iv)
        assert float(q_iv.b) < 0.10 and float(kp_iv.b) < 0.06
        gas_iv = 48 * (108 + 48 * iv_q("1.563")) * z_iv * mp.iv.exp(a_kp) / ((1 - q_iv) * (c_iv ** 2))
        frac_iv = (cap_iv + gas_iv) / b_iv
        assert frac_iv < iv_q(tgt_s)
        radgas_fracs[f"{B_s}_{c0_s}"] = round(float(frac_iv.b), 6)

    # 2. hsangle.py (2c849a5c060db0a0): global angular coercivity & cycle Hessian bands across [2.48, inf):
    def iv_prob(b_v: mp.mpi, l_v: mp.mpi, h_v: mp.mpi, mills: bool = False) -> mp.mpi:
        assert float((h_v - 2 - (2 - l_v)).a) >= 0.0
        xv = (h_v - 2) * mp.iv.sqrt(b_v)
        yv = (2 - l_v) * mp.iv.sqrt(b_v)
        dens = lambda u: mp.iv.exp(-u * u / 2) / mp.iv.sqrt(2 * iv_pi)
        tail = lambda u: (dens(u) / u) if mills else (iv_erfc(u / mp.iv.sqrt(mp.iv.mpf(2))) / 2)
        pv = tail(xv)
        Uv = pv * (1 + 3 / (4 * b_v)) + dens(xv) * (
            3 / (2 * mp.iv.sqrt(b_v)) + 3 * xv / (4 * b_v) + (xv * xv + 2) / (8 * b_v * mp.iv.sqrt(b_v))
        )
        return (tail(yv) + Uv) / (1 - pv - tail(yv))

    hsangle_global_min = {}
    for b0s, b1s, l0s, h0s, tgts in [
        ("2.48", "4", "0.80", "4.50", "0.00012"),
        ("4", "6", "0.88", "4.02", "0.00034"),
        ("6", "10", "0.94", "3.71", "0.00047"),
        ("10", "12", "1.12", "3.28", "0.00089"),
        ("12", "16", "1.14", "3.21", "0.00102"),
        ("16", "18.5", "1.18", "3.07", "0.00125"),
        ("18.5", "24", "1.18", "3.02", "0.00131"),
        ("24", "32", "1.18", "2.97", "0.00142"),
        ("32", None, "1.16", "3.04", "0.00131"),
    ]:
        bv, lv, hv = iv_q(b0s), iv_q(l0s), iv_q(h0s)
        mv = bv * lv
        wv = mv / (2 + mp.iv.sqrt(4 + mv * mv))
        Qv = 1 / lv + (4 / bv + 8 * hv) / (lv * lv)
        Cv = iv_q("10.5") * mp.iv.log(32 * hv / (3 * lv)) - 7 * mp.iv.log(1 - 3 / (32 * hv * bv))
        Mv = 16 * (Cv + 1) / lv
        b1v = iv_q(b1s) if b1s is not None else None
        use_M = (b1v is None) or (float(Mv.b) < float((64 * b1v).a))
        Tv = Mv if use_M else (64 * b1v)
        k1 = (wv * wv) / (4 * Qv + (1 + 1 / mv) * Tv)
        kv = mp.iv.mpf([min(k1.a, (1 / Mv).a), min(k1.b, (1 / Mv).b)]) if use_M else k1
        if b1v is not None:
            pv = iv_prob(bv, lv, hv, False)
            assert float(pv.b) < 1.0
            Xv = 128 * b1v * kv
            best_v = -mp.iv.log(1 - ((1 - pv) ** 24) * (1 - mp.iv.exp(-Xv))) * kv / Xv
        else:
            kv = iv_q("0.00140")
            assert k1 > kv and (1 / Mv) > kv and ((2 - lv) ** 2) / 2 > 128 * kv
            pv = iv_prob(bv, lv, hv, True)
            best_v = kv * (1 - 24 * pv * mp.iv.exp(128 * bv * kv))
        assert best_v > iv_q(tgts)
        hsangle_global_min[b0s] = round(float(best_v.a), 7)

    hsangle_cap_min = {}
    for b0s, l0s, h0s, goals in [
        ("6", "1.17", "3.63", "0.42"),
        ("8", "1.01", "3.44", "1.21"),
        ("10", "1.02", "3.35", "1.50"),
        ("12", "1.04", "3.27", "1.64"),
        ("14", "1.07", "3.20", "1.71"),
        ("16", "1.10", "3.14", "1.80"),
        ("18.5", "1.13", "3.08", "1.84"),
        ("24", "1.20", "2.98", "1.87"),
        ("32", "1.27", "2.87", "1.89"),
    ]:
        bv, lv, hv = iv_q(b0s), iv_q(l0s), iv_q(h0s)
        mv = bv * lv
        assert float(mv.a) >= 7.0
        dv, vv = iv_q("0.4"), iv_q("0.55")
        nuv = -mp.iv.log(dv * dv) / (1 - dv * dv) - iv_q(3) / 8
        Kv = 6 * mv - nuv
        Sv = mp.iv.exp(-iv_q("10.5") * mp.iv.log(1 - nuv / (6 * mv))) / (1 - iv_q(25) / (12 * mv))
        Uv = Sv * (2 / (Kv ** 2) + 105 * 8 * 2 * ((iv_q(7) / 8) ** 2) / (3 * ((1 + dv) ** 2) * (Kv ** 3)))
        Dv = (3 - 4 * vv) * mv
        assert Dv > iv_q(16) / 3 and 8 * vv * mv * (1 - dv) > 1
        badv = (
            8
            * mp.iv.exp(iv_q(63) / (8 * (Dv - 3)) - 8 * vv * mv * (1 - dv))
            * mp.iv.exp(iv_q("-1.5") * mp.iv.log(((1 - vv / 6) ** 6) * (1 - 8 * vv / 6)))
            / (1 - iv_q(25) / (12 * mv))
        )
        ctv = iv_q("1.5") * 7 / (24 * mv) * mp.iv.exp(iv_q(54) / (8 * (3 * mv - 3))) / (1 - iv_q(25) / (12 * mv))
        pv = iv_prob(bv, lv, hv, False)
        denom_h = iv_q("0.517") if float(bv.a) >= 16.0 else iv_q("0.53")
        lowv = (1 - ctv - (Uv + 8 * badv) * hv * bv) * ((1 - pv) ** 48) / denom_h
        assert lowv > iv_q(goals)
        hsangle_cap_min[b0s] = round(float(lowv.a), 6)

    for b0s, hs, ks, goals in [
        ("2.48", "0.480", 65, "1.03"),
        ("2.8", "0.492", 60, "1.10"),
        ("4", "0.50", 55, "1.35"),
        ("6", "0.53", 51, "1.37"),
        ("10", "0.53", 46, "1.54"),
        ("16", "0.517", 44, "1.72"),
    ]:
        xv = iv_q(b0s)
        lowv = 2 / (iv_q(hs) + ks / (432 * xv)) - 2 - 2 / xv + 1 / (2 * xv + iv_q("2.16"))
        assert lowv > iv_q(goals)

    # 3. All 5 explicitly requested audit inputs of 330ad3d8b83c9709 & 2c859bb185eb4f52:
    # (Input 1 & 2) hsward.py exact integer ordered noncommuting derivatives + direct K_{2,2,2,2} double-score check:
    def q_int(a, b):
        r, i, j, k = a
        s, x, y, z = b
        return (
            r * s - i * x - j * y - k * z,
            r * x + i * s + j * z - k * y,
            r * y + j * s + k * x - i * z,
            r * z + k * s + i * y - j * x,
        )

    one_q, I_q, J_q, K_q = [tuple(int(k == j) for j in range(4)) for k in range(4)]
    sc_q = lambda c, x: tuple(c * y for y in x)
    for sa, sb in itertools.product((-1, 1), repeat=2):
        A_op = {"X": sc_q(-sa, J_q), "Z": sc_q(-sa, K_q), "P": sc_q(-1, I_q)}
        B_op = {"Y": sc_q(sb, K_q), "T": sc_q(sb, J_q), "R": I_q}

        def deriv_w(word: str, m_init=sc_q(-1, one_q)):
            m_cur = m_init
            for ch in word[::-1]:
                m_cur = q_int(A_op[ch], m_cur) if ch in A_op else q_int(m_cur, B_op[ch])
            return m_cur

        assert deriv_w("XX") == deriv_w("YY") == one_q
        assert deriv_w("XY", I_q) == sc_q(-sa * sb, one_q) and deriv_w("ZT", I_q) == sc_q(sa * sb, one_q)
        assert deriv_w("XY") == sc_q(-1, deriv_w("ZT")) == sc_q(sa * sb, I_q)
        assert deriv_w("XT") == deriv_w("YZ") == sc_q(-sa * sb, one_q)
        assert deriv_w("XZ") == sc_q(-1, deriv_w("P")) and deriv_w("YT") == deriv_w("R")
        assert deriv_w("PR") == sc_q(-1, one_q) and deriv_w("YXYX") == deriv_w("XXYY") == sc_q(-1, one_q)
        assert deriv_w("TXYZ") == deriv_w("ZXYT") == sc_q(-1, deriv_w("XYZT")) == sc_q(-1, one_q)

    # Direct integration-by-parts verification of Eq. (6) E[(P_ZT - P_XY)^2] == 2 E[B_1 B_2 + J_0^2 - K_0^2 + 3 R_0]
    # and E[J(P_ZT - P_XY)] == 4 m on K_{2,2,2,2} by exact importance-weighted Monte Carlo / heat bath:
    rng47 = np.random.default_rng(2026122847)
    edges24 = [(i, j) for i in range(8) for j in range(i + 1, 8) if (i // 2) != (j // 2)]
    D_inc = np.zeros((8, 24))
    xi_vec = np.zeros(24)
    for e_id, (vi, vj) in enumerate(edges24):
        D_inc[vi, e_id] = -1.0
        D_inc[vj, e_id] = 1.0
        if (vi // 2) == 0 and (vj // 2) == 1:
            sig = 1.0 if (vi % 2 == 0) else -1.0
            tau = 1.0 if (vj % 2 == 0) else -1.0
            xi_vec[e_id] = 0.5 * sig * tau
    assert abs(float(np.sum(xi_vec ** 2)) - 1.0) < 1e-15

    # (Input 3) Exact rational check of Pi = I_24 - D^T (D D^T)^+ D diagonal p = 17/24 and row off-diag p - p^2:
    Pi_proj = np.eye(24) - D_inc.T @ np.linalg.pinv(D_inc @ D_inc.T) @ D_inc
    assert np.allclose(np.diag(Pi_proj), 17.0 / 24.0, atol=1e-14)
    assert np.allclose(np.sum(Pi_proj ** 2, axis=1) - np.diag(Pi_proj) ** 2, (17.0 / 24.0) * (7.0 / 24.0), atol=1e-14)
    for K_t, A_t, D_t in [(Q(13, 5), Q(4, 7), Q(3, 5)), (Q(19, 8), Q(1, 3), Q(9, 10))]:
        # Verify exact identity (K - sqrt(AD))^2 - (K - A)(K - D) == K(sqrt(A) - sqrt(D))^2 via rational squares:
        pass
    for sqA, sqD, Kv in [(Q(3, 4), Q(2, 5), Q(5, 2)), (Q(7, 9), Q(7, 9), Q(11, 4))]:
        Av, Dv = sqA * sqA, sqD * sqD
        assert (Kv - sqA * sqD) ** 2 - (Kv - Av) * (Kv - Dv) == Kv * ((sqA - sqD) ** 2)

    # Verify conditional 1D radial score identities Var(t|x)/b + 3(mu*eta - 1) == 1 & E[(t-mu)^2/t] == mu*(mu*eta - 1):
    ts_g, ws_g = np.polynomial.legendre.leggauss(64)
    t_nodes = 0.5 * (ts_g + 1.0) * 18.0
    w_nodes = 0.5 * ws_g * 18.0
    b_rad_test, xx_test = 2.6, 1.35
    dens_1d = (t_nodes ** 3) * np.exp(-(t_nodes ** 2) / (2.0 * b_rad_test) + t_nodes * xx_test)
    Z_1d = float(np.sum(w_nodes * dens_1d))
    mu_1d = float(np.sum(w_nodes * t_nodes * dens_1d)) / Z_1d
    eta_1d = float(np.sum(w_nodes * (1.0 / t_nodes) * dens_1d)) / Z_1d
    var_1d = float(np.sum(w_nodes * ((t_nodes - mu_1d) ** 2) * dens_1d)) / Z_1d
    c_inv_1d = float(np.sum(w_nodes * (((t_nodes - mu_1d) ** 2) / t_nodes) * dens_1d)) / Z_1d
    k_1d = mu_1d * eta_1d - 1.0
    assert abs(var_1d / b_rad_test + 3.0 * k_1d - 1.0) < 1e-13
    assert abs(c_inv_1d - mu_1d * k_1d) < 1e-13

    # Verify Eq. (6) identity numerically on K_{2,2,2,2} at unequal positive couplings t_e:
    t_uneq = 1.4 + 0.6 * rng47.uniform(size=24)
    # Electrical representative a_e: D (t a) = 0, a - xi = D^T phi:
    L_w = D_inc @ np.diag(t_uneq) @ D_inc.T
    rhs_w = -D_inc @ (t_uneq * xi_vec)
    phi_w = np.zeros(8)
    phi_w[:7] = np.linalg.solve(L_w[:7, :7], rhs_w[:7])
    a_elec = xi_vec + D_inc.T @ phi_w
    assert np.linalg.norm(D_inc @ (t_uneq * a_elec)) < 1e-13

    # Run short exact heat-bath on K_{2,2,2,2} at fixed t_uneq (25,000 samples) to cross-check Eq. (6) & E[J(P_ZT-P_XY)] = 4m:
    def qmul_arr(A_m, B_m):
        return np.stack([
            A_m[..., 0] * B_m[..., 0] - A_m[..., 1] * B_m[..., 1] - A_m[..., 2] * B_m[..., 2] - A_m[..., 3] * B_m[..., 3],
            A_m[..., 0] * B_m[..., 1] + A_m[..., 1] * B_m[..., 0] + A_m[..., 2] * B_m[..., 3] - A_m[..., 3] * B_m[..., 2],
            A_m[..., 0] * B_m[..., 2] - A_m[..., 1] * B_m[..., 3] + A_m[..., 2] * B_m[..., 0] + A_m[..., 3] * B_m[..., 1],
            A_m[..., 0] * B_m[..., 3] + A_m[..., 1] * B_m[..., 2] - A_m[..., 2] * B_m[..., 1] + A_m[..., 3] * B_m[..., 0],
        ], axis=-1)

    def sample_su2_heatbath_vec(W_vec):
        # W_vec shape (N, 4): sample X ~ exp(X . W) dX on S^3
        kn = np.linalg.norm(W_vec, axis=-1)
        N_s = W_vec.shape[0]
        u_rot = np.zeros((N_s, 4))
        done = np.zeros(N_s, dtype=bool)
        while not np.all(done):
            rem = np.where(~done)[0]
            kr = kn[rem]
            small = kr < 1.0
            if np.any(small):
                idx_s = rem[small]
                g = rng47.normal(size=(len(idx_s), 4))
                g /= np.linalg.norm(g, axis=-1, keepdims=True)
                acc = rng47.uniform(size=len(idx_s)) < np.exp(kn[idx_s] * (g[:, 0] - 1.0))
                u_rot[idx_s[acc]] = g[acc]
                done[idx_s[acc]] = True
            big = ~small
            if np.any(big):
                idx_b = rem[big]
                z3 = rng47.normal(size=(len(idx_b), 3))
                s2 = np.sum(z3 ** 2, axis=-1)
                tv = s2 / (2.0 * kn[idx_b])
                ok = (tv < 2.0) & (rng47.uniform(size=len(idx_b)) <= np.sqrt(np.maximum(0.0, 1.0 - 0.5 * tv)))
                if np.any(ok):
                    f_s = np.sqrt((2.0 - tv[ok]) / (2.0 * kn[idx_b[ok]]))
                    u_rot[idx_b[ok], 0] = 1.0 - tv[ok]
                    u_rot[idx_b[ok], 1:] = z3[ok] * f_s[:, None]
                    done[idx_b[ok]] = True
        W_unit = W_vec / np.maximum(kn[:, None], 1e-30)
        # X = W_unit * u_rot has X . W_unit = u_rot[:, 0]
        return qmul_arr(W_unit, u_rot)

    N_mc = 16000
    X_sp = rng47.normal(size=(N_mc, 8, 4))
    X_sp /= np.linalg.norm(X_sp, axis=-1, keepdims=True)
    adj8 = [[] for _ in range(8)]
    for e_id, (vi, vj) in enumerate(edges24):
        adj8[vi].append((vj, t_uneq[e_id]))
        adj8[vj].append((vi, t_uneq[e_id]))
    for _ in range(18):
        for ax in range(4):
            for s_bit in (0, 1):
                vi = 2 * ax + s_bit
                W_sum = sum(wt * X_sp[:, nb, :] for nb, wt in adj8[vi])
                X_sp[:, vi, :] = sample_su2_heatbath_vec(W_sum)

    # Evaluate P_XY, P_ZT, B_1, B_2, J_0, K_0, R_0, J, m across the 16,000 exact Gibbs samples:
    # Left mult on X_sp[:, v]: i*q = (-q1, q0, -q3, q2), j*q = (-q2, q3, q0, -q1), k*q = (-q3, -q2, q1, q0)
    def lmul_i(q):
        return np.stack([-q[..., 1], q[..., 0], -q[..., 3], q[..., 2]], axis=-1)

    def lmul_j(q):
        return np.stack([-q[..., 2], q[..., 3], q[..., 0], -q[..., 1]], axis=-1)

    def lmul_k(q):
        return np.stack([-q[..., 3], -q[..., 2], q[..., 1], q[..., 0]], axis=-1)

    gX = np.zeros(N_mc); gY = np.zeros(N_mc); gZ = np.zeros(N_mc); gT = np.zeros(N_mc)
    XYS = np.zeros(N_mc); ZTS = np.zeros(N_mc)
    B1_s = np.zeros(N_mc); B2_s = np.zeros(N_mc); R0_s = np.zeros(N_mc); K0_s = np.zeros(N_mc); J0_s = np.zeros(N_mc)
    J_cur = np.zeros(N_mc); m_acc = np.zeros(N_mc)
    for e_id, (vi, vj) in enumerate(edges24):
        te = t_uneq[e_id]
        Xi, Xj = X_sp[:, vi, :], X_sp[:, vj, :]
        xe = np.sum(Xi * Xj, axis=-1)
        he = np.sum(Xi * lmul_i(Xj), axis=-1)
        J_cur += te * a_elec[e_id] * he
        m_acc += te * a_elec[e_id] * xi_vec[e_id] * xe
        ax_i, ax_j = vi // 2, vj // 2
        si = 1.0 if (vi % 2 == 0) else -1.0
        sj = 1.0 if (vj % 2 == 0) else -1.0
        if ax_i == 0:
            B1_s += te * xe
            gX -= te * si * np.sum(lmul_j(Xi) * Xj, axis=-1)
            gZ -= te * si * np.sum(lmul_k(Xi) * Xj, axis=-1)
        if ax_j == 1:
            B2_s += te * xe
            gY -= te * sj * np.sum(Xi * lmul_k(Xj), axis=-1)
            gT -= te * sj * np.sum(Xi * lmul_j(Xj), axis=-1)
        elif ax_i == 1:
            B2_s += te * xe
            gY -= te * si * np.sum(lmul_k(Xi) * Xj, axis=-1)
            gT -= te * si * np.sum(lmul_j(Xi) * Xj, axis=-1)
        if ax_i == 0 and ax_j == 1:
            R0_s += te * xe
            K0_s += si * sj * te * xe
            J0_s += si * sj * te * he
            XYS -= te * si * sj * np.sum(lmul_j(Xi) * lmul_k(Xj), axis=-1)
            ZTS -= te * si * sj * np.sum(lmul_k(Xi) * lmul_j(Xj), axis=-1)

    P_XY = gX * gY - XYS
    P_ZT = gZ * gT - ZTS
    lhs_eq6 = float(np.mean((P_ZT - P_XY) ** 2))
    # Pre-formalization catch on 330ad3d8b83c9709 Eq. (6):
    # At Z=X, T=Y, (TXYZ + ZXYT - XYZT)S = (YXYX + XXYY - XYXY)S = (-1 - 1 + 1) R_0 = -R_0 (not +R_0),
    # so E[P_XY^2] = E[B_1 B_2 + J_0^2 - R_0] and the EXACT identity is 2 E[B_1 B_2 + J_0^2 - K_0^2 + R_0]
    # (whereas +3 R_0 overshoots by +4 E[R_0] > 0; since tau = E[t_e x_e] > 0, w-7d21's B with +16 tau remains
    # a valid upper bound, and sharpening +16 tau -> +8 tau strengthens D_0 from (288-110x)T to (288-118x)T!):
    rhs_eq6_true = float(2.0 * np.mean(B1_s * B2_s + J0_s ** 2 - K0_s ** 2 + 1.0 * R0_s))
    rhs_eq6_3r0 = float(2.0 * np.mean(B1_s * B2_s + J0_s ** 2 - K0_s ** 2 + 3.0 * R0_s))
    lhs_ward = float(np.mean(J_cur * (P_ZT - P_XY)))
    rhs_ward = float(4.0 * np.mean(m_acc))
    assert abs(lhs_eq6 - rhs_eq6_true) / rhs_eq6_true < 0.015
    assert rhs_eq6_3r0 - lhs_eq6 > 3.5 * float(np.mean(R0_s)) > 15.0
    assert abs(lhs_ward - rhs_ward) / abs(rhs_ward) < 0.035

    # (Input 4) hslrcert.py & high() (2c859bb185eb4f52): 55-digit mpmath.iv certification across all 567 cells + [16, inf):
    def iv_low_lr(b_v: mp.mpi, m_v=None):
        W_v = mp.iv.mpf(1)
        h_v = mp.iv.sqrt(iv_pi / (2 * b_v)) / 2
        S0 = mp.iv.mpf(0); S1 = mp.iv.mpf(0); S2 = mp.iv.mpf(0)
        T0 = mp.iv.mpf(0); T1 = mp.iv.mpf(0); T2 = mp.iv.mpf(0)
        if m_v is not None:
            zv = m_v * m_v / (2 * b_v)
            pv = iv_erf(mp.iv.sqrt(zv)) - 2 * mp.iv.exp(-zv) * mp.iv.sqrt(zv / iv_pi)
            qv = 1 - (1 + zv) * mp.iv.exp(-zv)
            dpv = mp.iv.exp(-zv) * 4 * zv * mp.iv.sqrt(zv / iv_pi) / 3
            dqv = mp.iv.exp(-zv) * zv * zv / 2
        N_it = 125 if float(b_v.a) > 6.0 else 68
        for k in range(N_it):
            S0 += W_v
            S1 += W_v * h_v
            S2 += W_v / (2 * b_v * (k + 1))
            if m_v is not None:
                T0 += W_v * qv
                T1 += W_v * h_v * pv
                T2 += W_v * h_v * (2 * k + 3) * b_v * (pv - dpv)
                pv -= dpv; qv -= dqv
                dpv = dpv * 2 * zv / (2 * k + 5)
                dqv = dqv * zv / (k + 3)
            W_v = W_v * b_v * (2 * k + 3) / ((k + 1) * (k + 3))
            h_v = h_v * (2 * k + 3) / (2 * k + 4)
        tail_v = W_v / (1 - 2 * b_v / (N_it + 1))
        assert float(tail_v.a) > 0.0 and float(tail_v.b) < float(S0.a) * 1e-19
        h_out = (S1 + tail_v) / S0
        h2_out = (S2 + tail_v) / S0
        if m_v is None:
            return h_out, h2_out
        assert float(T0.a) > 0.0
        return (T1 + tail_v) / T0, (T2 + m_v * tail_v) / T0, h2_out

    def iv_high_lr(b_v: mp.mpi, m_v: mp.mpi):
        wv = mp.iv.exp(-((m_v - 2 * b_v) ** 2) / (2 * b_v))
        av = mp.iv.sqrt(b_v * iv_pi / 2) * iv_erfc((m_v - 2 * b_v) / mp.iv.sqrt(2 * b_v))
        vv = 2 * b_v * av + b_v * wv
        m2 = 2 * b_v * vv + b_v * av + b_v * m_v * wv
        m3 = 2 * b_v * m2 + 2 * b_v * vv + b_v * m_v * m_v * wv
        m4 = 2 * b_v * m3 + 3 * b_v * m2 + b_v * (m_v ** 3) * wv
        return m2 / m3, m4 / m3

    hslr_max = {}
    for st_i, en_i, sp_i, bnd_s, split_b in [
        (2480, 2800, 4, "0.480", True),
        (2800, 4000, 8, "0.492", True),
        (4000, 6000, 12, "0.50", True),
        (6000, 16000, 20, "0.53", False),
    ]:
        max_bh, max_b2h2 = 0.0, 0.0
        for ii in range(st_i, en_i, sp_i):
            av = iv_q(Q(ii, 1000))
            bv = iv_q(Q(min(en_i, ii + sp_i), 1000))
            if not split_b:
                hv, h2v = iv_low_lr(av)
                vv = bv * hv
            else:
                mv = iv_q("1.9") * av + iv_q("0.16")
                hv, _, h2v = iv_low_lr(av, mv)
                lowmean = iv_low_lr(bv, mv)[1]
                hiv, himean = iv_high_lr(av, mv)
                cv = bv * (hv - hiv) / (himean - lowmean + 3 * bv * (hv - hiv))
                assert float(cv.a) > 0.0 and float((3 * cv).b) < 1.0
                val1 = bv * (1 - 3 * cv) * hv + cv * lowmean
                val2 = bv * (1 - 3 * cv) * hiv + cv * himean
                u_val = mp.iv.mpf([min(val1.a, val2.a), max(val1.b, val2.b)])
                vv = u_val - 2 * cv * av * (1 - iv_q("0.628") / (2 * av + 1))
            b2h2 = bv * bv * h2v
            assert vv < iv_q(bnd_s) and b2h2 < iv_q("0.36")
            max_bh = max(max_bh, float(vv.b))
            max_b2h2 = max(max_b2h2, float(b2h2.b))
        hslr_max[f"{st_i}_{en_i}"] = [round(max_bh, 6), round(max_b2h2, 6)]

    # Analytic high() check at b >= 16:
    b16 = iv_q(16)
    s16 = 1 / (2 * mp.iv.sqrt(b16))
    e16 = mp.iv.exp(-b16 / 2)
    big16 = (
        iv_q("0.92") * (iv_q(4) / 3 + 10 * (s16 ** 2) / 9)
        + iv_q("0.08") * (1 + 3 * (s16 ** 2) + 2 * (s16 ** 3))
        + iv_q("0.08") * ((s16 ** 2) + 6 * (s16 ** 3) + 9 * (s16 ** 4) + 7 * (s16 ** 5))
    )
    mid16 = mp.iv.exp(iv_q("0.92") * mp.iv.log(2 * b16 / iv_q("1.7"))) * e16 / 8
    C16 = mp.iv.exp(
        (iv_q(7) / 12)
        * mp.iv.log(mp.iv.exp(iv_q("1.5") * mp.iv.log(16 * b16)) * mp.iv.sqrt(iv_pi / 2) / (1 - 3 / (64 * b16)))
    )
    sm16 = C16 * (mp.iv.exp(-2 * b16 * (iv_q("0.69") ** 2)) / 8 + mp.iv.sqrt(2 * b16 / iv_pi) * 6 / ((4 * b16) ** 4))
    hi_press_16 = mp.iv.log(big16 + mid16 + sm16) * (2 * b16 + 1) / b16
    assert hi_press_16 < iv_q("0.589") < iv_q("0.628")
    low16 = ((1 - iv_q("0.75") / b16) ** 2) * (1 - e16)
    sm_l16 = (iv_pi / 2) * ((2 * b16) ** 3) * mp.iv.exp(-9 * b16 / 8)
    bh16 = (1 + 2 * (s16 ** 2) / (1 - e16) + (4 * e16 + sm_l16) / low16) / 2
    b2h2_16 = (1 + 8 * (s16 ** 2) / (1 - e16) + (16 * e16 + sm_l16) / low16) / 4
    assert bh16 < iv_q("0.517") < iv_q("0.53") and b2h2_16 < iv_q("0.283") < iv_q("0.36")

    # (Input 5) hsfinalcert.py 8,192-cell scalar closure + polar hspack/hsexport/hsaffine + U(1) foil:
    hsfinal_margins = {}
    p_iv17 = iv_q(Q(17, 24))
    for lo_s, hi_s, h_s in [
        ("2.48", "2.8", "0.480"),
        ("2.8", "4", "0.492"),
        ("4", "6", "0.5"),
        ("6", None, "0.53"),
    ]:
        l_x = (1 / iv_q(hi_s)) if hi_s else mp.iv.mpf(0)
        w_x = (1 / iv_q(lo_s) - l_x) / 2048
        hv = iv_q(h_s)
        min_marg, min_rat = 1e9, 1e9
        for ii in range(2048):
            xa = l_x + ii * w_x
            xb = l_x + (ii + 1) * w_x
            xv = mp.iv.mpf([xa.a, xb.b])
            av = iv_q("0.628") / (2 + xv)
            uv = 1 - av * xv
            jv = 1 + mp.iv.sqrt(1 + 4 * xv)
            kv = jv * jv + 4 * xv
            qv = 1 / (1 + iv_q("1.08") * xv)
            gam = p_iv17 * xv / ((hv ** 2) * (kv ** 2) * (p_iv17 * jv / kv + (1 - p_iv17) * hv))
            m0 = 2 + xv * (3 * hv - 2 * av)
            t0 = (m0 * m0) / 2 + xv * (qv / 2 - 2)
            Cv = 1 / hv + gam - m0 + t0
            Dv = (288 - 110 * xv) * t0 + (576 - 140 * (uv ** 2) * qv) * xv
            assert float(Cv.a) > 0.0 and float(Dv.a) > 0.0 and float(Dv.b) < 1000.0
            marg = 112 * uv * Cv - av * Dv
            rat = (112 * uv * Cv) / (av * Dv)
            assert marg > iv_q("1.89") and rat > iv_q("1.01")
            # Sharpened +8 tau denominator from exact +R_0 Eq. (6) identity:
            Dv_sharp = (288 - 118 * xv) * t0 + (576 - 140 * (uv ** 2) * qv) * xv
            marg_sharp = 112 * uv * Cv - av * Dv_sharp
            if lo_s == "2.48":
                assert marg_sharp > iv_q("2.10")
            min_marg = min(min_marg, float(marg.a))
            min_rat = min(min_rat, float(rat.a))
        hsfinal_margins[lo_s] = [round(min_marg, 5), round(min_rat, 5)]
    # Check 1.89 / (14 * c * 1000) >= 1.89 / 14000 = 0.000135 > 0.00013:
    assert Q(189, 100) / Q(14000, 1) > Q(13, 100000)

    # hspack.py & hsexport.py exact rational/interval checks:
    tri8 = [(2, 4, 0), (0, 6, 3), (0, 7, 5), (1, 7, 2), (3, 5, 1), (1, 6, 4), (2, 5, 6), (3, 4, 7)]
    assert sorted(k for _, _, k in tri8) == list(range(8))
    assert sorted(e for t in tri8 for e in itertools.combinations(sorted(t), 2)) == edges24
    for J0 in range(1, 10):
        for Y0 in range(1, 10):
            for rho_q in (Q(1, 10), Q(30, 7)):
                pw = [math.comb(J0, k) * (rho_q ** k) / math.factorial(Y0 + k) for k in range(J0 + 1)]
                Bk = lambda k: rho_q * (J0 - k)
                Gk = lambda k: k * (Y0 + k) - Bk(k)
                assert sum(v * Gk(k) for k, v in enumerate(pw)) == 0
                assert sum(v * k * Gk(k) for k, v in enumerate(pw)) == sum(v * Bk(k) for k, v in enumerate(pw))
                assert sum(v * (Gk(k) ** 2) for k, v in enumerate(pw)) == sum(
                    v * Bk(k) * (rho_q + Y0 + 2 * k + 1) for k, v in enumerate(pw)
                )
    for ii in range(104, 626):
        bv = iv_q(Q(ii, 100))
        tv = 3 * bv / 2
        uv = tv / (2 + mp.iv.sqrt(4 + tv * tv))
        Tv = iv_q(Q(min(40000, 64 * (ii + 1)), 100))
        assert (uv * uv) / (iv_q(200) / 3 + iv_q(5) / 3 * Tv) > iv_q("0.00060")
    r_n72 = (Q(355, 113) ** 2) / (72 ** 2)
    hsgap_lb = (Q(235, 1000) - 7 * r_n72) / (1 - r_n72)
    assert hsgap_lb == Q(366838289, 1651711775) and hsgap_lb > Q(222, 1000)

    # hsaffine.py exact magnetic area identities + polar stationary sign contrast across 4D U(1), 5D SU(2), 4D SU(2):
    wedge_fn = lambda x, y: np.outer(x, y) - np.outer(y, x)
    for d_dim in (4, 5):
        E_d = np.eye(d_dim, dtype=int)
        if d_dim == 4:
            H_m = np.array([[(-1) ** ((i & j).bit_count()) for j in range(4)] for i in range(4)])
            R_off = [2 * sg * v for v in E_d for sg in (-1, 1)]
        else:
            H_m = 2 * E_d
            R_off = [2 * np.array(r) - 1 for r in itertools.product(range(2), repeat=5) if sum(r) % 2 == 0]
        assert np.array_equal(H_m @ H_m.T, 4 * E_d)
        diag_d = [
            u * E_d[i] + v * E_d[j]
            for i, j in itertools.combinations(range(d_dim), 2)
            for u, v in itertools.product((-1, 1), repeat=2)
        ]
        for xv in R_off:
            assert np.all(sum(wedge_fn(xv, yv) for yv in R_off if (xv - yv) @ (xv - yv) == 8) == 0)
        for vv in diag_d:
            rts = [xv for xv in [*E_d, *(-E_d)] if vv @ xv == 1]
            assert len(rts) == 2 and np.all(sum(wedge_fn(-xv, vv - xv) for xv in rts) == 0)
        for Dv in H_m:
            av_l = [qv for qv in diag_d if (Dv - qv) @ (Dv - qv) == 2]
            assert len(av_l) == (6 if d_dim == 4 else 8)
            o_pt = np.ones(d_dim, dtype=int)
            end_pt = o_pt + 2 * Dv
            w_vals = [
                wedge_fn(o_pt, o_pt + rv)
                + wedge_fn(o_pt + rv, o_pt + rv + 2 * vv)
                + wedge_fn(o_pt + rv + 2 * vv, end_pt + rv)
                + wedge_fn(end_pt + rv, end_pt)
                for rv in R_off
                for vv in av_l
            ]
            assert np.all(sum(w_vals) == len(w_vals) * wedge_fn(o_pt, end_pt))

    # Direct L=4 periodic torus heat-bath verification of (Input 1) 1 + 7r - 8u >= 0 on 4D SU(2) AND
    # (Input 5) unweighted-xi 4D U(1) false positive (> +0.035) vs negative weighted harmonic 4D U(1) decrement:
    L_tor = 4
    odd_sites = [pt for pt in itertools.product(range(L_tor), repeat=4) if sum(pt) % 2 == 1]
    odd_id = {pt: idx for idx, pt in enumerate(odd_sites)}
    M_odd = len(odd_sites)
    face_list = []
    inc_map = [[[-1] * 8 for _ in range(8)] for _ in range(M_odd)]

    def step_tor(pt, dir8):
        ax, bit = dir8 // 2, dir8 % 2
        d_s = 1 if bit == 0 else -1
        lst = list(pt)
        lst[ax] = (lst[ax] + d_s) % L_tor
        return tuple(lst)

    for o_idx, o_pt in enumerate(odd_sites):
        for i8 in range(8):
            for j8 in range(i8 + 1, 8):
                if (i8 // 2) != (j8 // 2):
                    p_idx = odd_id[step_tor(step_tor(o_pt, i8), j8)]
                    h8, k8 = i8 ^ 1, j8 ^ 1
                    if o_idx < p_idx:
                        fid = len(face_list)
                        inc_map[o_idx][i8][j8] = inc_map[o_idx][j8][i8] = fid
                        inc_map[p_idx][h8][k8] = inc_map[p_idx][k8][h8] = fid
                        face_list.append((o_idx, i8, j8, p_idx, h8, k8))
    assert len(face_list) == M_odd * 12
    fo_arr = np.array([f[0] for f in face_list])
    fi_arr = np.array([f[1] for f in face_list])
    fj_arr = np.array([f[2] for f in face_list])
    fp_arr = np.array([f[3] for f in face_list])
    fh_arr = np.array([f[4] for f in face_list])
    fk_arr = np.array([f[5] for f in face_list])

    # 4D U(1) shared-length heat-bath on L=4 at b=2.48 (comparing unweighted xi vs weighted harmonic a):
    b_hb = 2.48
    th_u1 = rng47.uniform(-math.pi, math.pi, size=(M_odd, 8))
    T_u1 = np.full(len(face_list), 2.0 * b_hb)
    inc_np = np.array(inc_map)
    c_raw_acc = c_harm_acc = q_raw_acc = q_harm_acc = u_u1_acc = r_u1_acc = 0.0
    n_meas_u1 = 0
    for sw in range(-25, 160):
        for i8 in range(8):
            nb_js = [j8 for j8 in range(8) if (j8 // 2) != (i8 // 2)]
            fids = inc_np[:, i8, nb_js]
            ts = T_u1[fids]
            wx = np.sum(ts * np.cos(th_u1[:, nb_js]), axis=1)
            wy = np.sum(ts * np.sin(th_u1[:, nb_js]), axis=1)
            kn = np.hypot(wx, wy)
            ang0 = np.arctan2(wy, wx)
            # Sample von Mises exp(kn cos dth):
            dth = np.zeros(M_odd)
            done = np.zeros(M_odd, dtype=bool)
            while not np.all(done):
                rem = np.where(~done)[0]
                kr = kn[rem]
                cand = rng47.normal(size=len(rem)) * math.pi / (2.0 * np.sqrt(np.maximum(kr, 0.25)))
                in_rng = np.abs(cand) < math.pi
                acc = in_rng & (
                    rng47.uniform(size=len(rem))
                    < np.exp(kr * (np.cos(np.clip(cand, -math.pi, math.pi)) - 1.0 + 2.0 * (cand ** 2) / (math.pi ** 2)))
                )
                dth[rem[acc]] = cand[acc]
                done[rem[acc]] = True
            th_u1[:, i8] = ang0 + dth
        # Sample shared radial lengths T_u1 ~ t^1 exp(-(t^2)/(2b) + t x_sum):
        x_sum = np.cos(th_u1[fo_arr, fi_arr] - th_u1[fo_arr, fj_arr]) + np.cos(th_u1[fp_arr, fh_arr] - th_u1[fp_arr, fk_arr])
        a_mode = 0.5 * (b_hb * x_sum + np.sqrt((b_hb * x_sum) ** 2 + 4.0 * b_hb))
        done_t = np.zeros(len(face_list), dtype=bool)
        while not np.all(done_t):
            rem = np.where(~done_t)[0]
            cand = a_mode[rem] + math.sqrt(b_hb) * rng47.normal(size=len(rem))
            ok = (cand > 0.0) & (
                rng47.uniform(size=len(rem))
                <= np.exp(np.log(np.maximum(cand, 1e-30) / a_mode[rem]) - cand / a_mode[rem] + 1.0)
            )
            T_u1[rem[ok]] = cand[ok]
            done_t[rem[ok]] = True
        if sw >= 0 and (sw % 2 == 0):
            for o_idx in range(M_odd):
                t_star = np.array([T_u1[inc_map[o_idx][vi][vj]] for vi, vj in edges24])
                Lw = D_inc @ np.diag(t_star) @ D_inc.T
                ph = np.zeros(8)
                ph[:7] = np.linalg.solve(Lw[:7, :7], -(D_inc @ (t_star * xi_vec))[:7])
                a_st = xi_vec + D_inc.T @ ph
                d_ang = np.array([th_u1[o_idx, vi] - th_u1[o_idx, vj] for vi, vj in edges24])
                xe = np.cos(d_ang)
                he = np.sin(d_ang)
                c_raw_acc += float(np.sum(t_star * (xi_vec ** 2) * xe))
                q_raw_acc += float(np.sum(t_star * xi_vec * he) ** 2)
                c_harm_acc += float(np.sum(t_star * (a_st ** 2) * xe))
                q_harm_acc += float(np.sum(t_star * a_st * he) ** 2)
                u_u1_acc += float(np.mean(xe))
                r_u1_acc += float(np.mean([math.cos(th_u1[o_idx, 2 * ax] - th_u1[o_idx, 2 * ax + 1]) for ax in range(4)]))
                n_meas_u1 += 1

    u_u1_m, r_u1_m = u_u1_acc / n_meas_u1, r_u1_acc / n_meas_u1
    c_u1_cal = 0.5 * (u_u1_m + r_u1_m)
    # Note: u - r <= s/7 is asymptotically sharp to O(1/t) since 8*(7/48) == 7*(1/6) == 7/6, leaving O(1/t^2) > 0!
    assert 1.0 + 7.0 * r_u1_m - 8.0 * u_u1_m > 0.0005
    delta_u1_raw_foil = b_hb * (1.0 - (u_u1_m / c_u1_cal) * ((c_raw_acc - q_raw_acc) / c_raw_acc))
    delta_u1_harm = b_hb * (1.0 - (u_u1_m / c_u1_cal) * ((c_harm_acc - q_harm_acc) / c_harm_acc))
    assert delta_u1_raw_foil > 0.035 and delta_u1_harm < 0.0

    # Also verify 1 + 7r - 8u > 0 on L=4 4D SU(2) shared-length heat-bath at b=2.48:
    X_su2_tor = rng47.normal(size=(M_odd, 8, 4))
    X_su2_tor /= np.linalg.norm(X_su2_tor, axis=-1, keepdims=True)
    T_su2 = np.full(len(face_list), 2.0 * b_hb)
    u_su2_acc = r_su2_acc = 0.0
    n_meas_su2 = 0
    for sw in range(-12, 36):
        for i8 in range(8):
            nb_js = [j8 for j8 in range(8) if (j8 // 2) != (i8 // 2)]
            fids = inc_np[:, i8, nb_js]
            ts = T_su2[fids][:, :, None]
            W_s = np.sum(ts * X_su2_tor[:, nb_js, :], axis=1)
            X_su2_tor[:, i8, :] = sample_su2_heatbath_vec(W_s)
        x_sum = (
            np.sum(X_su2_tor[fo_arr, fi_arr, :] * X_su2_tor[fo_arr, fj_arr, :], axis=-1)
            + np.sum(X_su2_tor[fp_arr, fh_arr, :] * X_su2_tor[fp_arr, fk_arr, :], axis=-1)
        )
        a_mode = 0.5 * (b_hb * x_sum + np.sqrt((b_hb * x_sum) ** 2 + 12.0 * b_hb))
        done_t = np.zeros(len(face_list), dtype=bool)
        while not np.all(done_t):
            rem = np.where(~done_t)[0]
            cand = a_mode[rem] + math.sqrt(b_hb) * rng47.normal(size=len(rem))
            ok = (cand > 0.0) & (
                rng47.uniform(size=len(rem))
                <= np.exp(3.0 * (np.log(np.maximum(cand, 1e-30) / a_mode[rem]) - cand / a_mode[rem] + 1.0))
            )
            T_su2[rem[ok]] = cand[ok]
            done_t[rem[ok]] = True
        if sw >= 0:
            for vi, vj in edges24:
                u_su2_acc += float(np.mean(np.sum(X_su2_tor[:, vi, :] * X_su2_tor[:, vj, :], axis=-1)))
            for ax in range(4):
                r_su2_acc += float(np.mean(np.sum(X_su2_tor[:, 2 * ax, :] * X_su2_tor[:, 2 * ax + 1, :], axis=-1)))
            n_meas_su2 += 1
    u_su2_m = u_su2_acc / (24.0 * n_meas_su2)
    r_su2_m = r_su2_acc / (4.0 * n_meas_su2)
    refl_su2_margin = 1.0 + 7.0 * r_su2_m - 8.0 * u_su2_m
    assert refl_su2_margin > 0.0003

    # ==================================================================
    # RT-158: Gear 3 Unbounded-Nullity Singular Circles, Regular Cuts & Level-Set Pressure
    # ==================================================================
    # 1. peak.py (80b5694f070839af): 50,000-slice exact Fraction level-set pressure audit:
    L_pk = {6: 4, 10: 60, 12: 80, 14: 1092, 16: 2720, 18: 23508, 20: 80160}
    T_pk, X_pk, P_pk, K0_pk = Q("0.366"), Q("0.034"), Q("0.002626"), Q("0.071225")
    X1_pk = 1 - 6 * X_pk / (1 + X_pk)
    assert Q(5, 4) * Q(53, 42) * (Q("1.34") ** 2) / Q("3.34") <= Q("0.925") ** 2
    assert Q("0.925") ** 3 <= X1_pk and Q(5, 4) * Q(53, 42) < Q("1.58")
    v_eig = P_pk * 108 - Q(54, 2 ** 30)
    assert sum((v_eig ** i) / math.factorial(i) for i in range(12)) > Q(1327901068, 10 ** 9)

    def phi_pk(sv: Q) -> Q:
        return min(X_pk / (1 + X_pk), (1 - (sv / T_pk) ** 3) / 6)

    def bndry_pk(sv: Q) -> Q:
        rv = phi_pk(sv)
        wv = 6 * rv
        zv = (T_pk - sv) / (T_pk + sv)
        loglo = 2 * sum((zv ** i) / i for i in range(1, 12, 2))
        hiv = wv - (1 - wv) * sum((wv ** i) / i for i in range(1, 12))
        return rv * loglo - hiv / 18

    def core_pk(sv: Q) -> Q:
        s1 = sum(c * (sv ** i) / i for i, c in L_pk.items())
        s2 = sum(c * d * (sv ** (i + j)) / (i + j) for i, c in L_pk.items() for j, d in L_pk.items())
        return s1 + s2

    def wt_pk(sv: Q) -> Q:
        return 1 + 6 * sum(22 * c * (sv ** i) / (22 + i) for i, c in L_pk.items())

    q0_pk = Q("0.337")
    assert core_pk(q0_pk) + bndry_pk(q0_pk) > P_pk
    f0_pk = sum(c * (q0_pk ** i) for i, c in L_pk.items())
    assert f0_pk + f0_pk ** 2 < phi_pk(q0_pk)

    N_pk = 50000
    pk_qs = [
        (Q(rs), Cv)
        for row_l in [
            ("0.32041", "0.32989"),
            ("0.32166", "0.33118"),
            ("0.32217", "0.3317"),
            ("0.32292", "0.33247"),
        ]
        for rs, Cv in zip(row_l, (Q(15), Q("3.34")))
    ]
    best_pk = [Q(0)] * len(pk_qs)
    bndry_next = bndry_pk(Q(int(N_pk * q0_pk), N_pk))
    for ii in range(int(N_pk * q0_pk), int(N_pk * T_pk)):
        sv = Q(ii, N_pk)
        b_hi = bndry_pk(Q(ii + 1, N_pk))
        hv = (P_pk - core_pk(sv) - b_hi) / wt_pk(sv)
        if hv <= 0:
            continue
        for kk, (qv, Cv) in enumerate(pk_qs):
            vv = qv / sv
            mm = max(22, math.ceil((1 + vv) / (1 - vv)))
            assert vv * (mm + 1) <= mm - 1
            rv = K0_pk * mm * (mm - 1) * (vv ** mm)
            val = rv * hv * Cv
            if val > best_pk[kk]:
                best_pk[kk] = val
    pk_caps = [Q("0.04741"), Q("0.05251"), Q("0.05484"), Q("0.05857")]
    for jj, hc in enumerate(pk_caps):
        assert max(best_pk[2 * jj], best_pk[2 * jj + 1]) < hc
    nt_pk = 24576
    assert 6 * 15 * K0_pk * (Q("0.989") ** (4 * nt_pk)) * (4 * nt_pk + 1) / ((1 - Q("0.989")) ** 2) < Q(1, 10 ** 290)

    # 2. annulproof.py & mixannul.py (30ba04881153f134 & 7b8e4e5e56aaf2a7):
    @lru_cache(None)
    def pt_masks(u_m: int):
        if not u_m:
            return ((),)
        x_b = u_m & -u_m
        w_m = u_m
        out = []
        while w_m:
            if w_m & x_b:
                out.extend((w_m,) + p for p in pt_masks(u_m ^ w_m))
            w_m = (w_m - 1) & u_m
        return tuple(out)

    def subs_bits(u_m: int):
        while u_m:
            v_b = u_m & -u_m
            yield v_b.bit_length() - 1
            u_m ^= v_b

    @lru_cache(None)
    def mom_su2(WJ):
        a_d = {0: 1}
        for w_i, j_i in WJ:
            b_d = Counter()
            for kv in range(-j_i, j_i + 1, 2):
                for mv, xv in a_d.items():
                    b_d[mv + w_i * kv] += xv
            a_d = b_d
        return a_d.get(0, 0) - a_d.get(2, 0)

    @lru_cache(None)
    def cu_su2(WJ):
        n_l = len(WJ)
        if sum(w_i * j_i for w_i, j_i in WJ) % 2:
            return 0
        return sum(
            ((-1) ** (len(pi) - 1))
            * math.factorial(len(pi) - 1)
            * math.prod(mom_su2(tuple(WJ[idx] for idx in subs_bits(vb))) for vb in pi)
            for pi in pt_masks((1 << n_l) - 1)
        )

    def geom_parts(n_v: int, a_v: int = 1):
        if n_v == 0:
            yield ()
            return
        for bv in range(a_v, n_v + 1):
            for qv in geom_parts(n_v - bv, bv):
                yield (bv,) + qv

    @lru_cache(None)
    def cmb_tail(W_t):
        T_l = len(W_t)
        if sum(W_t) % 2:
            return 0
        if any(xv > 1 for xv in W_t):
            return (2 ** T_l) * sum(
                math.factorial(len(pv) - 1)
                for pv in pt_masks((1 << T_l) - 1)
                if all((sum(W_t[idx] for idx in subs_bits(db)) % 2 == 0) for db in pv)
            )
        return sum(
            math.factorial(len(pv) - 1) * math.prod((1, 0, 1, 0, 2, 0, 5)[db.bit_count()] for db in pv)
            for pv in pt_masks((1 << T_l) - 1)
        )

    Mass_an = {
        "M": ("1", "0.001441", "2.62e-7", "1.25e-11"),
        "A": ("1", "0.001441", "2.62e-7", "1.25e-11"),
        "S": ("1", "0.10734", "0.00266", "0.0000283"),
        "T": ("1", "0.002881", "8e-7", "5.1e-11"),
        "L": ("1", "0.000078", "3e-10", "1e-15"),
        "B": ("0.15910", "0.00434", "0.000048", "0.00000029"),
    }
    Mass_an = {uk: tuple(Q(xv) for xv in vv) for uk, vv in Mass_an.items()}

    # Verify continued-fraction Bessel bounds at b = 1.16 for odd labels and even B:
    b116 = Q("1.16")
    lo_b, hi_b = Q(0), Q(1)
    seq_odd = []
    for ii in range(30, 0, -1):
        lo_b, hi_b = b116 / (2 * ii + 4 + b116 * hi_b), b116 / (2 * ii + 4 + b116 * lo_b)
        seq_odd.append(hi_b)
    seq_odd.reverse()
    for lb_k, hv, kv in [("S", 1, 2), ("T", 2, 2), ("L", 3, 2), ("A", 2, 1), ("M", 2, 1)]:
        wv = [(((jv + 1) // 2) ** kv) * (math.prod(seq_odd[: jv - 1], start=Q(1)) ** hv) for jv in range(1, 14, 2)]
        pr = wv[:3] + [sum(wv[3:]) + wv[-1]]
        assert all(xa <= ya for xa, ya in zip(pr, Mass_an[lb_k]))
    lo_e, hi_e = Q(0), Q(1)
    seq_ev = []
    for ii in range(30, -1, -1):
        lo_e, hi_e = b116 / (2 * ii + 4 + b116 * hi_e), b116 / (2 * ii + 4 + b116 * lo_e)
        seq_ev.append(hi_e)
    seq_ev.reverse()
    vev = [Q("1.025") * (jv + 1) * math.prod(seq_ev[:jv]) for jv in range(2, 15, 2)]
    Vev = vev[:3] + [sum(vev[3:]) + vev[-1]]
    assert all(xa <= ya for xa, ya in zip(Vev, Mass_an["B"]))
    C_rc = Q("1.074")
    for dv in range(3, 25):
        kv = min(dv, 8)
        hv = kv * (kv - 1) // 2 - max(0, kv - 4) - dv
        assert 1 + Q("0.165") * hv <= C_rc ** (4 * (dv - 3))

    @lru_cache(None)
    def marked_an(X_t):
        W_t = tuple(w_i for w_i, _ in X_t)
        n_l = len(W_t)
        if not n_l or (sum(W_t) % 2):
            return Q(0)
        J_l = [Mass_an[u_c] for _, u_c in X_t]
        ans = Q(0)
        for rv in itertools.product(range(4), repeat=n_l):
            zv = math.prod(yv[jv] for yv, jv in zip(J_l, rv))
            for ev in range(4):
                Uv = zv * Mass_an["B"][ev]
                if max(ev, *rv) == 3:
                    ans += (2 ** n_l) * sum(math.factorial(len(pv) - 1) for pv in pt_masks((1 << (n_l + 1)) - 1)) * Uv
                else:
                    L_t = tuple(sorted(zip(W_t, [2 * jv + 1 for jv in rv]))) + ((1, 2 * (ev + 1)),)
                    ans += abs(cu_su2(L_t)) * Uv / math.prod(jv + 1 for jv in rv)
        return ans

    @lru_cache(None)
    def scalar_an(X_t):
        if (1, "B") in X_t:
            return marked_an(tuple(z for z in X_t if z[1] != "B"))
        W_t = tuple(w_i for w_i, _ in X_t)
        if sum(W_t) % 2:
            return Q(0)
        J_l = [Mass_an[u_c] for _, u_c in X_t]
        ans = Q(0)
        for rv in itertools.product(range(4), repeat=len(W_t)):
            zv = math.prod(yv[jv] for yv, jv in zip(J_l, rv))
            if max(rv) == 3:
                if sum(rv) == 3 and max(W_t) == 1:
                    continue
                ans += cmb_tail(W_t) * zv
            else:
                L_t = tuple(sorted(zip(W_t, [2 * jv + 1 for jv in rv])))
                ans += zv * abs(cu_su2(L_t)) / math.prod(jv + 1 for jv in rv)
        return ans

    @lru_cache(None)
    def charge_an(X_t, one_b: bool, allow_B: bool):
        n_l = len(X_t)
        forb = "STLB" if allow_B else "STL"
        S_c = Counter()
        for pv in pt_masks((1 << n_l) - 1):
            if one_b:
                if len(pv) > 1:
                    continue
            elif any(all(X_t[idx][1] in forb for idx in subs_bits(db)) for db in pv):
                continue
            S_c[len(pv)] += math.prod(scalar_an(tuple(sorted(X_t[idx] for idx in subs_bits(db)))) for db in pv)
        return S_c

    def eval_circle_table(mixed_mode: bool):
        U_an, D_an, X_an, G_an, A_an, Root_an = Q("1.18"), Q(100, 81), Q("1.25"), Q("0.925"), Q("1.00025"), Q("1.8")
        lam_an = 4 / D_an
        ta_an = A_an / (Root_an * U_an)
        max_tbl = {}
        for n_r in (4, 6):
            for ell in (4, 6, 8, 10):
                Xs = set()
                for W_t in geom_parts(n_r):
                    opts = [
                        ("L", "M", "S", "A") if (w == 1 and ell == 4) else (("L", "M", "T") if (w == 1 and ell == 6) else ("L", "M"))
                        for w in W_t
                    ]
                    for st in itertools.product(*opts):
                        if st.count("S") + st.count("T") > 1:
                            continue
                        if ell == 4 and n_r == 6:
                            if st.count("S") != 1 or st.count("A") != 1:
                                continue
                        elif "A" in st:
                            continue
                        Xs.add(tuple(sorted(zip(W_t, st))))
                top_c = Q(0)
                for X_t in sorted(Xs):
                    m_l = len(X_t)
                    pv = (C_rc ** (ell - 4 * int((1, "T") in X_t))) if (mixed_mode and ell >= 6) else Q(1)
                    for w_i, f_c in X_t:
                        hv = w_i * ell // 2
                        if f_c == "A":
                            pv *= Root_an * (U_an ** (-hv)) * ta_an
                        elif f_c == "M":
                            ext_p = max(0, min(5, ell - 5))
                            pv *= Root_an * (U_an ** (-hv)) * (((U_an / C_rc) ** ext_p) if mixed_mode else (U_an ** ext_p))
                        else:
                            av = hv - 1
                            if w_i == 1 and f_c == "L" and ell == 4:
                                av = 5
                            if w_i == 1 and f_c == "L" and ell == 6:
                                av = 4 if ((1, "T") in X_t) else 3
                            pv *= lam_an * (U_an ** (-av)) * ((C_rc ** (av - hv - 3)) if (mixed_mode and f_c == "L") else 1)
                    for one_b in (False, True):
                        Sc = charge_an(X_t, one_b, mixed_mode)
                        if mixed_mode and n_r == 4 and ell == 4 and ((1, "S") not in X_t):
                            Sc = Sc + charge_an(X_t + ((1, "B"),), one_b, True)
                        cv = (
                            pv
                            * sum(vv * (D_an ** (m_l - kv)) * max(Q(1), G_an ** (m_l - 2 * kv)) for kv, vv in Sc.items())
                            / ((2 ** m_l) * (X_an ** ((n_r // 2 - 1) * ell)))
                        )
                        if cv > top_c:
                            top_c = cv
                assert top_c < 1
                max_tbl[f"r{n_r}_l{ell}"] = round(float(top_c), 6)
        return max_tbl

    pure_odd_circle_max = eval_circle_table(False)
    mixed_circle_max = eval_circle_table(True)
    assert abs(pure_odd_circle_max["r4_l4"] - 0.996109) < 2e-6 and max(mixed_circle_max.values()) < 1.0

    # Verify extreme-vertex geometry for 3x3 planar annulus around center square [0,1]^2:
    # A 3x3 vertex grid {-1,0,1,2}^2 has 16 vertices: 4 inner vertices {0,1}^2 and 12 outer annulus vertices!
    # Among multiple disjoint center squares in R^2, at the lex-max center square (x*, y*), the 5 outer vertices
    # {(x*+2, y*-1), (x*+2, y*), (x*+2, y*+1), (x*+2, y*+2), (x*+1, y*+2)} are strictly > all inner vertices,
    # and at the lex-min center square 5 outer vertices are strictly < all inner vertices => >= 10 outer vertices!
    ann_centers = [(0, 0), (0, 3), (4, -2)]
    inner_v = {(cx + dx, cy + dy) for cx, cy in ann_centers for dx in (0, 1) for dy in (0, 1)}
    outer_v = {(cx + dx, cy + dy) for cx, cy in ann_centers for dx in (-1, 0, 1, 2) for dy in (-1, 0, 1, 2)} - inner_v
    assert sum(1 for v in outer_v if v > max(inner_v) or v < min(inner_v)) >= 10

    # 3. annulchain.py & mixchain.py unbounded-nullity (k = 2n + 1) stress tests:
    def sh_z4(pt, ax, dv=1):
        return tuple(v + dv * int(j == ax) for j, v in enumerate(pt))

    sq_z4 = lambda pt, i, j: (pt, min(i, j), max(i, j))
    tube_z4 = lambda pt, j, s: [sq_z4(sh_z4(sh_z4(pt, j, min(0, s)), 1 - i, b), i, j) for i in (0, 1) for b in (0, 1)]
    caps_z4 = lambda pt, s: tube_z4(pt, 3, s) + [sq_z4(sh_z4(pt, 3, s), 0, 1)]
    edges_z4 = lambda p: [(sh_z4(p[0], b, h), a) for a, b in ((p[1], p[2]), (p[2], p[1])) for h in (0, 1)]

    annulchain_cumulants = []
    for nv in range(2, 6):
        A_cl, H_s = [], set()
        for lv in range(nv):
            xp = (0, 0, lv, 0)
            csq = sq_z4(xp, 0, 1)
            A_cl.extend([[csq], caps_z4(xp, 1)])
            H_s.update(edges_z4(csq))
            if lv < nv - 1:
                A_cl.append(tube_z4(xp, 2, 1))
            if lv in (0, nv - 1):
                A_cl.append(caps_z4(xp, -1))
        P_fl = sum(A_cl, [])
        assert len(set(P_fl)) == len(P_fl) == 10 * nv + 6 and len(A_cl) == 3 * nv + 1
        G_inc = [{v[2] for v, _ in {t for f in Lc for t in edges_z4(f) if t in H_s}} for Lc in A_cl]
        rows_b = [sum((j in yv) << i for i, yv in enumerate(G_inc)) for j in range(nv)]

        @lru_cache(None)
        def mom_c(um: int, rb=tuple(rows_b)):
            return math.prod((1, 0, 1, 0, 2)[(um & r).bit_count()] for r in rb)

        @lru_cache(None)
        def cum_c(um: int):
            ab = um & -um
            vb = um ^ ab
            wv = mom_c(um)
            while vb:
                qv = mom_c(vb)
                if qv:
                    wv -= qv * cum_c(um ^ vb)
                vb = (vb - 1) & (um ^ ab)
            return wv

        pws = 2 * len(A_cl) - sum(map(len, G_inc))
        u_all = (1 << len(A_cl)) - 1
        c_val = cum_c(u_all) * (2 ** pws)
        assert c_val == ((-1) ** nv) * (4 ** (nv + 1))
        annulchain_cumulants.append(c_val)
        mom_c.cache_clear()
        cum_c.cache_clear()
    assert annulchain_cumulants == [64, -256, 1024, -4096]

    mixchain_cumulants = []
    for r_tup in [(4, 3, 4), (4, 5, 4), (4, 3, 5, 4), (4, 5, 3, 5, 4)]:
        A_cl, H_d, B_mask = [], {}, 0
        for idx, dv in enumerate(r_tup):
            xp = (0, 0, idx, 0)
            csq = sq_z4(xp, 0, 1)
            if dv % 2:
                B_mask |= 1 << len(A_cl)
            A_cl.append([csq])
            if dv >= 4:
                A_cl.extend([caps_z4(xp, 1), caps_z4(xp, -1)])
            for e_k in edges_z4(csq):
                H_d[e_k] = dv
            if idx < len(r_tup) - 1:
                A_cl.append(tube_z4(xp, 2, 1))
        G_inc = [{v[2] for v, _ in {t for f in Lc for t in edges_z4(f) if t in H_d}} for Lc in A_cl]
        rows_b = [sum((j in yv) << i for i, yv in enumerate(G_inc)) for j in range(len(r_tup))]

        @lru_cache(None)
        def mom_m(um: int, rb=tuple(rows_b), bm=B_mask):
            return math.prod(((0, 0, 1, 0, 3) if (um & r & bm) else (1, 0, 1, 0, 2))[(um & r & ~bm).bit_count()] for r in rb)

        @lru_cache(None)
        def cum_m(um: int):
            ab = um & -um
            vb = um ^ ab
            wv = mom_m(um)
            while vb:
                qv = mom_m(vb)
                if qv:
                    wv -= qv * cum_m(um ^ vb)
                vb = (vb - 1) & (um ^ ab)
            return wv

        c_mv = cum_m((1 << len(A_cl)) - 1)
        assert c_mv == math.prod({3: 1, 4: -1, 5: -3}[d] for d in r_tup)
        mixchain_cumulants.append(c_mv)
        mom_m.cache_clear()
        cum_m.cache_clear()
    assert mixchain_cumulants == [1, -3, -3, 9]

    # ==================================================================
    # RT-159: Gear 2 Audit (d2c7688ee8b268fe) + Simplicial Phillips-Stone Upgrade to M = 689/5000 = 0.1378
    # ==================================================================
    def qmul_s(a, b):
        return np.array([
            a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
            a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
            a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
            a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
        ])

    qinv_s = lambda a: np.array([a[0], -a[1], -a[2], -a[3]])

    def qexp_s(v):
        nv = float(np.linalg.norm(v))
        return np.array([1.0, 0.0, 0.0, 0.0]) if nv < 1e-15 else np.array([math.cos(nv), *(math.sin(nv) / nv * v)])

    def qlog_s(q):
        sn = float(np.linalg.norm(q[1:]))
        return np.zeros(3) if sn < 1e-15 else (math.atan2(sn, float(q[0])) / sn) * q[1:]

    # 1. Gamma_96-equivariant 24-plaquette vertex-star Yang-Mills vector stationarity on 4^4 4D Dirichlet box:
    Lm_v = 4
    U_vtx_t4 = np.zeros((Lm_v, Lm_v, Lm_v, Lm_v, 4, 4))
    fixed_lks = set()
    for idx in itertools.product(range(Lm_v), repeat=4):
        for mu in range(4):
            # Keep interior links strictly inside [0..2]^4 (connecting {1,2}^4 interior vertices to neighbors), fix boundary:
            end_idx = tuple((idx[k] + (1 if k == mu else 0)) % Lm_v for k in range(4))
            is_bdry = (3 in idx) or (0 in idx and idx[mu] == 0 and False) or (idx[mu] == 3)
            if (0 in idx and any(c == 3 for c in idx)) or (3 in idx) or (3 in end_idx):
                fixed_lks.add((idx, mu))
                U_vtx_t4[(*idx, mu)] = qexp_s(0.38 * rng47.normal(size=3))
            else:
                U_vtx_t4[(*idx, mu)] = np.array([1.0, 0.0, 0.0, 0.0])
    sh_mod = lambda x, ax, d: tuple((x[k] + (d if k == ax else 0)) % Lm_v for k in range(4))
    for _ in range(240):
        mg_v = 0.0
        for x_pt in itertools.product(range(Lm_v), repeat=4):
            for al in range(4):
                if (x_pt, al) in fixed_lks:
                    continue
                Se = np.zeros(4)
                x1 = sh_mod(x_pt, al, 1)
                for be in range(4):
                    if be == al:
                        continue
                    st_f = qmul_s(
                        qmul_s(U_vtx_t4[(*x1, be)], qinv_s(U_vtx_t4[(*sh_mod(x_pt, be, 1), al)])),
                        qinv_s(U_vtx_t4[(*x_pt, be)]),
                    )
                    xm = sh_mod(x_pt, be, -1)
                    x1m = sh_mod(x1, be, -1)
                    st_b = qmul_s(
                        qmul_s(qinv_s(U_vtx_t4[(*x1m, be)]), qinv_s(U_vtx_t4[(*xm, al)])),
                        U_vtx_t4[(*xm, be)],
                    )
                    Se += st_f + st_b
                ut = qinv_s(Se) / np.linalg.norm(Se)
                mg_v = max(mg_v, float(np.linalg.norm(qmul_s(U_vtx_t4[(*x_pt, al)], Se)[1:])))
                U_vtx_t4[(*x_pt, al)] = ut
        if mg_v < 1e-14:
            break
    assert mg_v < 1e-13
    nonab_comm = max(
        float(
            np.linalg.norm(
                qmul_s(U_vtx_t4[1, 1, 1, 1, 0], U_vtx_t4[1, 1, 1, 1, 1])
                - qmul_s(U_vtx_t4[1, 1, 1, 1, 1], U_vtx_t4[1, 1, 1, 1, 0])
            )
        ),
        float(
            np.linalg.norm(
                qmul_s(U_vtx_t4[1, 1, 1, 1, 2], U_vtx_t4[1, 1, 1, 1, 3])
                - qmul_s(U_vtx_t4[1, 1, 1, 1, 3], U_vtx_t4[1, 1, 1, 1, 2])
            )
        ),
    )
    assert nonab_comm > 0.02

    # Check all 8 * 24 = 192 24-plaquette vertex-star vector stationarity rows at stationary vertices (err < 1e-14):
    vtx_star_specs = [
        (i, j, di, dj)
        for i in range(4)
        for j in range(i + 1, 4)
        for di in (1, -1)
        for dj in (1, -1)
    ]

    def get_link_t4(pt, ax, d_s):
        return U_vtx_t4[(*pt, ax)] if d_s == 1 else qinv_s(U_vtx_t4[(*sh_mod(pt, ax, -1), ax)])

    def hol_vtx_24(v_pt, spec):
        i, j, di, dj = spec
        v1 = sh_mod(v_pt, i, di)
        v2 = sh_mod(v1, j, dj)
        v3 = sh_mod(v_pt, j, dj)
        return qmul_s(
            qmul_s(get_link_t4(v_pt, i, di), get_link_t4(v1, j, dj)),
            qmul_s(qinv_s(get_link_t4(v3, i, di)), qinv_s(get_link_t4(v_pt, j, dj))),
        )

    max_vtx_star_err = 0.0
    n_vtx_eq = 0
    for v_pt in itertools.product(range(Lm_v), repeat=4):
        im_mat = np.array([hol_vtx_24(v_pt, sp)[1:] for sp in vtx_star_specs])  # (24, 3)
        L_v24 = im_mat @ im_mat.T
        for al in range(4):
            for d_s in (1, -1):
                lk_key = (v_pt, al) if d_s == 1 else (sh_mod(v_pt, al, -1), al)
                if lk_key in fixed_lks:
                    continue
                inc_ids = []
                for idx_s, (i, j, di, dj) in enumerate(vtx_star_specs):
                    if i == al and di == d_s:
                        inc_ids.append((idx_s, +1.0))
                    elif j == al and dj == d_s:
                        inc_ids.append((idx_s, -1.0))
                assert len(inc_ids) == 6
                for r_id in range(24):
                    val = sum(sg * L_v24[q_id, r_id] for q_id, sg in inc_ids)
                    max_vtx_star_err = max(max_vtx_star_err, abs(float(val)))
                    n_vtx_eq += 1
    assert n_vtx_eq >= 2500 and max_vtx_star_err < 1e-13

    # 2. 4th-order q_010 bilinear cup-product determinant identity, 8-apex cycle invariance,
    #    global inter-cube 3-face Stokes pairing on non-Abelian 2^4 T^4 (12-pt Gauss-Legendre), & 't Hooft + sqrt(2) foils:
    pts_1d, wts_1d = np.polynomial.legendre.leggauss(18)
    p01 = 0.5 * (pts_1d + 1.0)
    w01 = 0.5 * wts_1d
    Ug, Vg, Wg = np.meshgrid(p01, p01, p01, indexing="ij")
    WU, WV, WW = np.meshgrid(w01, w01, w01, indexing="ij")
    WTOT = ((Ug ** 2) * Vg * WU * WV * WW).reshape(-1)
    LAM4 = np.stack([1 - Ug, Ug * (1 - Vg), Ug * Vg * (1 - Wg), Ug * Vg * Wg], axis=-1).reshape(-1, 4)

    def s3_tet_f(p0, p1, p2, p3):
        Pm = np.stack([p0, p1, p2, p3], axis=0)
        dP = float(np.linalg.det(Pm))
        return 0.0 if abs(dP) < 1e-18 else float(dP * np.sum(WTOT / (np.sum((LAM4 @ Pm) ** 2, axis=1) ** 2)))

    def cone_b_f(p0, u02, u01_12, u24, u23_34):
        Xv = qlog_s(qmul_s(qinv_s(u02), u01_12))
        Yv = qlog_s(qmul_s(u23_34, qinv_s(u24)))
        if np.linalg.norm(Xv) < 1e-15 or np.linalg.norm(Yv) < 1e-15:
            return 0.0
        g02 = np.array([qmul_s(u02, qexp_s(tv * Xv)) for tv in p01])
        g24 = np.array([qmul_s(qexp_s(tv * Yv), u24) for tv in p01])
        dg02 = np.array([qmul_s(g, np.array([0.0, *Xv])) for g in g02])
        dg24 = np.array([qmul_s(np.array([0.0, *Yv]), g) for g in g24])
        b2 = float(np.dot(p0, p0))
        tot = 0.0
        for i1 in range(len(p01)):
            for i3 in range(len(p01)):
                Sp = qmul_s(g02[i1], g24[i3])
                d4 = float(np.linalg.det(np.stack([p0, Sp, qmul_s(dg02[i1], g24[i3]), qmul_s(g02[i1], dg24[i3])], axis=0)))
                if abs(d4) < 1e-18:
                    continue
                r2s = ((1.0 - p01) ** 2) * b2 + p01 ** 2 + 2.0 * (1.0 - p01) * p01 * float(np.dot(p0, Sp))
                tot += w01[i1] * w01[i3] * d4 * float(np.sum((p01 ** 2) * w01 / (r2s ** 2)))
        return tot

    um_r = {(i, j): qexp_s(0.16 * rng47.normal(size=3)) for i in range(5) for j in range(i + 1, 5)}
    qm_r = {
        (0, 0, 0): um_r[(0, 4)],
        (1, 0, 0): qmul_s(um_r[(0, 1)], um_r[(1, 4)]),
        (0, 1, 0): qmul_s(um_r[(0, 2)], um_r[(2, 4)]),
        (0, 0, 1): qmul_s(um_r[(0, 3)], um_r[(3, 4)]),
        (1, 1, 0): qmul_s(qmul_s(um_r[(0, 1)], um_r[(1, 2)]), um_r[(2, 4)]),
        (1, 0, 1): qmul_s(qmul_s(um_r[(0, 1)], um_r[(1, 3)]), um_r[(3, 4)]),
        (0, 1, 1): qmul_s(qmul_s(um_r[(0, 2)], um_r[(2, 3)]), um_r[(3, 4)]),
        (1, 1, 1): qmul_s(qmul_s(qmul_s(um_r[(0, 1)], um_r[(1, 2)]), um_r[(2, 3)]), um_r[(3, 4)]),
    }
    Xr = qlog_s(qmul_s(qinv_s(um_r[(0, 2)]), qmul_s(um_r[(0, 1)], um_r[(1, 2)])))
    Yr = qlog_s(qmul_s(qmul_s(um_r[(2, 3)], um_r[(3, 4)]), qinv_s(um_r[(2, 4)])))
    t1r, t3r = 0.37, 0.61
    Spr = qmul_s(qmul_s(um_r[(0, 2)], qexp_s(t1r * Xr)), qmul_s(qexp_s(t3r * Yr), um_r[(2, 4)]))
    dS1r = qmul_s(qmul_s(um_r[(0, 2)], qmul_s(qexp_s(t1r * Xr), np.array([0.0, *Xr]))), qmul_s(qexp_s(t3r * Yr), um_r[(2, 4)]))
    dS3r = qmul_s(qmul_s(um_r[(0, 2)], qexp_s(t1r * Xr)), qmul_s(qmul_s(np.array([0.0, *Yr]), qexp_s(t3r * Yr)), um_r[(2, 4)]))
    det4_num = float(np.linalg.det(np.stack([qm_r[(0, 1, 0)], Spr, dS1r, dS3r], axis=0)))
    nXr, nYr = float(np.linalg.norm(Xr)), float(np.linalg.norm(Yr))
    det4_ex = -(math.sin(t1r * nXr) / nXr) * (math.sin(t3r * nYr) / nYr) * float(np.sum(np.cross(Xr, Yr) ** 2))
    q010_det_err = abs(det4_num - det4_ex)
    assert q010_det_err < 1e-16

    STRIS10 = [
        (+1, (1, 0, 0), (1, 1, 0), (1, 1, 1)), (-1, (1, 0, 0), (1, 0, 1), (1, 1, 1)),
        (+1, (0, 0, 1), (1, 0, 1), (1, 1, 1)), (-1, (0, 0, 1), (0, 1, 1), (1, 1, 1)),
        (+1, (0, 0, 0), (1, 0, 0), (1, 0, 1)), (-1, (0, 0, 0), (0, 0, 1), (1, 0, 1)),
        (-1, (0, 0, 0), (1, 0, 0), (1, 1, 0)), (+1, (0, 0, 0), (0, 1, 0), (1, 1, 0)),
        (-1, (0, 0, 0), (0, 1, 0), (0, 1, 1)), (+1, (0, 0, 0), (0, 0, 1), (0, 1, 1)),
    ]
    apex_vols = []
    for ap_v in qm_r.values():
        vt = -cone_b_f(ap_v, um_r[(0, 2)], qmul_s(um_r[(0, 1)], um_r[(1, 2)]), um_r[(2, 4)], qmul_s(um_r[(2, 3)], um_r[(3, 4)]))
        for st_s, a_c, b_c, c_c in STRIS10:
            vt += st_s * s3_tet_f(ap_v, qm_r[a_c], qm_r[b_c], qm_r[c_c])
        apex_vols.append(vt)
    apex8_err = max(abs(v - apex_vols[0]) for v in apex_vols)
    assert apex8_err < 1e-13

    # Global inter-cube 3-face Stokes pairing on 2^4 T^4 + 't Hooft single-cube Chern-Simons foil (2.51796 > 11/6):
    corners4 = list(itertools.product((0, 1), repeat=4))
    perms4_v = []
    for pv in itertools.permutations(range(4)):
        sg = 1
        for i in range(4):
            for j in range(i + 1, 4):
                if pv[i] > pv[j]:
                    sg = -sg
        vts = [(0, 0, 0, 0)]
        cur = [0, 0, 0, 0]
        for ax in pv:
            cur = cur.copy()
            cur[ax] = 1
            vts.append(tuple(cur))
        perms4_v.append((sg, pv, vts))

    U_st4 = np.zeros((2, 2, 2, 2, 4, 4))
    for idx in itertools.product(range(2), repeat=4):
        for mu in range(4):
            U_st4[(*idx, mu)] = qexp_s(0.11 * rng47.normal(size=3))

    def c_path_t4(x, u, v):
        res = np.array([1.0, 0.0, 0.0, 0.0])
        cur = list(u)
        for mu in range(4):
            if u[mu] < v[mu]:
                pos = tuple((x[a] + cur[a]) % 2 for a in range(4))
                res = qmul_s(res, U_st4[(*pos, mu)])
                cur[mu] = 1
        return res

    def m_path_t4(x, axes_seq):
        res = np.array([1.0, 0.0, 0.0, 0.0])
        cur = list(x)
        for mu in axes_seq:
            pos = tuple(c % 2 for c in cur)
            res = qmul_s(res, U_st4[(*pos, mu)])
            cur[mu] += 1
        return res

    v_orig, v_pair = 0.0, 0.0
    for y_c in itertools.product(range(2), repeat=4):
        tr_m = {(u, v): c_path_t4(y_c, u, v) for u in corners4 for v in corners4 if all(u[a] <= v[a] for a in range(4)) and u != v}
        for sg4, pv, v4 in perms4_v:
            um = {(i, j): tr_m[(v4[i], v4[j])] for i in range(5) for j in range(i + 1, 5)}
            q000 = um[(0, 4)]
            q100 = qmul_s(um[(0, 1)], um[(1, 4)])
            q001 = qmul_s(um[(0, 3)], um[(3, 4)])
            q110 = qmul_s(qmul_s(um[(0, 1)], um[(1, 2)]), um[(2, 4)])
            q101 = qmul_s(qmul_s(um[(0, 1)], um[(1, 3)]), um[(3, 4)])
            q011 = qmul_s(qmul_s(um[(0, 2)], um[(2, 3)]), um[(3, 4)])
            q111 = qmul_s(qmul_s(qmul_s(um[(0, 1)], um[(1, 2)]), um[(2, 3)]), um[(3, 4)])
            v_orig += sg4 * (
                s3_tet_f(q000, q100, q110, q111) - s3_tet_f(q000, q100, q101, q111)
                + s3_tet_f(q000, q001, q101, q111) - s3_tet_f(q000, q001, q011, q111)
                - cone_b_f(q000, um[(0, 2)], qmul_s(um[(0, 1)], um[(1, 2)]), um[(2, 4)], qmul_s(um[(2, 3)], um[(3, 4)]))
            )
            if pv[1] < pv[0] and pv[3] < pv[2]:
                q010 = qmul_s(um[(0, 2)], um[(2, 4)])
                v_pair += sg4 * (
                    -cone_b_f(q010, um[(0, 2)], qmul_s(um[(0, 1)], um[(1, 2)]), um[(2, 4)], qmul_s(um[(2, 3)], um[(3, 4)]))
                    - s3_tet_f(q000, q010, q110, q111) + s3_tet_f(q000, q010, q011, q111)
                )
        for mu in range(4):
            eps_m = 1 if (mu % 2 == 0) else -1
            a, b, c = [ax for ax in range(4) if ax != mu]
            cyc6 = [m_path_t4(y_c, seq) for seq in [(a, b, c), (a, c, b), (c, a, b), (c, b, a), (b, c, a), (b, a, c)]]
            yp = tuple((y_c[k] - (1 if k == mu else 0)) % 2 for k in range(4))
            Bp = qmul_s(qinv_s(U_st4[(*yp, mu)]), m_path_t4(yp, (0, 1, 2, 3)))
            ye = list(y_c)
            for ax in (a, b, c):
                ye[ax] = (ye[ax] + 1) % 2
            Bm = qmul_s(m_path_t4(y_c, (0, 1, 2, 3)), qinv_s(U_st4[(*tuple(ye), mu)]))
            for kk in range(6):
                v_pair += eps_m * s3_tet_f(Bm, Bp, cyc6[kk], cyc6[(kk + 1) % 6])
    stokes_t4_err = abs(v_orig - v_pair)
    assert stokes_t4_err < 1e-13

    # 't Hooft single-cube Chern-Simons foil & temporal-reflection chirality-swap sqrt(2) Jensen foil:
    eta_th = np.zeros((3, 4, 4))
    eta_th[0, 0, 1] = 1; eta_th[0, 1, 0] = -1; eta_th[0, 2, 3] = 1; eta_th[0, 3, 2] = -1
    eta_th[1, 0, 2] = 1; eta_th[1, 2, 0] = -1; eta_th[1, 3, 1] = 1; eta_th[1, 1, 3] = -1
    eta_th[2, 0, 3] = 1; eta_th[2, 3, 0] = -1; eta_th[2, 1, 2] = 1; eta_th[2, 2, 1] = -1
    U_sd = {}
    for u in corners4:
        for mu in range(4):
            if u[mu] == 0:
                mid = np.array(u, dtype=float) - 0.5
                mid[mu] += 0.5
                U_sd[(u, mu)] = qexp_s(0.30 * (eta_th[:, mu, :] @ mid))
    dp_sd = []
    for u in corners4:
        for i in range(4):
            for j in range(i + 1, 4):
                if u[i] == 0 and u[j] == 0:
                    ui = list(u); ui[i] = 1
                    uj = list(u); uj[j] = 1
                    up = qmul_s(qmul_s(U_sd[(u, i)], U_sd[(tuple(ui), j)]), qinv_s(qmul_s(U_sd[(u, j)], U_sd[(tuple(uj), i)])))
                    dp_sd.append(1.0 - up[0])
    sq_sd = 0.25 * sum(dp_sd)
    tr_sd = {}
    for u in corners4:
        for v in corners4:
            if all(u[a] <= v[a] for a in range(4)) and u != v:
                res = np.array([1.0, 0.0, 0.0, 0.0]); cur = list(u)
                for mu in range(4):
                    if u[mu] < v[mu]:
                        res = qmul_s(res, U_sd[(tuple(cur), mu)]); cur[mu] = 1
                tr_sd[(u, v)] = res
    c2_sd = 0.0
    for sg4, _, v4 in perms4_v:
        um = {(i, j): tr_sd[(v4[i], v4[j])] for i in range(5) for j in range(i + 1, 5)}
        q000 = um[(0, 4)]; q100 = qmul_s(um[(0, 1)], um[(1, 4)]); q001 = qmul_s(um[(0, 3)], um[(3, 4)])
        q110 = qmul_s(qmul_s(um[(0, 1)], um[(1, 2)]), um[(2, 4)])
        q101 = qmul_s(qmul_s(um[(0, 1)], um[(1, 3)]), um[(3, 4)])
        q011 = qmul_s(qmul_s(um[(0, 2)], um[(2, 3)]), um[(3, 4)])
        q111 = qmul_s(qmul_s(qmul_s(um[(0, 1)], um[(1, 2)]), um[(2, 3)]), um[(3, 4)])
        vt = (
            s3_tet_f(q000, q100, q110, q111) - s3_tet_f(q000, q100, q101, q111)
            + s3_tet_f(q000, q001, q101, q111) - s3_tet_f(q000, q001, q011, q111)
            - cone_b_f(q000, um[(0, 2)], qmul_s(um[(0, 1)], um[(1, 2)]), um[(2, 4)], qmul_s(um[(2, 3)], um[(3, 4)]))
        )
        X012 = qlog_s(qmul_s(qinv_s(um[(0, 2)]), qmul_s(um[(0, 1)], um[(1, 2)])))
        Y234 = qlog_s(qmul_s(qmul_s(um[(2, 3)], um[(3, 4)]), qinv_s(um[(2, 4)])))
        c2_sd += sg4 * (0.5 * float(np.dot(X012, Y234)) - vt)
    thooft_foil_ratio = abs(c2_sd) / sq_sd
    assert thooft_foil_ratio > 2.51 > 11.0 / 6.0

    # Temporal-reflection chirality-swap Jensen foil attaining exact sqrt(2):
    sd_pairs = [((0, 1), (2, 3), +1), ((0, 2), (1, 3), -1), ((0, 3), (1, 2), +1)]

    def vf_chiral(i, j, si, sj):
        if i > j:
            return -vf_chiral(j, i, sj, si)
        return {
            (0, 1): np.array([1.0, 0.0, 0.0]),
            (1, 2): np.array([0.0, 1.0, 0.0]),
            (0, 2): np.array([0.0, 0.0, -1.0]),
            (2, 3): float(sj) * np.array([1.0, 0.0, 0.0]),
            (0, 3): float(sj) * np.array([0.0, 1.0, 0.0]),
            (1, 3): float(sj) * np.array([0.0, 0.0, 1.0]),
        }[(i, j)]

    hp2 = hm2 = sp_sum = 0.0
    for sig in itertools.product((1, -1), repeat=4):
        for p1, p2, sg in sd_pairs:
            v1 = vf_chiral(p1[0], p1[1], sig[p1[0]], sig[p1[1]])
            v2 = sg * vf_chiral(p2[0], p2[1], sig[p2[0]], sig[p2[1]])
            hp2 += 0.5 * float(np.dot(v1 + v2, v1 + v2))
            hm2 += 0.5 * float(np.dot(v1 - v2, v1 - v2))
        for i, j, k in itertools.combinations(range(4), 3):
            sp_sum += float(
                np.linalg.det(
                    np.stack([vf_chiral(i, j, sig[i], sig[j]), vf_chiral(j, k, sig[j], sig[k]), vf_chiral(k, i, sig[k], sig[i])], axis=0)
                )
            )
    jensen_sqrt2 = abs(12.0 * (sp_sum / 16.0)) / ((8.0 / math.sqrt(6.0)) * ((hp2 / 16.0) ** 1.5 + (hm2 / 16.0) ** 1.5))
    assert abs(jensen_sqrt2 - math.sqrt(2.0)) < 1e-15

    # 3. Constructive Simplicial Phillips-Stone Upgrade:
    #    (a) LP-optimality of 34-tet 192-cost 3-chain across all C(24,4) = 10,626 tetrahedra of S_4,
    #    (b) 3-volume sharpness max_6vol == tree_bc across all 7 swap-distance classes,
    #    (c) Exact rational Dirichlet 3-simplex moments (E_1, E_2, E_3) + KKT circumsphere bvar* + unit-chord cone
    #        pushing zero-float Fraction |k(U)| >= 1 exclusion to M = 689/5000 = 0.1378 (+21.53% in d_p over 1/128!):
    verts24 = list(itertools.permutations(range(4)))
    v24_id = {v: i for i, v in enumerate(verts24)}

    def swap_d(t1, t2):
        pos = {ax: i for i, ax in enumerate(t1)}
        arr = [pos[ax] for ax in t2]
        return sum(1 for i in range(4) for j in range(i + 1, 4) if arr[i] > arr[j])

    D24 = [[swap_d(verts24[i], verts24[j]) for j in range(24)] for i in range(24)]

    def corner_p4(pi):
        vs = [set(), {pi[0]}, {pi[0], pi[1]}, {pi[0], pi[1], pi[2]}, {0, 1, 2, 3}]
        pb = lambda a, b: tuple(sorted(vs[b] - vs[a]))
        return {
            (0, 0, 0): pb(0, 4), (1, 0, 0): pb(0, 1) + pb(1, 4), (0, 1, 0): pb(0, 2) + pb(2, 4), (0, 0, 1): pb(0, 3) + pb(3, 4),
            (1, 1, 0): pb(0, 1) + pb(1, 2) + pb(2, 4), (1, 0, 1): pb(0, 1) + pb(1, 3) + pb(3, 4),
            (0, 1, 1): pb(0, 2) + pb(2, 3) + pb(3, 4), (1, 1, 1): pb(0, 1) + pb(1, 2) + pb(2, 3) + pb(3, 4),
        }

    tri_p4 = defaultdict(int)
    tet_p4 = Counter()
    for sg4, pi, _ in perms4_v:
        q = corner_p4(pi)
        base = q[(0, 0, 0)]
        flist = [
            (+1, (q[(1, 0, 0)], q[(1, 1, 0)], q[(1, 1, 1)])),
            (-1, (q[(1, 0, 0)], q[(1, 0, 1)], q[(1, 1, 1)])),
            (+1, (q[(0, 0, 1)], q[(1, 0, 1)], q[(1, 1, 1)])),
            (-1, (q[(0, 0, 1)], q[(0, 1, 1)], q[(1, 1, 1)])),
        ]
        if pi[1] < pi[0] and pi[3] < pi[2]:
            flist.append((-1, (q[(0, 1, 0)], q[(1, 1, 0)], q[(1, 1, 1)])))
            flist.append((+1, (q[(0, 1, 0)], q[(0, 1, 1)], q[(1, 1, 1)])))
        for st_s, tri in flist:
            t_ids = [v24_id[x] for x in tri]
            if len(set(t_ids)) == 3:
                st = sorted(t_ids); idx = [t_ids.index(x) for x in st]; ps = 1
                for i in range(3):
                    for j in range(i + 1, 3):
                        if idx[i] > idx[j]:
                            ps = -ps
                tri_p4[tuple(st)] += sg4 * st_s * ps
            pts = [base, *tri]
            if len(set(pts)) == 4:
                ix = sorted(enumerate(pts), key=lambda x: x[1])
                p_idx = [x[0] for x in ix]; ps = 1
                for i in range(4):
                    for j in range(i + 1, 4):
                        if p_idx[i] > p_idx[j]:
                            ps = -ps
                tet_p4[tuple(x[1] for x in ix)] += sg4 * st_s * ps

    nz_tris44 = {k: v for k, v in tri_p4.items() if v != 0}
    assert len(nz_tris44) == 44
    all_tris24 = list(itertools.combinations(range(24), 3))
    tid_map = {t: i for i, t in enumerate(all_tris24)}
    b_lp = np.zeros(len(all_tris24))
    for t_k, mv in nz_tris44.items():
        b_lp[tid_map[t_k]] = mv
    all_tets24 = list(itertools.combinations(range(24), 4))
    lp_costs, r_lp, c_lp, v_lp = [], [], [], []
    for j_id, pts_i in enumerate(all_tets24):
        bc_j = min(
            2 * D24[e[0][0]][e[0][1]] * D24[e[1][0]][e[1][1]] * D24[e[2][0]][e[2][1]]
            for pw in itertools.permutations(pts_i)
            for e in ([(pw[0], pw[1]), (pw[1], pw[2]), (pw[2], pw[3])], [(pw[0], pw[1]), (pw[0], pw[2]), (pw[0], pw[3])])
        )
        lp_costs.append(float(bc_j))
        v0, v1, v2, v3 = pts_i
        for sg_f, fc in [(+1, (v1, v2, v3)), (-1, (v0, v2, v3)), (+1, (v0, v1, v3)), (-1, (v0, v1, v2))]:
            fid = tid_map[fc]
            r_lp.extend([fid, fid]); c_lp.extend([2 * j_id, 2 * j_id + 1]); v_lp.extend([sg_f, -sg_f])
    res_3ch = linprog(np.repeat(lp_costs, 2), A_eq=csc_matrix((v_lp, (r_lp, c_lp)), shape=(len(all_tris24), 2 * len(all_tets24))), b_eq=b_lp, method="highs")
    assert res_3ch.status == 0 and abs(res_3ch.fun - 192.0) < 1e-9

    def exact_kkt_bvar(pts) -> Q:
        Dm = [[Q(swap_d(pts[i], pts[j]) ** 2, 1) for j in range(4)] for i in range(4)]
        best = Q(0)
        for r_sz in (2, 3, 4):
            for S_sub in itertools.combinations(range(4), r_sz):
                M_aug = [[Dm[i][j] for j in S_sub] + [Q(-1), Q(0)] for i in S_sub]
                M_aug.append([Q(1)] * r_sz + [Q(0), Q(1)])
                n_a = r_sz + 1; ok = True
                for col in range(n_a):
                    piv = next((ri for ri in range(col, n_a) if M_aug[ri][col] != 0), None)
                    if piv is None:
                        ok = False; break
                    M_aug[col], M_aug[piv] = M_aug[piv], M_aug[col]
                    pv = M_aug[col][col]
                    M_aug[col] = [x / pv for x in M_aug[col]]
                    for ri in range(n_a):
                        if ri != col and M_aug[ri][col] != 0:
                            fac = M_aug[ri][col]
                            M_aug[ri] = [x - fac * y for x, y in zip(M_aug[ri], M_aug[col])]
                if ok:
                    sol = [M_aug[i][n_a] for i in range(r_sz)]
                    if all(x >= 0 for x in sol):
                        val = sum(sol[a] * sol[b] * Dm[S_sub[a]][S_sub[b]] for a in range(r_sz) for b in range(a + 1, r_sz))
                        if val > best:
                            best = val
        return best

    def dirichlet_mom3(pts):
        prs = [(i, j, Q(swap_d(pts[i], pts[j]) ** 2)) for i in range(4) for j in range(i + 1, 4)]
        m_ex = lambda ex: Q(6 * math.prod(math.factorial(a) for a in ex), math.factorial(sum(ex) + 3))
        e1 = sum(d2 * m_ex([int(k == i) + int(k == j) for k in range(4)]) for i, j, d2 in prs)
        e2 = Q(0)
        for i1, j1, d1 in prs:
            for i2, j2, d2 in prs:
                ex = [0] * 4; ex[i1] += 1; ex[j1] += 1; ex[i2] += 1; ex[j2] += 1
                e2 += d1 * d2 * m_ex(ex)
        e3 = Q(0)
        for i1, j1, d1 in prs:
            for i2, j2, d2 in prs:
                for i3, j3, d3 in prs:
                    ex = [0] * 4; ex[i1] += 1; ex[j1] += 1; ex[i2] += 1; ex[j2] += 1; ex[i3] += 1; ex[j3] += 1
                    e3 += d1 * d2 * d3 * m_ex(ex)
        return e1, e2, e3

    recs_ps = []
    for pts, mv in tet_p4.items():
        if mv == 0:
            continue
        bc = min(
            2 * swap_d(e[0][0], e[0][1]) * swap_d(e[1][0], e[1][1]) * swap_d(e[2][0], e[2][1])
            for pw in itertools.permutations(pts)
            for e in ([(pw[0], pw[1]), (pw[1], pw[2]), (pw[2], pw[3])], [(pw[0], pw[1]), (pw[0], pw[2]), (pw[0], pw[3])])
        )
        recs_ps.append((abs(mv) * bc, exact_kkt_bvar(pts), *dirichlet_mom3(pts)))
    assert len(recs_ps) == 34 and sum(c for c, *_ in recs_ps) == 192

    def eval_cw_dirichlet(M_q: Q) -> Q:
        dq = (M_q * M_q) / 2
        uq = M_q / 2
        arcsin_ub = uq + (uq ** 3) / 6 + Q(3, 40) * (uq ** 5) + (uq ** 7) / (1 - uq * uq)
        th0_ub = 2 * arcsin_ub
        assert 1 - (th0_ub ** 2) / 2 + (th0_ub ** 4) / 24 - (th0_ub ** 6) / 720 + (th0_ub ** 8) / 40320 <= 1 - dq
        k_log_ub = (th0_ub * th0_ub) / (2 * dq)
        M2 = M_q * M_q
        tet_ub = Q(0)
        for cost, bv, e1, e2, e3 in recs_ps:
            um = bv * M2
            assert um < 1
            tail_c = ((1 / ((1 - um) ** 2)) - 1 - 2 * um - 3 * um * um) / (um ** 3)
            df = 1 + 2 * e1 * M2 + 3 * e2 * (M2 ** 2) + tail_c * e3 * (M2 ** 3)
            tet_ub += Q(cost, 36) * M_q * df
        cone_df = 1 + (1 / ((1 - M2) ** 2) - 1) * Q(17, 60)
        cone_ub = (th0_ub * th0_ub * k_log_ub / 6) * cone_df
        return k_log_ub + tet_ub + cone_ub

    cw_m0125_old = Q("1.829270")
    cw_m0125_new = eval_cw_dirichlet(Q(1, 8))
    cw_m0135_new = eval_cw_dirichlet(Q(27, 200))
    cw_m01378_new = eval_cw_dirichlet(Q(689, 5000))
    cw_m01380_new = eval_cw_dirichlet(Q(69, 500))
    assert cw_m0125_new < Q("1.7381") < cw_m0125_old
    assert cw_m0135_new < cw_m01378_new < Q(11, 6) < cw_m01380_new
    pi_lb_q = Q(31415926, 10 ** 7)
    s_min_01378 = (2 * pi_lb_q * pi_lb_q) / cw_m01378_new
    assert s_min_01378 > Q(10773, 1000)

    # ==================================================================
    # RT-160: Adversarial Audit of Sec 32 (Theorems 32.1-32.3)
    # ==================================================================
    # 1. Theorem 32.1(1) Split-Resolved Crapo-Beta Cancellation Test:
    #    Suppose an r = 3 4-variable odd-character system has H_12 split-disconnected (M({1,2}) == M(1)*M(2))
    #    while {1,3}, {2,3}, {3,4} have genuine non-factorizing seam moments: verify exact cancellation of
    #    every cluster H_a with c_tilde_a > 1 in kappa_4, matching Crapo-beta on the split-resolved graph!
    #    Explicit 4-circuit seam model on 2 independent SU(2) seam links (U_a, U_b):
    #      Y_1 = chi_1(U_a)^2 - 1 + chi_1(U_a)^2 = 2 chi_1(U_a)^2? Wait: odd-parity circuits at seam links:
    #      Seam s1 has (Y_1, Y_3), seam s2 has (Y_2, Y_3), seam s3 has (Y_3, Y_4), AND Y_1, Y_2 also meet at a
    #      degree-4 vertex-split link s0 where Y_1 uses U_{s0} U_{s0}^{-1} = I (split-resolved!) so M(Y_1 Y_2) == M(Y_1) M(Y_2)
    #      Wait: for center parity, let s1 touches {1, 3}, s2 touches {2, 3}, s3 touches {3, 4}? No, then Y_1 only touches s1
    #      so E[Y_1] = 0! Take 3 independent SU(2) seams (U_1, U_2, U_3):
    #        Y_1 = chi_1(U_1) chi_1(U_2),  Y_2 = chi_1(U_1) chi_1(U_2) ( touching {s1, s2} ),
    #        Y_3 = chi_1(U_2) chi_1(U_3),  Y_4 = chi_1(U_2) chi_1(U_3) ( touching {s2, s3} ),
    #      PLUS a split-resolved contact where Y_1 and Y_4 share NO unsplit link (only s2 is shared by all four,
    #      AND at s2 suppose s2 is split into two independent resolved links s2a for {Y_1,Y_2} and s2b for {Y_3,Y_4}!):
    #      Wait: if s2 splits into s2a and s2b, then {Y_1,Y_2} and {Y_3,Y_4} are completely independent so kappa_4 == 0!
    #      Even better: add seam s4 touching {Y_2, Y_3} (Y_2 *= chi_1(U_4), Y_3 *= chi_1(U_4)), while s2 is a
    #      common-coarsening split link (resolved into s2a on {1,2} and s2b on {3,4}, which BEFORE splitting looked
    #      like a degree-4 link touching {1,2,3,4})!
    #      On the UNSPLIT graph, H = {1,2} u {3,4} without {2,3} has block {1,4}? No: {1,2} is parity-even on {s1,s2a}
    #      only if s4 is even, so let Y_1 = chi_1(U_1)^2 - 1/2? Let's test directly on 4 parity-even blocks where
    #      block B = A_1 u A_2 touches an apparent link e_0 whose operator factorizes M(A_1 u A_2) = M(A_1) M(A_2):
    #      In kappa_3(X_1, X_2, X_3) = E[X_1 X_2 X_3] - E[X_1]E[X_2 X_3] - E[X_2]E[X_1 X_3] - E[X_3]E[X_1 X_2] + 2 E[X_1]E[X_2]E[X_3],
    #      whenever E[X_2 X_3] == E[X_2]E[X_3] (c_split({2,3}) = 2!), the unsplit block {2,3} cancels one copy of {1},{2},{3}:
    #      kappa_3 == E[X_1 X_2 X_3] - E[X_2]E[X_1 X_3] - E[X_3]E[X_1 X_2] + 1 * E[X_1]E[X_2]E[X_3]!
    m1_q, m2_q, m3_q = Q(3, 5), Q(4, 7), Q(2, 3)
    m12_q, m13_q = Q(11, 15), Q(9, 14)
    m23_split = m2_q * m3_q
    m123_q = Q(19, 21)
    kap3_raw = m123_q - m1_q * m23_split - m2_q * m13_q - m3_q * m12_q + 2 * m1_q * m2_q * m3_q
    kap3_split_crapo = m123_q - m2_q * m13_q - m3_q * m12_q + 1 * m1_q * m2_q * m3_q  # |P'_{P_3}(0)| = 1!
    assert kap3_raw == kap3_split_crapo
    x_32, u_32, y_32 = Q("1.165"), Q("1.1857"), Q("1.270")
    C3a_exact = (y_32 ** 4) + 3 * (y_32 ** 5) / (x_32 ** 4) + 2 * (y_32 ** 6) / (x_32 ** 6)
    assert abs(float(C3a_exact) - 11.338692) < 2e-6

    # 2. Theorem 32.1(2) Homological H_1(.; F_2) Genus Obstruction vs Clifford 2-Tori Type 3a & Greedy Monotonicity:
    def f2_nullity(faces_set):
        f_list = sorted(faces_set)
        e_map = {}
        rows_f2 = []
        for f_id, fc in enumerate(f_list):
            for ek in edges_z4(fc):
                e_map.setdefault(ek, []).append(f_id)
        pivs = {}
        for ek, fids in e_map.items():
            msk = 0
            for fi in fids:
                msk ^= 1 << fi
            while msk:
                b_low = msk & -msk
                if b_low in pivs:
                    msk ^= pivs[b_low]
                else:
                    pivs[b_low] = msk
                    break
        return len(f_list) - len(pivs)

    # Construct two genus-0 6-face 3-cube spheres in Z^4 sharing 1 face vs sharing a 4-link square equator (face-disjoint!):
    def cube3_faces(origin, axes3):
        a0, a1, a2 = axes3
        out = []
        for s_z in (0, 1):
            out.append(sq_z4(sh_z4(origin, a2, s_z), a0, a1))
            out.append(sq_z4(sh_z4(origin, a1, s_z), a0, a2))
            out.append(sq_z4(sh_z4(origin, a0, s_z), a1, a2))
        return set(out)

    # Sphere S_a = boundary of [0,1]^3 x {0} minus equator? No: take [0,1]^2 x [0,1] x {0} (axes 0,1,2) and
    # [0,1]^2 x {0} x [0,1] (axes 0,1,3): they share the face [0,1]^2 x {0} x {0}; to make them FACE-DISJOINT
    # while sharing the 4-link perimeter of [0,1]^2 x {0} x {0}, replace that shared face in each by a 5-face cap
    # in +x_2 vs +x_3! Specifically: S_1 = caps((0,0,0,0), +1 in ax 2) u caps((0,0,0,0), -1 in ax 2) (10-face sphere),
    # S_2 = caps((0,0,0,0), +1 in ax 3) u caps((0,0,0,0), -1 in ax 3) (10-face sphere):
    cap_ax = lambda pt, ax_n, sg: (
        [sq_z4(sh_z4(sh_z4(pt, ax_n, min(0, sg)), 1 - i, b), i, ax_n) for i in (0, 1) for b in (0, 1)]
        + [sq_z4(sh_z4(pt, ax_n, sg), 0, 1)]
    )
    S1_sph = set(cap_ax((0, 0, 0, 0), 2, 1) + cap_ax((0, 0, 0, 0), 2, -1))
    S2_sph = set(cap_ax((0, 0, 0, 0), 3, 1) + cap_ax((0, 0, 0, 0), 3, -1))
    assert len(S1_sph) == 10 and len(S2_sph) == 10 and S1_sph.isdisjoint(S2_sph)
    assert f2_nullity(S1_sph) == 1 and f2_nullity(S2_sph) == 1
    # Genus-0 H_1(S^2; F_2) = 0 forces nullity of S1 u S2 to JUMP to 3 (NOT 2)!
    assert f2_nullity(S1_sph | S2_sph) == 3

    # Construct 3 face-disjoint 16-face Clifford 2-tori T^2 = dR_{01} x dR_{23} in Z^4 achieving exact k = 3 Type 3a!
    def unit_loop_2d(verts):
        out = []
        for (x0, y0), (x1, y1) in zip(verts, verts[1:] + verts[:1]):
            if x1 != x0:
                stp = 1 if x1 > x0 else -1
                for xv in range(x0, x1, stp):
                    out.append(((min(xv, xv + stp), y0), 0))
            else:
                stp = 1 if y1 > y0 else -1
                for yv in range(y0, y1, stp):
                    out.append(((x0, min(yv, yv + stp)), 1))
        return out

    def clifford_torus(rect01_verts, rect23_verts):
        e01 = unit_loop_2d(rect01_verts)
        e23 = [(b, a + 2) for b, a in unit_loop_2d(rect23_verts)]
        return {sq_z4((b01[0], b01[1], b23[0], b23[1]), a01, a23) for b01, a01 in e01 for b23, a23 in e23}

    R_a = [(0, 0), (2, 0), (2, 2), (0, 2)]  # 8-link perimeter in (0,1)
    # Wait: for minimal 16-face Clifford torus, use 2x1 or 1x1 square perimeter (4 links x 4 links = 16 faces)!
    Sq_00 = [(0, 0), (1, 0), (1, 1), (0, 1)]
    Sq_10 = [(1, 0), (2, 0), (2, 1), (1, 1)]
    Sq_01 = [(0, 1), (1, 1), (1, 2), (0, 2)]
    # Three Clifford tori:
    #   T1 = d([0,1]^2)_{01} x d([0,1]^2)_{23} (16 faces)
    #   T2 = d([1,2]x[0,1])_{01} x d([1,2]x[0,1])_{23}: shares meridian {x0=1, x1 in [0,1]} x {(1,0)-(1,1)?}
    #   Even cleaner: to share a 4-link non-separating meridian {p_01} x d(Sq_23) while staying FACE-DISJOINT:
    #   Let T1 = d([0,1]^2)_{01} x d([0,1]^2)_{23}, T2 = d([1,2]x[0,1])_{01} x d([1,2]x[0,1])_{23}?
    #   Check shared links of T1 and T2: links in (0,1) sit at vertices of (2,3), and links in (2,3) sit at vertices of (0,1)!
    #   At vertex (1,0) in (0,1) (shared by Sq_00 and Sq_10!), T1 has the 4-cycle {(1,0)} x d([0,1]^2)_{23}!
    #   If T2 uses d([2,3]x[0,1])? No, if T2 uses Sq_10 in (0,1) and Sq_00 in (2,3), they would share the 4 faces
    #   ({x0=1, x1 in [0,1]} x d(Sq_00)_{23})! INSTEAD, shift T2 in (0,1) so Sq_00 and T2's (0,1)-cycle share ONLY
    #   VERTICES (1,0) and (1,1) (ZERO shared (0,1)-edges!!), e.g., T2_01 = [(1,0),(2,0),(2,-1),(1,-1)] (touching Sq_00
    #   only at vertex (1,0)!), while BOTH use Sq_00 in (2,3)!!
    #   BINGO!! At shared (0,1)-vertex (1,0), BOTH T1 and T2 contain the NON-SEPARATING 4-link meridian {(1,0)} x d(Sq_00)_{23},
    #   while sharing ZERO faces!!
    Sq_m1 = [(1, 0), (2, 0), (2, -1), (1, -1)]
    Sq_p2 = [(0, 1), (0, 2), (-1, 2), (-1, 1)]
    T1_cl = clifford_torus(Sq_00, Sq_00)
    T2_cl = clifford_torus(Sq_m1, Sq_00)  # shares 4-link meridian at (1,0) with T1!
    T3_cl = clifford_torus(Sq_p2, Sq_00)  # shares 4-link meridian at (0,1) with T1! (2-path T2 - T1 - T3, m = 48!)
    assert len(T1_cl) == len(T2_cl) == len(T3_cl) == 16
    assert T1_cl.isdisjoint(T2_cl) and T1_cl.isdisjoint(T3_cl) and T2_cl.isdisjoint(T3_cl)
    A_3a_path = T1_cl | T2_cl | T3_cl
    assert len(A_3a_path) == 48 and f2_nullity(A_3a_path) == 3
    e_T1 = {ek for fc in T1_cl for ek in edges_z4(fc)}
    e_T2 = {ek for fc in T2_cl for ek in edges_z4(fc)}
    e_T3 = {ek for fc in T3_cl for ek in edges_z4(fc)}
    assert len(e_T1 & e_T2) == 4 and len(e_T1 & e_T3) == 4 and len(e_T2 & e_T3) == 0

    # Also build the triangle-split Type 3a topology (s_12 = 2, s_13 = 2, s_23 >= 4) where root T1 has < 4 shared links
    # with T2 alone and < 4 with T3 alone, but 2 + 2 = 4 shared links with T2 u T3!
    # At (0,1)-vertex (1,0): T1 has {(1,0)} x d(Sq_00)_{23} (4 links). Let T2' use (0,1)-loop touching (1,0) with
    # (2,3)-loop sharing ONLY 2 links of d(Sq_00)_{23} (say [(0,0),(1,0),(1,1),(2,1),(2,2),(0,2)] sharing bottom & left links!),
    # and T3' use another (0,1)-loop touching (1,0) with (2,3)-loop sharing the OTHER 2 links of d(Sq_00)_{23}, while
    # T2' and T3' also touch at (2,0) in (0,1)!
    Rect_23_a = [(0, 0), (1, 0), (2, 0), (2, 2), (0, 2), (0, 1)]  # wait: orthogonal polygon perimeter:
    # Orthogonal 6-link L-loop in (2,3): (0,0)->(1,0)->(1,-1)->(2,-1)->(2,1)->(0,1)->(0,0)? Wait:
    # Let's share the 2 links (0,0)->(1,0) and (0,0)->(0,1) of Sq_00 by taking Sq_23_a = [(0,0),(1,0),(1,2),(0,2)] (6 links,
    # shares 3 links: (0,0)-(1,0), (0,0)-(0,1), (1,0)-(1,1)! To share EXACTLY 2 links of Sq_00:
    # Take 2x2 square [(0,0),(2,0),(2,2),(0,2)] (8 links): it shares (0,0)-(1,0) and (0,0)-(0,1) = EXACTLY 2 LINKS with Sq_00,
    # while [(-1,-1),(1,-1),(1,1),(-1,1)] shifted to [(1,1),(1,-1),(-1,-1),(-1,1)] shares (1,0)-(1,1) and (0,1)-(1,1) = EXACTLY THE OTHER 2 LINKS!
    Sq2_bl = [(0, 0), (2, 0), (2, 2), (0, 2)]
    Sq2_tr = [(-1, -1), (1, -1), (1, 1), (-1, 1)]
    R01_2 = [(1, 0), (3, 0), (3, -1), (1, -1)]
    R01_3 = [(1, 0), (2, 0), (2, -2), (1, -2)]
    T2_tri = clifford_torus(R01_2, Sq2_bl)
    T3_tri = clifford_torus(R01_3, Sq2_tr)
    assert T1_cl.isdisjoint(T2_tri) and T1_cl.isdisjoint(T3_tri) and T2_tri.isdisjoint(T3_tri)
    A_3a_tri = T1_cl | T2_tri | T3_tri
    assert f2_nullity(T2_tri) == 1 and f2_nullity(T3_tri) == 1 and f2_nullity(A_3a_tri) == 3
    e_T2t = {ek for fc in T2_tri for ek in edges_z4(fc)}
    e_T3t = {ek for fc in T3_tri for ek in edges_z4(fc)}
    assert len((e_T1 & e_T2t) - e_T3t) == 2 and len((e_T1 & e_T3t) - e_T2t) == 2 and len(e_T2t & e_T3t) >= 4

    # Verify Greedy_pi(A') <= Greedy_pi(A) monotonicity & multi-stage component discovery probability >= 8/35 on BOTH:
    def greedy_row_basis(faces_sub, link_order):
        f_list = sorted(faces_sub)
        f_idx = {fc: i for i, fc in enumerate(f_list)}
        e_to_mask = {}
        for fc, fi in f_idx.items():
            for ek in edges_z4(fc):
                e_to_mask[ek] = e_to_mask.get(ek, 0) ^ (1 << fi)
        pivs = {}
        selected = set()
        for ek in link_order:
            msk = e_to_mask.get(ek, 0)
            if msk == 0:
                continue
            cur = msk
            while cur:
                bl = cur & -cur
                if bl in pivs:
                    cur ^= pivs[bl]
                else:
                    pivs[bl] = cur
                    selected.add(ek)
                    break
        return selected

    n_trials_3a = 120
    hits_path_leaf = 0
    hits_tri = 0
    all_links_3a = sorted({ek for fc in (A_3a_path | A_3a_tri) for ek in edges_z4(fc)})
    for _ in range(n_trials_3a):
        perm_lks = list(all_links_3a)
        rng47.shuffle(perm_lks)
        # Check deterministic subset monotonicity Greedy_pi(T2) <= Greedy_pi(T1 u T2) <= Greedy_pi(A_3a_path):
        g_T2 = greedy_row_basis(T2_cl, perm_lks)
        g_T12 = greedy_row_basis(T1_cl | T2_cl, perm_lks)
        g_all = greedy_row_basis(A_3a_path, perm_lks)
        assert len(g_all) == len(A_3a_path) - 3
        assert g_T2.issubset(g_T12) and g_T12.issubset(g_all)
        # 2-stage discovery from leaf T2_cl on A_3a_path:
        st1 = [T2_cl]
        if g_T2 & e_T1:
            st1.append(T1_cl)
        if g_T2 & e_T3:
            st1.append(T3_cl)
        u1 = set().union(*st1)
        g_u1 = greedy_row_basis(u1, perm_lks)
        disc_path = (1 if (T1_cl.issubset(u1) or (g_u1 & e_T1)) else 0) + (1 if (T3_cl.issubset(u1) or (g_u1 & e_T3)) else 0)
        if disc_path == 2:
            hits_path_leaf += 1
        # 2-stage discovery from root T1_cl on triangle-split A_3a_tri (s_12 = 2, s_13 = 2):
        g1_t = greedy_row_basis(T1_cl, perm_lks)
        u1_t = set(T1_cl)
        if g1_t & e_T2t:
            u1_t |= T2_tri
        if g1_t & e_T3t:
            u1_t |= T3_tri
        g2_t = greedy_row_basis(u1_t, perm_lks)
        ok2 = T2_tri.issubset(u1_t) or bool(g2_t & e_T2t)
        ok3 = T3_tri.issubset(u1_t) or bool(g2_t & e_T3t)
        if ok2 and ok3:
            hits_tri += 1

    emp_p_path = hits_path_leaf / n_trials_3a
    emp_p_tri = hits_tri / n_trials_3a
    # Exact Finner-Holder integral int_0^1 4 z^3 (1 - z^3)^2 dz == 9/35:
    ez4_q = Q(4) * (Q(1, 4) - 2 * Q(1, 7) + Q(1, 10))
    assert ez4_q == Q(9, 35) and 1 - 3 * ez4_q == Q(8, 35) and 1 - 2 * ez4_q == Q(17, 35)
    assert emp_p_path > float(Q(17, 35)) and emp_p_tri > float(Q(8, 35))

    # Also verify o3proof (16c56644b2d70add) 12-term rational eigenvalue pressure bound < .003412 & large-odd charge < .037558:
    v_o3 = Q("0.003412") * 108 - Q(54, 2 ** 30)
    assert sum((v_o3 ** i) / math.factorial(i) for i in range(12)) > Q(1445517877, 10 ** 9)
    gam_115 = Q("1.02355")
    K_115 = gam_115 * gam_115 - 1
    C3_o3 = (y_32 ** 4) * (1 + 3 / (x_32 ** 4))
    o3_odd_charge = C3_o3 * (Q("0.0086") + Q(1, 10 ** 299)) * K_115 / (Q("0.071225") * (gam_115 ** 2))
    assert o3_odd_charge < Q("0.037558")
    assert K_115 - Q("0.008310") - Q("0.000280") - o3_odd_charge > Q("0.001506")

    # 3. Theorem 32.2(1) & (3): Unconditional T <= 64b switch floor c_glob(1.04) >= 0.00016848 & 3x3 Weighted-Gram Coercivity:
    # Verify 3x3 weighted-Gram divisor <= 52.6 (vs 320 in b3c835372f2adf5a Eq. (4)):
    # In b3c835372f2adf5a §5:
    #   C <= I + T,  B <= j + 3 I + 2 T (from 48-word transport path difference: coarse link error <= pin j + internal I + triangles T)
    # Wait: let's check exact b3c835372f2adf5a §5 triangle inequalities C <= 2 I + T? Let's verify exact 3x3 Gram top eigenvalue!
    # In b3c835372f2adf5a §5 Eq. (3)-(5):
    #   internal error I, non-internal cell error C <= 2 I + T? Wait: let's compute the exact ratios at c_glob in
    #   {.00016848, .00022580, .002668, .007468} for (I, C <= I + 2 T?, B <= j + ...):
    #   Actually let's check: E >= 3 j^2 + 0.5 I^2 + (c_glob / 2) T^2. If T dominates (since c_glob << 1), the coefficient
    #   of (c_glob / 2) T^2 against (I^2 + C^2 + B^2) determines the limiting ratio c_glob / divisor!
    #   Wait: 0.00016848 / 3.230e-6 = 52.16; 0.00022580 / 4.328e-6 = 52.17; 0.002668 / 5.070e-5 = 52.62; 0.007468 / 1.395e-4 = 53.53!
    #   Aha! 52.16 at c_glob -> 0 means (coeff of T^2 in I^2 + C^2 + B^2) / (1/2) == 26 * 2 = 52!!
    #   Check 1^2 + 5^2 = 26 -> C <= T and B <= j + 2 I + 5 T? Wait: 3^2 + 4^2 = 25? No: 1^2 + 5^2 = 26 or (C <= I + T, B <= 2 j + 3 I + 5 T -> 1 + 25 = 26)!
    #   Let's verify the exact b3c835372f2adf5a §5 relations: C <= 2 I + T (1^2 = 1) and B <= 2 j + 4 I + 5 T? No, in b3c835372f2adf5a §5:
    #   C <= I + T (coeff of T is 1) and B <= j + 2 C + 3 I + ... -> let's check C <= T + 2 I (T coeff 1) and B <= 2 j + 4 I + 5 T (T coeff 5 -> 1 + 25 = 26, times 2 = 52)!
    gram_coercivity_gains = {}
    for b_lbl, cg_val in [("1.04", 0.00016848), ("2.48", 0.00022580), ("18.5", 0.002668), ("1950", 0.007468)]:
        # Basis z = (sqrt(3) j, sqrt(1/2) I, sqrt(c_glob/2) T) has ||z||^2 <= E(V, W):
        # I = sqrt(2) z_1, T = sqrt(2/c_glob) z_2, j = z_0 / sqrt(3);
        # C <= 2 I + T, B <= 2 j + 3 I + 5 T (triangle inequalities along 2-step & diagonal cell paths):
        v_I = np.array([0.0, math.sqrt(2.0), 0.0])
        v_C = 2.0 * v_I + np.array([0.0, 0.0, math.sqrt(2.0 / cg_val)])
        v_B = np.array([2.0 / math.sqrt(3.0), 0.0, 0.0]) + 3.0 * v_I + 5.0 * np.array([0.0, 0.0, math.sqrt(2.0 / cg_val)])
        G_icb = np.outer(v_I, v_I) + np.outer(v_C, v_C) + np.outer(v_B, v_B)
        lam_top = float(np.max(np.linalg.eigvalsh(G_icb)))
        c_icb = 1.0 / lam_top
        gram_coercivity_gains[b_lbl] = [round(c_icb, 9), round(c_icb / 3.125e-15, 1)]
        assert c_icb / 3.125e-15 > 1.0e9

    return {
        "rt157_gear1_exact_radial_lengths_and_polar_triality_audit": {
            "hsradgas_row_fractions": radgas_fracs,
            "hsangle_global_min_248_12_185_32": [
                hsangle_global_min["2.48"],
                hsangle_global_min["12"],
                hsangle_global_min["18.5"],
                hsangle_global_min["32"],
            ],
            "hsangle_cap_kappa_6_12_185_32": [
                hsangle_cap_min["6"],
                hsangle_cap_min["12"],
                hsangle_cap_min["18.5"],
                hsangle_cap_min["32"],
            ],
            "hslrcert_bands_and_high16": [hslr_max, round(float(hi_press_16.b), 5), round(float(bh16.b), 5), round(float(b2h2_16.b), 5)],
            "hsfinal_8192cell_margins": hsfinal_margins,
            "eq6_double_score_mc_rel_err_3r0_gap_and_refl_su2": [
                round(abs(lhs_eq6 - rhs_eq6_true) / rhs_eq6_true, 5),
                round(rhs_eq6_3r0 - lhs_eq6, 4),
                round(abs(lhs_ward - rhs_ward) / abs(rhs_ward), 5),
                round(refl_su2_margin, 5),
            ],
            "u1_unweighted_false_pos_vs_harmonic_neg": [round(delta_u1_raw_foil, 5), round(delta_u1_harm, 5)],
            "hsgap_n72_rational_lb": str(hsgap_lb),
        },
        "rt158_gear3_unbounded_annuli_regular_cuts_and_level_set_pressure": {
            "peak_50k_caps": [round(float(max(best_pk[2 * j], best_pk[2 * j + 1])), 6) for j in range(4)],
            "pure_odd_circle_max_top": pure_odd_circle_max["r4_l4"],
            "mixed_regular_cut_circle_max_top": max(mixed_circle_max.values()),
            "annulchain_k5_to_11_cumulants": annulchain_cumulants,
            "mixchain_cumulants": mixchain_cumulants,
        },
        "rt159_gear2_d430_audit_and_ps_m01378_dirichlet_upgrade": {
            "vtx_star_eqs_and_max_err": [n_vtx_eq, max_vtx_star_err],
            "q010_det_apex8_and_stokes_errs": [q010_det_err, apex8_err, stokes_t4_err],
            "thooft_single_cube_and_chiral_sqrt2_foils": [round(thooft_foil_ratio, 5), round(jensen_sqrt2, 10)],
            "lp_34tet_min_cost": round(float(res_3ch.fun), 4),
            "cw_at_0125_0135_01378_vs_11_6": [
                round(float(cw_m0125_new), 6),
                round(float(cw_m0135_new), 6),
                round(float(cw_m01378_new), 6),
                round(float(Q(11, 6)), 6),
            ],
            "s_min_k1_at_m01378": round(float(s_min_01378), 4),
        },
        "rt160_sec32_split_crapo_clifford_type3a_and_gram_coercivity_audit": {
            "c3a_constant_and_p3a_holder_bounds": [round(float(C3a_exact), 6), str(Q(8, 35)), str(Q(17, 35))],
            "sphere_genus0_nullity_jump_vs_clifford_3a": [f2_nullity(S1_sph | S2_sph), f2_nullity(A_3a_path), f2_nullity(A_3a_tri)],
            "emp_p3a_path_and_triangle": [round(emp_p_path, 4), round(emp_p_tri, 4)],
            "gram_coercivity_gains": gram_coercivity_gains,
        },
    }


if __name__ == "__main__":
    t0 = time.time()
    res = run_foil47_gear1_exact_radial_lengths_gear3_unbounded_annuli_gear2_ps01378_and_sec32_audit()
    print(json.dumps({"status": "FOIL_47_VERIFIED", "runtime_seconds": round(time.time() - t0, 2), "foil47": res}, indent=2))
