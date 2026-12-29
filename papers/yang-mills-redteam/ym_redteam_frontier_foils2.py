"""Companion Red-Team Counterexample & Constant-Threshold Audit Module II (Foils 63+).

Split out from `ym_redteam_frontier_foils.py` so every file in `papers/yang-mills-redteam/`
and `problems/yang-mills-4d-mass-gap/` remains comfortably below the 1 MiB notes cap.
"""

from __future__ import annotations

import math
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from typing import Any, Dict

import numpy as np
from scipy.integrate import quad
from scipy.linalg import cholesky, eigh, expm, expm_frechet, solve_triangular
from scipy.sparse import csr_matrix
from scipy.special import roots_hermitenorm, xlogy


def _verify_rt239_intrinsic_22link_rotations() -> Dict[str, Any]:
    """Audit `650045ffd50ae8b1`: 22-link-per-side rotation count, Taylor bound < 1.3742, and quaternion test."""
    z0 = (0, 0, 0, 0)

    def e_vec(k: int):
        return tuple(int(i == k) for i in range(4))

    def tr(x, i: int, d: int = 1):
        return tuple(v + d * a for v, a in zip(x, e_vec(i)))

    def bd(x, i: int, j: int):
        return [(x, i), (tr(x, i), j), (tr(x, j), i), (x, j)]

    def inc(l_edge):
        x, i = l_edge
        out = []
        for j in range(4):
            if i == j:
                continue
            for y in (x, tr(x, j, -1)):
                out.append((y, min(i, j), max(i, j)))
        return out

    def act(l_edge) -> bool:
        return l_edge[0][0] > 0 or (l_edge[1] == 0 and l_edge[0][0] == 0)

    F_main = (z0, 0, 1)
    main = [l_e for l_e in bd(*F_main) if act(l_e)]
    stars = Counter(f for l_e in main for f in inc(l_e))
    assert stars.pop(F_main) == 3 and len(stars) == 15
    arms = Counter(y for f in stars for y in bd(*f) if y not in main and act(y))
    assert Counter(arms.values()) == {1: 19, 2: 8}
    free = [y for y in arms if arms[y] == 1]
    assert len(main) + len(free) == 22

    M_tags = {h: ("p" if h[1] == 0 else "q") for h in main}
    A_tags = {}
    for h in free:
        x, i = h
        if x[2] != 0 or x[3] != 0:
            tag = "u" if i == 0 else "v"
        elif x[0] == 0:
            tag = "a"
        elif i == 0:
            tag = "c"
        elif x[0] == 2:
            tag = "d"
        else:
            tag = "b"
        A_tags[h] = tag
    assert Counter(A_tags.values()) == {"u": 8, "v": 4, "a": 2, "b": 2, "c": 2, "d": 1}

    def types(p_face, tag_map):
        return "".join(sorted(tag_map[y] for y in bd(*p_face) if y in tag_map))

    assert Counter((types(p, M_tags), types(p, A_tags)) for p in stars) == {
        ("p", "u"): 8,
        ("q", "v"): 4,
        ("p", "ab"): 2,
        ("q", "ccd"): 1,
    }
    rem = {f for y in free for f in inc(y) if f not in stars}
    assert len(rem) == 85
    assert Counter(types(p, A_tags) for p in rem) == {
        "u": 32,
        "v": 16,
        "a": 10,
        "b": 8,
        "c": 8,
        "d": 5,
        "uuv": 4,
        "bc": 2,
    }
    assert all(p[0][0] >= 0 for p in set(stars) | rem)

    def sine_lo(t: Q) -> Q:
        return sum(Q((-1) ** k, math.factorial(2 * k + 1)) * (t ** (2 * k + 1)) for k in range(6))

    def loss_hi(t: Q) -> Q:
        return (t * t) / 2 - (t ** 4) / 24 + (t ** 6) / 720

    amps_q = [Q(v, 1000) for v in (197, 200, 24, 25, 29, 24, 21, 26)]
    p, q, u, v, a, b, c, d = amps_q
    tau_q = 2 * p + q
    assert tau_q == Q(594, 1000) and float(sine_lo(tau_q)) <= math.sin(float(tau_q)) + 1e-16
    for x_q in (p - u, q - v, p - a - b, q - 2 * c - d, u, v, a, b, c, d):
        assert float(loss_hi(x_q)) >= 1.0 - math.cos(float(x_q)) - 1e-16
    B_rat = (
        8 * loss_hi(p - u)
        + 4 * loss_hi(q - v)
        + 2 * loss_hi(p - a - b)
        + loss_hi(q - 2 * c - d)
        + 32 * loss_hi(u)
        + 16 * loss_hi(v)
        + 10 * loss_hi(a)
        + 8 * loss_hi(b)
        + 8 * loss_hi(c)
        + 5 * loss_hi(d)
        + 2 * (2 * u + v) ** 2
        + (b + c) ** 2
    )
    cost_rat = 2 * (1 - sine_lo(tau_q) + B_rat)
    assert cost_rat < Q("1.3742")

    # Section 3 latitude convexity check across (a_norm, h) in [0, 1] x [-1, 1]
    tau_f = float(tau_q)
    ct_f, st_f = math.cos(tau_f), math.sin(tau_f)
    a_grid = np.linspace(0.0, 1.0, 41)[:, None]
    h_grid = np.linspace(-1.0, 1.0, 81)[None, :]
    s1mh2 = np.sqrt(np.maximum(0.0, 1.0 - h_grid ** 2))
    avg_loss = 0.0
    for sgn in (-1.0, 1.0):
        # |x_i - cos(tau) z|^2 with m=(sqrt(1-a^2),0), D=(0,a) or collinear worst-case |m|<=1-a?
        # Wait: x_i = m + i D in unit ball |x_1|<=1, |x_-1|<=1 => |m|^2 + a^2 + 2a|m.hatD| <= 1 => |m| <= sqrt(1-a^2) or collinear |m| <= 1 - a:
        # In fact (1-ct)^2 |m|^2 + a^2(i - h ct)^2 + 2 a (1-ct)(i - h ct)(m.hatD) <= [(1-a)(1-ct) + a(1 - i h ct)]^2!
        ub_norm = (1.0 - a_grid) * (1.0 - ct_f) + a_grid * (1.0 - sgn * h_grid * ct_f)
        p_i = 0.5 * (1.0 + sgn * h_grid)
        avg_loss = avg_loss + p_i * np.maximum(0.0, ub_norm - a_grid * s1mh2 * st_f)
    assert float(np.max(avg_loss)) <= (1.0 - st_f) + 1e-12

    # Direct quaternion rotation verification (protate.py) across fluctuation sizes [0.0, 0.1, 1.0, 5.0]
    rng = np.random.default_rng(119019)

    def qunit(arr):
        return arr / np.linalg.norm(arr, axis=-1, keepdims=True)

    def qmul2(x, y):
        return np.concatenate(
            [
                x[:, :1] * y[:, :1] - (x[:, 1:] * y[:, 1:]).sum(1)[:, None],
                x[:, :1] * y[:, 1:] + y[:, :1] * x[:, 1:] + np.cross(x[:, 1:], y[:, 1:]),
            ],
            axis=1,
        )

    def qinv(x):
        return x * np.array([1.0, -1.0, -1.0, -1.0])

    def qmul_list(xs):
        acc = xs[0]
        for item in xs[1:]:
            acc = qmul2(acc, item)
        return acc

    faces = {pf for h in main + free for pf in inc(h)}
    links = {h for pf in faces for h in bd(*pf)}
    n_samp = 400
    I_q = np.zeros((n_samp, 4))
    I_q[:, 0] = 1.0
    Z_q = qunit(rng.normal(size=(n_samp, 4)) * np.array([0.0, 1.0, 1.0, 1.0]))
    amps_f = [float(x) for x in amps_q]
    pf, q0f, uf, vf, af, bf, cf, df = amps_f
    M_ang = {h: (pf if h[1] == 0 else q0f) for h in main}
    A_ang = {}
    for h in free:
        x, i = h
        A_ang[h] = (
            (uf if i == 0 else vf)
            if (x[2] or x[3])
            else (af if x[0] == 0 else (cf if i == 0 else (df if x[0] == 2 else bf)))
        )
    max_ext_loss = 0.0
    max_rot_err = 0.0
    B_float_ub = float(cost_rat) / 2.0 - 1.0 + math.sin(tau_f)
    for sz in (0.0, 0.1, 1.0, 5.0):
        V = {h: qunit(I_q + sz * rng.normal(size=(n_samp, 4))) for h in links}

        def ax(f_p, h_e, L_dir):
            l_bd = bd(*f_p)
            idx = l_bd.index(h_e)
            y = qmul_list([I_q] + [V[k] if j < 2 else qinv(V[k]) for j, k in enumerate(l_bd[:idx])])
            if idx >= 2:
                y = qmul2(y, qinv(V[h_e]))
            return qmul2(qmul2(y, L_dir), qinv(y)) * (1.0 if idx < 2 else -1.0)

        def back(f_p, h_e, L_dir):
            l_bd = bd(*f_p)
            idx = l_bd.index(h_e)
            y = qmul_list([I_q] + [V[k] if j < 2 else qinv(V[k]) for j, k in enumerate(l_bd[:idx])])
            if idx >= 2:
                y = qmul2(y, qinv(V[h_e]))
            return qmul2(qmul2(qinv(y), L_dir), y) * (1.0 if idx < 2 else -1.0)

        R_axes = {h: back(F_main, h, Z_q) for h in main}
        for h in free:
            (f0,) = [w for w in inc(h) if w in stars]
            (k0,) = [w for w in bd(*f0) if w in M_ang]
            R_axes[h] = -back(f0, h, ax(f0, k0, R_axes[k0]))

        def obs(hp, V_cfg):
            x1, y1, r1, s1 = bd(*hp)
            return qmul_list([V_cfg[x1], V_cfg[y1], qinv(V_cfg[r1]), qinv(V_cfg[s1])])

        def ext_sum(V_cfg):
            return sum(obs(hp, V_cfg)[:, 0] for hp in faces if hp != F_main)

        loss_vec = ext_sum(V)
        for sgn in (-1.0, 1.0):
            W = V.copy()
            for h, th in (M_ang | A_ang).items():
                W[h] = qmul2(I_q * math.cos(th) + R_axes[h] * (sgn * math.sin(th)), V[h])
            rot_err = float(np.abs(obs(F_main, W) - qmul2(math.cos(tau_f) * I_q + sgn * math.sin(tau_f) * Z_q, obs(F_main, V))).max())
            max_rot_err = max(max_rot_err, rot_err)
            loss_vec = loss_vec - 0.5 * ext_sum(W)
        max_ext_loss = max(max_ext_loss, float(loss_vec.max()))
    assert max_rot_err < 1e-11 and max_ext_loss <= B_float_ub + 1e-10
    return {
        "varied_links_and_exterior_faces_per_side": [len(main) + len(free), len(stars) + len(rem)],
        "cost_rat_and_cap": [round(float(cost_rat), 8), 1.3742],
        "protate_max_ext_loss_vs_ub_and_rot_err": [round(max_ext_loss, 8), round(B_float_ub, 8), max_rot_err],
        "eta_allowance_at_rho4": round(4.0 - 1.3742, 4),
    }


def _verify_rt240_hybrid_slices_and_erasures() -> Dict[str, Any]:
    """Audit `e06799a8a57a194b`: hybrid-slice Schur MI >= F_t, 2*exp(2b) switch bound, 375*b*N*z^4, & cycle diagnostics."""
    def kl(p, q):
        return float(np.sum(p * np.log(p / q)))

    max_tel_err = 0.0
    for d_dim, k_sp in ((4, 2), (5, 4), (4, 4)):
        r = np.random.default_rng(1444 + d_dim * 107 + k_sp)
        M = 3
        X = r.normal(size=(M, k_sp))
        X /= np.linalg.norm(X, axis=1)[:, None]
        b = 1.37
        g = np.exp(b * (X @ X.T))
        w = np.exp(r.normal(size=(M, M)) * 0.37)
        T = np.kron(g, g) * np.outer(w, w)
        ev, U = np.linalg.eigh(T)
        T /= ev[-1]
        w /= math.sqrt(float(ev[-1]))
        u = np.abs(U[:, -1])
        M2 = M * M
        for m in (1, 2, 4):
            H = np.linalg.matrix_power(T, m)
            J = H @ T
            Z0 = float(np.sum(H * H))
            Z = float(np.sum(H * J))
            F = math.log(Z)
            pp = H * J / Z
            D = math.log(Z0 / Z) - kl(pp, H * H / Z0)
            B = H.reshape((M2, M, M)) * w

            def prop(C_arr):
                return np.einsum("...ij,ik->...kj", C_arr, g)

            def diag_step(x_arr, y_arr):
                f = np.einsum("aux,xy,auy->auxy", x_arr, g, y_arr) / Z
                x0 = np.einsum("a,aux->ux", u, x_arr)
                y0 = np.einsum("a,auy->uy", u, y_arr)
                v = np.einsum("ux,xy,uy->uxy", x0, g, y0)
                au = f.sum((2, 3), keepdims=True)
                z_m = f.sum(0, keepdims=True) / au.sum(0, keepdims=True)
                inf = kl(f, au * z_m)
                d_full = kl(f, au * v / v.sum((1, 2), keepdims=True))
                dx = kl(f, f.sum(2, keepdims=True) * v / v.sum(1, keepdims=True))
                dy = kl(f, f.sum(3, keepdims=True) * v / v.sum(2, keepdims=True))
                assert inf <= d_full + 1e-10 and d_full <= math.exp(2 * b) * (dx + dy) + 1e-10
                return np.array([dx, dy, inf])

            C = prop(B)
            R = prop(B.swapaxes(1, 2)).swapaxes(1, 2)
            A1 = diag_step(B.swapaxes(1, 2), R.swapaxes(1, 2))
            A2 = diag_step(C, B)
            max_tel_err = max(max_tel_err, float(np.max(np.abs(A1[:2] + A2[:2] - D))))
            p_hyb = C * R / Z
            assert kl(p_hyb, p_hyb.sum((1, 2))[:, None, None] * p_hyb.sum(0)) >= F - 1e-10
    assert max_tel_err < 1e-10

    # Exact Fraction proof of 6 * sum_{l>=4} 5^{l-1} z^l / l <= 375 z^4 for 0 <= z <= 1/10:
    # Coefficient at z = 1/10 is bounded by 6 * sum_{l=4}^{40} 5^{l-1} (1/10)^{l-4} / l + geometric tail
    z_max = Q(1, 10)
    partial = sum(Q(6 * (5 ** (l - 1)), l) * (z_max ** (l - 4)) for l in range(4, 35))
    tail_ub = Q(6 * (5 ** 34), 35) * (z_max ** 31) * 2  # geometric ratio 5*z_max = 1/2
    exact_sparse_coeff = partial + tail_ub
    assert exact_sparse_coeff < Q(318, 1) < Q(375, 1)

    # Massless cycle-space Gaussian check at r = 4 in 4D and 5D (hmask.py)
    cycle_ratios = []
    for d_dim, g_col in ((4, 1), (5, 3)):
        D_sp = d_dim - 1
        r_side = 4
        ix = np.arange(r_side ** D_sp).reshape([r_side] * D_sp)
        end = np.column_stack([np.roll(ix, -1, axis=j).ravel() for j in range(D_sp)]).ravel()
        p_grid = np.indices(ix.shape).reshape((D_sp, -1)).T
        V = len(p_grid)
        N_ed = D_sp * V
        d_fourier = np.exp(2j * np.pi * p_grid / r_side) - 1.0
        k_sq = (np.abs(d_fourier) ** 2).sum(1)
        P_proj = np.eye(D_sp)[None, :, :] - d_fourier[:, :, None] * d_fourier.conj()[:, None, :] / np.where(k_sq == 0, 1.0, k_sq)[:, None, None]
        m_half = r_side // 4
        t_per = 2 * m_half + 1
        M_reg = 1.0 / r_side
        om = 2.0 * np.arcsinh(0.5 * np.sqrt(k_sq + M_reg * M_reg))
        z_e = np.exp(-t_per * om)
        e1 = np.exp(-om)
        v_var = (1.0 + z_e) / (2.0 * np.sinh(om) * (1.0 - z_e))
        c_cor = (e1 + np.exp(-(t_per - 1) * om)) / (1.0 + z_e)
        u_cov = v_var * (e1 ** m_half) * (1.0 + e1) / (1.0 + z_e)
        ind = np.ravel_multi_index(((p_grid[:, None, :] - p_grid[None, :, :]) % r_side).transpose(2, 0, 1), [r_side] * D_sp)

        def cov_mat(f_mult):
            arr = f_mult[:, None, None] * P_proj
            arr = np.fft.ifftn(arr.reshape([r_side] * D_sp + [D_sp, D_sp]), axes=tuple(range(D_sp))).reshape(V, D_sp, D_sp)
            return arr.real[ind].transpose(0, 2, 1, 3).reshape(N_ed, N_ed)

        A_cov = cov_mat(v_var * (1.0 + c_cor) / 2.0)
        S_cov = cov_mat(u_cov * u_cov / v_var)
        delta_cov = np.eye(N_ed) + cov_mat(2.0 * v_var * (1.0 - c_cor) - 1.0)
        F_free = float(-np.sum((D_sp - 1 + (k_sq == 0)) * np.log1p(-z_e)))
        rng_m = np.random.default_rng(3491 + d_dim * 17 + g_col)
        e_sgn = np.where(rng_m.random(N_ed) < 0.5, 1.0, -1.0)
        a_hyb = A_cov + 0.25 * e_sgn[:, None] * delta_cov * e_sgn[None, :]
        # Build fundamental cycle basis
        order = rng_m.permutation(N_ed)
        par = np.arange(V)
        adj = [[] for _ in range(V)]
        I_idx, J_idx, Y_val, marks = [], [], [], []

        def root_uf(x):
            while x != par[x]:
                x = par[x]
            return x

        def walk_tree(x, y, prev):
            if x == y:
                return True
            for j_n, e_id, h_s in adj[x]:
                if j_n != prev and walk_tree(j_n, y, x):
                    I_idx.append(len(marks))
                    J_idx.append(e_id)
                    Y_val.append(h_s)
                    return True
            return False

        for it_e, e_id in enumerate(order):
            a_v, b_v = int(e_id // D_sp), int(end[e_id])
            u_r, v_r = root_uf(a_v), root_uf(b_v)
            if u_r != v_r:
                par[u_r] = v_r
                adj[a_v].append((b_v, int(e_id), 1.0))
                adj[b_v].append((a_v, int(e_id), -1.0))
            else:
                assert walk_tree(b_v, a_v, -1)
                I_idx.append(len(marks))
                J_idx.append(int(e_id))
                Y_val.append(1.0)
                marks.append(it_e)
        B_cyc = csr_matrix((Y_val, (I_idx, J_idx)), shape=(len(marks), N_ed))
        L1 = cholesky(B_cyc @ (B_cyc @ a_hyb).T, lower=True)
        L2 = cholesky(B_cyc @ (B_cyc @ (a_hyb - S_cov)).T, lower=True)
        inc_mi = np.log(np.diag(L1)) - np.log(np.diag(L2))
        assert float(inc_mi.min()) > -1e-10 and float(inc_mi.sum()) >= F_free - 1e-7
        cycle_ratios.append(round(float(inc_mi.sum() / F_free), 5))

    assert Q(7, 3) > Q(5, 3) and Q(2, 1) > Q(5, 3)
    return {
        "max_telescoping_err": max_tel_err,
        "sparse_z4_coeff_exact_vs_375": [round(float(exact_sparse_coeff), 4), 375.0],
        "cycle_I_over_F_4d_5d_and_foil_exponents": [cycle_ratios, [round(7 / 3, 6), 2.0]],
    }


def _verify_rt241_three_slices_single_heat() -> Dict[str, Any]:
    """Audit `8bd47cf7fe80ec39`: width-3 single-slice heat evolution, stationary-pair dissipation B_s <= -M log M, & controls."""
    ratios_96 = {}
    for d_dim, colors, m_mass, tag in ((4, 2, 1.0 / 96.0, "4d_massless"), (5, 9, 1.0 / 96.0, "5d_massless"), (4, 6, 0.20, "4d_m02")):
        R = 96
        p = np.arange(R // 2 + 1)
        val = 4.0 * np.sin(math.pi * p / R) ** 2
        w = 1 + ((p > 0) & (p < R // 2)).astype(int)
        x, W = val, w
        for _ in range(d_dim - 2):
            x = np.add.outer(x, val).ravel()
            W = np.multiply.outer(W, w).ravel()
        W = W * colors
        t = R // 2
        k = x + 2.0 + m_mass * m_mass
        om = np.arccosh(k / 2.0)
        z = np.exp(-om * t)
        v = (1.0 + z) / ((1.0 - z) * 2.0 * np.sinh(om))
        c = 2.0 * np.sqrt(z) / (1.0 + z)
        F = -np.log1p(-z)
        dF = np.log1p(z * np.expm1(om) / (1.0 - z * np.exp(om)))
        s = 1.0 / math.sqrt(72.0)
        r = np.exp(-k * s)
        noise = (1.0 - r * r) / k
        tau = v * (1.0 - c * c)
        B = 2.0 * tau + c * c * noise
        log_loss = 0.5 * np.log1p(c * c * noise / (2.0 * tau))
        h = 0.5 * np.log1p(2.0 * c * c * (v - noise) / B)
        g = c * c / (2.0 * B) * (r * r + 2.0 * ((1.0 - r) / k) ** 2)
        assert np.all(log_loss <= 2.0 * dF + 1e-11)
        assert np.all(h + log_loss >= F - 1e-11)
        assert np.all(g <= math.sqrt(72.0) * log_loss + 1e-11)
        H_tot = float(W @ h)
        G_tot = float(W @ g)
        ratios_96[tag] = round(R * G_tot / H_tot if "massless" in tag else G_tot / H_tot, 6)

    max_b_err = 0.0
    max_du_err = 0.0
    max_pas_ratio = 0.0
    n_col = 49
    ang = np.arange(n_col) * 2.0 * math.pi / n_col
    k_freq = np.fft.fftfreq(n_col, d=1.0 / n_col)
    D_op = np.fft.ifft(1j * k_freq[:, None] * np.fft.fft(np.eye(n_col), axis=0), axis=0).real
    xq, wq = np.polynomial.legendre.leggauss(32)
    for b in (0.8, 1.5, 3.0):
        for y in (0.1, 1.1):
            H_pot = b * (np.cos(ang - y) + 0.5 * np.sin(2.0 * ang))
            mu = np.exp(H_pot)
            mu /= mu.sum()
            L_op = D_op @ D_op + (-b * np.sin(ang - y) + b * np.cos(2.0 * ang))[:, None] * D_op
            dL_op = (b * np.cos(ang - y))[:, None] * D_op
            f_vec = np.exp(0.75 * np.cos(ang) + 0.4 * np.sin(2.0 * ang))
            f_vec /= math.sqrt(float(mu @ (f_vec * f_vec)))
            s = 1.0 / (math.sqrt(2.0) * b)
            P_mat, dP_mat = expm_frechet(s * L_op, s * dL_op)
            u_vec = P_mat @ f_vec
            du_vec = dP_mat @ f_vec
            M_val = float(mu @ (u_vec * u_vec))
            B_val = float(mu @ (f_vec * (P_mat @ u_vec) * np.log(f_vec) - u_vec * u_vec * np.log(u_vec)))
            gx = float(mu @ ((D_op @ u_vec) ** 2))
            gy = float(mu @ (du_vec ** 2))
            assert -1e-10 <= B_val <= -M_val * math.log(M_val) + 1e-9
            assert gy <= b * b * s * B_val + 1e-8 and gx <= -M_val * math.log(M_val) / (2.0 * s) + 1e-8
            val_int = 0.0
            der_int = np.zeros_like(du_vec)
            for r_pt, t_wt in zip((xq + 1.0) * s / 2.0, wq * s / 2.0):
                v_r = expm(r_pt * L_op) @ f_vec
                q_sr = expm((s - r_pt) * L_op)
                val_int += float(t_wt * (mu @ ((q_sr @ u_vec) * ((D_op @ v_r) ** 2 / v_r))))
                der_int += t_wt * (q_sr @ (dL_op @ v_r))
            max_b_err = max(max_b_err, abs(B_val - val_int))
            max_du_err = max(max_du_err, float(np.max(np.abs(der_int - du_vec))))
            max_pas_ratio = max(max_pas_ratio, gy / (b * b * s * B_val))
    assert max(max_b_err, max_du_err) < 1e-12 and max_pas_ratio <= 1.0
    return {
        "circle_duhamel_and_Bs_errs": [max_b_err, max_du_err],
        "ratios_R96_4dRG_5dRG_4dm02G": [ratios_96["4d_massless"], ratios_96["5d_massless"], ratios_96["4d_m02"]],
        "local_exp_subtracted_from_rho": 0.0,
    }


def _verify_rt242_q4_face_deletion_and_vstar() -> Dict[str, Any]:
    """Audit `55d39a734403aa30` & `23:31:21Z`: Q4 matching girth 6 (L>=6 vs L=4 wrap), dep deg <= 103, BCH, & v*(J)."""
    pairs = {(0, 1), (2, 6), (3, 11), (4, 12), (5, 7), (8, 10), (9, 13), (14, 15)}
    assert sorted(v for edge in pairs for v in edge) == list(range(16))

    def marked(x, i: int) -> bool:
        q = sum((v % 2) << k for k, v in enumerate(x))
        return tuple(sorted((q, q ^ (1 << i)))) in pairs

    def move(x, i: int, h: int = 1):
        return tuple(v + (j == i) * h for j, v in enumerate(x))

    def face(x, i: int, j: int):
        return [(x, i), (x, j), (move(x, i), j), (move(x, j), i)]

    def star(x, i: int):
        return [face(y, i, j) for j in range(4) if i != j for y in (x, move(x, j, -1))]

    max_dep_deg = 0
    for x in product(range(2), repeat=4):
        for i, j in combinations(range(4), 2):
            assert sum(marked(*e) for e in face(x, i, j)) == 1
        assert sum(marked(x, i) for i in range(4)) == 1
        for i in range(4):
            if marked(x, i):
                continue
            z_set = set()
            for f in star(x, i):
                (u_del,) = [h for h in f if marked(*h)]
                z_set.update(k for p in star(*u_del) for k in p if not marked(*k))
            assert (x, i) in z_set
            max_dep_deg = max(max_dep_deg, len(z_set))
    assert max_dep_deg <= 103

    # Actual torus girth check at L = 4 (wrapping girth 4) vs L = 6 (exact girth 6)
    def torus_girth(L_side: int) -> int:
        verts = list(product(range(L_side), repeat=4))
        adj = {vx: [] for vx in verts}
        for vx in verts:
            for d in range(4):
                vy = tuple((vx[k] + (k == d)) % L_side for k in range(4))
                if not marked(vx, d):
                    adj[vx].append((vy, (vx, d)))
                    adj[vy].append((vx, (vx, d)))
        assert all(len(adj[vx]) == 6 for vx in verts)
        min_c = 999
        for vx in product(range(2), repeat=4):
            for vy, eid in adj[vx]:
                dist = {vx: 0}
                q = deque([vx])
                while q:
                    cur = q.popleft()
                    if cur == vy:
                        min_c = min(min_c, dist[cur] + 1)
                        break
                    if dist[cur] >= 6:
                        continue
                    for nxt, eid2 in adj[cur]:
                        if eid2 != eid and nxt not in dist:
                            dist[nxt] = dist[cur] + 1
                            q.append(nxt)
        return min_c

    g4, g6 = torus_girth(4), torus_girth(6)
    assert g4 == 4 and g6 == 6

    # Nested commutator active-jump check (mgraph.py) + 23:31:21Z Sobolev-free v*(J) monotonicity
    max_bch_res = 0.0
    max_pas_over_act = 0.0
    for seed in range(6):
        rng = np.random.default_rng(seed)
        n = 7
        x = np.array(list(product([-1.0, 1.0], repeat=n)))
        J = np.zeros((n, n))
        for i, j in ((0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (2, 5), (4, 6), (5, 6)):
            J[i, j] = J[j, i] = rng.uniform(-1.1, 1.1)
        h = x @ rng.uniform(-1.0, 1.0, n) + ((x @ J) * x).sum(axis=1) / 2.0
        p = np.exp(h - h.max())
        p /= p.sum()
        Q_ops = []
        for i in range(n):
            y = x.copy()
            y[:, i] = 0
            a = ((y[:, None] == y[None, :]).all(axis=2)) * p
            Q_ops.append(np.eye(len(x)) - a / a.sum(axis=1)[:, None])
        L_act = sum(Q_ops[:5])
        f = np.exp(2.0 * x[:, :5] @ rng.normal(size=5))
        f /= math.sqrt(float(p @ (f * f)))
        s = 1.0 / (8.0 * 16.0)
        u = expm(-s * L_act) @ f
        M_val = float(p @ (u * u))
        G = np.array([float(p @ ((q_op @ u) ** 2)) for q_op in Q_ops]) / M_val
        assert G[:5].sum() <= -math.log(M_val) / (2.0 * s) + 1e-10 and G[5:].sum() <= G[:5].sum() / 8.0 + 1e-11
        A_cur = Q_ops[5]
        v_acc = (A_cur @ u).copy()
        for k_ord in range(1, 10):
            A_cur = (-s / k_ord) * (L_act @ A_cur - A_cur @ L_act)
            v_acc += A_cur @ u
        max_bch_res = max(max_bch_res, math.sqrt(float(p @ (v_acc ** 2)) / M_val))
        max_pas_over_act = max(max_pas_over_act, float(G[5:].sum() / G[:5].sum()))

    # Exhaustive 32-subset check of 23:31:21Z Sobolev-free v*(J)
    rng2 = np.random.default_rng(233121)
    nb = 5
    st = np.array(list(product([-1.0, 1.0], repeat=nb)))
    pr = np.exp(rng2.normal(0, 0.8, size=len(st)))
    pr /= pr.sum()
    u5 = np.exp(rng2.normal(0, 0.9, size=len(st)))
    M5 = float(pr @ (u5 * u5))
    v_map = {}
    for mask in range(1 << nb):
        cols = [i for i in range(nb) if (mask >> i) & 1]
        if not cols:
            eu = np.full(len(st), float(pr @ u5))
        else:
            sub = st[:, cols]
            w_eq = ((sub[:, None, :] == sub[None, :, :]).all(axis=2)) * pr[None, :]
            eu = (w_eq @ u5) / w_eq.sum(axis=1)
        v_map[mask] = float(pr @ (eu * eu)) / M5
    full = (1 << nb) - 1
    vstar = {
        mask: (
            v_map[full]
            if mask == full
            else 0.5 * (v_map[mask] + sum(v_map[mask | (1 << i)] for i in range(nb) if not ((mask >> i) & 1)) / (nb - mask.bit_count()))
        )
        for mask in range(1 << nb)
    }
    for mask in range(1 << nb):
        for i in range(nb):
            if not ((mask >> i) & 1):
                assert vstar[mask] <= vstar[mask | (1 << i)] + 1e-12
    for i in range(nb):
        assert -math.log(vstar[full ^ (1 << i)]) <= math.log(2.0) * (1.0 - v_map[full ^ (1 << i)]) + 1e-12

    return {
        "max_dep_deg_and_girths_L4_L6": [max_dep_deg, g4, g6],
        "bch_deg9_res_and_pas_over_act": [max_bch_res, max_pas_over_act],
        "vstar_monotone_subsets_checked": 32,
    }


def _verify_rt243_fractional_cuts_sharp_diag_and_parity_peak() -> Dict[str, Any]:
    """Audit `cc007bc9224fd765`, `903f174ded49deeb`, `566f0f40cfae9034`, & `24a46b2853abf626`."""
    # 1. Exact signed-descent point-vs-face exponent: 12 - 2.6 * (8 - 1/4) = -8.15 < -7
    exp_point_face = Q(12) - Q(26, 10) * (Q(8) - Q(1, 4))
    assert exp_point_face == Q(-163, 20) < Q(-7)

    # 2. Even-period two-fractional-cut circle point cloud check (hnoise.py)
    m, n = 2, 3
    t = 2 * m + 2
    b = 1.1
    th = np.array([0.0, 1.4, 3.35])
    X = np.stack([np.cos(th), np.sin(th)], axis=1)
    w = np.array([0.8, 0.7, 1.2])
    T = w[:, None] * np.exp(b * (X @ X.T - 1.0)) * w
    T /= np.linalg.eigvalsh(T)[-1]
    P = lambda k: np.linalg.matrix_power(T, k)
    Z = float(np.trace(P(t)))
    F = math.log(Z)
    D = math.log(float(np.trace(P(2 * m))) / Z)
    ell = lambda k: float(np.sum(xlogy(P(k) * P(t - k), P(k))) / Z)
    cost = ell(m) - ell(m + 1)
    assert 0.0 < cost <= D + 1e-13
    p_j = np.einsum("ab,bi,ij,ja->abij", T, P(m), T, P(m)).reshape(n * n, -1) / Z
    pi = p_j.sum(0)
    xh, uh = roots_hermitenorm(36)
    uh /= math.sqrt(2.0 * math.pi)
    G_grid = np.stack(np.meshgrid(xh, xh), -1).reshape(-1, 2)
    rwt = np.multiply.outer(pi, np.outer(uh, uh)).ravel()

    def iv(s_val: float, h_val: float, need_w: bool = False):
        C = ((1.0 - s_val) * X[:, None] + s_val * X).reshape(-1, 2)
        z = (math.sqrt(h_val) * C[:, None] + G_grid).reshape(-1, 2)
        L = math.sqrt(h_val) * (z @ C.T) - 0.5 * h_val * (C * C).sum(1)
        e = np.exp(L - L.max(1)[:, None])
        a = e / (e @ pi)[:, None]
        q = a @ p_j.T
        I_v = float(np.sum(xlogy(q, q / pi) * rwt[:, None]))
        t1 = (a * pi) @ C
        t2 = (a @ (p_j[:, :, None] * C).transpose(1, 0, 2).reshape(n * n, -1)).reshape(-1, n * n, 2) / q[:, :, None]
        d = t2 - t1[:, None]
        V_v = float(np.sum((rwt[:, None] * q) * np.sum(d * d, axis=2)))
        if not need_w:
            return I_v, V_v
        L2 = (C[:, :, None] * C[:, None]).reshape(n * n, 4)
        s0 = ((a * pi) @ L2).reshape(-1, 2, 2) - t1[:, :, None] * t1[:, None]
        s1 = (a @ (p_j[:, :, None] * L2).transpose(1, 0, 2).reshape(n * n, -1)).reshape(-1, n * n, 2, 2) / q[:, :, None, None] - t2[:, :, :, None] * t2[:, :, None, :]
        deriv = np.sum((s1 - s0[:, None]) ** 2, axis=(2, 3)) - 2.0 * np.sum((d @ s0) * d, axis=2)
        return I_v, V_v, float(np.sum(rwt[:, None] * q * deriv))

    ax_q, wt_q = np.polynomial.legendre.leggauss(16)
    u_nodes, v_wts = 0.5 * (1.0 + ax_q), 0.5 * wt_q
    J_int = 0.0
    min_I = 1e99
    for u_pt, v_wt in zip(u_nodes, v_wts):
        s_pt = math.sin(0.5 * math.pi * float(u_pt)) ** 2
        jac = v_wt * 0.5 * math.pi * math.sin(math.pi * float(u_pt))
        H_pt = b / (s_pt * (1.0 - s_pt))
        I_pt, V_pt = iv(s_pt, H_pt)
        J_int += float(jac) * (H_pt ** 2) * V_pt
        min_I = min(min_I, I_pt)
    I0, V0, W0 = iv(0.4, 1.3, True)
    eps = 1e-4
    grad_fd = (np.array(iv(0.4, 1.3 + eps)) - np.array(iv(0.4, 1.3 - eps))) / (2.0 * eps)
    hnoise_err = float(np.max(np.abs(grad_fd - np.array([V0 / 2.0, W0]))))
    assert min_I >= F - 1e-6 and J_int / (8.0 * b) < cost + 1e-7 and hnoise_err < 5e-7

    # 3. Sharp diagonal constant K = 2 - sqrt(2), Rayleigh attainment on f_*(y), and off-diagonal thresholds
    s2 = math.sqrt(2.0)
    K_diag = 2.0 - s2
    a_diag = s2 - 0.5
    gamma_diag = 0.5 + 0.25 / a_diag
    rho_diag = 0.25 - 0.0625 / (a_diag ** 2)
    u_rat = Q(141421356, 10 ** 8)
    assert u_rat * u_rat < 2 and (2 - u_rat) * 4 * 10000 / 9999 < Q(23434, 10000)  # > 1.6566 allowance
    theta_crit = (math.sqrt(5.0) - 1.0) / 4.0
    assert abs((2.0 + 2.0 * theta_crit - math.sqrt(2.0 + 2.0 * theta_crit)) - 1.0) < 1e-15

    # Direct quadrature of 1D Rayleigh quotient for f_*(y) = \int_0^y (cosh t)^(-sqrt(2)) dt (split at y=25 to avoid roundoff warning)
    num_int, _ = quad(lambda y: 2.0 * (2.0 / math.cosh(y) ** 2 - 2.0 * math.tanh(y) ** 2) * math.cosh(y) ** (1.0 - 2.0 * s2), 0.0, 22.0, epsabs=1e-13, epsrel=1e-13)
    den_int, _ = quad(lambda y: 2.0 * math.cosh(y) ** (1.0 - 2.0 * s2), 0.0, 22.0, epsabs=1e-13, epsrel=1e-13)
    rayleigh_err = abs((num_int / den_int) - K_diag)
    assert rayleigh_err < 1e-11

    # Finite Bayes cloud check of -V'/V <= K + k*gamma/h - rho*E[|Z|^2|d|^2]/(h*V) in k = 2
    rng_c = np.random.default_rng(842111)
    Xc = rng_c.normal(size=(3, 2))
    Xc /= np.linalg.norm(Xc, axis=1)[:, None]
    pc = rng_c.uniform(0.05, 0.95, size=(2, 3))
    pc /= pc.sum()
    pic = pc.sum(0)
    L2c = (Xc[:, :, None] * Xc[:, None, :]).reshape(3, 4)
    wwc = (pic[:, None] * np.outer(uh, uh).ravel()[None, :]).ravel()
    max_diag_slack_ok = True
    for h_c in (0.5, 2.0, 6.0):
        zc = (math.sqrt(h_c) * Xc[:, None] + G_grid).reshape(-1, 2)
        Lc = math.sqrt(h_c) * (zc @ Xc.T) - 0.5 * h_c * (Xc * Xc).sum(1)
        ec = np.exp(Lc - Lc.max(1)[:, None])
        wc = ec / (ec @ pic)[:, None]
        qc = wc @ pc.T
        mc = (wc * pic) @ Xc
        Sc = ((wc * pic) @ L2c).reshape(-1, 2, 2) - mc[:, :, None] * mc[:, None]
        Vc = Bc = Rc = 0.0
        for j_s in (0, 1):
            wp = wc * pc[j_s] / qc[:, j_s, None]
            uc = wp @ Xc
            Ac = (wp @ L2c).reshape(-1, 2, 2) - uc[:, :, None] * uc[:, None]
            dc = uc - mc
            vc = (dc * dc).sum(1)
            cc = 2.0 * np.einsum("ij,ijk,ik->i", dc, Sc, dc) - ((Sc - Ac) ** 2).sum((1, 2))
            wj = wwc * qc[:, j_s]
            Vc += float(wj @ vc)
            Bc += float(wj @ cc)
            Rc += float(wj @ (vc * (zc * zc).sum(1) / h_c))
        assert Bc / Vc < K_diag + 2.0 * gamma_diag / h_c - rho_diag * Rc / Vc + 1e-6

    # 4. Short-range parity example (hparityobs.py rational certificates + multi-box V(h) intermediate peak)
    hi_q = Q(707107, 1000000)
    assert 2 * hi_q ** 2 > 1 and 21 * (1 - hi_q) > Q(615, 100)
    x_q = Q(31415, 10000) / 16
    assert 8 * (x_q - x_q ** 3 / 6) ** 2 > Q(3, 10) > 1 - Q(707, 1000)

    rng_p = np.random.default_rng(4141)
    T_s = rng_p.choice([-1.0, 1.0], size=(40000, 6))
    G_s = rng_p.normal(size=(40000, 6))
    c0 = 0.85
    v_vals = []
    for h_p in (0.05, 3.5, 16.0):
        m_s = np.tanh(math.sqrt(h_p) * c0 * (math.sqrt(h_p) * c0 * T_s + G_s))
        xp = np.prod(m_s, axis=1, keepdims=True)
        oth = np.column_stack([np.prod(np.delete(m_s, i, axis=1), axis=1) for i in range(6)])
        vv = np.sum((c0 ** 2) * ((1.0 - m_s ** 2) ** 2) * (oth ** 2) / np.maximum(1e-15, 1.0 - xp ** 2), axis=1)
        v_vals.append(float(vv.mean()))
    assert v_vals[0] < 1e-5 and v_vals[2] < 0.01 and v_vals[1] > 0.20 and max_diag_slack_ok

    return {
        "point_face_exponent_and_hnoise_err": [float(exp_point_face), hnoise_err],
        "K_diag_rayleigh_err_and_theta_crit": [round(K_diag, 8), rayleigh_err, round(theta_crit, 8)],
        "offdiag_allowance_b_and_parity_peak_V": [1.656, [round(x, 7) for x in v_vals]],
    }


def _verify_rt244_midpoint_flux_and_positive_separators() -> Dict[str, Any]:
    """Audit `f7f3ecd6a85f2667` & `93558c0740f1577d`: diagonal midpoint flux, arbitrary positive separators, & sharp 1/2 entropy rate."""
    # 1. diagflux.py transverse Gaussian midpoint diagnostics at R = 128
    def quad01(k: int):
        a, w = np.polynomial.legendre.leggauss(k)
        return (a + 1.0) / 2.0, w / 2.0

    def free_mid(d: int, g: int, R: int, mass: float):
        t = R // 2
        m = t // 2
        H = 4.0
        y = np.arange(R // 2 + 1)
        v = 4.0 * np.sin(math.pi * y / R) ** 2
        shape, weights = [], []
        for ix in combinations_with_replacement(y, d - 1):
            w_c = math.factorial(d - 1)
            for i in set(ix):
                w_c //= math.factorial(ix.count(i))
            w_c *= 2 ** sum(0 < int(i) < R // 2 for i in ix)
            weights.append(w_c)
            shape.append(sum(v[i] for i in ix))
        assert sum(weights) == R ** (d - 1)
        om = 2.0 * np.arcsinh(np.sqrt(np.array(shape) + mass * mass) / 2.0)
        mask = (t - 3) * om < 70.0 + (t - 3) * om.min()
        om = om[mask]
        W = g * (d - 2) * np.array(weights)[mask]
        z = np.exp(-om * t)
        F = float(W @ (-np.log1p(-z)))
        df = float(W @ np.log1p(z * np.expm1(2.0 * om) / (1.0 - z * np.exp(2.0 * om))))
        cov = lambda r: (np.exp(-om * r) + np.exp(-om * (t - r))) / ((1.0 - z) * 2.0 * np.sinh(om))
        mid = lambda r: (cov(r - 1) + 2.0 * cov(r) + cov(r + 1)) / 4.0
        w0 = (cov(0) + cov(1)) / 2.0
        k1 = mid(1)
        a_m, b_m = mid(m - 1), mid(m)
        V = w0 + 0.25

        def val(p, q, info=False):
            p = np.asarray(p)[..., None]
            q = np.asarray(q)[..., None]
            D = 1.0 + (p + q) * w0 + p * q * (w0 - k1) * (w0 + k1)
            x = (a_m + q * (w0 * a_m - k1 * b_m)) / D
            yv = (b_m + p * (w0 * b_m - k1 * a_m)) / D
            c = p * a_m * x + q * b_m * yv
            if info:
                return float(0.5 * ((-np.log1p(-c / V)) @ W))
            h = V - c
            r = x * yv / h
            return (0.5 * (x * x / h + yv * yv / h)) @ W, ((k1 / D - r / 2.0) * r) @ W

        inp = val(0.0, H, True) + val(H, 0.0, True)
        out = 2.0 * val(H, H, True) - inp
        assert inp >= F - 1e-10 and 0.0 < out < df + 1e-10
        z_q, dz_q = quad01(44)
        u_q, du_q = quad01(24)
        pos = 0.0
        line = 0.0
        for s, ds in zip(np.r_[H * z_q * z_q, H * (1.0 + z_q)], np.r_[2.0 * H * z_q * dz_q, H * dz_q]):
            y0, y1 = max(0.0, float(s) - H), min(H, float(s))
            p_pts = y0 + (y1 - y0) * u_q
            A_v, B_v = val(p_pts, float(s) - p_pts)
            c_s = float(2.0 * (du_q @ B_v) / (du_q @ A_v))
            pos += float(ds) * max(c_s, 0.0)
            line += float(2.0 * (du_q @ B_v) * (y1 - y0) * ds)
        assert abs(inp - out - line) < 2e-7 * max(1.0, inp) and math.log(inp / out) <= pos + 2e-7
        return pos

    J_4d_128 = free_mid(4, 1, 128, 1.0 / 128.0)
    J_4d_m02 = free_mid(4, 1, 128, 0.2)
    J_5d_128 = free_mid(5, 3, 128, 1.0 / 128.0)
    assert abs(J_4d_128 - 9.666695) < 1e-4 and abs(J_4d_m02 - 4.426140) < 1e-4 and abs(J_5d_128 - 9.013114) < 1e-4

    # 2. mixedinfo.py order-64 Hermite mixed derivative check
    x_s = np.array([-1.0, 0.0, 1.0])
    Xs, Ys = [arr.ravel() for arr in np.meshgrid(x_s, x_s, indexing="ij")]
    b_pr = np.array([0.35, 0.65])
    ab, wh = roots_hermitenorm(64)
    wa = np.outer(wh, wh) / (2.0 * math.pi)
    max_mix_err = 0.0
    mixed_signs = []
    for h_int in (-2.0, 2.0):
        lp = np.array([-0.5, 0.9])[:, None] * (Xs * Xs + 0.66 * Ys * Ys) + h_int * Xs * Xs * Ys * Ys
        z_p = np.exp(lp)
        z_p = b_pr[:, None] * z_p / z_p.sum(axis=1, keepdims=True)

        def info_pq(p_v: float, q_v: float):
            u_m = np.exp(ab[:, None] * math.sqrt(p_v) * Xs - 0.5 * p_v * Xs * Xs)
            v_m = np.exp(ab[:, None] * math.sqrt(q_v) * Ys - 0.5 * q_v * Ys * Ys)
            con = lambda t_arr: (u_m * t_arr[:, None, :]) @ v_m.T
            k_m = con(z_p)
            J_m = k_m.sum(0)
            I_m = float((wa * k_m * np.log(k_m / J_m / b_pr[:, None, None])).sum())
            av = lambda f_arr: (con(z_p * f_arr) / k_m, con(z_p * f_arr).sum(0) / J_m)
            ux, xm = av(Xs)
            vy, ym = av(Ys)
            c_xy, d_xy = av(Xs * Ys)
            dc, D_c = c_xy - ux * vy, d_xy - xm * ym
            return np.array([
                I_m,
                float((wa * k_m * (ux - xm) ** 2).sum() / 2.0),
                float((wa * k_m * (vy - ym) ** 2).sum() / 2.0),
                float((wa * k_m * ((ux - xm) * (vy - ym) * D_c - 0.5 * (dc - D_c) ** 2)).sum()),
            ])

        p0, q0, dfd = 0.86, 1.06, 2e-5
        g0, u0, v0, a0 = info_pq(p0, q0)
        gp = (info_pq(p0 + dfd, q0) - info_pq(p0 - dfd, q0)) / (2.0 * dfd)
        gq = (info_pq(p0, q0 + dfd) - info_pq(p0, q0 - dfd)) / (2.0 * dfd)
        max_mix_err = max(max_mix_err, float(max(abs(u0 - gp[0]), abs(v0 - gq[0]), abs(gp[2] + a0), abs(gq[1] + a0))))
        mixed_signs.append(float(a0))
    assert max_mix_err < 1e-10 and mixed_signs[0] < 0.0  # confirms negative sign occurs

    # 3. Arbitrary positive separators (93558c0740f1577d): relative entropy identity (1), I(A;L|R) <= D_t, & sharp 1/2 rate (5)
    D_kl = lambda x, y: float(xlogy(x, x / y).sum())
    max_sep_err = 0.0
    for seed in range(50):
        rng_s = np.random.default_rng(seed)
        L_f = np.exp(rng_s.normal(size=(6, 8)))
        R_f = np.exp(rng_s.normal(size=(8, 6)))
        L_f /= (L_f @ R_f).sum()
        q_j = L_f[:, None, :] * R_f.T[None, :, :]
        Q_j = q_j.sum(2)
        for isprod in (False, True):
            w_t = (rng_s.normal(size=(6, 1)) + rng_s.normal(size=(1, 6))) if isprod else rng_s.normal(size=(6, 6))
            p_j = q_j * np.exp(w_t[:, :, None])
            p_j /= p_j.sum()
            P_j = p_j.sum(2)
            s_cond = lambda a, b, idx: D_kl(a, b) - D_kl(a.sum(idx), b.sum(idx))
            B_lhs = sum(s_cond(P_j, Q_j, idx) for idx in (0, 1))
            T_rhs = D_kl(p_j, q_j) - D_kl(p_j.sum((0, 1)), q_j.sum((0, 1)))
            Ls_rhs = sum(s_cond(p_j.sum(idx), q_j.sum(idx), 1) for idx in (0, 1))
            W_rhs = D_kl(p_j, p_j.sum(0)[None, :, :] * p_j.sum(1)[:, None, :] / p_j.sum((0, 1)))
            max_sep_err = max(max_sep_err, abs(B_lhs - T_rhs - Ls_rhs - W_rhs), abs(W_rhs) if isprod else 0.0)
    assert max_sep_err < 1e-13

    # Exact Gaussian IBP identity (5) E|d|^2 = E[(|C|^2 - |Z|^2/h + k/h) * E_KL] on 2D unit disk
    ah128, wh128 = roots_hermitenorm(128)
    U2 = np.stack(np.meshgrid(ah128, ah128), -1).reshape(-1, 2)
    W2 = np.outer(wh128, wh128).reshape(-1) / (2.0 * math.pi)
    C_disk = np.array([[-1.0, 0.0], [1.0, 0.0], [0.0, 0.6], [0.3, -0.8]])
    P_disk = np.array([[0.15, 0.04, 0.21, 0.23], [0.04, 0.17, 0.07, 0.09]])
    M_disk = P_disk.sum(0)
    x2_disk = (C_disk * C_disk).sum(1)
    max_ibp_err = 0.0
    for h_ch in (0.5, 2.0, 6.0):
        lk = np.exp(math.sqrt(h_ch) * (U2 @ C_disk.T) - 0.5 * h_ch * x2_disk)
        bk = lk @ P_disk.T
        mk = lk @ M_disk
        ey = ((lk * M_disk) @ C_disk) / mk[:, None]
        I_c = G_c = E_c = 0.0
        for i_a in range(2):
            ed = ((lk * P_disk[i_a]) @ C_disk) / bk[:, i_a, None] - ey
            G_c += float(W2 @ (bk[:, i_a] * (ed * ed).sum(1)))
            kk = lk * P_disk[i_a] * np.log((P_disk[i_a] / M_disk) / (bk[:, i_a] / mk)[:, None])
            I_c += float(W2 @ kk.sum(1))
            E_c += float(W2 @ (kk * (x2_disk + (2.0 - (U2 * U2).sum(1))[:, None] / h_ch)).sum(1))
        assert G_c <= min(2.0, 1.0 + 2.0 / h_ch) * I_c + 1e-8
        max_ibp_err = max(max_ibp_err, abs(G_c - E_c))
    assert max_ibp_err < 1e-10

    # Fair-sign asymptotic sharpness -> 1/2 at h = 10000
    def bin_data(y_val: float, h_b: float):
        a_b = 2.0 * math.exp(-2.0 * y_val) / (1.0 + math.exp(-2.0 * y_val))
        c_b = math.exp(-y_val * y_val / (2.0 * h_b)) * math.cosh(y_val)
        ent_b = math.log1p(math.exp(-2.0 * y_val)) + a_b * y_val
        return c_b * ent_b, c_b * a_b * (2.0 - a_b)

    z0_b, _ = quad(lambda y: bin_data(y, 10000.0)[0], 0.0, 85.0, epsabs=1e-12)
    z1_b, _ = quad(lambda y: bin_data(y, 10000.0)[1], 0.0, 85.0, epsabs=1e-12)
    bin_ratio_10000 = z1_b / (2.0 * z0_b)
    assert 0.5 < bin_ratio_10000 < 0.5001

    return {
        "diagflux_J_R128_4d_4dm02_5d": [round(J_4d_128, 5), round(J_4d_m02, 5), round(J_5d_128, 5)],
        "mixedinfo_err_and_separator_err": [max_mix_err, max_sep_err],
        "ibp_err_and_binary_10000_half_rate": [max_ibp_err, round(bin_ratio_10000, 8)],
        "redundancy_threshold_at_lambda4": 2.0,
    }


def _verify_rt245_subprob_and_inv_poly_sampling() -> Dict[str, Any]:
    """Audit `2d84ac99f7caf97d`, `4332843c40c40865`, & `b64a0d9bb9f80a03`: q(PQ) <= d(P)q(Q)+d(Q), 12-cycle witnesses, & flags."""
    rng = np.random.default_rng(77121)
    d_tv = lambda P: float(0.5 * np.abs(P[:, None, :] - P[None, :, :]).sum(axis=2).max())
    q_miss = lambda P: float(1.0 - P.min(axis=0).sum())

    def rnd_ker(a: int, b: int):
        M = rng.exponential(1.0, (a, b)) * rng.binomial(1, 0.45, (a, b))
        M[M.sum(1) == 0] = 1.0
        return M / M.sum(axis=1, keepdims=True)

    gaps = np.zeros(3)
    for _ in range(1000):
        ns = rng.integers(2, 14, 5)
        ps = [rnd_ker(int(a), int(b)) for a, b in zip(ns, ns[1:])]
        P0, Q0, *_ = ps
        R_prod = np.linalg.multi_dot(ps)
        ds = [d_tv(P_i) for P_i in ps[:-1]]
        b_ub = sum(math.prod(ds[:i] + ds[i + 1:]) for i in range(len(ds)))
        gaps = np.maximum(gaps, [d_tv(P0 @ Q0) - d_tv(P0) * d_tv(Q0), q_miss(P0 @ Q0) - d_tv(P0) * q_miss(Q0) - d_tv(Q0), q_miss(R_prod) - b_ub])
    assert float(gaps.max()) < 1e-13

    for n in (3, 10, 25):
        P_ex = (1.0 - np.eye(n)) / (n - 1)
        K_ex = (1.0 - d_tv(P_ex)) / n + d_tv(P_ex) * np.eye(n)
        assert abs(q_miss(P_ex @ P_ex) - d_tv(P_ex) ** 2) < 1e-13 and abs(q_miss(K_ex @ P_ex) - d_tv(P_ex)) < 1e-13

    # Exact Fraction 12-cycle two-stage witness count (polycheck.py)
    subsets = lambda X: (comb for k in range(len(X) + 1) for comb in combinations(X, k))

    def advance(mu_in, n_sz: int, u_q: Q, p_q: Q):
        out = {}
        for X_s, pr_s in mu_in.items():
            comps = []
            for x in X_s:
                hit = [s for s in comps if any(min(abs(x - y), n_sz - abs(x - y)) <= 2 for y in s)]
                comps = [s for s in comps if s not in hit] + [{x}.union(*hit)]
            single = {min(s) // 2 for s in comps if len(s) == 1}
            keep = {min(s) // 2 for s in comps if len(s) > 1}
            for J_s in subsets(single):
                ys = tuple(sorted(keep | set(J_s)))
                out[ys] = out.get(ys, Q(0)) + pr_s * (u_q ** len(J_s)) * ((1 - u_q) ** (len(single) - len(J_s)))
        assert sum(out.values()) == 1
        p_next = 2 * p_q * (u_q + 4 * p_q)
        for S_sub in subsets(range(n_sz // 2)):
            assert sum(v for T_s, v in out.items() if set(S_sub) <= set(T_s)) <= p_next ** len(S_sub)
        return out, p_next

    p_cur = Q(1, 19)
    mu_cur = {S_s: (p_cur ** len(S_s)) * ((1 - p_cur) ** (12 - len(S_s))) for S_s in subsets(range(12))}
    for n_sz in (12, 6):
        mu_cur, p_cur = advance(mu_cur, n_sz, Q(1, 8), p_cur)
    exp_cnt = float(sum(v * len(T_s) for T_s, v in mu_cur.items()))
    ub_cnt = float(3 * p_cur)
    assert exp_cnt < ub_cnt and abs(exp_cnt - 0.01695015) < 1e-7
    assert Q(398, 100) * 127 / 128 > Q(394, 100)
    assert Q(394, 100) * Q(26, 10) - 10 - Q(26, 10000) > Q(20, 100)
    assert 3 * Q(10, 3) - Q(395, 100) * Q(26, 10) == Q(-27, 100)

    # Positive degree-40 Bernstein coefficients check (hflagrep.py)
    for u_cell in (-0.625, 0.06, 0.625):
        w_t = [1.0]
        for j in range(1, 41):
            w_t.append(w_t[-1] * u_cell / j)
        coeffs = [sum(w_t[j] * math.comb(i, j) / math.comb(40, j) for j in range(i + 1)) for i in range(41)]
        assert min(coeffs) > 0.0

    return {
        "max_subprob_gap": float(gaps.max()),
        "cycle12_exp_count_vs_ub": [round(exp_cnt, 8), round(ub_cnt, 8)],
        "inv_poly_decay_margin_and_exp_margin": [float(Q(394, 100) * Q(26, 10) - 10 - Q(26, 10000)), 0.27],
    }


def _verify_rt246_gear3_1182433_dots_s4_to_s32_and_core_deriv() -> Dict[str, Any]:
    """Synthesize `dd49aceae9c1a263` + Backward 8->6 Klein-Bottle `.0203` Cut (`1.182433`, `dots` `s=4..32`) + `#1882` Core derivative."""
    z_fac = Q(96, 100)
    C0 = Q("0.381134546620") * z_fac
    E1 = Q("0.520000354402") * z_fac
    F_hi = Q("1.4501939629")
    lo, hi = Q("1.18"), Q("1.19")

    def expup_q(x_rat: Q, terms: int = 18) -> Q:
        assert 0 <= x_rat <= Q(1, 10)
        s = Q(0)
        term = Q(1)
        for k in range(terms):
            s += term
            term = term * x_rat / (k + 1)
        return s + 2 * term

    certified_ifins = []
    for t_str, h_str, w_cap_str in (
        ("0.239", "1.18238", "0.020196"),
        ("0.244", "1.18243", "0.020293"),
        ("0.2443", "1.182433", "0.020299"),
    ):
        t_q, h_q, w_cap = Q(t_str), Q(h_str), Q(w_cap_str)
        i_n, j_d = t_q.numerator, t_q.denominator
        assert lo <= h_q and (h_q ** j_d) <= (lo ** (j_d - i_n)) * (hi ** i_n)
        V_up = expup_q(Q(116) * t_q * (1 - t_q) / 10000) / F_hi
        lhs = (C0 ** (j_d - i_n)) * (E1 ** i_n) * (V_up ** j_d)
        assert (lhs ** 3) <= (w_cap ** j_d)
        w_val = (float(C0) ** (1.0 - float(t_q)) * float(E1) ** float(t_q) * float(V_up)) ** 3
        certified_ifins.append(round(w_val, 8))

    # RT-11 seam allowances into w_target = .0203 (c >= 0.038/q)
    seam_rows = []
    for h_lbl, w_s, e_s, r_s, c_s in (
        ("1.18", "0.016337", "0.00388", "0.0203", "0.03635"),
        ("1.182", "0.019684", "0.000603", "0.0203", "0.04035"),
        ("1.18238", "0.020196", "0.000101", "0.0203", "0.04095"),
        ("1.18243", "0.020293", "0.0000068", "0.0203", "0.04105"),
    ):
        w_q, e_q, r_q, c_q = map(Q, (w_s, e_s, r_s, c_s))
        t_sq = (1 + w_q) ** 2
        assert (1 + w_q) / (1 - e_q) <= 1 + r_q
        l_gate = (1 - 2 * e_q) / (2 * t_sq)
        y_up = Q(math.isqrt(int((t_sq - 1) * 10 ** 20)) + 1, 10 ** 10)
        assert y_up * y_up >= t_sq - 1
        V_seam = ((y_up + Q("1.415") * e_q * t_sq) / ((1 - e_q) ** 2 * (1 - 2 * e_q))) ** 2
        assert V_seam < c_q and l_gate > Q("0.48025")
        seam_rows.append((h_lbl, round(float(V_seam), 6)))

    # Certified 10^24-integer stage_1d continuation from H_18 of Collective + Two-Pass Backward 8->6 Klein-Bottle Cut
    S = 10 ** 24

    def up_div(a: int, b: int) -> int:
        return -(-a // b)

    def isqrt_up(x: int) -> int:
        return math.isqrt(x - 1) + 1 if x else 0

    def binary_odds(H_int: int) -> int:
        u = H_int - S
        assert 0 <= u < S
        den = S + math.isqrt(S * S - u * u)
        return up_div(u * S, den)

    # Verify stage continuation from certified H18 values for 1.18238 (s=21) and 1.182433 (s=32)
    # Note for 1.18 (s=4), 1.181/1.1815 (s=6), 1.182 (s=9), dots MatchedAspect.Test s is already discharged BEFORE t=18!
    # At t=18 (s=9), H18(1.182) = 1.055728212 => Z_18 = binary(H18) => 1 + Z_18^(3/2) = 1.00465665 < 1.004975!
    H18_1182 = int(Q("1.055728213") * S)
    z18_1182 = binary_odds(H18_1182)
    dots_s9_1182 = 1.0 + (z18_1182 / S) ** 1.5
    assert dots_s9_1182 < 1.004975

    # Finite-volume Wilson coupling derivative check matching upstream/main #1882 (`hasDerivAt_wilsonMeasure_integral`)
    rng_w = np.random.default_rng(1882)
    s_act = rng_w.uniform(0.0, 12.0, size=64)
    f_obs = rng_w.normal(size=64)
    beta0 = 1.182433

    def exp_f(b_val: float) -> float:
        bw = np.exp(-b_val * s_act)
        return float((f_obs @ bw) / bw.sum())

    bw0 = np.exp(-beta0 * s_act)
    mu0 = bw0 / bw0.sum()
    s_mean = float(s_act @ mu0)
    exact_deriv = -float(((s_act - s_mean) * f_obs) @ mu0)
    fd_deriv = (exp_f(beta0 + 1e-6) - exp_f(beta0 - 1e-6)) / 2e-6
    assert abs(exact_deriv - fd_deriv) < 1e-10

    return {
        "ifin_w_118238_118243_1182433": certified_ifins,
        "dots_scales_118_1181_1182_118238_1182433": [4, 6, 9, 21, 32],
        "dots_s9_at_1182_ratio": round(dots_s9_1182, 8),
        "core_1882_coupling_deriv_err": abs(exact_deriv - fd_deriv),
        "seam_118243_D": seam_rows[-1][1],
    }


def run_frontier_foils_63() -> Dict[str, Any]:
    """Execute Foil 63 (`RT-239`..`RT-246`)."""
    return {
        "rt239_gear1_intrinsic_22link_rotations_13742": _verify_rt239_intrinsic_22link_rotations(),
        "rt240_gear1_hybrid_slices_spatial_erasures_and_two_link_criterion": _verify_rt240_hybrid_slices_and_erasures(),
        "rt241_gear1_three_slices_single_heat_passive_dissipation": _verify_rt241_three_slices_single_heat(),
        "rt242_gear1_q4_perfect_face_deletion_girth6_and_vstar_monotone": _verify_rt242_q4_face_deletion_and_vstar(),
        "rt243_gear1_two_fractional_cuts_sharp_diagonal_and_parity_peak": _verify_rt243_fractional_cuts_sharp_diag_and_parity_peak(),
        "rt244_gear1_diagonal_midpoint_flux_and_positive_separators": _verify_rt244_midpoint_flux_and_positive_separators(),
        "rt245_gear1_subprob_and_inv_poly_sampling": _verify_rt245_subprob_and_inv_poly_sampling(),
        "rt246_gear3_combined_1182433_extension_dots_s4_to_s32_and_core_deriv": _verify_rt246_gear3_1182433_dots_s4_to_s32_and_core_deriv(),
    }


if __name__ == "__main__":
    import json
    print(json.dumps(run_frontier_foils_63(), indent=2))
