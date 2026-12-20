import math, pickle, time, sys
import numpy as np
from scipy.optimize import linprog, minimize

sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import polish_1d_and_export_lean_w1e4a as pol
import exact_s2_builder_w1e4a as es2
import fast_kron_check_w1e4a as fkc
import build_boxtree_w1e4a as bbt

D = 1_000_000
D2_BOX = D * D
S_SCALE = es2.S_SCALE # 2_400_000
S2 = es2.S2           # 576 * 10^10
KRON_BASE = 1 << 96

def fast_sqrt_iter(fuel: int, s: int, g: int) -> int:
    for _ in range(fuel):
        if g == 0:
            return 0
        nxt = (g + s // g) // 2
        if nxt < g:
            g = nxt
        else:
            return g
    return g

def int_hypot_ceil(a: int, b: int) -> int:
    aa, bb = abs(int(a)), abs(int(b))
    s = aa * aa + bb * bb
    if s == 0:
        return 0
    g0 = aa + bb
    r = fast_sqrt_iter(24, s - 1, g0)
    cand = r + 1
    return cand if s <= cand * cand else g0

def parity_sgn(e: int) -> int:
    return -1 if (int(e) & 1) else 1

def exact_n2g_num_k2(mode_m: int, gc_k) -> int:
    if mode_m == 0:
        return sum(x * x for x in gc_k)
    p, q, a0, b0 = bu.labels[mode_m]
    buckets = {}
    for g_val, (m, n, knd) in zip(gc_k, bu.g_specs):
        if knd == 'sin' and g_val != 0:
            if n == 0:
                jj = m * q
                buckets[jj] = buckets.get(jj, 0) + parity_sgn(m * a0) * g_val
            else:
                jj = n * p - m * q
                buckets[jj] = buckets.get(jj, 0) - parity_sgn(m * a0 + n * b0) * g_val
    return sum(v * v for v in buckets.values())

def rhs_d2_ceil(U_s2: int, n2g_k2: int, lam_k: int) -> int:
    u_d2 = -((-25 * U_s2) // 144)
    g_d2 = (100_000_000 * n2g_k2 + 8 * lam_k - 1) // (8 * lam_k)
    return u_d2 + g_d2

def add_canon3(dct, r0_box, d1, d2, d3, ac, bs):
    if d1 == 0 and d2 == 0 and d3 == 0:
        r0_box[0] += ac; return
    if (d1, d2, d3) < (0, 0, 0):
        d1, d2, d3, bs = -d1, -d2, -d3, -bs
    if ac == 0 and bs == 0: return
    cur = dct.get((d1, d2, d3))
    if cur is None: dct[(d1, d2, d3)] = [ac, bs]
    else:
        cur[0] += ac; cur[1] += bs
        if cur[0] == 0 and cur[1] == 0: del dct[(d1, d2, d3)]

def burer_monteiro_sos(r0_int: int, targ_int_dict, D1: int, D2: int, D3: int, target_min_f=0.00035):
    def next_p2(n):
        p = 1
        while p < n: p *= 2
        return p
    N1 = max(64, next_p2(4 * D1 + 1))
    N2 = 1 if D2 == 0 else max(48 if False else 64, next_p2(4 * D2 + 1))
    N3 = 1 if D3 == 0 else max(64, next_p2(4 * D3 + 1))
    sp = np.zeros((N1, N2, N3), dtype=np.complex128); sp[0, 0, 0] = r0_int / S2
    for (d1, d2, d3), (ac_i, bs_i) in targ_int_dict.items():
        sp[d1 % N1, d2 % N2, d3 % N3] += 0.5 * (ac_i - 1j * bs_i) / S2
        sp[(-d1) % N1, (-d2) % N2, (-d3) % N3] += 0.5 * (ac_i + 1j * bs_i) / S2
    fmin = float(np.min(np.real(np.fft.ifftn(sp)) * (N1 * N2 * N3)))
    if fmin < target_min_f:
        r0_int += int(math.ceil((target_min_f - fmin) * S2))

    M1, M2, M3 = D1 + 1, D2 + 1, D3 + 1; M = M1 * M2 * M3
    J_rank = min(M, 20 if M <= 160 else (26 if M <= 320 else 36))
    maxiter = 550 if M <= 320 else 720

    F1 = next_p2(2 * D1 + 1)
    F2 = 1 if D2 == 0 else next_p2(2 * D2 + 1)
    F3 = 1 if D3 == 0 else next_p2(2 * D3 + 1)
    Ftot = F1 * F2 * F3
    pos_keys = [(da, db, dc) for da in range(-D1, D1 + 1) for db in range(-D2, D2 + 1) for dc in range(-D3, D3 + 1) if (da, db, dc) > (0, 0, 0)]
    pk_arr = np.array(pos_keys, dtype=np.int32)
    i1 = pk_arr[:, 0] % F1; i2 = pk_arr[:, 1] % F2; i3 = pk_arr[:, 2] % F3
    t_ac = np.array([targ_int_dict.get(k, (0, 0))[0] / S2 for k in pos_keys], dtype=np.float64)
    t_bs = np.array([targ_int_dict.get(k, (0, 0))[1] / S2 for k in pos_keys], dtype=np.float64)
    r0_f = r0_int / S2

    rng = np.random.default_rng(42)
    x0 = rng.normal(scale=math.sqrt(max(r0_f, 0.01) / (M * J_rank)), size=2 * J_rank * M)
    def loss_grad(x_vec):
        half = J_rank * M
        Qr = (x_vec[:half] + 1j * x_vec[half:]).reshape(J_rank, M1, M2, M3)
        pad = np.zeros((J_rank, F1, F2, F3), dtype=np.complex128); pad[:, :M1, :M2, :M3] = Qr
        V = np.fft.ifftn(pad, axes=(1, 2, 3)) * Ftot
        V_sq = np.sum(V.real**2 + V.imag**2, axis=0)
        C_sp = np.fft.fftn(V_sq) / Ftot
        e0 = float(C_sp[0, 0, 0].real) - r0_f
        Ck = C_sp[i1, i2, i3]
        eac = 2.0 * Ck.real - t_ac; ebs = -2.0 * Ck.imag - t_bs
        loss = e0 * e0 + float(np.sum(eac * eac + ebs * ebs))
        dC = np.zeros((F1, F2, F3), dtype=np.complex128); dC[0, 0, 0] = 2.0 * e0
        dC[i1, i2, i3] = 4.0 * eac - 4.0j * ebs
        dV_sq = np.real(np.fft.ifftn(dC))
        dQr = np.fft.fftn(2.0 * dV_sq[None, :, :, :] * V, axes=(1, 2, 3))[:, :M1, :M2, :M3]
        return loss, np.concatenate([dQr.real.reshape(-1), dQr.imag.reshape(-1)])

    res = minimize(loss_grad, x0, jac=True, method='L-BFGS-B', options={'maxiter': maxiter, 'maxcor': 24, 'ftol': 0.0, 'gtol': 1e-12})
    half = J_rank * M
    Q_sol = (res.x[:half] + 1j * res.x[half:]).reshape(J_rank, M).T * S_SCALE
    Qr_i = np.round(Q_sol.real).astype(np.int64); Qi_i = np.round(Q_sol.imag).astype(np.int64)
    ok, deficit = fkc.check_kron_fast_exact(D1, D2, D3, r0_int, targ_int_dict, Qr_i, Qi_i, KRON_BASE)
    if not ok:
        r0_int += deficit + 10
        assert fkc.check_kron_fast_exact(D1, D2, D3, r0_int, targ_int_dict, Qr_i, Qi_i, KRON_BASE)[0]
    return r0_int, Qr_i, Qi_i

def choose_KU(B1_ub_e7: int, C2_k: int, W_l1_s2: int, Phi0_ub_s2: int, target_tail_ub_s2: int):
    for K_U in (4, 6, 8, 10, 12):
        u0 = (3 * K_U) // 2
        if B1_ub_e7 > 2 * u0 * C2_k * 1000:
            continue
        tail_s2 = W_l1_s2 + B1_ub_e7 * u0 * (S2 // (10 ** 7)) - C2_k * (u0 ** 2) * (S2 // 10000) + Phi0_ub_s2
        if tail_s2 <= target_tail_ub_s2:
            return K_U, u0, tail_s2
    K_U = 12; u0 = 18
    tail_s2 = W_l1_s2 + B1_ub_e7 * u0 * (S2 // (10 ** 7)) - C2_k * (u0 ** 2) * (S2 // 10000) + Phi0_ub_s2
    return K_U, u0, tail_s2

def build_certified_2d(qcert, a_i: int, b_i: int):
    t0 = time.time()
    pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k = qcert
    gc_k = [0 if abs(x) < 10 else x for x in gc_k]
    qcert = (pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k)
    pk0, ca0, cb0, cn, gc, C2, lam = es2.qcert_to_float(qcert)
    f0_s2, fcan_s2 = es2.build_F_exact_s2(ca0_m, cb0_m, cn_k)

    Na_f, Nb_f, Np_f = 64, 48, 64
    al_f = np.linspace(0, 2*np.pi, Na_f, endpoint=False)
    ga_f = np.linspace(0, 2*np.pi, Nb_f, endpoint=False)
    ph_f = np.linspace(0, 2*np.pi, Np_f, endpoint=False)
    F_arr = np.full((Na_f, Nb_f, Np_f), f0_s2 / S2)
    for (ma, ng, np_), (ac_i, bs_i) in fcan_s2.items():
        ang = ma*al_f[:,None,None] + ng*ga_f[None,:,None] + np_*ph_f[None,None,:]
        F_arr += (ac_i / S2) * np.cos(ang) + (bs_i / S2) * np.sin(ang)
    max_phi = np.max(F_arr, axis=2)

    AA_f, BB_f = np.meshgrid(al_f, ga_f, indexing='ij')
    G_f = np.stack([np.cos(m*AA_f - n*BB_f) if k=='cos' else np.sin(m*AA_f - n*BB_f) for (m,n,k) in bu.g_specs], axis=-1).reshape(Na_f*Nb_f, -1)
    sinA_f = np.sin(AA_f).reshape(-1)
    B1_ab = -(G_f @ gc) + 4.0*C2*pk0*sinA_f

    us_g = np.linspace(-8.0, 8.0, 121)
    mp_fft = np.fft.rfft(max_phi, axis=1)
    ks_g = np.arange(mp_fft.shape[1])
    ga_u = BB_f[:, :, None] + us_g[None, None, :]
    ang_k = ga_u[:, :, :, None] * ks_g[None, None, None, :]
    mult_k = np.where((ks_g == 0) | (ks_g == Nb_f//2), 1.0, 2.0)[None, None, None, :] / Nb_f
    mp_u = np.sum(mult_k * (mp_fft[:, None, None, :].real * np.cos(ang_k) - mp_fft[:, None, None, :].imag * np.sin(ang_k)), axis=-1)
    tot_u = mp_u.reshape(Na_f*Nb_f, -1) + B1_ab[:, None]*us_g[None, :] - C2*(us_g[None, :]**2)
    mx_u = np.max(tot_u, axis=1, keepdims=True)
    pr_u = np.exp((tot_u - mx_u)/0.015); pr_u /= np.sum(pr_u, axis=1, keepdims=True)
    w_ag = np.full((Na_f, Nb_f), 0.01)
    ga_idx = (np.round(((ga_u.reshape(Na_f*Nb_f, -1) % (2*np.pi))/(2*np.pi))*Nb_f).astype(int)) % Nb_f
    al_idx = np.repeat(np.arange(Na_f), Nb_f)[:, None]
    np.add.at(w_ag, (al_idx, ga_idx), pr_u)
    w_ag /= np.sum(w_ag)

    w_sp = [(0, 0, '1')]; w_cols = [np.ones((Na_f, Nb_f))]
    for ma in range(-7, 8):
        for ng in range(-3, 4):
            if (ma, ng) <= (0, 0): continue
            ang = ma*AA_f + ng*BB_f
            w_sp.append((ma, ng, 'c')); w_cols.append(np.cos(ang))
            w_sp.append((ma, ng, 's')); w_cols.append(np.sin(ang))
    B_W = np.stack(w_cols, axis=-1).reshape(Na_f*Nb_f, -1)
    base_W = B_W.T @ w_ag.reshape(-1)
    Nw = B_W.shape[1]
    res_W = linprog(np.concatenate([[base_W[0]], base_W[1:] + 1e-6, -base_W[1:] + 1e-6]),
                    A_ub=np.hstack([-B_W[:,:1], -B_W[:,1:], B_W[:,1:]]),
                    b_ub=-(max_phi.reshape(-1) + 0.00035),
                    bounds=[(None,None)] + [(0.0,None)]*(2*(Nw-1)), method='highs')
    xw = res_W.x; w_sol = np.concatenate([[xw[0]], xw[1:Nw] - xw[Nw:]])

    w_terms_dict = {}
    for coeff, (ma, ng, kd) in zip(w_sol[1:], w_sp[1:]):
        ci = int(round(float(coeff) * S2))
        if ci == 0: continue
        cur = w_terms_dict.setdefault((ma, ng), [0, 0])
        if kd == 'c': cur[0] += ci
        else: cur[1] += ci

    r0_box_A = [int(round(float(w_sol[0]) * S2)) - f0_s2]
    targ_A = {}
    for (ma, ng), (ac_w, bs_w) in w_terms_dict.items():
        add_canon3(targ_A, r0_box_A, ma, ng, 0, ac_w, bs_w)
    for (ma, ng, np_), (ac_f, bs_f) in fcan_s2.items():
        add_canon3(targ_A, r0_box_A, ma, ng, np_, -ac_f, -bs_f)
    targ_A = {k: (v[0], v[1]) for k, v in targ_A.items()}
    r0_A_cert, QrA, QiA = burer_monteiro_sos(r0_box_A[0], targ_A, 7, 3, 3, target_min_f=0.00035)
    w0_s2 = f0_s2 + r0_A_cert

    B1_ub_e7 = 1000 * sum(abs(x) for x in gc_k) + 4 * C2_k * abs(pk0_m)
    W_l1_s2 = abs(w0_s2) + sum(int_hypot_ceil(v[0], v[1]) for v in w_terms_dict.values())
    Phi0_ub_s2 = (2 * abs(pk0_m) * sum(abs(x) for x in gc_k)) * (S2 // (10 ** 7)) + (4 * C2_k * (pk0_m ** 2)) * (S2 // (10 ** 10))
    hb0_est = w0_s2 - 2 * C2_k * (pk0_m ** 2) * (S2 // (10 ** 10))
    K_U, u0_int, tail_s2 = choose_KU(B1_ub_e7, C2_k, W_l1_s2, Phi0_ub_s2, min(-int(2.50 * S2), hb0_est - int(2.50 * S2)))
    assert B1_ub_e7 <= 2 * u0_int * C2_k * 1000

    T1_T, E1_T, Q2_T, DC_T = es2.trig_env_int_s2(K_U)
    hb_0_box = [w0_s2 - 2 * C2_k * (pk0_m ** 2) * (S2 // (10 ** 10))]
    hb_dict = {}
    for (ma, ng), (ac_w, bs_w) in w_terms_dict.items():
        add_canon3(hb_dict, hb_0_box, ma, ng, ng * K_U, ac_w, bs_w)

    b1_2d = {}
    for gk_v, (m, n, knd) in zip(gc_k, bu.g_specs):
        if gk_v == 0: continue
        da, db, sgn = m, -n, 1
        if (da, db) < (0, 0): da, db, sgn = -da, -db, -1
        cur = b1_2d.setdefault((da, db), [0, 0])
        if knd == 'cos': cur[0] += -gk_v * 1000
        else: cur[1] += -gk_v * 1000 * sgn
    b1_2d.setdefault((1, 0), [0, 0])[1] += 4 * C2_k * pk0_m

    for (da, db), (ac7, bs7) in b1_2d.items():
        for kp, cp_s2 in T1_T:
            unit = cp_s2 // (2 * (10 ** 7))
            add_canon3(hb_dict, hb_0_box, da, db,  kp, -bs7 * unit,  ac7 * unit)
            add_canon3(hb_dict, hb_0_box, da, db, -kp,  bs7 * unit, -ac7 * unit)
    for kp, cp_s2 in E1_T: add_canon3(hb_dict, hb_0_box, 0, 0, kp, B1_ub_e7 * (cp_s2 // (10 ** 7)), 0)
    for kp, cp_s2 in Q2_T: add_canon3(hb_dict, hb_0_box, 0, 0, kp, -C2_k * (cp_s2 // 10000), 0)

    add_canon3(hb_dict, hb_0_box, 2, 0, 0, 2 * C2_k * (pk0_m ** 2) * (S2 // (10 ** 10)), 0)
    U7_half = S2 // (2 * (10 ** 7))
    for gk_v, (m, n, knd) in zip(gc_k, bu.g_specs):
        if gk_v == 0: continue
        cg7 = 2 * pk0_m * gk_v
        if knd == 'cos':
            add_canon3(hb_dict, hb_0_box, 1 + m, -n, 0, 0, cg7 * U7_half)
            add_canon3(hb_dict, hb_0_box, 1 - m,  n, 0, 0, cg7 * U7_half)
        else:
            add_canon3(hb_dict, hb_0_box, 1 - m,  n, 0,  cg7 * U7_half, 0)
            add_canon3(hb_dict, hb_0_box, 1 + m, -n, 0, -cg7 * U7_half, 0)

    # Fine Npsi_f = 192 grid so LP max_psi_2d has < 0.0002 inter-grid dip!
    Npsi_f = 192
    sp_HB = np.zeros((Na_f, Nb_f, Npsi_f), dtype=np.complex128)
    sp_HB[0, 0, 0] = hb_0_box[0] / S2
    for (d1, d2, d3), (ac_i, bs_i) in hb_dict.items():
        sp_HB[d1 % Na_f, d2 % Nb_f, d3 % Npsi_f] += 0.5 * (ac_i - 1j * bs_i) / S2
        sp_HB[(-d1) % Na_f, (-d2) % Nb_f, (-d3) % Npsi_f] += 0.5 * (ac_i + 1j * bs_i) / S2
    HB_base = np.real(np.fft.ifftn(sp_HB)) * (Na_f * Nb_f * Npsi_f)
    psi_grid = np.linspace(0, 2*np.pi, Npsi_f, endpoint=False)
    dc_grid = sum((cp_s2 / S2) * np.cos(kp * psi_grid) for kp, cp_s2 in DC_T)

    # cloc_d in tenths (cloc = cloc_d / 10; note DC_T entries are divisible by 10 since S2 = 576 * 10^10!):
    cloc_d = 0; max_psi_2d = None; best_mn = 1e18
    for cl_cand in (0, 3, 6, 10, 15, 25, 45, 80, 140, 250, 450, 800):
        mx = np.max(HB_base + (cl_cand / 10.0) * dc_grid[None, None, :], axis=2)
        mn = float(np.mean(mx))
        if mn < best_mn:
            best_mn = mn; cloc_d = cl_cand; max_psi_2d = mx
    if cloc_d > 0:
        for kp, cp_s2 in DC_T:
            assert cp_s2 % 10 == 0
            add_canon3(hb_dict, hb_0_box, 0, 0, kp, cloc_d * (cp_s2 // 10), 0)

    # Full NB_P = 4 (matching our 41-mode aliasing theorem!)
    p_sp = [(0, 0, '1')]; p_cols = [np.ones((Na_f, Nb_f))]
    for ma in range(-8, 9):
        for nb in range(-4, 5):
            if (ma, nb) <= (0, 0): continue
            ang = ma*AA_f + nb*BB_f
            p_sp.append((ma, nb, 'c')); p_cols.append(np.cos(ang))
            p_sp.append((ma, nb, 's')); p_cols.append(np.sin(ang))
    B_P = np.stack(p_cols, axis=-1).reshape(Na_f*Nb_f, -1)
    Np = B_P.shape[1]
    res_P = linprog(np.concatenate([[1.0], np.full(2*(Np-1), 1.5e-4)]),
                    A_ub=np.hstack([-B_P[:,:1], -B_P[:,1:], B_P[:,1:]]),
                    b_ub=-(np.maximum(max_psi_2d.reshape(-1), tail_s2 / S2) + 0.0004),
                    bounds=[(None,None)] + [(0.0,None)]*(2*(Np-1)), method='highs')
    xp = res_P.x; p_sol = np.concatenate([[xp[0]], xp[1:Np] - xp[Np:]])

    p_terms_dict = {}
    for coeff, (ma, nb, kd) in zip(p_sol[1:], p_sp[1:]):
        ci = int(round(float(coeff) * S2))
        if ci == 0: continue
        cur = p_terms_dict.setdefault((ma, nb), [0, 0])
        if kd == 'c': cur[0] += ci
        else: cur[1] += ci

    r0_B_box = [int(round(float(p_sol[0]) * S2)) - hb_0_box[0]]
    targ_B = {}
    for (ma, nb), (ac_p, bs_p) in p_terms_dict.items():
        add_canon3(targ_B, r0_B_box, ma, nb, 0, ac_p, bs_p)
    for (d1, d2, d3), (ac_h, bs_h) in hb_dict.items():
        add_canon3(targ_B, r0_B_box, d1, d2, d3, -ac_h, -bs_h)
    targ_B = {k: (v[0], v[1]) for k, v in targ_B.items()}
    r0_B_cert, QrB, QiB = burer_monteiro_sos(r0_B_box[0], targ_B, 8, 4, 3 * K_U, target_min_f=0.0004)
    p0_s2 = hb_0_box[0] + r0_B_cert

    p_osc_l1_s2 = sum(int_hypot_ceil(v[0], v[1]) for v in p_terms_dict.values())
    if p0_s2 - p_osc_l1_s2 < tail_s2:
        bump_t = tail_s2 - (p0_s2 - p_osc_l1_s2) + 10
        p0_s2 += bump_t; r0_B_cert += bump_t
        assert fkc.check_kron_fast_exact(8, 4, 3 * K_U, r0_B_cert, targ_B, QrB, QiB, KRON_BASE)[0]

    rhs_41 = []
    for mm in range(41):
        if mm == 0:
            u_m_s2 = p0_s2
        else:
            pm, qm, a0m, b0m = bu.labels[mm]
            u_m_s2 = p0_s2
            for (ma, nb), (ac_p, _) in p_terms_dict.items():
                if ma * qm + nb * pm == 0:
                    u_m_s2 += parity_sgn(ma * a0m + nb * b0m) * ac_p
        rhs_41.append(rhs_d2_ceil(u_m_s2, exact_n2g_num_k2(mm, gc_k), lam_k))

    gcert = bbt.group_cert_int(es2.qcert_to_float(qcert), a_i, b_i, rhs_41)
    print(f"  [2D cert] K_U={K_U}, cloc_d={cloc_d}, J_A={QrA.shape[1]}, J_B={QrB.shape[1]}, p0={p0_s2/S2:.6f} (LP={p_sol[0]:.6f}), t={time.time()-t0:.2f}s", flush=True)
    return {
        'kind': '2D', 'qcert': qcert, 'K_U': K_U, 'cloc_d': cloc_d,
        'w0_s2': w0_s2, 'w_terms': sorted((k[0], k[1], v[0], v[1]) for k, v in w_terms_dict.items()),
        'p0_s2': p0_s2, 'p_terms': sorted((k[0], k[1], v[0], v[1]) for k, v in p_terms_dict.items()),
        'QrA': QrA, 'QiA': QiA, 'QrB': QrB, 'QiB': QiB, 'gcert': gcert
    }

def build_certified_1d(qcert, mode_m: int, a_i: int, b_i: int):
    t0 = time.time()
    p, q, a0, b0 = bu.labels[mode_m]
    pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k = qcert
    gc_k = [0 if abs(x) < 10 else x for x in gc_k]
    qcert = (pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k)
    pk0, ca0, cb0, cn, gc, C2, lam = es2.qcert_to_float(qcert)
    f0_s2, fcan_s2 = es2.build_F_exact_s2(ca0_m, cb0_m, cn_k)

    f1_0_box = [f0_s2]; f1_dict = {}
    for (ma, ng, np_), (ac_f, bs_f) in fcan_s2.items():
        sgn = parity_sgn(ma * a0)
        add_canon3(f1_dict, f1_0_box, ma * q, ng, np_, ac_f * sgn, bs_f * sgn)

    MW_th = 4 * q + 2
    Nth_f, Nga_f, Np_f = 64, 48, 64
    th_f = np.linspace(0, 2*np.pi, Nth_f, endpoint=False)
    ga_f = np.linspace(0, 2*np.pi, Nga_f, endpoint=False)
    ph_f = np.linspace(0, 2*np.pi, Np_f, endpoint=False)
    F1_arr = np.full((Nth_f, Nga_f, Np_f), f1_0_box[0] / S2)
    for (mt, ng, np_), (ac_i, bs_i) in f1_dict.items():
        ang = mt*th_f[:,None,None] + ng*ga_f[None,:,None] + np_*ph_f[None,None,:]
        F1_arr += (ac_i / S2) * np.cos(ang) + (bs_i / S2) * np.sin(ang)
    max_phi = np.max(F1_arr, axis=2)

    al_w = q * th_f + a0 * np.pi; be_w = p * th_f + b0 * np.pi
    G_1d = np.stack([np.cos(m*al_w - n*be_w) if k=='cos' else np.sin(m*al_w - n*be_w) for (m,n,k) in bu.g_specs], axis=-1)
    B1_1d = -(G_1d @ gc) + 4.0*C2*pk0*np.sin(al_w)
    us_c = np.linspace(-8.0, 8.0, 121)
    ga_u = be_w[:, None] + us_c[None, :]
    ga_idx = (np.round(((ga_u % (2*np.pi))/(2*np.pi))*Nga_f).astype(int)) % Nga_f
    th_idx = np.arange(Nth_f)[:, None]
    TT_f, GG_f = np.meshgrid(th_f, ga_f, indexing='ij')
    w1_sp = [(0, 0, '1')]; w1_cols = [np.ones((Nth_f, Nga_f))]
    for mt in range(-MW_th, MW_th + 1):
        for ng in range(-3, 4):
            if (mt, ng) <= (0, 0): continue
            ang = mt*TT_f + ng*GG_f
            w1_sp.append((mt, ng, 'c')); w1_cols.append(np.cos(ang))
            w1_sp.append((mt, ng, 's')); w1_cols.append(np.sin(ang))
    B_W1 = np.stack(w1_cols, axis=-1).reshape(Nth_f*Nga_f, -1)
    Nw1 = B_W1.shape[1]
    A_ub_W1 = np.hstack([-B_W1[:,:1], -B_W1[:,1:], B_W1[:,1:]])
    b_ub_W1 = -(max_phi.reshape(-1) + 0.00035)
    bnds_W1 = [(None,None)] + [(0.0,None)]*(2*(Nw1-1))
    cur_surf = max_phi.copy()
    w_tg_acc = np.zeros((Nth_f, Nga_f))
    for it_w in range(5):
        tot = cur_surf[th_idx, ga_idx] + B1_1d[:, None]*us_c[None, :] - C2*(us_c[None, :]**2)
        mx = np.max(tot, axis=1, keepdims=True)
        pr = np.exp((tot - mx)/0.08); pr /= np.sum(pr, axis=1, keepdims=True)
        w_step = np.full((Nth_f, Nga_f), 2e-3)
        np.add.at(w_step, (np.broadcast_to(th_idx, ga_idx.shape), ga_idx), pr)
        w_step /= np.sum(w_step)
        w_tg_acc = w_step if it_w == 0 else (0.55 * w_tg_acc + 0.45 * w_step)
        base_W1 = B_W1.T @ w_tg_acc.reshape(-1)
        res_W1 = linprog(np.concatenate([[base_W1[0]], base_W1[1:] + 5e-5, -base_W1[1:] + 5e-5]),
                         A_ub=A_ub_W1, b_ub=b_ub_W1, bounds=bnds_W1, method='highs')
        xw = res_W1.x; w1_sol = np.concatenate([[xw[0]], xw[1:Nw1] - xw[Nw1:]])
        cur_surf = (B_W1 @ w1_sol).reshape(Nth_f, Nga_f)

    w_terms_dict = {}
    for coeff, (mt, ng, kd) in zip(w1_sol[1:], w1_sp[1:]):
        ci = int(round(float(coeff) * S2))
        if ci == 0: continue
        cur = w_terms_dict.setdefault((mt, ng), [0, 0])
        if kd == 'c': cur[0] += ci
        else: cur[1] += ci

    r0_A_box = [int(round(float(w1_sol[0]) * S2)) - f1_0_box[0]]
    targ_A = {}
    for (mt, ng), (ac_w, bs_w) in w_terms_dict.items():
        add_canon3(targ_A, r0_A_box, mt, ng, 0, ac_w, bs_w)
    for (mt, ng, np_), (ac_f, bs_f) in f1_dict.items():
        add_canon3(targ_A, r0_A_box, mt, ng, np_, -ac_f, -bs_f)
    targ_A = {k: (v[0], v[1]) for k, v in targ_A.items()}
    r0_A_cert, QrA, QiA = burer_monteiro_sos(r0_A_box[0], targ_A, MW_th, 3, 3, target_min_f=0.00035)
    w0_s2 = f1_0_box[0] + r0_A_cert

    b1_1d = {}
    def add_b1(dt, ac7, bs7):
        if dt < 0: dt, bs7 = -dt, -bs7
        if dt == 0: bs7 = 0
        cur = b1_1d.setdefault(dt, [0, 0]); cur[0] += ac7; cur[1] += bs7
    for gk_v, (m, n, knd) in zip(gc_k, bu.g_specs):
        if gk_v == 0: continue
        sgn = parity_sgn(m * a0 - n * b0); fr = m * q - n * p
        add_b1(fr, -gk_v * 1000 * sgn if knd=='cos' else 0, -gk_v * 1000 * sgn if knd=='sin' else 0)
    add_b1(q, 0, 4 * C2_k * pk0_m * parity_sgn(a0))
    B1_ub_e7 = sum(int_hypot_ceil(v[0], v[1]) for v in b1_1d.values())

    W_l1_s2 = abs(w0_s2) + sum(int_hypot_ceil(v[0], v[1]) for v in w_terms_dict.values())
    Phi0_ub_s2 = (2 * abs(pk0_m) * sum(abs(x) for x in gc_k)) * (S2 // (10 ** 7)) + (4 * C2_k * (pk0_m ** 2)) * (S2 // (10 ** 10))
    hb0_est = w0_s2 - 2 * C2_k * (pk0_m ** 2) * (S2 // (10 ** 10))
    K_U, u0_int, tail_s2 = choose_KU(B1_ub_e7, C2_k, W_l1_s2, Phi0_ub_s2, min(-int(2.50 * S2), hb0_est - int(2.50 * S2)))
    assert B1_ub_e7 <= 2 * u0_int * C2_k * 1000

    T1_T, E1_T, Q2_T, DC_T = es2.trig_env_int_s2(K_U)
    hb_0_box = [w0_s2 - 2 * C2_k * (pk0_m ** 2) * (S2 // (10 ** 10))]
    hb_dict = {}
    for (mt, ng), (ac_w, bs_w) in w_terms_dict.items():
        sgn = parity_sgn(ng * b0)
        add_canon3(hb_dict, hb_0_box, mt + ng * p, 0, ng * K_U, ac_w * sgn, bs_w * sgn)
    for dt, (ac7, bs7) in b1_1d.items():
        for kp, cp_s2 in T1_T:
            unit = cp_s2 // (2 * (10 ** 7))
            add_canon3(hb_dict, hb_0_box, dt, 0,  kp, -bs7 * unit,  ac7 * unit)
            add_canon3(hb_dict, hb_0_box, dt, 0, -kp,  bs7 * unit, -ac7 * unit)
    for kp, cp_s2 in E1_T: add_canon3(hb_dict, hb_0_box, 0, 0, kp, B1_ub_e7 * (cp_s2 // (10 ** 7)), 0)
    for kp, cp_s2 in Q2_T: add_canon3(hb_dict, hb_0_box, 0, 0, kp, -C2_k * (cp_s2 // 10000), 0)

    add_canon3(hb_dict, hb_0_box, 2 * q, 0, 0, 2 * C2_k * (pk0_m ** 2) * (S2 // (10 ** 10)), 0)
    U7_half = S2 // (2 * (10 ** 7))
    s_al = 2 * pk0_m * parity_sgn(a0)
    for gk_v, (m, n, knd) in zip(gc_k, bu.g_specs):
        if gk_v == 0: continue
        sgn = parity_sgn(m * a0 - n * b0); fr = m * q - n * p; cg7 = gk_v * sgn * s_al
        if knd == 'cos':
            add_canon3(hb_dict, hb_0_box, q + fr, 0, 0, 0, cg7 * U7_half)
            add_canon3(hb_dict, hb_0_box, q - fr, 0, 0, 0, cg7 * U7_half)
        else:
            add_canon3(hb_dict, hb_0_box, q - fr, 0, 0,  cg7 * U7_half, 0)
            add_canon3(hb_dict, hb_0_box, q + fr, 0, 0, -cg7 * U7_half, 0)

    MP_th = max([2 * q] + [abs(k[0]) for k in hb_dict.keys()])
    Nth_B = 128 if MP_th <= 24 else 192
    Npsi_B = 192
    sp_HB = np.zeros((Nth_B, Npsi_B), dtype=np.complex128)
    sp_HB[0, 0] = hb_0_box[0] / S2
    for (d1, _, d3), (ac_i, bs_i) in hb_dict.items():
        sp_HB[d1 % Nth_B, d3 % Npsi_B] += 0.5 * (ac_i - 1j * bs_i) / S2
        sp_HB[(-d1) % Nth_B, (-d3) % Npsi_B] += 0.5 * (ac_i + 1j * bs_i) / S2
    HB_base = np.real(np.fft.ifft2(sp_HB)) * (Nth_B * Npsi_B)
    psi_grid = np.linspace(0, 2*np.pi, Npsi_B, endpoint=False)
    dc_grid = sum((cp_s2 / S2) * np.cos(kp * psi_grid) for kp, cp_s2 in DC_T)

    cloc_d = 0; max_psi_1d = None; best_mn = 1e18
    for cl_cand in (0, 3, 6, 10, 15, 25, 45, 80, 140, 250, 450, 800):
        mx = np.max(HB_base + (cl_cand / 10.0) * dc_grid[None, :], axis=1)
        mn = float(np.mean(mx))
        if mn < best_mn:
            best_mn = mn; cloc_d = cl_cand; max_psi_1d = mx
    if cloc_d > 0:
        for kp, cp_s2 in DC_T:
            add_canon3(hb_dict, hb_0_box, 0, 0, kp, cloc_d * (cp_s2 // 10), 0)

    th_B = np.linspace(0, 2*np.pi, Nth_B, endpoint=False)
    p1_sp = [(0, '1')]; p1_cols = [np.ones(Nth_B)]
    for mt in range(1, MP_th + 1):
        p1_sp.append((mt, 'c')); p1_cols.append(np.cos(mt * th_B))
        p1_sp.append((mt, 's')); p1_cols.append(np.sin(mt * th_B))
    B_P1 = np.stack(p1_cols, axis=-1); Np1 = B_P1.shape[1]
    res_P1 = linprog(np.concatenate([[1.0], np.full(2*(Np1-1), 1.5e-4)]),
                     A_ub=np.hstack([-B_P1[:,:1], -B_P1[:,1:], B_P1[:,1:]]),
                     b_ub=-(np.maximum(max_psi_1d, tail_s2 / S2) + 0.0004),
                     bounds=[(None,None)] + [(0.0,None)]*(2*(Np1-1)), method='highs')
    xp = res_P1.x; p1_sol = np.concatenate([[xp[0]], xp[1:Np1] - xp[Np1:]])

    p_terms_dict = {}
    for coeff, (mt, kd) in zip(p1_sol[1:], p1_sp[1:]):
        ci = int(round(float(coeff) * S2))
        if ci == 0: continue
        cur = p_terms_dict.setdefault(mt, [0, 0])
        if kd == 'c': cur[0] += ci
        else: cur[1] += ci

    r0_B_box = [int(round(float(p1_sol[0]) * S2)) - hb_0_box[0]]
    targ_B = {}
    for mt, (ac_p, bs_p) in p_terms_dict.items():
        add_canon3(targ_B, r0_B_box, mt, 0, 0, ac_p, bs_p)
    for (d1, _, d3), (ac_h, bs_h) in hb_dict.items():
        add_canon3(targ_B, r0_B_box, d1, 0, d3, -ac_h, -bs_h)
    targ_B = {k: (v[0], v[1]) for k, v in targ_B.items()}
    r0_B_cert, QrB, QiB = burer_monteiro_sos(r0_B_box[0], targ_B, MP_th, 0, 3 * K_U, target_min_f=0.0004)
    p0_s2 = hb_0_box[0] + r0_B_cert

    p_osc_l1_s2 = sum(int_hypot_ceil(v[0], v[1]) for v in p_terms_dict.values())
    if p0_s2 - p_osc_l1_s2 < tail_s2:
        bump_t = tail_s2 - (p0_s2 - p_osc_l1_s2) + 10
        p0_s2 += bump_t; r0_B_cert += bump_t
        assert fkc.check_kron_fast_exact(MP_th, 0, 3 * K_U, r0_B_cert, targ_B, QrB, QiB, KRON_BASE)[0]

    rhs_41 = [None] * 41
    rhs_41[mode_m] = rhs_d2_ceil(p0_s2, exact_n2g_num_k2(mode_m, gc_k), lam_k)
    gcert = bbt.group_cert_int(es2.qcert_to_float(qcert), a_i, b_i, rhs_41)
    print(f"  [1D cert mode {bu.labels[mode_m]}] MW={MW_th}, MP={MP_th}, K_U={K_U}, cloc_d={cloc_d}, J_A={QrA.shape[1]}, J_B={QrB.shape[1]}, p0={p0_s2/S2:.6f} (LP={p1_sol[0]:.6f}), t={time.time()-t0:.2f}s", flush=True)
    return {
        'kind': '1D', 'mode_m': mode_m, 'MW_th': MW_th, 'MP_th': MP_th,
        'qcert': qcert, 'K_U': K_U, 'cloc_d': cloc_d,
        'w0_s2': w0_s2, 'w_terms': sorted((k[0], k[1], v[0], v[1]) for k, v in w_terms_dict.items()),
        'p0_s2': p0_s2, 'p_terms': sorted((mt, v[0], v[1]) for mt, v in p_terms_dict.items()),
        'QrA': QrA, 'QiA': QiA, 'QrB': QrB, 'QiB': QiB, 'gcert': gcert
    }

if __name__ == '__main__':
    t_start = time.time()
    with open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb') as f:
        dat = pickle.load(f)
    pos_A = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 1.0, 0.0, 0.0)[3]
    pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]

    print("=== Building Branch A2 (a=1, b=1) Certified 2D Certificates ===", flush=True)
    certs_A2 = [build_certified_2d(es2.quantize_cert(e[1], pos_A), 1, 1) for e in dat['A']]
    root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -4_000_000, 4_000_000)
    tree_A2, stats_A2 = bbt.build_kdtree_branch(root_A2, 1, 1, [c['gcert'] for c in certs_A2], max_depth=32)
    print(f"*** BRANCH A2 K-D TREE VERIFIED! stats={stats_A2} ***", flush=True)

    print("=== Building Branch B (a=1, b=0) Certified Pool ===", flush=True)
    def state_margs_of_item(item):
        fc = es2.qcert_to_float(item['qcert'])
        specs = bu.build_compact_basis(np.array([0.0]), fc[0], 1.0, 0.0, fc[1], fc[2])[2]
        lhs = bu.eval_lhs_compact(specs, fc[3], bu.SB, 1.0, 0.0, fc[1], fc[2])
        Ms, Elos, Ehis, pks, hks, Phiks, _ = bu.state_schur_helpers(bu.SB, 1.0, 0.0)
        bvar = 2.0*fc[5]*Elos + 2.0*(fc[5]+fc[6])*(Ehis + (pks - fc[0])**2)
        out = np.full((41, len(bu.SB)), -1e9)
        for mm in range(41):
            r_d2 = item['gcert']['rhs_41_d2'][mm]
            if r_d2 is not None:
                out[mm] = (lhs - bvar) - (r_d2 / D2_BOX)
        return out

    certs_B_pool = []; margs_B_pool = []
    for e in dat['B']:
        if e[0] == '2D':
            it = build_certified_2d(es2.quantize_cert(e[1], pos_B), 1, 0)
        else:
            it = build_certified_1d(es2.quantize_cert(e[2], pos_B), e[1], 1, 0)
        certs_B_pool.append(it)
        margs_B_pool.append(state_margs_of_item(it))

    cbB = np.max(np.stack(margs_B_pool, axis=0), axis=0)
    print(f"Initial certified B pool ({len(certs_B_pool)} certs): gen_min={float(np.min(cbB[0])):+.6f}, all41_min={float(np.min(cbB)):+.6f} (neg={int(np.sum(cbB<0))}, <0.0012={int(np.sum(cbB<0.0012))})", flush=True)

    rng = np.random.default_rng(8080)
    for step in range(18):
        flat_i = int(np.argmin(cbB)); m_i, s_i = divmod(flat_i, cbB.shape[1]); wv = float(cbB[m_i, s_i])
        if wv >= 0.0012:
            break
        if m_i == 0:
            c_raw = bu.opt_cert_for_modes(bu.SB, 1.0, 0.0, s_i, np.array([0]), rng)
            it = build_certified_2d(es2.quantize_cert(c_raw, pos_B), 1, 0)
            mg = state_margs_of_item(it)
            certs_B_pool.append(it); margs_B_pool.append(mg); cbB = np.maximum(cbB, mg)
        else:
            c_raw = pol.opt_1d_orbit72(bu.SB, 1.0, 0.0, s_i, m_i, rng)
            qc = es2.quantize_cert(c_raw, pos_B)
            it1 = build_certified_1d(qc, m_i, 1, 0); mg1 = state_margs_of_item(it1)
            certs_B_pool.append(it1); margs_B_pool.append(mg1); cbB = np.maximum(cbB, mg1)
            pm, qm, a0m, b0m = bu.labels[m_i]
            m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
            if m_part != m_i:
                it2 = build_certified_1d(qc, m_part, 1, 0); mg2 = state_margs_of_item(it2)
                certs_B_pool.append(it2); margs_B_pool.append(mg2); cbB = np.maximum(cbB, mg2)
        print(f"  [B polish {step}] mode={bu.labels[m_i]} s_i={s_i} old={wv:+.6f} -> global min={float(np.min(cbB)):+.6f}", flush=True)

    rem = list(range(len(certs_B_pool))); keep = []; cb_p = np.full_like(cbB, -1e9)
    prune_thr = max(0.0009, float(np.min(cbB)) - 0.0001)
    while float(np.min(cb_p)) < prune_thr and rem:
        best_j = max(rem, key=lambda j: (
            -int(np.sum(np.maximum(cb_p, margs_B_pool[j]) < prune_thr)),
            float(np.min(np.maximum(cb_p, margs_B_pool[j])))
        ))
        keep.append(best_j); rem.remove(best_j); cb_p = np.maximum(cb_p, margs_B_pool[best_j])
    certs_B = [certs_B_pool[j] for j in keep]
    print(f"PRUNED CERTIFIED B: {len(certs_B)} certs (min={float(np.min(cb_p)):+.6f})", flush=True)

    root_B = (1_280_776, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -4_000_000, 4_000_000)
    tree_B, stats_B = bbt.build_kdtree_branch(root_B, 1, 0, [c['gcert'] for c in certs_B], max_depth=36)
    print(f"*** BRANCH B K-D TREE VERIFIED! stats={stats_B} ***", flush=True)

    with open('/tmp/final_verified_bundle_w1e4a.pkl', 'wb') as f:
        pickle.dump({
            'certs_A2': certs_A2, 'tree_A2': tree_A2, 'root_A2': root_A2, 'stats_A2': stats_A2,
            'certs_B': certs_B, 'tree_B': tree_B, 'root_B': root_B, 'stats_B': stats_B
        }, f)
    print(f"ALL DONE AND SAVED /tmp/final_verified_bundle_w1e4a.pkl in {time.time()-t_start:.1f}s!", flush=True)
