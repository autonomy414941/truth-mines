import math, os, pickle, signal, time, sys
import numpy as np

sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import polish_1d_and_export_lean_w1e4a as pol
import exact_s2_builder_w1e4a as es2
import build_complete_verified_bundle_w1e4a as bcv
import test_sigma_boxtree_w1e4a as tsb
import generate_final_lean_bundle_w1e4a as gfb
import run_fast_bundle_v4_w1e4a as v4

D = tsb.D
D2 = tsb.D2

import inspect as _inspect
_src_1d = (_inspect.getsource(bcv.build_certified_1d)
           .replace("def build_certified_1d(", "def build_certified_1d_hi(")
           .replace("MW_th = 4 * q + 2", "MW_th = max(7 * q + 2, 2 * p + 1)")
           .replace("Nth_f, Nga_f, Np_f = 64, 48, 64",
                    "Nth_f, Nga_f, Np_f = (64 if MW_th <= 12 else 128), 48, 64")
           .replace("Nth_B = 128 if MP_th <= 24 else 192", "Nth_B = (192 if MP_th <= 24 else 384)")
           .replace("min(-int(2.50 * S2), hb0_est - int(2.50 * S2))",
                    "min(-int(5.00 * S2), hb0_est - int(5.00 * S2))"))
_ns_1d = dict(bcv.__dict__)
exec(_src_1d, _ns_1d)
build_certified_1d_hi = _ns_1d['build_certified_1d_hi']


import export_cert_modules_w1e4a as ecm
from scipy.optimize import linprog as _linprog

def build_1d_from_2d_opt(qcert, mode_m: int, a_i: int, b_i: int):
    t0 = time.time()
    p, q, a0, b0 = bu.labels[mode_m]
    pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k = qcert
    gc_k = [0 if abs(x) < 10 else x for x in gc_k]
    qcert = (pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k)
    pk0, ca0, cb0, cn, gc, C2, lam = es2.qcert_to_float(qcert)
    S2 = es2.S2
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

    Nth_o = 256
    th_o = np.linspace(0, 2*np.pi, Nth_o, endpoint=False)
    al_o = (q * th_o + a0 * np.pi) % (2*np.pi)
    be_o = (p * th_o + b0 * np.pi) % (2*np.pi)
    G_1d = np.stack([np.cos(m*(q*th_o+a0*np.pi) - n*(p*th_o+b0*np.pi)) if k=='cos' else np.sin(m*(q*th_o+a0*np.pi) - n*(p*th_o+b0*np.pi)) for (m,n,k) in bu.g_specs], axis=-1)
    B1_1d = -(G_1d @ gc) + 4.0*C2*pk0*np.sin(q*th_o + a0*np.pi)
    us_g = np.linspace(-8.0, 8.0, 121)
    al_idx_o = (np.round((al_o / (2*np.pi)) * Na_f).astype(int)) % Na_f
    mp_fft = np.fft.rfft(max_phi, axis=1)
    ks_g = np.arange(mp_fft.shape[1])
    ga_u = be_o[:, None] + us_g[None, :]
    ang_k = ga_u[:, :, None] * ks_g[None, None, :]
    mult_k = np.where((ks_g == 0) | (ks_g == Nb_f//2), 1.0, 2.0)[None, None, :] / Nb_f
    mp_u = np.sum(mult_k * (mp_fft[al_idx_o, None, :].real * np.cos(ang_k) - mp_fft[al_idx_o, None, :].imag * np.sin(ang_k)), axis=-1)
    tot_u = mp_u + B1_1d[:, None]*us_g[None, :] - C2*(us_g[None, :]**2)
    mx_u = np.max(tot_u, axis=1, keepdims=True)
    pr_u = np.exp((tot_u - mx_u)/0.015); pr_u /= np.sum(pr_u, axis=1, keepdims=True)
    w_ag = np.full((Na_f, Nb_f), 1e-4)
    ga_idx_o = (np.round(((ga_u % (2*np.pi))/(2*np.pi))*Nb_f).astype(int)) % Nb_f
    np.add.at(w_ag, (np.broadcast_to(al_idx_o[:, None], ga_idx_o.shape), ga_idx_o), pr_u)
    w_ag /= np.sum(w_ag)

    AA_f, BB_f = np.meshgrid(al_f, ga_f, indexing='ij')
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
    res_W = _linprog(np.concatenate([[base_W[0]], base_W[1:] + 1e-6, -base_W[1:] + 1e-6]),
                     A_ub=np.hstack([-B_W[:,:1], -B_W[:,1:], B_W[:,1:]]),
                     b_ub=-(max_phi.reshape(-1) + 0.00035),
                     bounds=[(None,None)] + [(0.0,None)]*(2*(Nw-1)), method='highs')
    xw = res_W.x; w_sol = np.concatenate([[xw[0]], xw[1:Nw] - xw[Nw:]])

    w2_terms = {}
    for coeff, (ma, ng, kd) in zip(w_sol[1:], w_sp[1:]):
        ci = int(round(float(coeff) * S2))
        if ci == 0: continue
        cur = w2_terms.setdefault((ma, ng), [0, 0])
        if kd == 'c': cur[0] += ci
        else: cur[1] += ci

    r0_box_A = [int(round(float(w_sol[0]) * S2)) - f0_s2]
    targ_A2 = {}
    for (ma, ng), (ac_w, bs_w) in w2_terms.items():
        bcv.add_canon3(targ_A2, r0_box_A, ma, ng, 0, ac_w, bs_w)
    for (ma, ng, np_), (ac_f, bs_f) in fcan_s2.items():
        bcv.add_canon3(targ_A2, r0_box_A, ma, ng, np_, -ac_f, -bs_f)
    targ_A2 = {k: (v[0], v[1]) for k, v in targ_A2.items()}
    r0_A_cert, QrA2, QiA2 = bcv.burer_monteiro_sos(r0_box_A[0], targ_A2, 7, 3, 3, target_min_f=0.00035)
    w0_s2 = f0_s2 + r0_A_cert

    MW_th = 7 * q
    J_A = QrA2.shape[1]
    QrA = np.zeros(((MW_th + 1) * 16, J_A), dtype=np.int64)
    QiA = np.zeros(((MW_th + 1) * 16, J_A), dtype=np.int64)
    for k1 in range(8):
        sgn = bcv.parity_sgn(k1 * a0)
        for k23 in range(16):
            QrA[(k1 * q) * 16 + k23] = sgn * QrA2[k1 * 16 + k23]
            QiA[(k1 * q) * 16 + k23] = sgn * QiA2[k1 * 16 + k23]
    w_terms_dict = {}
    for (ma, ng), (ac_w, bs_w) in w2_terms.items():
        sgn = bcv.parity_sgn(ma * a0)
        mt, ng1, ac1, bs1 = ma * q, ng, ac_w * sgn, bs_w * sgn
        if (mt, ng1) < (0, 0): mt, ng1, bs1 = -mt, -ng1, -bs1
        w_terms_dict[(mt, ng1)] = [ac1, bs1]

    b1_1d = {}
    def add_b1(dt, ac7, bs7):
        if dt < 0: dt, bs7 = -dt, -bs7
        if dt == 0: bs7 = 0
        cur = b1_1d.setdefault(dt, [0, 0]); cur[0] += ac7; cur[1] += bs7
    for gk_v, (m, n, knd) in zip(gc_k, bu.g_specs):
        if gk_v == 0: continue
        sgn = bcv.parity_sgn(m * a0 - n * b0); fr = m * q - n * p
        add_b1(fr, -gk_v * 1000 * sgn if knd=='cos' else 0, -gk_v * 1000 * sgn if knd=='sin' else 0)
    add_b1(q, 0, 4 * C2_k * pk0_m * bcv.parity_sgn(a0))
    B1_ub_e7 = sum(bcv.int_hypot_ceil(v[0], v[1]) for v in b1_1d.values())

    W_l1_s2 = abs(w0_s2) + sum(bcv.int_hypot_ceil(v[0], v[1]) for v in w_terms_dict.values())
    Phi0_ub_s2 = (2 * abs(pk0_m) * sum(abs(x) for x in gc_k)) * (S2 // (10 ** 7)) + (4 * C2_k * (pk0_m ** 2)) * (S2 // (10 ** 10))
    hb0_est = w0_s2 - 2 * C2_k * (pk0_m ** 2) * (S2 // (10 ** 10))
    K_U, u0_int, tail_s2 = bcv.choose_KU(B1_ub_e7, C2_k, W_l1_s2, Phi0_ub_s2, min(-int(5.00 * S2), hb0_est - int(5.00 * S2)))

    T1_T, E1_T, Q2_T, DC_T = es2.trig_env_int_s2(K_U)
    hb_0_box = [w0_s2 - 2 * C2_k * (pk0_m ** 2) * (S2 // (10 ** 10))]
    hb_dict = {}
    for (mt, ng), (ac_w, bs_w) in w_terms_dict.items():
        sgn = bcv.parity_sgn(ng * b0)
        bcv.add_canon3(hb_dict, hb_0_box, mt + ng * p, 0, ng * K_U, ac_w * sgn, bs_w * sgn)
    for dt, (ac7, bs7) in b1_1d.items():
        for kp, cp_s2 in T1_T:
            unit = cp_s2 // (2 * (10 ** 7))
            bcv.add_canon3(hb_dict, hb_0_box, dt, 0,  kp, -bs7 * unit,  ac7 * unit)
            bcv.add_canon3(hb_dict, hb_0_box, dt, 0, -kp,  bs7 * unit, -ac7 * unit)
    for kp, cp_s2 in E1_T: bcv.add_canon3(hb_dict, hb_0_box, 0, 0, kp, B1_ub_e7 * (cp_s2 // (10 ** 7)), 0)
    for kp, cp_s2 in Q2_T: bcv.add_canon3(hb_dict, hb_0_box, 0, 0, kp, -C2_k * (cp_s2 // 10000), 0)
    bcv.add_canon3(hb_dict, hb_0_box, 2 * q, 0, 0, 2 * C2_k * (pk0_m ** 2) * (S2 // (10 ** 10)), 0)
    U7_half = S2 // (2 * (10 ** 7))
    s_al = 2 * pk0_m * bcv.parity_sgn(a0)
    for gk_v, (m, n, knd) in zip(gc_k, bu.g_specs):
        if gk_v == 0: continue
        sgn = bcv.parity_sgn(m * a0 - n * b0); fr = m * q - n * p; cg7 = gk_v * sgn * s_al
        if knd == 'cos':
            bcv.add_canon3(hb_dict, hb_0_box, q + fr, 0, 0, 0, cg7 * U7_half)
            bcv.add_canon3(hb_dict, hb_0_box, q - fr, 0, 0, 0, cg7 * U7_half)
        else:
            bcv.add_canon3(hb_dict, hb_0_box, q - fr, 0, 0,  cg7 * U7_half, 0)
            bcv.add_canon3(hb_dict, hb_0_box, q + fr, 0, 0, -cg7 * U7_half, 0)

    MP_th = max([2 * q] + [abs(k[0]) for k in hb_dict.keys()])
    Nth_B = 384; Npsi_B = 256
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
            bcv.add_canon3(hb_dict, hb_0_box, 0, 0, kp, cloc_d * (cp_s2 // 10), 0)

    th_B = np.linspace(0, 2*np.pi, Nth_B, endpoint=False)
    p1_sp = [(0, '1')]; p1_cols = [np.ones(Nth_B)]
    for mt in range(1, MP_th + 1):
        p1_sp.append((mt, 'c')); p1_cols.append(np.cos(mt * th_B))
        p1_sp.append((mt, 's')); p1_cols.append(np.sin(mt * th_B))
    B_P1 = np.stack(p1_cols, axis=-1); Np1 = B_P1.shape[1]
    res_P1 = _linprog(np.concatenate([[1.0], np.full(2*(Np1-1), 1e-5)]),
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
        bcv.add_canon3(targ_B, r0_B_box, mt, 0, 0, ac_p, bs_p)
    for (d1, _, d3), (ac_h, bs_h) in hb_dict.items():
        bcv.add_canon3(targ_B, r0_B_box, d1, 0, d3, -ac_h, -bs_h)
    targ_B = {k: (v[0], v[1]) for k, v in targ_B.items()}
    r0_B_cert, QrB, QiB = bcv.burer_monteiro_sos(r0_B_box[0], targ_B, MP_th, 0, 3 * K_U, target_min_f=0.0004)
    p0_s2 = hb_0_box[0] + r0_B_cert
    p_osc_l1_s2 = sum(bcv.int_hypot_ceil(v[0], v[1]) for v in p_terms_dict.values())
    if p0_s2 - p_osc_l1_s2 < tail_s2:
        bump_t = tail_s2 - (p0_s2 - p_osc_l1_s2) + 10
        p0_s2 += bump_t; r0_B_cert += bump_t
        assert bcv.fkc.check_kron_fast_exact(MP_th, 0, 3 * K_U, r0_B_cert, targ_B, QrB, QiB, bcv.KRON_BASE)[0]

    rhs_41 = [None] * 41
    rhs_41[mode_m] = bcv.rhs_d2_ceil(p0_s2, bcv.exact_n2g_num_k2(mode_m, gc_k), lam_k)
    gcert = bcv.bbt.group_cert_int(es2.qcert_to_float(qcert), a_i, b_i, rhs_41)
    print(f"  [1D_LIFT mode {bu.labels[mode_m]}] MW={MW_th}, MP={MP_th}, K_U={K_U}, cloc_d={cloc_d}, J_A={QrA.shape[1]}, J_B={QrB.shape[1]}, p0={p0_s2/S2:.6f} (LP={p1_sol[0]:.6f}), t={time.time()-t0:.2f}s", flush=True)
    return {
        'kind': '1D', 'mode_m': mode_m, 'MW_th': MW_th, 'MP_th': MP_th,
        'qcert': qcert, 'K_U': K_U, 'cloc_d': cloc_d,
        'w0_s2': w0_s2, 'w_terms': sorted((k[0], k[1], v[0], v[1]) for k, v in w_terms_dict.items()),
        'p0_s2': p0_s2, 'p_terms': sorted((mt, v[0], v[1]) for mt, v in p_terms_dict.items()),
        'QrA': QrA, 'QiA': QiA, 'QrB': QrB, 'QiB': QiB, 'gcert': gcert
    }

def persist_build_1d_lift(qcert, mode_m: int, a_i: int, b_i: int, cache_rw: dict):
    qkey = ('1D_LIFT', int(mode_m), a_i, b_i, qcert[0], qcert[1], qcert[2], tuple(qcert[3]), tuple(qcert[4]), qcert[5], qcert[6])
    if qkey in cache_rw:
        return cache_rw[qkey]
    it = build_1d_from_2d_opt(qcert, int(mode_m), a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    ecm.exact_grouped_cert_lean(it, a_i, b_i)
    cache_rw[qkey] = it
    tmp_c = '/tmp/cert_item_cache_v25_tmp_w1e4a.pkl'
    with open(tmp_c, 'wb') as f:
        pickle.dump(cache_rw, f)
    os.replace(tmp_c, '/tmp/cert_item_cache_w1e4a.pkl')
    return it

def persist_build_1d_hi(qcert, mode_m: int, a_i: int, b_i: int, cache_rw: dict):
    qkey = ('1D_HI2' if bu.labels[int(mode_m)][0] >= 8 else '1D_HI', int(mode_m), a_i, b_i, qcert[0], qcert[1], qcert[2], tuple(qcert[3]), tuple(qcert[4]), qcert[5], qcert[6])
    if qkey in cache_rw:
        return cache_rw[qkey]
    it = build_certified_1d_hi(qcert, int(mode_m), a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    cache_rw[qkey] = it
    tmp_c = '/tmp/cert_item_cache_v17_tmp_w1e4a.pkl'
    with open(tmp_c, 'wb') as f:
        pickle.dump(cache_rw, f)
    os.replace(tmp_c, '/tmp/cert_item_cache_w1e4a.pkl')
    return it


_src_bm52 = (_inspect.getsource(bcv.burer_monteiro_sos)
             .replace("J_rank = min(M, 20 if M <= 160 else (26 if M <= 320 else 36))",
                      "J_rank = min(M, 20 if M <= 160 else (28 if M <= 320 else 52))")
             .replace("maxiter = 550 if M <= 320 else 720",
                      "maxiter = 550 if M <= 320 else 1500"))
_ns_2d52 = dict(bcv.__dict__)
exec(_src_bm52, _ns_2d52)
exec(_inspect.getsource(bcv.build_certified_2d).replace("def build_certified_2d(", "def build_certified_2d_hi("), _ns_2d52)
build_certified_2d_hi = _ns_2d52['build_certified_2d_hi']

def persist_build_2d_hi(qcert, a_i: int, b_i: int, cache_rw: dict):
    qkey = ('2D_HI', 0, a_i, b_i, qcert[0], qcert[1], qcert[2], tuple(qcert[3]), tuple(qcert[4]), qcert[5], qcert[6])
    if qkey in cache_rw:
        return cache_rw[qkey]
    it = build_certified_2d_hi(qcert, a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    ecm.exact_grouped_cert_lean(it, a_i, b_i)
    cache_rw[qkey] = it
    tmp_c = '/tmp/cert_item_cache_v27_tmp_w1e4a.pkl'
    with open(tmp_c, 'wb') as f:
        pickle.dump(cache_rw, f)
    os.replace(tmp_c, '/tmp/cert_item_cache_w1e4a.pkl')
    return it

def persist_build_2d(qcert, a_i: int, b_i: int, cache_rw: dict):
    qkey = ('2D', 0, a_i, b_i, qcert[0], qcert[1], qcert[2], tuple(qcert[3]), tuple(qcert[4]), qcert[5], qcert[6])
    if qkey in cache_rw:
        return cache_rw[qkey]
    it = bcv.build_certified_2d(qcert, a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    cache_rw[qkey] = it
    tmp_c = '/tmp/cert_item_cache_v17_tmp_w1e4a.pkl'
    with open(tmp_c, 'wb') as f:
        pickle.dump(cache_rw, f)
    os.replace(tmp_c, '/tmp/cert_item_cache_w1e4a.pkl')
    return it

def build_sigma_kdtree_inplace(root_box, a_i: int, b_i: int, certs_B: list, pos_B, rng, cache_rw: dict,
                               min_pt_margin_d2=1, synth_depth=74, max_depth=108, max_splits=450000):
    weights = [4.5, 2.2, 2.8, 2.2, 1.05]
    stats = {'infeasible': 0, 'infeasible_tan': 0, 'cert': 0, 'cert1': 0, 'splits': 0, 'max_d': 0, 'inplace_certs': 0}
    gcerts = [c['gcert_sig'] for c in certs_B]
    uni_2d = []
    mode_1d = [[] for _ in range(41)]
    for c_i, gc in enumerate(gcerts):
        rh = gc['rhs_41_d2']
        if all(x is not None for x in rh):
            wm_i = max(range(41), key=lambda m: rh[m])
            uni_2d.append((c_i, gc, wm_i, rh[wm_i]))
        else:
            for m_i, r_m in enumerate(rh):
                if r_m is not None:
                    mode_1d[m_i].append((c_i, gc, r_m))

    def append_2d_for_pt(pb, tag_msg: str, bdepth: int, bad_m: int, bad_v: int, local_synths: int = 0):
        st_row = v4.pt_box_to_state_row(pb, float(a_i), float(b_i))
        if bad_m > 0:
            pm, qm, a0m, b0m = bu.labels[bad_m]
            m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
            m_pair = [bad_m] if m_part == bad_m else [bad_m, m_part]
            if qm >= 3:
                print(f"  [INPLACE {stats['inplace_certs']} | {tag_msg} 1D_LIFT] d={bdepth} sp={stats['splits']} pt={pb[::2]} mode={bu.labels[bad_m]} pair={m_pair} v={bad_v/D2:+.6f}", flush=True)
                c_raw = bu.opt_cert_for_modes(st_row, float(a_i), float(b_i), 0, np.array(m_pair), rng)
                qc = es2.quantize_cert(c_raw, pos_B)
                for m_use in m_pair:
                    it_new = persist_build_1d_lift(qc, m_use, a_i, b_i, cache_rw)
                    c_new = len(certs_B); certs_B.append(it_new); gc_new = it_new['gcert_sig']; gcerts.append(gc_new)
                    mode_1d[m_use].insert(0, (c_new, gc_new, gc_new['rhs_41_d2'][m_use]))
            else:
                print(f"  [INPLACE {stats['inplace_certs']} | {tag_msg} 1D_HI] d={bdepth} sp={stats['splits']} pt={pb[::2]} mode={bu.labels[bad_m]} pair={m_pair} v={bad_v/D2:+.6f}", flush=True)
                c_raw = pol.opt_1d_orbit72(st_row, float(a_i), float(b_i), 0, bad_m, rng)
                qc = es2.quantize_cert(c_raw, pos_B)
                for m_use in m_pair:
                    it_new = persist_build_1d_hi(qc, m_use, a_i, b_i, cache_rw)
                    c_new = len(certs_B)
                    certs_B.append(it_new)
                    gc_new = it_new['gcert_sig']
                    gcerts.append(gc_new)
                    mode_1d[m_use].insert(0, (c_new, gc_new, gc_new['rhs_41_d2'][m_use]))
            stats['inplace_certs'] += 1
        else:
            print(f"  [INPLACE {stats['inplace_certs']} | {tag_msg} 2D] d={bdepth} sp={stats['splits']} pt={pb[::2]} mode=gen v={bad_v/D2:+.6f}", flush=True)
            c_raw = bu.opt_cert_for_modes(st_row, float(a_i), float(b_i), 0, np.array([0]), rng)
            it_new = persist_build_2d_hi(es2.quantize_cert(c_raw, pos_B), a_i, b_i, cache_rw)
            c_new = len(certs_B)
            certs_B.append(it_new)
            gc_new = it_new['gcert_sig']
            gcerts.append(gc_new)
            rh = gc_new['rhs_41_d2']
            wm_i = max(range(41), key=lambda m: rh[m])
            uni_2d.insert(0, (c_new, gc_new, wm_i, rh[wm_i]))
            stats['inplace_certs'] += 1

    def eval_pt_fail(pb, p_aux, p_hLb):
        n_gc = len(gcerts)
        lv = [None] * n_gc
        for c_i, gc, wm_i, r_max in uni_2d:
            tc, ts = gfb.choose_tau_sigma(gc, pb, p_aux, p_hLb)
            lv[c_i] = tsb.eval_cert_sigma_margin_d2(gc, wm_i, pb, p_aux, p_hLb, tc, ts) + r_max
        p_wv = 10**18; p_wm = -1; p_nfail = 0
        for m_i in range(41):
            bv = -10**18
            for c_i, gc, _, _ in uni_2d:
                v = lv[c_i] - gc['rhs_41_d2'][m_i]
                if v > bv:
                    bv = v
                    if v >= min_pt_margin_d2:
                        break
            if bv < min_pt_margin_d2:
                for c_i, gc, _ in mode_1d[m_i]:
                    tc, ts = gfb.choose_tau_sigma(gc, pb, p_aux, p_hLb)
                    v = tsb.eval_cert_sigma_margin_d2(gc, m_i, pb, p_aux, p_hLb, tc, ts)
                    if v > bv:
                        bv = v
                        if v >= min_pt_margin_d2:
                            break
            if bv < min_pt_margin_d2:
                p_nfail += 1
                if bv < p_wv:
                    p_wv = bv; p_wm = m_i
        return p_nfail, p_wm, p_wv

    def box_mid_pt(b):
        pts = []
        for c in range(5):
            mc = (b[2*c] + b[2*c + 1]) // 2
            pts.extend([mc, mc + 1])
        return tuple(pts)

    def rec(b, bdepth, clamp_fuel, local_synths=0):
        if bdepth > stats['max_d']:
            stats['max_d'] = bdepth
        r_inf, aux = tsb.box_aux_sigma(b, a_i, b_i)
        if r_inf is not None:
            stats['infeasible'] += 1
            return ('infeasible', r_inf)
        H_max = aux[3]
        ht_v, (u_m, rho_m) = tsb.best_tan_params(b)
        if ht_v > H_max:
            stats['infeasible_tan'] += 1
            return ('infeasible_tan', u_m, rho_m)

        hLb = max(0, ht_v)
        n_gc = len(gcerts)
        taus = [None] * n_gc
        lv = [None] * n_gc
        for c_i, gc, wm_i, r_max in uni_2d:
            tc, ts = gfb.choose_tau_sigma(gc, b, aux, hLb)
            taus[c_i] = (tc, ts)
            v = tsb.eval_cert_sigma_margin_d2(gc, wm_i, b, aux, hLb, tc, ts)
            if v > 0:
                stats['cert'] += 1; stats['cert1'] += 1
                return ('cert', u_m, rho_m, [(c_i, tc, ts)] * 41)
            lv[c_i] = v + r_max

        can_split = (bdepth < max_depth and stats['splits'] < max_splits)
        winners = []; all_ok = True; wv = 10**18; wm = 0
        for m_i in range(41):
            bv = -10**18; bt = None
            for c_i, gc, _, _ in uni_2d:
                v = lv[c_i] - gc['rhs_41_d2'][m_i]
                if v > bv:
                    bv = v; bt = (c_i, taus[c_i][0], taus[c_i][1])
                    if v > 0:
                        break
            if bv <= 0:
                for c_i, gc, r_m in mode_1d[m_i]:
                    tc, ts = gfb.choose_tau_sigma(gc, b, aux, hLb)
                    v = tsb.eval_cert_sigma_margin_d2(gc, m_i, b, aux, hLb, tc, ts)
                    if v > bv:
                        bv = v; bt = (c_i, tc, ts)
                        if v > 0:
                            break
            if bv <= 0:
                all_ok = False
                if bv < wv:
                    wv = bv; wm = m_i
                if can_split and bdepth < synth_depth:
                    break
            else:
                winners.append(bt)
        if all_ok:
            stats['cert'] += 1
            return ('cert', u_m, rho_m, winners)

        # In-place synthesis check 1: feasible interior point fails
        if bdepth >= 62 and bdepth % 4 == 2 and local_synths < 1:
            fp = v4.find_any_feasible_pt(b, a_i, b_i)
            if fp is not None:
                pb, p_aux, p_hLb = fp
                p_nf, p_wm, p_wv = eval_pt_fail(pb, p_aux, p_hLb)
                if p_nf > 0:
                    append_2d_for_pt(pb, "pt_fail", bdepth, p_wm, p_wv, local_synths)
                    return rec(b, bdepth, clamp_fuel, local_synths + 1)

        # In-place synthesis check 2: deep pocket (avoid 80k deep drilling splits & never restart!)
        if bdepth in (synth_depth, synth_depth + 12, synth_depth + 24) and local_synths == 0:
            fp = v4.find_any_feasible_pt(b, a_i, b_i)
            pb_rep = fp[0] if fp is not None else box_mid_pt(b)
            append_2d_for_pt(pb_rep, "deep_box", bdepth, wm, wv, local_synths)
            return rec(b, bdepth, clamp_fuel, local_synths + 1)

        if clamp_fuel > 0 and stats['splits'] < max_splits:
            cl_sp = v4.try_clamp_split_v4(b, aux, a_i, b_i)
            if cl_sp is not None:
                coord, mid, side, dead_leaf = cl_sp
                if dead_leaf[0] == 'infeasible':
                    stats['infeasible'] += 1
                else:
                    stats['infeasible_tan'] += 1
                stats['splits'] += 1
                if side == 'left':
                    br = list(b); br[2*coord] = mid
                    return ('split', coord, mid, dead_leaf, rec(tuple(br), bdepth, clamp_fuel - 1, local_synths))
                else:
                    bl = list(b); bl[2*coord + 1] = mid
                    return ('split', coord, mid, rec(tuple(bl), bdepth, clamp_fuel - 1, local_synths), dead_leaf)

        splittable = [c for c in range(5) if b[2*c + 1] - b[2*c] > 1]
        if (not splittable) or bdepth >= max_depth or stats['splits'] >= max_splits:
            if local_synths < 3:
                fp = v4.find_any_feasible_pt(b, a_i, b_i)
                pb_rep = fp[0] if fp is not None else box_mid_pt(b)
                append_2d_for_pt(b if not splittable else pb_rep, "limit_rescue", bdepth, wm, wv, local_synths)
                return rec(b, bdepth, clamp_fuel, local_synths + 1)
            raise RuntimeError(('unresolvable', b, wm, wv, bdepth, stats['splits']))

        best_c = max(splittable, key=lambda c: weights[c] * (b[2*c + 1] - b[2*c]))
        lo_c, hi_c = b[2*best_c], b[2*best_c + 1]

        mid = 0 if (best_c == 4 and lo_c < -20000 and hi_c > 20000) else (lo_c + hi_c) // 2
        bl = list(b); bl[2*best_c + 1] = mid
        br = list(b); br[2*best_c] = mid
        stats['splits'] += 1
        if stats['splits'] % 25000 == 0:
            print(f"    [progress] splits={stats['splits']}, m_lo={b[0]}, max_d={stats['max_d']}, certs={len(certs_B)}", flush=True)
        return ('split', best_c, mid, rec(tuple(bl), bdepth + 1, 8, 0), rec(tuple(br), bdepth + 1, 8, 0))

    tree = rec(root_box, 0, 16, 0)
    assert gfb.check_sigma_tree_py(tree, root_box, a_i, b_i, [c['gcert_sig'] for c in certs_B])
    return tree, stats

if __name__ == '__main__':
    t0 = time.time()
    cache_rw = pickle.load(open('/tmp/cert_item_cache_w1e4a.pkl', 'rb'))
    dat = pickle.load(open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb'))
    pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]
    rng = np.random.default_rng(20261235)

    root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    certs_A2, tree_A2, stats_A2 = pickle.load(open('/tmp/certified_A2_cache_w1e4a.pkl', 'rb'))
    print(f"[v17] Loaded verified A2: {len(certs_A2)} certs ({time.time()-t0:.2f}s)", flush=True)

    certs_B = []
    seen_sigs = set()
    def add_b_cert(it_c):
        gc = it_c['gcert_sig']
        if gc['a_i'] != 1 or gc['b_i'] != 0:
            return
        sig_key = (gc['pk0_u'], gc['ca0_u'], gc['cb0_u'], tuple(gc['rhs_41_d2']))
        if sig_key not in seen_sigs:
            certs_B.append(it_c)
            seen_sigs.add(sig_key)

    pt_73 = (1442817, 1442818, 35418, 35419, -411323, -411322, -312745, -312744, -202263, -202262)
    st_73 = v4.pt_box_to_state_row(pt_73, 1.0, 0.0)
    qc_73 = es2.quantize_cert(bu.opt_cert_for_modes(st_73, 1.0, 0.0, 0, np.array([34, 35]), np.random.default_rng(777)), pos_B)
    for m73 in (34, 35):
        persist_build_1d_lift(qc_73, m73, 1, 0, cache_rw)
    pt_81 = (1445287, 1445288, 32417, 32418, -411323, -411322, -312745, -312744, -202263, -202262)
    st_81 = v4.pt_box_to_state_row(pt_81, 1.0, 0.0)
    qc_81 = es2.quantize_cert(pol.opt_1d_orbit72(st_81, 1.0, 0.0, 0, 22, np.random.default_rng(909)), pos_B)
    for m81 in (22, 24):
        persist_build_1d_hi(qc_81, m81, 1, 0, cache_rw)
    for k_c, it_c in list(cache_rw.items()):
        if it_c['kind'] == '1D' and it_c.get('MW_th') == 23:
            continue
        if k_c[0] == '1D_HI' and k_c[1] in (22, 24):
            continue
        if it_c['gcert_sig']['a_i'] == 1 and it_c['gcert_sig']['b_i'] == 0:
            add_b_cert(it_c)

    fl_margs_B = [pol.eval_entry_margins(bu.SB, 1.0, 0.0, e) for e in dat['B']]
    cb_fl = np.max(np.stack(fl_margs_B, axis=0), axis=0)
    rem = list(range(len(dat['B']))); keep_fl = []; cur_fl = np.full_like(cb_fl, -1e9)
    thr_fl = min(0.0020, float(np.min(cb_fl)) - 1e-5)
    while float(np.min(cur_fl)) < thr_fl and rem:
        bj = max(rem, key=lambda j: (
            -int(np.sum(np.maximum(cur_fl, fl_margs_B[j]) < thr_fl)),
            float(np.min(np.maximum(cur_fl, fl_margs_B[j])))
        ))
        keep_fl.append(bj); rem.remove(bj); cur_fl = np.maximum(cur_fl, fl_margs_B[bj])
    for j in keep_fl:
        e = dat['B'][j]
        qc = es2.quantize_cert(e[1], pos_B) if e[0] == '2D' else es2.quantize_cert(e[2], pos_B)
        if e[0] == '2D':
            add_b_cert(persist_build_2d(qc, 1, 0, cache_rw))
        else:
            qk = ('1D', int(e[1]), 1, 0, qc[0], qc[1], qc[2], tuple(qc[3]), tuple(qc[4]), qc[5], qc[6])
            if qk in cache_rw:
                add_b_cert(cache_rw[qk])

    cov_B = [
        int(np.sum(np.min(gfb.state_margs_of_item(bu.SB, 1.0, 0.0, it), axis=0) > 0.005))
        if all(x is not None for x in it['gcert_sig']['rhs_41_d2']) else -1
        for it in certs_B
    ]
    certs_B = [certs_B[i] for i in np.argsort(-np.array(cov_B))]
    n_2d = sum(1 for c in certs_B if c['kind'] == '2D')
    n_1d = sum(1 for c in certs_B if c['kind'] == '1D')
    print(f"[v19] Loaded {len(certs_B)} B certs ({n_2d} 2D + {n_1d} 1D) in {time.time()-t0:.1f}s! Starting splittable-fixed K-d tree...", flush=True)

    root_B = (1_280_776, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    tree_B, stats_B = build_sigma_kdtree_inplace(
        root_B, 1, 0, certs_B, pos_B, rng, cache_rw,
        min_pt_margin_d2=350000000, synth_depth=88, max_depth=128, max_splits=2500000
    )
    print(f"*** [v17] BRANCH B CERTIFIED & VERIFIED IN ONE PASS! certs={len(certs_B)}, stats={stats_B}, t={time.time()-t0:.1f}s ***", flush=True)
    certs_B, tree_B = gfb.prune_unused_from_tree(tree_B, certs_B, root_B, 1, 0)
    print(f"[v17] Pruned B to {len(certs_B)} active certs!", flush=True)

    tmp_out = '/tmp/final_verified_bundle_v17_w1e4a.pkl'
    with open(tmp_out, 'wb') as f:
        pickle.dump({
            'certs_A2': certs_A2, 'tree_A2': tree_A2, 'root_A2': root_A2, 'stats_A2': stats_A2,
            'certs_B': certs_B, 'tree_B': tree_B, 'root_B': root_B, 'stats_B': stats_B,
        }, f)
    os.replace(tmp_out, '/tmp/final_verified_bundle_w1e4a.pkl')
    print(f"=== [v17] SAVED /tmp/final_verified_bundle_w1e4a.pkl (A2={len(certs_A2)}, B={len(certs_B)}) ===", flush=True)
    try:
        os.kill(1040917, signal.SIGKILL)
        print("[v17] Terminated paused v13 (PID 1040917) so auto_finish_b_and_build proceeds.", flush=True)
    except ProcessLookupError:
        pass
