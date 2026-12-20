with open('/tmp/run_inplace_bundle_v17_w1e4a.py', 'r') as f:
    src = f.read()

helper_code = '''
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
'''

src = src.replace("def persist_build_1d_hi(", helper_code + "\ndef persist_build_1d_hi(")

old_branch = '''            print(f"  [INPLACE {stats['inplace_certs']} | {tag_msg} 1D_HI] d={bdepth} sp={stats['splits']} pt={pb[::2]} mode={bu.labels[bad_m]} pair={m_pair} v={bad_v/D2:+.6f}", flush=True)
            c_raw = pol.opt_1d_orbit72(st_row, float(a_i), float(b_i), 0, bad_m, rng)
            qc = es2.quantize_cert(c_raw, pos_B)
            for m_use in m_pair:
                it_new = persist_build_1d_hi(qc, m_use, a_i, b_i, cache_rw)'''

new_branch = '''            if qm >= 3:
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
                    it_new = persist_build_1d_hi(qc, m_use, a_i, b_i, cache_rw)'''

assert old_branch in src, "old_branch not found"
old_tail = '''                c_new = len(certs_B)
                certs_B.append(it_new)
                gc_new = it_new['gcert_sig']
                gcerts.append(gc_new)
                mode_1d[m_use].insert(0, (c_new, gc_new, gc_new['rhs_41_d2'][m_use]))'''
src = src.replace(old_branch + "\n" + old_tail, new_branch + "\n" + "    " + old_tail.replace("\n", "\n    "))

# Prevent useless double-trigger on pt_fail (local_synths < 1):
src = src.replace("if bdepth >= 62 and bdepth % 4 == 2 and local_synths < 2:",
                  "if bdepth >= 62 and bdepth % 4 == 2 and local_synths < 1:")

# Filter dead MW_th==23 certs from cache load and pre-seed (7,3) pair at (1442817, 35418, -411323, -312745, -202263):
old_load = '''    for it_c in list(cache_rw.values()):
        if it_c['gcert_sig']['a_i'] == 1 and it_c['gcert_sig']['b_i'] == 0:
            add_b_cert(it_c)'''
new_load = '''    pt_73 = (1442817, 1442818, 35418, 35419, -411323, -411322, -312745, -312744, -202263, -202262)
    st_73 = v4.pt_box_to_state_row(pt_73, 1.0, 0.0)
    qc_73 = es2.quantize_cert(bu.opt_cert_for_modes(st_73, 1.0, 0.0, 0, np.array([34, 35]), np.random.default_rng(777)), pos_B)
    for m73 in (34, 35):
        persist_build_1d_lift(qc_73, m73, 1, 0, cache_rw)
    for it_c in list(cache_rw.values()):
        if it_c['kind'] == '1D' and it_c.get('MW_th') == 23:
            continue
        if it_c['gcert_sig']['a_i'] == 1 and it_c['gcert_sig']['b_i'] == 0:
            add_b_cert(it_c)'''
assert old_load in src, "old_load not found"
src = src.replace(old_load, new_load)

with open('/tmp/run_inplace_bundle_v25_w1e4a.py', 'w') as f:
    f.write(src)
print("Wrote /tmp/run_inplace_bundle_v25_w1e4a.py cleanly!")
