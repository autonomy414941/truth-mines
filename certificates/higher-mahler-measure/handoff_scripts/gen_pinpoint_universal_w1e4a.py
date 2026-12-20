import pickle
import numpy as np
from scipy.optimize import minimize

with open('/tmp/gen_pinpoint_pool_w1e4a.py') as f:
    src = f.read().split('# Fast optimizer')[0]
ns_p = {}
exec(src, ns_p)

SB = ns_p['SB']; modes = ns_p['modes']; eval_pinpoint_cert = ns_p['eval_pinpoint_cert']
d = ns_p['d']; ns = ns_p['ns']; Ng = ns_p['Ng']

Na_o, Nb_o, Nx_o, Np_o = 24, 24, 81, 36
al_o, be_o = ns['alphas'], ns['betas']
AA_o, BB_o = np.meshgrid(al_o, be_o, indexing='ij')
Em_o, Gf_o = ns['Em'], ns['G_flat']
xs_o = np.linspace(-8.0, 8.0, Nx_o); x2_o = xs_o**2
phs_o = np.linspace(0, 2*np.pi, Np_o, endpoint=False)
Ephi_o = {n: np.exp(1j * n * phs_o)[None, None, :] for n in range(1, 6)}

all_mds = ['gen'] + modes
W_rows = []; Q_list = []
W_gen = np.full(Na_o*Nb_o, 1.0/(Na_o*Nb_o))
Q_gen = np.eye(Ng); Q_gen[0, 0] = 0.0
W_rows.append(W_gen); Q_list.append(Q_gen)
for (p, q, eps) in modes:
    K = np.zeros((Na_o, Nb_o), dtype=np.complex128)
    for n in range(-11, 12):
        if (n * p) % q == 0:
            m = -(n * p) // q
            if -11 <= m <= 11: K[m % Na_o, n % Nb_o] = eps ** abs(n)
    W_rows.append(np.real(np.fft.ifft2(K)).reshape(Na_o * Nb_o))
    rows_g = {}
    idx = 1
    for m in range(2, 8): idx += 1; jj = m * q; v = rows_g.setdefault(jj, np.zeros(Ng)); v[idx] += 1.0; idx += 1
    for n in range(1, 6):
        for m in range(-7, 2*n): idx += 1; jj = n * p - m * q; v = rows_g.setdefault(jj, np.zeros(Ng)); v[idx] -= (eps ** n); idx += 1
    Q_list.append(sum((np.outer(v, v) for v in rows_g.values()), np.zeros((Ng, Ng))))
W_mat = np.stack(W_rows, axis=0) # (137, 576)
Q_arr = np.stack(Q_list, axis=0) # (137, Ng, Ng)

def opt_pinpoint_cluster(idx_seed, uncov_idxs, rng):
    st0 = SB[idx_seed]
    # Pick up to 160 nearest uncovered states in (M, pk, hk, Phik, Elo) around st0!
    scale = np.array([2.5, 1.0, 0.5, 2.0, 2.5, 1.5])
    dists = np.linalg.norm((SB[uncov_idxs] - st0) * scale[None, :], axis=1)
    cl_idxs = uncov_idxs[np.argsort(dists)[:min(160, len(uncov_idxs))]]
    CL = SB[cl_idxs] # (K, 6)
    Ms_c, Elos_c, Ehis_c, pks_c, hks_c, Phiks_c = [CL[:, i] for i in range(6)]

    # Anchor pk0, ca0, cb0, beta_h, tau at centroid of top-40 closest uncovered states!
    C40 = CL[:min(40, len(CL))]
    M, Elo, Ehi, pk, hk, Phik = np.mean(C40, axis=0)
    pk0 = round(float(pk)*1000)/1000.0
    ca0 = round(((hk + 1.0)/(M**2 - 1.0))*1000)/1000.0
    cb0 = round((hk/(M**2 - 1.0))*1000)/1000.0
    beta_h = round(min(4.0, abs(hk - pk)/max(Elo, 0.025))*1000)/1000.0
    H_lb0 = max(0.0, 2*beta_h*abs(hk - pk) - (beta_h**2)*Elo)
    D1_0 = max(1e-3, float(np.sqrt(max(0.0, M**2 - 1.0 - H_lb0 - (M**2/(M**2-1.0))*(hk+1.0)**2))))
    D2_0 = max(1e-3, float(np.sqrt(max(0.0, M**2 - 1.0 - H_lb0 - (M**2/(M**2-1.0))*(hk**2)))))
    # Gentle tau in [0.30, 3.20] so footprint across (M, hk) is wide!
    tau = round(min(3.20, max(0.30, D2_0 / D1_0)) * 100) / 100.0

    Ep_w = np.exp(-1j * (BB_o[:, :, None] + xs_o[None, None, :] + 2.0 * pk0 * np.sin(AA_o[:, :, None])))
    O1 = np.ones_like(Ep_w)
    by_n = {n: [] for n in range(6)}; specs_by_n = {n: [] for n in range(6)}
    def add_Z(n_phi, Z_arr, spec): by_n[n_phi].append(Z_arr.reshape(Na_o*Nb_o, Nx_o)); specs_by_n[n_phi].append(spec)
    add_Z(1, O1, ('invM', 1, 1.0)); add_Z(1, Em_o[-1][:,:,None]*O1, ('hk_a', 1.0))
    for m in range(1, 7): add_Z(1, Em_o[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(1, Ep_w, ('invM', 1, 1.0)); add_Z(1, Em_o[1][:,:,None]*Ep_w, ('hk_b', 1.0))
    for m in range(1, 7): add_Z(1, Em_o[-m][:,:,None]*Ep_w, ('zero', 0.0))
    for r in (1, 2):
        Pr = np.conj(Ep_w)**r; Qr1 = Ep_w**(r+1)
        add_Z(1, Pr, ('invM', 2*r+1, 1.0)); add_Z(1, Qr1, ('invM', 2*r+1, 1.0))
        add_Z(1, Em_o[-1][:,:,None]*Pr - Em_o[1][:,:,None]*Qr1, ('invM', 2*r+1, 1.0))
        for m in range(1, 5): add_Z(1, Em_o[m][:,:,None]*Pr, ('zero', 0.0)); add_Z(1, Em_o[-m][:,:,None]*Qr1, ('zero', 0.0))
    Ep2 = Ep_w**2
    add_Z(2, O1, ('invM', 2, 1.0)); add_Z(2, Em_o[-1][:,:,None]*O1, ('B1sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em_o[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(2, Ep2, ('invM', 2, 1.0)); add_Z(2, Em_o[1][:,:,None]*Ep2, ('B2sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em_o[-m][:,:,None]*Ep2, ('zero', 0.0))
    Pr1 = np.conj(Ep_w); Qr3 = Ep_w**3
    add_Z(2, Pr1, ('invM', 4, 1.0)); add_Z(2, Qr3, ('invM', 4, 1.0))
    add_Z(2, Em_o[-1][:,:,None]*Pr1 - Em_o[1][:,:,None]*Qr3, ('invM', 4, 2.0))
    for m in range(1, 5): add_Z(2, Em_o[m][:,:,None]*Pr1, ('zero', 0.0)); add_Z(2, Em_o[-m][:,:,None]*Qr3, ('zero', 0.0))
    for n in (3, 4, 5):
        Epn = Ep_w**n
        add_Z(n, O1, ('invM', n, 1.0)); add_Z(n, Epn, ('invM', n, 1.0))
        add_Z(n, Em_o[-1][:,:,None]*O1 - Em_o[1][:,:,None]*Epn, ('invM', n, float(n)))
        for m in range(1, 6): add_Z(n, Em_o[m][:,:,None]*O1, ('zero', 0.0)); add_Z(n, Em_o[-m][:,:,None]*Epn, ('zero', 0.0))
    for md_a, sp in [(np.ones_like(AA_o), ('invM', 2, 1.0)), (Em_o[1], ('Phik', 1.0))] + [(Em_o[-m], ('zero', 0.0)) for m in range(1, 7)]:
        by_n[0].append(np.real(md_a[:,:,None]*Ep_w).reshape(Na_o*Nb_o, Nx_o)); specs_by_n[0].append(sp)
    for r in (2, 3, 4):
        Epr = Ep_w**r; by_n[0].append(np.real(Epr).reshape(Na_o*Nb_o, Nx_o)); specs_by_n[0].append(('invM', 2*r, 1.0))
        for m in range(1, 6): by_n[0].append(np.real(Em_o[-m][:,:,None]*Epr).reshape(Na_o*Nb_o, Nx_o)); specs_by_n[0].append(('zero', 0.0))
    Z_sch = ((1.0 + ca0*cb0) + ca0*Em_o[1][:,:,None] + cb0*Em_o[-1][:,:,None]).reshape(Na_o*Nb_o, 1) * Ep_w.reshape(Na_o*Nb_o, Nx_o)
    by_n[2].extend([Z_sch, -Z_sch, -1j*Z_sch, 1j*Z_sch])
    specs_by_n[2].extend([('sch_lb',), ('sch_ub',), ('sch_rad',), ('sch_rad',)])

    T_o = {}; sl = {}; specs = []; cur = 0; sch_idxs = []
    for n in range(6):
        T_o[n] = np.stack(by_n[n], axis=-1); kn = T_o[n].shape[-1]; sl[n] = (cur, cur+kn)
        if n == 2: sch_idxs = list(range(cur + kn - 4, cur + kn))
        cur += kn; specs.extend(specs_by_n[n])
    Nm = cur

    # Precompute exact LHS matrix DL_mat of shape (K, Nm) across all K cluster states!
    ca_c = (hks_c + 1.0) / (Ms_c**2 - 1.0); cb_c = hks_c / (Ms_c**2 - 1.0)
    H_lb_c = np.maximum(0.0, 2.0 * beta_h * np.abs(hks_c - pks_c) - (beta_h**2) * Elos_c)
    D1_sq_c = (Ms_c**2 - 1.0) - H_lb_c - (Ms_c**2 / (Ms_c**2 - 1.0)) * ((hks_c + 1.0)**2)
    D2_sq_c = (Ms_c**2 - 1.0) - H_lb_c - (Ms_c**2 / (Ms_c**2 - 1.0)) * (hks_c**2)
    rad_c = 0.5 * (tau * D1_sq_c + D2_sq_c / tau) / (Ms_c**2) + np.abs(ca_c*cb_c - ca0*cb0) + np.abs(ca_c - ca0) + np.abs(cb_c - cb0)
    cen_c = (1.0 + H_lb_c + (Ms_c**4 / ((Ms_c**2 - 1.0)**2)) * (hks_c + 1.0) * hks_c) / (Ms_c**2)

    DL_mat = np.zeros((len(CL), Nm))
    for j_col, sp in enumerate(specs):
        if sp[0] == 'sch_lb': DL_mat[:, j_col] = cen_c - rad_c
        elif sp[0] == 'sch_ub': DL_mat[:, j_col] = -(cen_c + rad_c)
        elif sp[0] == 'sch_rad': DL_mat[:, j_col] = -rad_c
        else: DL_mat[:, j_col] = ns['eval_lhs_vec']([sp], [1.0], Ms_c, hks_c, Phiks_c, 1.0, 0.0)
    Ehis_eff_c = Ehis_c + (pks_c - pk0)**2

    bnds = [(0.0, 1.0) if i in sch_idxs else (-1.0, 1.0) for i in range(Nm)] + [(-2.0, 0.6), (-2.5, 0.8), (0.0, 0.0)] + [(-0.4, 0.4)]*(Ng - 1)

    def vg(ap):
        c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6; cn = c / sc
        C2 = float(np.exp(ap[Nm])); lam = float(np.exp(ap[Nm+1])); gc = ap[Nm+2:]
        gs = Gf_o @ gc
        H3 = ((T_o[0] @ cn[sl[0][0]:sl[0][1]]) - gs[:, None]*xs_o[None, :] - C2*x2_o[None, :])[:, :, None]
        for n in range(1, 6): H3 = H3 + np.real((T_o[n] @ cn[sl[n][0]:sl[n][1]])[:, :, None] * Ephi_o[n])
        Hf = H3.reshape(Na_o*Nb_o, Nx_o*Np_o)
        tau_s = 0.0006
        mx = np.max(Hf, axis=1, keepdims=True); ex = np.exp((Hf - mx)/tau_s); sm = np.sum(ex, axis=1, keepdims=True)
        u_pt = np.squeeze(mx, 1) + tau_s*np.log(np.squeeze(sm, 1))
        U_137 = W_mat @ u_pt # (137,)
        Qg_137 = np.einsum('mij,j->mi', Q_arr, gc)
        n2g_137 = 0.5 * np.einsum('mi,i->m', Qg_137, gc)
        mode_part = U_137 + n2g_137/(4.0*lam) # (137,)

        lhs_c = DL_mat @ cn # (K,)
        state_var_c = 2.0*C2*Elos_c + 2.0*(C2 + lam)*Ehis_eff_c # (K,)
        state_net_c = lhs_c - state_var_c # (K,); margin(m, k) = state_net_c[k] - mode_part[m]!!
        # Factored softmin over K states and softmax over 137 modes!
        tau_m = 0.0010; tau_k = 0.0030
        mmx = float(np.max(mode_part)); mex = np.exp((mode_part - mmx)/tau_m); msm = float(np.sum(mex))
        mode_worst = mmx + tau_m * np.log(msm)
        mw = mex / msm # (137,)

        smn = float(np.min(state_net_c)); sex = np.exp(-(state_net_c - smn)/tau_k); ssm = float(np.sum(sex))
        state_worst = smn - tau_k * np.log(ssm)
        sw = sex / ssm # (K,)

        W_eff = mw @ W_mat
        Qg_eff = mw @ Qg_137
        n2g_eff = float(np.dot(mw, n2g_137))
        Elo_eff = float(np.dot(sw, Elos_c))
        Ehi_eff = float(np.dot(sw, Ehis_eff_c))
        dl_eff = sw @ DL_mat

        w = ((ex / sm) * W_eff[:, None]).reshape(Na_o*Nb_o, Nx_o, Np_o)
        dr = np.zeros(Nm); wx = np.sum(w, axis=2)
        dr[sl[0][0]:sl[0][1]] = np.einsum('ij,ijk->k', wx, T_o[0])
        for n in range(1, 6): dr[sl[n][0]:sl[n][1]] = np.real(np.einsum('ij,ijk->k', np.sum(w * Ephi_o[n], axis=2), T_o[n]))
        g_cn = -(dl_eff - dr)
        grad = np.zeros_like(ap)
        grad[:Nm] = (g_cn - float(np.dot(g_cn, cn))*cn)/sc + 0.02*(sc - 1.0)*cn
        grad[Nm] = C2*(-float(np.sum(wx * x2_o[None,:])) + 2.0*(Elo_eff + Ehi_eff))
        grad[Nm+1] = lam*(-n2g_eff/(4.0*lam**2) + 2.0*Ehi_eff)
        grad[Nm+2:] = -(Gf_o.T @ (wx @ xs_o)) + Qg_eff/(4.0*lam); grad[Nm+2] = 0.0
        return -(state_worst - mode_worst) + 0.01*(sc - 1.0)**2, grad

    x0 = np.concatenate([np.where(np.isin(np.arange(Nm), sch_idxs), 0.08, rng.normal(scale=0.04, size=Nm)), [-1.1, -1.1, 0.0], np.zeros(Ng-1)])
    r = minimize(vg, x0, jac=True, method='L-BFGS-B', bounds=bnds, options={'maxiter': 150})
    ap = r.x
    for si in sch_idxs: ap[si] = max(0.0, ap[si])
    cn = ap[:Nm]/np.linalg.norm(ap[:Nm]); C2 = float(np.exp(ap[Nm])); lam = float(np.exp(ap[Nm+1])); gc = ap[Nm+2:].copy(); gc[0] = 0.0
    c_base = np.delete(cn, sch_idxs)
    sch_p = (ca0, cb0, tau, beta_h, float(cn[sch_idxs[0]]), float(cn[sch_idxs[1]]), float(cn[sch_idxs[2]]), float(cn[sch_idxs[3]]))
    return pk0, c_base, gc, C2, lam, sch_p

pool_B = [(float(d['pks_B'][j]), d['cs_B'][j], d['gcs_B'][j], float(d['C2s_B'][j]), float(d['lams_B'][j]), None) for j in range(len(d['pks_B']))]
cert_margs = [eval_pinpoint_cert(*p) for p in pool_B]
print("Loaded 19 base certs; starting WIDE-CLUSTER ALL-137-MODE pinpoint optimizer!", flush=True)

rng = np.random.default_rng(2026)
for step in range(14):
    worst_per_state = np.min(np.stack([np.max(np.stack([cm[md] for cm in cert_margs], axis=0), axis=0) for md in all_mds], axis=0), axis=0)
    idx = int(np.argmin(worst_per_state))
    wv = float(worst_per_state[idx])
    uncov = np.where(worst_per_state < 0.0075)[0]
    neg_cnt = int(np.sum(worst_per_state < 0.0))
    print(f"Step {step}: TRUE 161x64 ALL-137-MODE worst = {wv:+.6f} at idx={idx} (neg={neg_cnt}, <0.0075={len(uncov)})", flush=True)
    if wv >= 0.0075: break
    new_p = opt_pinpoint_cluster(idx, uncov, rng)
    cm = eval_pinpoint_cert(*new_p)
    min_137 = min(float(cm[md][idx]) for md in all_mds)
    pool_B.append(new_p); cert_margs.append(cm)
    new_worst = np.min(np.stack([np.max(np.stack([c2[md] for c2 in cert_margs], axis=0), axis=0) for md in all_mds], axis=0), axis=0)
    print(f"   -> added WIDE pinpoint cert (tau={new_p[5][2]}): at_idx={min_137:+.6f}, neg_left={int(np.sum(new_worst<0))}, <0.0075_left={int(np.sum(new_worst<0.0075))}", flush=True)

keep = []; rem = list(range(len(cert_margs)))
cur_best = {md: np.full(len(SB), -1e9) for md in all_mds}
while True:
    wv = min(float(v.min()) for v in cur_best.values())
    if wv >= 0.0065 or not rem: break
    best_j = max(rem, key=lambda j: (
        -sum(int(np.sum(np.maximum(cur_best[md], cert_margs[j][md]) < 0.0065)) for md in all_mds),
        min(float(np.maximum(cur_best[md], cert_margs[j][md]).min()) for md in all_mds)
    ))
    keep.append(best_j); rem.remove(best_j)
    for md in all_mds: cur_best[md] = np.maximum(cur_best[md], cert_margs[best_j][md])
    print(f"  Pruned keep={len(keep)}: TRUE 161x64 ALL-137-MODE global_min={min(float(v.min()) for v in cur_best.values()):+.6f} (pinpoint={pool_B[best_j][5] is not None})", flush=True)

with open('/tmp/pool_pinpoint_final_w1e4a.pkl', 'wb') as f:
    pickle.dump({'B': [pool_B[j] for j in keep],
                 'A': [(float(d['pks_A'][j]), d['cs_A'][j], d['gcs_A'][j], float(d['C2s_A'][j]), float(d['lams_A'][j]), None) for j in range(len(d['pks_A']))]}, f)
print(f"SAVED /tmp/pool_pinpoint_final_w1e4a.pkl with {len(keep)} B-certs and 4 A-certs!", flush=True)
