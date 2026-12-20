import pickle
import numpy as np
from scipy.optimize import minimize

with open('/tmp/gen_pinpoint_pool_w1e4a.py') as f:
    src = f.read().split('def eval_pinpoint_cert')[0]
ns_p = {}
exec(src, ns_p)

SB = ns_p['SB']; modes = ns_p['modes']; d = ns_p['d']; ns = ns_p['ns']; Ng = ns_p['Ng']
Na_v, Nb_v, Nx_v, Np_v = ns_p['Na_v'], ns_p['Nb_v'], ns_p['Nx_v'], ns_p['Np_v']
AA_v, BB_v, Em_v, Gf_v = ns_p['AA_v'], ns_p['BB_v'], ns_p['Em_v'], ns_p['Gf_v']
xs_v, x2_v, Ephi_v = ns_p['xs_v'], ns_p['x2_v'], ns_p['Ephi_v']
Ms, Elos, Ehis, pks, hks, Phiks = [SB[:, i] for i in range(6)]
all_mds = ['gen'] + modes

# Exact H_min(state) from SubgoldenAnalyticSystem (hσ_abs, hcs_hk, hcs_coupled):
sig_all = np.abs(Ms**2 * Phiks - (2.0 * hks + 1.0))
dh2_all = (hks - pks)**2
H_min_all = np.where(
    Elos <= 1e-12,
    np.where(dh2_all > 1e-15, Ms**2 - 1.0, sig_all),
    np.where(sig_all >= 2.0 * dh2_all / np.maximum(Elos, 1e-12), sig_all,
             dh2_all / np.maximum(Elos, 1e-12) + np.maximum(Elos, 1e-12) * (sig_all**2) / np.maximum(4.0 * dh2_all, 1e-18))
)
D1_all = np.sqrt(np.maximum(0.0, (Ms**2 - 1.0) - H_min_all - (Ms**2 / (Ms**2 - 1.0)) * ((hks + 1.0)**2)))
D2_all = np.sqrt(np.maximum(0.0, (Ms**2 - 1.0) - H_min_all - (Ms**2 / (Ms**2 - 1.0)) * (hks**2)))
ca_all = (hks + 1.0) / (Ms**2 - 1.0)
cb_all = hks / (Ms**2 - 1.0)
cen_all = (1.0 + H_min_all + (Ms**4 / ((Ms**2 - 1.0)**2)) * (hks + 1.0) * hks) / (Ms**2)
rad_core_all = (D1_all * D2_all) / (Ms**2)

def eval_pinpoint_exact(pk0, c_base, gc, C2, lam_hi, schur_params=None):
    # schur_params: None, or (ca0, cb0, cr_lb, cr_ub, ci_lb, ci_ub) -- NO tau or beta_h needed in cert!!
    Ep_w = np.exp(-1j * (BB_v[:, :, None] + xs_v[None, None, :] + 2.0 * pk0 * np.sin(AA_v[:, :, None])))
    O1 = np.ones_like(Ep_w)
    by_n = {n: [] for n in range(6)}; specs_by_n = {n: [] for n in range(6)}
    def add_Z(n_phi, Z_arr, spec):
        by_n[n_phi].append(Z_arr.reshape(Na_v*Nb_v, Nx_v)); specs_by_n[n_phi].append(spec)
    add_Z(1, O1, ('invM', 1, 1.0)); add_Z(1, Em_v[-1][:,:,None]*O1, ('hk_a', 1.0))
    for m in range(1, 7): add_Z(1, Em_v[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(1, Ep_w, ('invM', 1, 1.0)); add_Z(1, Em_v[1][:,:,None]*Ep_w, ('hk_b', 1.0))
    for m in range(1, 7): add_Z(1, Em_v[-m][:,:,None]*Ep_w, ('zero', 0.0))
    for r in (1, 2):
        Pr = np.conj(Ep_w)**r; Qr1 = Ep_w**(r+1)
        add_Z(1, Pr, ('invM', 2*r+1, 1.0)); add_Z(1, Qr1, ('invM', 2*r+1, 1.0))
        add_Z(1, Em_v[-1][:,:,None]*Pr - Em_v[1][:,:,None]*Qr1, ('invM', 2*r+1, 1.0))
        for m in range(1, 5): add_Z(1, Em_v[m][:,:,None]*Pr, ('zero', 0.0)); add_Z(1, Em_v[-m][:,:,None]*Qr1, ('zero', 0.0))
    Ep2 = Ep_w**2
    add_Z(2, O1, ('invM', 2, 1.0)); add_Z(2, Em_v[-1][:,:,None]*O1, ('B1sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em_v[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(2, Ep2, ('invM', 2, 1.0)); add_Z(2, Em_v[1][:,:,None]*Ep2, ('B2sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em_v[-m][:,:,None]*Ep2, ('zero', 0.0))
    Pr1 = np.conj(Ep_w); Qr3 = Ep_w**3
    add_Z(2, Pr1, ('invM', 4, 1.0)); add_Z(2, Qr3, ('invM', 4, 1.0))
    add_Z(2, Em_v[-1][:,:,None]*Pr1 - Em_v[1][:,:,None]*Qr3, ('invM', 4, 2.0))
    for m in range(1, 5): add_Z(2, Em_v[m][:,:,None]*Pr1, ('zero', 0.0)); add_Z(2, Em_v[-m][:,:,None]*Qr3, ('zero', 0.0))
    for n in (3, 4, 5):
        Epn = Ep_w**n
        add_Z(n, O1, ('invM', n, 1.0)); add_Z(n, Epn, ('invM', n, 1.0))
        add_Z(n, Em_v[-1][:,:,None]*O1 - Em_v[1][:,:,None]*Epn, ('invM', n, float(n)))
        for m in range(1, 6): add_Z(n, Em_v[m][:,:,None]*O1, ('zero', 0.0)); add_Z(n, Em_v[-m][:,:,None]*Epn, ('zero', 0.0))
    for md, sp in [(np.ones_like(AA_v), ('invM', 2, 1.0)), (Em_v[1], ('Phik', 1.0))] + [(Em_v[-m], ('zero', 0.0)) for m in range(1, 7)]:
        by_n[0].append(np.real(md[:,:,None]*Ep_w).reshape(Na_v*Nb_v, Nx_v)); specs_by_n[0].append(sp)
    for r in (2, 3, 4):
        Epr = Ep_w**r; by_n[0].append(np.real(Epr).reshape(Na_v*Nb_v, Nx_v)); specs_by_n[0].append(('invM', 2*r, 1.0))
        for m in range(1, 6): by_n[0].append(np.real(Em_v[-m][:,:,None]*Epr).reshape(Na_v*Nb_v, Nx_v)); specs_by_n[0].append(('zero', 0.0))
    T_v = {}; sl = {}; specs = []; cur = 0
    for n in range(6):
        T_v[n] = np.stack(by_n[n], axis=-1); kn = T_v[n].shape[-1]; sl[n] = (cur, cur+kn); cur += kn; specs.extend(specs_by_n[n])
    gs = Gf_v @ gc
    H3 = ((T_v[0] @ c_base[sl[0][0]:sl[0][1]]) - gs[:, None]*xs_v[None, :] - C2*x2_v[None, :])[:, :, None]
    for n in range(1, 6): H3 = H3 + np.real((T_v[n] @ c_base[sl[n][0]:sl[n][1]])[:, :, None] * Ephi_v[n])
    lhs = ns['eval_lhs_vec'](specs, c_base, Ms, hks, Phiks, 1.0, 0.0)
    if schur_params is not None:
        ca0, cb0, cr_lb, cr_ub, ci_lb, ci_ub = schur_params
        Z_sch = ((1.0 + ca0*cb0) + ca0*Em_v[1][:,:,None] + cb0*Em_v[-1][:,:,None]).reshape(Na_v*Nb_v, 1) * Ep_w.reshape(Na_v*Nb_v, Nx_v)
        mult_Z = (cr_lb - cr_ub) + 1j * (ci_ub - ci_lb)
        H3 = H3 + np.real((mult_Z * Z_sch)[:, :, None] * Ephi_v[2])
        D1_c = np.sqrt(np.maximum(0.0, (Ms**2)*(1.0 + ca0**2) - 1.0 - H_min_all - ((hks + 1.0 + ca0)**2)))
        D2_c = np.sqrt(np.maximum(0.0, (Ms**2)*(1.0 + cb0**2) - 1.0 - H_min_all - ((hks + cb0)**2)))
        rad_s = (D1_c * D2_c) / (Ms**2)
        cen_s = (1.0 + H_min_all + (hks + 1.0 + ca0) * (hks + cb0)) / (Ms**2)
        lhs = lhs + cr_lb * (cen_s - rad_s) - cr_ub * (cen_s + rad_s) - (ci_lb + ci_ub) * rad_s
    U2d = np.max(H3.reshape(Na_v*Nb_v, Nx_v*Np_v), axis=1).reshape(Na_v, Nb_v)
    U_fft = np.fft.fft2(U2d) / (Na_v * Nb_v)
    base_var = 2*C2*Elos + 2*(C2+lam_hi)*(Ehis + (pks - pk0)**2)
    out = {'gen': lhs - (float(np.real(U_fft[0, 0])) + 0.5*float(np.sum(gc[1:]**2))/(4.0*lam_hi) + base_var)}
    for (p, q, eps) in modes:
        avg_U = 0.0
        for n in range(-11, 12):
            if (n * p) % q == 0:
                m = -(n * p) // q
                if -11 <= m <= 11: avg_U += float(np.real(U_fft[m % Na_v, n % Nb_v])) * (eps ** abs(n))
        freq_sin = {}
        idx = 1
        for m in range(2, 8): idx += 1; jj = m * q; freq_sin[jj] = freq_sin.get(jj, 0.0) + gc[idx]; idx += 1
        for n in range(1, 6):
            for m in range(-7, 2*n): idx += 1; jj = n * p - m * q; freq_sin[jj] = freq_sin.get(jj, 0.0) - (eps ** n) * gc[idx]; idx += 1
        out[(p, q, eps)] = lhs - (avg_U + 0.5 * sum(v*v for v in freq_sin.values())/(4.0*lam_hi) + base_var)
    return out

Na_o, Nb_o, Nx_o, Np_o = 24, 24, 81, 36
al_o, be_o = ns['alphas'], ns['betas']
AA_o, BB_o = np.meshgrid(al_o, be_o, indexing='ij')
Em_o, Gf_o = ns['Em'], ns['G_flat']
xs_o = np.linspace(-8.0, 8.0, Nx_o); x2_o = xs_o**2
phs_o = np.linspace(0, 2*np.pi, Np_o, endpoint=False)
Ephi_o = {n: np.exp(1j * n * phs_o)[None, None, :] for n in range(1, 6)}

W_rows = [np.full(Na_o*Nb_o, 1.0/(Na_o*Nb_o))]
Q_gen = np.eye(Ng); Q_gen[0, 0] = 0.0; Q_list = [Q_gen]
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
W_mat = np.stack(W_rows, axis=0); Q_arr = np.stack(Q_list, axis=0)

def opt_pinpoint_cluster(idx_seed, active_m_idxs, rng):
    cl_idxs = np.array([idx_seed])
    pk0 = round(float(pks[idx_seed])*1000)/1000.0
    ca0 = round(float(ca_all[idx_seed])*1000)/1000.0
    cb0 = round(float(cb_all[idx_seed])*1000)/1000.0
    W_sub = np.maximum(0.0, 0.80 * W_mat[active_m_idxs] + 0.20 * W_mat[0:1])
    W_sub = W_sub / np.sum(W_sub, axis=1, keepdims=True)
    Q_sub = 0.85 * Q_arr[active_m_idxs] + 0.15 * Q_arr[0:1]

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

    D1_cl = np.sqrt(np.maximum(0.0, (Ms[cl_idxs]**2)*(1.0 + ca0**2) - 1.0 - H_min_all[cl_idxs] - ((hks[cl_idxs] + 1.0 + ca0)**2)))
    D2_cl = np.sqrt(np.maximum(0.0, (Ms[cl_idxs]**2)*(1.0 + cb0**2) - 1.0 - H_min_all[cl_idxs] - ((hks[cl_idxs] + cb0)**2)))
    rad_c = (D1_cl * D2_cl) / (Ms[cl_idxs]**2)
    cen_c = (1.0 + H_min_all[cl_idxs] + (hks[cl_idxs] + 1.0 + ca0) * (hks[cl_idxs] + cb0)) / (Ms[cl_idxs]**2)
    DL_mat = np.zeros((len(cl_idxs), Nm))
    for j_col, sp in enumerate(specs):
        if sp[0] == 'sch_lb': DL_mat[:, j_col] = cen_c - rad_c
        elif sp[0] == 'sch_ub': DL_mat[:, j_col] = -(cen_c + rad_c)
        elif sp[0] == 'sch_rad': DL_mat[:, j_col] = -rad_c
        else: DL_mat[:, j_col] = ns['eval_lhs_vec']([sp], [1.0], Ms[cl_idxs], hks[cl_idxs], Phiks[cl_idxs], 1.0, 0.0)
    Elos_c = Elos[cl_idxs]; Ehis_eff_c = Ehis[cl_idxs] + (pks[cl_idxs] - pk0)**2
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
        U_137 = W_mat @ u_pt
        Qg_137 = np.einsum('mij,j->mi', Q_arr, gc)
        n2g_137 = 0.5 * np.einsum('mi,i->m', Qg_137, gc)
        mode_part = U_137 + n2g_137/(4.0*lam)

        state_net_c = (DL_mat @ cn) - (2.0*C2*Elos_c + 2.0*(C2 + lam)*Ehis_eff_c)
        tau_m = 0.0010; tau_k = 0.0020
        mmx = float(np.max(mode_part)); mex = np.exp((mode_part - mmx)/tau_m); msm = float(np.sum(mex))
        mode_worst = mmx + tau_m * np.log(msm); mw = mex / msm
        smn = float(np.min(state_net_c)); sex = np.exp(-(state_net_c - smn)/tau_k); ssm = float(np.sum(sex))
        state_worst = smn - tau_k * np.log(ssm); sw = sex / ssm

        W_eff = mw @ W_mat; Qg_eff = mw @ Qg_137; n2g_eff = float(np.dot(mw, n2g_137))
        Elo_eff = float(np.dot(sw, Elos_c)); Ehi_eff = float(np.dot(sw, Ehis_eff_c)); dl_eff = sw @ DL_mat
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
    sch_p = (ca0, cb0, float(cn[sch_idxs[0]]), float(cn[sch_idxs[1]]), float(cn[sch_idxs[2]]), float(cn[sch_idxs[3]]))
    return pk0, c_base, gc, C2, lam, sch_p

pool_B = [(float(d['pks_B'][j]), d['cs_B'][j], d['gcs_B'][j], float(d['C2s_B'][j]), float(d['lams_B'][j]), None) for j in range(len(d['pks_B']))]
cert_margs = [eval_pinpoint_exact(*p) for p in pool_B]
print("Loaded 19 base certs; starting EXACT-LHS WIDE-CLUSTER ALL-137-MODE optimizer!", flush=True)

rng = np.random.default_rng(2026)
# Phase 1: Lift 'gen' (index 0) above +0.0040!
for step in range(8):
    gen_best = np.max(np.stack([cm['gen'] for cm in cert_margs], axis=0), axis=0)
    idx = int(np.argmin(gen_best))
    wv = float(gen_best[idx])
    print(f"Phase 1 ('gen') Step {step}: TRUE 161x64 'gen' worst = {wv:+.6f} at idx={idx} (gen<0={int(np.sum(gen_best<0))}, gen<0.004={int(np.sum(gen_best<0.0040))})", flush=True)
    if wv >= 0.0040: break
    new_p = opt_pinpoint_cluster(idx, np.array([0]), rng)
    cm = eval_pinpoint_exact(*new_p)
    pool_B.append(new_p); cert_margs.append(cm)
    gen_new = np.max(np.stack([c2['gen'] for c2 in cert_margs], axis=0), axis=0)
    print(f"   -> added 'gen' cert: at_idx={cm['gen'][idx]:+.6f}, gen<0_left={int(np.sum(gen_new<0))}, gen<0.004_left={int(np.sum(gen_new<0.0040))}", flush=True)

# Phase 2: Lift every resonant slope mode above +0.0040!
for step in range(12):
    by_mode_mat = np.stack([np.max(np.stack([cm[md] for cm in cert_margs], axis=0), axis=0) for md in all_mds], axis=0)
    worst_per_state = np.min(by_mode_mat, axis=0)
    idx = int(np.argmin(worst_per_state))
    wv = float(worst_per_state[idx])
    md_idx = int(np.argmin(by_mode_mat[:, idx]))
    neg_mds = int(np.sum(np.min(by_mode_mat, axis=1) < 0.0))
    low_mds = int(np.sum(np.min(by_mode_mat, axis=1) < 0.0040))
    print(f"Phase 2 (slope) Step {step}: worst = {wv:+.6f} on mode={all_mds[md_idx]} at idx={idx} (modes<0: {neg_mds}/137, modes<0.004: {low_mds}/137)", flush=True)
    if wv >= 0.0040: break
    new_p = opt_pinpoint_cluster(idx, np.array([md_idx]), rng)
    cm = eval_pinpoint_exact(*new_p)
    pool_B.append(new_p); cert_margs.append(cm)
    print(f"   -> added SLOPE cert for {all_mds[md_idx]}: at_idx={cm[all_mds[md_idx]][idx]:+.6f}", flush=True)

keep = []; rem = list(range(len(cert_margs)))
cur_best = {md: np.full(len(SB), -1e9) for md in all_mds}
while True:
    wv = min(float(v.min()) for v in cur_best.values())
    if wv >= 0.0038 or not rem: break
    best_j = max(rem, key=lambda j: (
        -sum(int(np.sum(np.maximum(cur_best[md], cert_margs[j][md]) < 0.0038)) for md in all_mds),
        min(float(np.maximum(cur_best[md], cert_margs[j][md]).min()) for md in all_mds)
    ))
    keep.append(best_j); rem.remove(best_j)
    for md in all_mds: cur_best[md] = np.maximum(cur_best[md], cert_margs[best_j][md])
    print(f"  Pruned keep={len(keep)}: TRUE 161x64 ALL-137-MODE global_min={min(float(v.min()) for v in cur_best.values()):+.6f} (pinpoint={pool_B[best_j][5] is not None})", flush=True)

with open('/tmp/pool_pinpoint_final_w1e4a.pkl', 'wb') as f:
    pickle.dump({'B': [pool_B[j] for j in keep],
                 'A': [(float(d['pks_A'][j]), d['cs_A'][j], d['gcs_A'][j], float(d['C2s_A'][j]), float(d['lams_A'][j]), None) for j in range(len(d['pks_A']))]}, f)
print(f"SAVED /tmp/pool_pinpoint_final_w1e4a.pkl with {len(keep)} B-certs and 4 A-certs!", flush=True)
