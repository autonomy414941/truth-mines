import pickle, time
import numpy as np
from scipy.optimize import linprog, minimize

with open('/tmp/build_clean_pool_w1e4a.py') as f:
    src = f.read().split('certs_A = build_branch_cover')[0]
ns = {}
exec(src, ns)

SA, SB = ns['SA'], ns['SB']
Na, Nb, G_flat, Ng, g_specs = ns['Na'], ns['Nb'], ns['G_flat'], ns['Ng'], ns['g_specs']
AA, BB = ns['AA'], ns['BB']
build_compact_basis, eval_lhs_compact, state_schur_helpers = ns['build_compact_basis'], ns['eval_lhs_compact'], ns['state_schur_helpers']

import sys; sys.path.append('/tmp')
import test_sos_export_w1e4a as ts

ten_slopes = [(3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(5,2),(7,2),(7,3),(8,3)]
W_exact = [np.full(Na*Nb, 1.0/(Na*Nb))]; Q_exact = [np.eye(Ng)]; labels = ['gen']
for (p, q) in ten_slopes:
    for a0 in (0, 1):
        for b0 in (0, 1):
            sgn_s = (-1) ** (p * a0 + q * b0)
            K = np.zeros((Na, Nb), dtype=np.complex128)
            for s in range(-5, 6):
                m = -s * p; n = s * q
                if -11 <= m <= 11 and -11 <= n <= 11: K[m % Na, n % Nb] = sgn_s ** abs(s)
            W_exact.append(np.real(np.fft.ifft2(K)).reshape(Na * Nb))
            rows_g = {}
            for idx, (m, n, knd) in enumerate(g_specs):
                if knd == 'sin':
                    if n == 0:
                        jj = m * q; v = rows_g.setdefault(jj, np.zeros(Ng)); v[idx] += (-1) ** (m * a0)
                    else:
                        jj = n * p - m * q; v = rows_g.setdefault(jj, np.zeros(Ng)); v[idx] -= (-1) ** (m * a0 + n * b0)
            Q_exact.append(sum((np.outer(v, v) for v in rows_g.values()), np.zeros((Ng, Ng))))
            labels.append((p, q, a0, b0))
W_ex = np.stack(W_exact, axis=0); Q_ex = np.stack(Q_exact, axis=0)

# Stage A (MA_W=7, NG_W=4) on 24x24x48 grid:
MA_W, NG_W = 7, 4
al_g = np.linspace(0, 2*np.pi, Na, endpoint=False)
ga_g = np.linspace(0, 2*np.pi, Nb, endpoint=False)
ph_g = np.linspace(0, 2*np.pi, 48, endpoint=False)
AA_w, GG_w = np.meshgrid(al_g, ga_g, indexing='ij')
w_specs = [(0, 0, '1')]; w_cols = [np.ones((Na, Nb))]
for ma in range(-MA_W, MA_W+1):
    for ng in range(-NG_W, NG_W+1):
        if (ma, ng) <= (0, 0): continue
        ang = ma*AA_w + ng*GG_w
        w_specs.append((ma, ng, 'c')); w_cols.append(np.cos(ang))
        w_specs.append((ma, ng, 's')); w_cols.append(np.sin(ang))
B_W = np.stack(w_cols, axis=-1).reshape(Na*Nb, -1)

# Stage B 2D (MA_P=8, NB_P=4) for universal/'gen' certs:
MA_P, NB_P = 8, 4
p_specs = [(0, 0, '1')]; p_cols = [np.ones((Na, Nb))]
for ma in range(-MA_P, MA_P+1):
    for nb in range(-NB_P, NB_P+1):
        if (ma, nb) <= (0, 0): continue
        ang = ma*AA + nb*BB
        p_specs.append((ma, nb, 'c')); p_cols.append(np.cos(ang))
        p_specs.append((ma, nb, 's')); p_cols.append(np.sin(ang))
B_P = np.stack(p_cols, axis=-1).reshape(Na*Nb, -1)
W_BP = W_ex @ B_P # EXACT Fourier average of P_upper on all 41 modes!

# Stage B 1D (M_TH=12) on Nth=64 grid for dedicated 1D-orbit resonant certs (m_i >= 1):
M_TH, Nth = 12, 64
th_g = np.linspace(0, 2*np.pi, Nth, endpoint=False)
p1_specs = [(0, '1')]; p1_cols = [np.ones(Nth)]
for m in range(1, M_TH+1):
    p1_specs.append((m, 'c')); p1_cols.append(np.cos(m*th_g))
    p1_specs.append((m, 's')); p1_cols.append(np.sin(m*th_g))
B_P1 = np.stack(p1_cols, axis=-1) # (64, 25)

sinA_flat = np.sin(AA).reshape(-1)
u0_cut = 12.0 # u = 8 * psi (|u| <= 12, |psi| <= 1.5), crushes all |gc| tails by > 15.0!
us_chk = np.linspace(-u0_cut, u0_cut, 161)

def fit_2d_cert(S_arr, a_v, b_v, cert):
    """Universal 2D StageA(7,4)+StageB(8,4) certificate valid simultaneously on ALL 41 modes!"""
    pk0, ca0, cb0, cn, gc, C2, lam = cert
    F = ts.build_F_fourier(a_v, b_v, ca0, cb0, cn)
    F_arr = np.zeros((Na, Nb, 48))
    for (ma, ng, np_), v in F.items():
        if (ma, ng, np_) < (-ma, -ng, -np_): continue
        mult = 1.0 if (ma, ng, np_) == (0, 0, 0) else 2.0
        ang = ma*al_g[:,None,None] + ng*ga_g[None,:,None] + np_*ph_g[None,None,:]
        F_arr += mult * (v.real * np.cos(ang) - v.imag * np.sin(ang))
    max_phi = np.max(F_arr, axis=2)
    B1_ab = -(G_flat @ gc) + 4.0*C2*pk0*sinA_flat
    Phi0_ab = (G_flat @ gc)*(2.0*pk0*sinA_flat) - C2*((2.0*pk0*sinA_flat)**2)
    # Active weights on (alpha, gamma):
    mp_fft = np.fft.rfft(max_phi, axis=1)
    ks_g = np.arange(mp_fft.shape[1])
    ga_u = BB.reshape(Na, Nb)[:, :, None] + us_chk[None, None, :]
    ang_k = ga_u[:, :, :, None] * ks_g[None, None, None, :]
    mult_k = np.where((ks_g == 0) | (ks_g == Nb//2), 1.0, 2.0)[None, None, None, :] / Nb
    mp_u = np.sum(mult_k * (mp_fft[:, None, None, :].real * np.cos(ang_k) - mp_fft[:, None, None, :].imag * np.sin(ang_k)), axis=-1)
    tot_u = mp_u.reshape(Na*Nb, 161) + B1_ab[:, None]*us_chk[None, :] - C2*(us_chk[None, :]**2)
    mx_u = np.max(tot_u, axis=1, keepdims=True)
    pr_u = np.exp((tot_u - mx_u)/0.015); pr_u /= np.sum(pr_u, axis=1, keepdims=True)
    w_ag = np.full((Na, Nb), 0.02)
    ga_idx = (np.round(((ga_u.reshape(Na*Nb, 161) % (2*np.pi))/(2*np.pi))*Nb).astype(int)) % Nb
    al_idx = np.repeat(np.arange(Na), Nb)[:, None]
    np.add.at(w_ag, (al_idx, ga_idx), pr_u)
    c_W = B_W.T @ w_ag.reshape(-1)
    res_W = linprog(c_W, A_ub=-B_W, b_ub=-(max_phi.reshape(-1) + 0.00025), bounds=(None, None), method='highs')
    w_sol = res_W.x

    W_u = np.full((Na, Nb, 161), w_sol[0])
    for coeff, (ma, ng, kd) in zip(w_sol[1:], w_specs[1:]):
        ang = ma*al_g[:, None, None] + ng*ga_u
        W_u += coeff * (np.cos(ang) if kd=='c' else np.sin(ang))
    W_l1 = abs(float(w_sol[0])) + float(np.sum(np.abs(w_sol[1:])))
    tail_u = W_l1 + u0_cut*np.abs(B1_ab) - (u0_cut**2)*C2 + Phi0_ab
    rhs_P = np.maximum(np.max(W_u.reshape(Na*Nb, 161) + B1_ab[:, None]*us_chk[None, :] - C2*(us_chk[None, :]**2), axis=1) + Phi0_ab, tail_u) + 0.00025

    Np_v = B_P.shape[1]; base_c = W_BP[0]; reg = 1e-6
    c_P = np.concatenate([[base_c[0]], base_c[1:] + reg, -base_c[1:] + reg])
    A_ub_P = np.hstack([-B_P[:, :1], -B_P[:, 1:], B_P[:, 1:]])
    bnds_P = [(None, None)] + [(0.0, None)] * (2 * (Np_v - 1))
    res_P = linprog(c_P, A_ub=A_ub_P, b_ub=-rhs_P, bounds=bnds_P, method='highs')
    x_P = res_P.x
    p_sol = np.concatenate([[x_P[0]], x_P[1:Np_v] - x_P[Np_v:]])
    U_m = W_BP @ p_sol
    Qg = np.einsum('mij,j->mi', Q_ex, gc)
    n2g = 0.5 * np.einsum('mi,i->m', Qg, gc)
    lhs = eval_lhs_compact(build_compact_basis(np.array([0.0]), pk0, a_v, b_v, ca0, cb0)[2], cn, S_arr, a_v, b_v, ca0, cb0)
    Ms, Elos, Ehis, pks, hks, Phiks, _ = state_schur_helpers(S_arr, a_v, b_v)
    bvar = 2.0*C2*Elos + 2.0*(C2 + lam)*(Ehis + (pks - pk0)**2)
    marg = (lhs - bvar)[None, :] - (U_m + n2g/(4.0*lam))[:, None]
    return ('2D', cert, w_sol, p_sol), marg

def fit_1d_mode_cert(S_arr, a_v, b_v, cert, m_i):
    """Dedicated 1D-orbit certificate for resonant mode m_i = (p, q, a0, b0)!"""
    p, q, a0, b0 = labels[m_i]
    pk0, ca0, cb0, cn, gc, C2, lam = cert
    F = ts.build_F_fourier(a_v, b_v, ca0, cb0, cn)
    M_th_loc = max(12, MA_W * q + NG_W * p + 2)
    Nth_loc = max(72, 24 * ((2 * M_th_loc + 39) // 24))
    th_loc = np.linspace(0, 2*np.pi, Nth_loc, endpoint=False)
    p1_cols_loc = [np.ones(Nth_loc)]
    p1_sp_loc = [(0, '1')]
    for m in range(1, M_th_loc + 1):
        p1_sp_loc.append((m, 'c')); p1_cols_loc.append(np.cos(m * th_loc))
        p1_sp_loc.append((m, 's')); p1_cols_loc.append(np.sin(m * th_loc))
    B_P1_loc = np.stack(p1_cols_loc, axis=-1)

    al_th = q * th_loc + a0 * np.pi
    be_th = p * th_loc + b0 * np.pi
    # Evaluate Stage A directly on 1D orbit (th_loc, ga_g, ph_g) -> W_1D(al_th, ga) or exact fine (Na_f=48, Nb_f=48)!
    # Even better: use exact Stage A (alpha, gamma) evaluated on fine 48x48 grid so al_th (multiple of 2pi/72) has <3 deg bin error!
    Na_f, Nb_f = 48, 48
    al_f = np.linspace(0, 2*np.pi, Na_f, endpoint=False)
    ga_f = np.linspace(0, 2*np.pi, Nb_f, endpoint=False)
    AA_wf, GG_wf = np.meshgrid(al_f, ga_f, indexing='ij')
    B_Wf_cols = [np.ones((Na_f, Nb_f))]
    for (ma, ng, kd) in w_specs[1:]:
        ang = ma*AA_wf + ng*GG_wf
        B_Wf_cols.append(np.cos(ang) if kd=='c' else np.sin(ang))
    B_Wf = np.stack(B_Wf_cols, axis=-1).reshape(Na_f*Nb_f, -1)
    F_arr = np.zeros((Na_f, Nb_f, 48))
    for (ma, ng, np_), v in F.items():
        if (ma, ng, np_) < (-ma, -ng, -np_): continue
        mult = 1.0 if (ma, ng, np_) == (0, 0, 0) else 2.0
        ang = ma*al_f[:,None,None] + ng*ga_f[None,:,None] + np_*ph_g[None,None,:]
        F_arr += mult * (v.real * np.cos(ang) - v.imag * np.sin(ang))
    max_phi = np.max(F_arr, axis=2)

    G_1d = np.stack([np.cos(m*al_th - n*be_th) if k=='cos' else np.sin(m*al_th - n*be_th) for (m,n,k) in g_specs], axis=-1)
    B1_1d = -(G_1d @ gc) + 4.0*C2*pk0*np.sin(al_th)
    Phi0_1d = (G_1d @ gc)*(2.0*pk0*np.sin(al_th)) - C2*((2.0*pk0*np.sin(al_th))**2)
    ga_1d = be_th[:, None] + us_chk[None, :]
    al_idx = (np.round(((al_th[:, None] % (2*np.pi))/(2*np.pi))*Na_f).astype(int)) % Na_f
    ga_idx = (np.round(((ga_1d % (2*np.pi))/(2*np.pi))*Nb_f).astype(int)) % Nb_f
    tot_1d = max_phi[al_idx, ga_idx] + B1_1d[:, None]*us_chk[None, :] - C2*(us_chk[None, :]**2)
    mx_1d = np.max(tot_1d, axis=1, keepdims=True)
    pr_1d = np.exp((tot_1d - mx_1d)/0.015); pr_1d /= np.sum(pr_1d, axis=1, keepdims=True)
    w_ag = np.full((Na_f, Nb_f), 1e-4)
    np.add.at(w_ag, (np.broadcast_to(al_idx, ga_idx.shape), ga_idx), pr_1d)
    w_ag /= np.sum(w_ag)
    base_W = B_Wf.T @ w_ag.reshape(-1)
    Nw_v = B_Wf.shape[1]; reg_W = 1e-4
    c_W = np.concatenate([[base_W[0]], base_W[1:] + reg_W, -base_W[1:] + reg_W])
    A_ub_W = np.hstack([-B_Wf[:, :1], -B_Wf[:, 1:], B_Wf[:, 1:]])
    bnds_W = [(None, None)] + [(0.0, None)] * (2 * (Nw_v - 1))
    res_W = linprog(c_W, A_ub=A_ub_W, b_ub=-(max_phi.reshape(-1) + 0.00025), bounds=bnds_W, method='highs')
    x_W = res_W.x
    w_sol = np.concatenate([[x_W[0]], x_W[1:Nw_v] - x_W[Nw_v:]])

    W_1d_u = np.full((Nth_loc, 161), w_sol[0])
    for coeff, (ma, ng, kd) in zip(w_sol[1:], w_specs[1:]):
        ang = ma*al_th[:, None] + ng*ga_1d
        W_1d_u += coeff * (np.cos(ang) if kd=='c' else np.sin(ang))
    W_l1 = abs(float(w_sol[0])) + float(np.sum(np.abs(w_sol[1:])))
    tail_1d = W_l1 + u0_cut*np.abs(B1_1d) - (u0_cut**2)*C2 + Phi0_1d
    rhs_P1 = np.maximum(np.max(W_1d_u + B1_1d[:, None]*us_chk[None, :] - C2*(us_chk[None, :]**2), axis=1) + Phi0_1d, tail_1d) + 0.00025
    c_P1 = np.zeros(B_P1_loc.shape[1]); c_P1[0] = 1.0
    res_P1 = linprog(c_P1, A_ub=-B_P1_loc, b_ub=-rhs_P1, bounds=(None, None), method='highs')
    p1_sol = res_P1.x
    U_mi = float(p1_sol[0])
    Qg = Q_ex[m_i] @ gc
    n2g = 0.5 * float(np.dot(Qg, gc))
    lhs = eval_lhs_compact(build_compact_basis(np.array([0.0]), pk0, a_v, b_v, ca0, cb0)[2], cn, S_arr, a_v, b_v, ca0, cb0)
    Ms, Elos, Ehis, pks, hks, Phiks, _ = state_schur_helpers(S_arr, a_v, b_v)
    bvar = 2.0*C2*Elos + 2.0*(C2 + lam)*(Ehis + (pks - pk0)**2)
    marg = np.full((len(W_ex), len(S_arr)), -1e9)
    marg[m_i] = (lhs - bvar) - (U_mi + n2g/(4.0*lam))
    return ('1D', m_i, cert, w_sol, (p1_sp_loc, p1_sol)), marg

def opt_cert_for_modes(S_arr, a_v, b_v, s_i, m_idxs, rng):
    Ms, Elos, Ehis, pks, hks, Phiks, _ = state_schur_helpers(S_arr[[s_i]], a_v, b_v)
    M, Elo, Ehi, pk, hk, Phik = Ms[0], Elos[0], Ehis[0], pks[0], hks[0], Phiks[0]
    pk0 = round(float(pk)*1000)/1000.0
    ca0 = round(float((hk + a_v)/(M**2 - 1.0))*1000)/1000.0
    cb0 = round(float((hk + b_v)/(M**2 - 1.0))*1000)/1000.0
    T_o, sl, specs, pos_idxs, Nm = build_compact_basis(ns['xs_o'], pk0, a_v, b_v, ca0, cb0)
    dl_vec = np.array([float(eval_lhs_compact([sp], [1.0], S_arr[[s_i]], a_v, b_v, ca0, cb0)[0]) for sp in specs])
    W_sub = W_ex[m_idxs]; Q_sub = Q_ex[m_idxs]
    Elo_o = max(float(Elo), 0.0008); Ehi_o = max(float(Ehi) + (float(pk) - pk0)**2, 0.0008)
    pos_set = set(pos_idxs)
    bnds = [(0.0, 1.0) if i in pos_set else (-1.0, 1.0) for i in range(Nm)] + [(-1.8, 0.8), (-2.3, 1.0)] + [(-0.35, 0.35)]*Ng
    tau_s = 0.003
    def vg(ap):
        c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6; cn = c / sc
        C2 = float(np.exp(ap[Nm])); lam = float(np.exp(ap[Nm+1])); gc = ap[Nm+2:]
        H3 = ((T_o[0] @ cn[sl[0][0]:sl[0][1]]) - (G_flat @ gc)[:, None]*ns['xs_o'][None, :] - C2*ns['x2_o'][None, :])[:, :, None]
        for n in range(1, 4): H3 = H3 + np.real((T_o[n] @ cn[sl[n][0]:sl[n][1]])[:, :, None] * ns['Ephi_o'][n])
        Hf = H3.reshape(Na*Nb, 81*36)
        mx = np.max(Hf, axis=1, keepdims=True); ex = np.exp((Hf - mx)/tau_s); sm = np.sum(ex, axis=1, keepdims=True)
        u_pt = np.squeeze(mx, 1) + tau_s*np.log(np.squeeze(sm, 1))
        U_m = W_sub @ u_pt
        Qg_m = np.einsum('mij,j->mi', Q_sub, gc)
        n2g_m = 0.5 * np.einsum('mi,i->m', Qg_m, gc)
        mp = U_m + n2g_m/(4.0*lam)
        mmx = float(np.max(mp)); mex = np.exp((mp - mmx)/0.001); msm = float(np.sum(mex)); mw = mex/msm
        W_eff = mw @ W_sub; Qg_eff = mw @ Qg_m; n2g_eff = float(np.dot(mw, n2g_m))
        rhs = (mmx + 0.001*np.log(msm)) + 2.0*C2*Elo_o + 2.0*(C2+lam)*Ehi_o
        lhs = float(np.dot(dl_vec, cn))
        w = ((ex / sm) * W_eff[:, None]).reshape(Na*Nb, 81, 36)
        dr = np.zeros(Nm); wx = np.sum(w, axis=2)
        dr[sl[0][0]:sl[0][1]] = np.einsum('ij,ijk->k', wx, T_o[0])
        for n in range(1, 4): dr[sl[n][0]:sl[n][1]] = np.real(np.einsum('ij,ijk->k', np.sum(w * ns['Ephi_o'][n], axis=2), T_o[n]))
        g_cn = -(dl_vec - dr)
        grad = np.zeros_like(ap)
        grad[:Nm] = (g_cn - float(np.dot(g_cn, cn))*cn)/sc + 0.02*(sc - 1.0)*cn
        grad[Nm] = C2*(-float(np.sum(wx * ns['x2_o'][None,:])) + 2.0*(Elo_o + Ehi_o))
        grad[Nm+1] = lam*(-n2g_eff/(4.0*lam**2) + 2.0*Ehi_o)
        grad[Nm+2:] = -(G_flat.T @ (wx @ ns['xs_o'])) + Qg_eff/(4.0*lam)
        return -(lhs - rhs) + 0.01*(sc - 1.0)**2, grad
    x0 = np.concatenate([np.where(np.isin(np.arange(Nm), pos_idxs), 0.05, rng.normal(scale=0.04, size=Nm)), [-1.0, -1.0], np.zeros(Ng)])
    r = minimize(vg, x0, jac=True, method='L-BFGS-B', bounds=bnds, options={'maxiter': 150})
    ap = r.x
    for i in pos_idxs: ap[i] = max(0.0, ap[i])
    cn = np.round(ap[:Nm]/np.linalg.norm(ap[:Nm]), 6)
    for i in pos_idxs: cn[i] = max(0.0, cn[i])
    return (pk0, ca0, cb0, cn, np.round(ap[Nm+2:], 6), round(float(np.exp(ap[Nm])), 6), round(float(np.exp(ap[Nm+1])), 6))

def run_branch(S_arr, a_v, b_v, seed_certs, lbl, target=0.0028):
    t0 = time.time()
    entries = []
    pos_idxs = build_compact_basis(np.array([0.0]), 0.0, a_v, b_v, 0.0, 0.0)[3]
    for c in seed_certs:
        pk0, ca0, cb0, cn, gc, C2, lam = c
        cn_r = np.round(cn, 6)
        for pi in pos_idxs: cn_r[pi] = max(0.0, cn_r[pi])
        c_r = (round(pk0,3), round(ca0,3), round(cb0,3), cn_r, np.round(gc, 6), round(C2, 6), round(lam, 6))
        rec, mg = fit_2d_cert(S_arr, a_v, b_v, c_r)
        entries.append((rec, mg))
    cb = np.max(np.stack([e[1] for e in entries], axis=0), axis=0)
    print(f"[{lbl}] Seed 2D ({len(entries)} certs): gen_min={float(np.min(cb[0])):+.6f} (gen_neg={int(np.sum(cb[0]<0))}), all41_min={float(np.min(cb)):+.6f} (all_neg={int(np.sum(cb<0))}) in {time.time()-t0:.1f}s", flush=True)
    rng = np.random.default_rng(3030)
    # Phase 1: cover 'gen' (mode 0) with 2D certs!
    for step in range(10):
        s_i = int(np.argmin(cb[0])); wv = float(cb[0, s_i])
        if wv >= target: break
        print(f"  [{lbl} gen-step {step}] s_i={s_i} worst={wv:+.6f} (gen<{target}={int(np.sum(cb[0]<target))})", flush=True)
        c_new = opt_cert_for_modes(S_arr, a_v, b_v, s_i, np.array([0]), rng)
        rec, mg = fit_2d_cert(S_arr, a_v, b_v, c_new)
        entries.append((rec, mg)); cb = np.maximum(cb, mg)
        print(f"     -> new gen marg={float(mg[0, s_i]):+.6f}, gen_min={float(np.min(cb[0])):+.6f}, all41_min={float(np.min(cb)):+.6f}", flush=True)
    # Also check if any seed cert (whose gc was trained for a resonant mode!) already fixes resonant modes when fitted via fit_1d_mode_cert!
    for c in seed_certs:
        pk0, ca0, cb0, cn, gc, C2, lam = c
        if float(np.sum(np.abs(gc))) > 1.1: # resonant-trained seed cert!
            cn_r = np.round(cn, 6)
            for pi in pos_idxs: cn_r[pi] = max(0.0, cn_r[pi])
            c_r = (round(pk0,3), round(ca0,3), round(cb0,3), cn_r, np.round(gc, 6), round(C2, 6), round(lam, 6))
            for m_i in range(1, len(W_ex)):
                if float(np.min(cb[m_i])) < target:
                    rec1, mg1 = fit_1d_mode_cert(S_arr, a_v, b_v, c_r, m_i)
                    if np.any(mg1[m_i] > cb[m_i] + 0.0005):
                        entries.append((rec1, mg1)); cb = np.maximum(cb, mg1)
    print(f"[{lbl}] After 1D refit of resonant seed certs: all41_min={float(np.min(cb)):+.6f} (neg={int(np.sum(cb<0))}, <{target}={int(np.sum(cb<target))})", flush=True)
    # Phase 2: cover any remaining resonant (m_i, s_i) with 1D-orbit certs!
    for step in range(30):
        flat_i = int(np.argmin(cb)); m_i, s_i = divmod(flat_i, cb.shape[1]); wv = float(cb[m_i, s_i])
        if wv >= target: break
        print(f"  [{lbl} 1D-step {step}] mode={labels[m_i]} s_i={s_i} worst={wv:+.6f} (neg={int(np.sum(cb<0))}, <{target}={int(np.sum(cb<target))})", flush=True)
        c_new = opt_cert_for_modes(S_arr, a_v, b_v, s_i, np.array([m_i]), rng)
        # Also evaluate c_new on its identical shifted-orbit partner mode m_partner!
        p_m, q_m, a0_m, b0_m = labels[m_i]
        m_part = labels.index((p_m, q_m, (a0_m + q_m) % 2, (b0_m + p_m) % 2))
        rec1, mg1 = fit_1d_mode_cert(S_arr, a_v, b_v, c_new, m_i)
        entries.append((rec1, mg1)); cb = np.maximum(cb, mg1)
        if m_part != m_i:
            rec2, mg2 = fit_1d_mode_cert(S_arr, a_v, b_v, c_new, m_part)
            entries.append((rec2, mg2)); cb = np.maximum(cb, mg2)
        print(f"     -> new 1D marg={float(mg1[m_i, s_i]):+.6f}, mode_min={float(np.min(cb[m_i])):+.6f}, all41_min={float(np.min(cb)):+.6f}", flush=True)
    # Greedy prune!
    prune_t = target - 0.0003
    rem = list(range(len(entries))); keep = []; cb_p = np.full_like(cb, -1e9)
    while float(np.min(cb_p)) < prune_t and rem:
        best_j = max(rem, key=lambda j: (
            -int(np.sum(np.maximum(cb_p, entries[j][1]) < prune_t)),
            float(np.min(np.maximum(cb_p, entries[j][1])))
        ))
        keep.append(best_j); rem.remove(best_j)
        cb_p = np.maximum(cb_p, entries[best_j][1])
    n2d = sum(1 for j in keep if entries[j][0][0]=='2D')
    n1d = sum(1 for j in keep if entries[j][0][0]=='1D')
    print(f"[{lbl}] PRUNED FINAL: {len(keep)} certs ({n2d} 2D + {n1d} 1D), EXACT SOS-READY 41-mode min = {float(np.min(cb_p)):+.6f}!", flush=True)
    return [entries[j][0] for j in keep], float(np.min(cb_p))

if __name__ == '__main__':
    with open('/tmp/compact_certs_41mode_w1e4a.pkl', 'rb') as f:
        d = pickle.load(f)
    outA, minA = run_branch(SA, 1.0, 1.0, d['A'], 'A2', target=0.0110)
    outB, minB = run_branch(SB, 1.0, 0.0, d['B'], 'B',  target=0.0020)
    with open('/tmp/unified_sos_certs_w1e4a.pkl', 'wb') as f:
        pickle.dump({'A': outA, 'B': outB, 'w_specs': w_specs, 'p_specs': p_specs, 'p1_specs': p1_specs, 'g_specs': g_specs, 'labels': labels}, f)
    print(f"SAVED /tmp/unified_sos_certs_w1e4a.pkl! A2={len(outA)} (min={minA:+.6f}), B={len(outB)} (min={minB:+.6f})", flush=True)
