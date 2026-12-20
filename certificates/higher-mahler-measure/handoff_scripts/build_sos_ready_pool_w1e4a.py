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

# Exact 41 modes: 'gen' + 10 coprime slopes x 4 phase pairs (a0, b0) in {0, 1}^2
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

# Precompute Stage A (MA_W=5, NG_W=3) and Stage B (MA_P=6, NB_P=3) LP matrices!
MA_W, NG_W = 5, 3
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

MA_P, NB_P = 6, 3
p_specs = [(0, 0, '1')]; p_cols = [np.ones((Na, Nb))]
for ma in range(-MA_P, MA_P+1):
    for nb in range(-NB_P, NB_P+1):
        if (ma, nb) <= (0, 0): continue
        ang = ma*AA + nb*BB
        p_specs.append((ma, nb, 'c')); p_cols.append(np.cos(ang))
        p_specs.append((ma, nb, 's')); p_cols.append(np.sin(ang))
B_P = np.stack(p_cols, axis=-1).reshape(Na*Nb, -1)
W_BP = W_ex @ B_P # (41, N_P)

sinA_flat = np.sin(AA).reshape(-1)
us_chk = np.linspace(-9.0, 9.0, 121)

def fit_stageAB_and_eval(S_arr, a_v, b_v, cert, active_modes=None):
    """Returns (w_sol, p_sol_dict_by_mode_group, margins_41_x_NS)"""
    pk0, ca0, cb0, cn, gc, C2, lam = cert
    F = ts.build_F_fourier(a_v, b_v, ca0, cb0, cn)
    # 1. Evaluate max_phi F on (Na, Nb):
    F_arr = np.zeros((Na, Nb, 48))
    for (ma, ng, np_), v in F.items():
        if (ma, ng, np_) < (-ma, -ng, -np_): continue
        mult = 1.0 if (ma, ng, np_) == (0, 0, 0) else 2.0
        ang = ma*al_g[:,None,None] + ng*ga_g[None,:,None] + np_*ph_g[None,None,:]
        F_arr += mult * (v.real * np.cos(ang) - v.imag * np.sin(ang))
    max_phi = np.max(F_arr, axis=2) # (Na, Nb)
    # Active (alpha, gamma) weights from u*:
    B1_ab = -(G_flat @ gc) + 4.0*C2*pk0*sinA_flat
    Phi0_ab = (G_flat @ gc)*(2.0*pk0*sinA_flat) - C2*((2.0*pk0*sinA_flat)**2)
    w_ag = np.full((Na, Nb), 0.02)
    # Fast FFT interpolation of max_phi along gamma:
    mp_fft = np.fft.rfft(max_phi, axis=1) # (Na, Nb//2 + 1)
    ks_g = np.arange(mp_fft.shape[1])
    # Evaluate max_phi(al_i, BB_ij + u) via trig interp:
    ga_u = BB.reshape(Na, Nb)[:, :, None] + us_chk[None, None, :] # (Na, Nb, 121)
    # real irfft evaluation:
    ang_k = ga_u[:, :, :, None] * ks_g[None, None, None, :]
    mult_k = np.where((ks_g == 0) | (ks_g == Nb//2), 1.0, 2.0)[None, None, None, :] / Nb
    mp_u = np.sum(mult_k * (mp_fft[:, None, None, :].real * np.cos(ang_k) - mp_fft[:, None, None, :].imag * np.sin(ang_k)), axis=-1)
    tot_u = mp_u.reshape(Na*Nb, 121) + B1_ab[:, None]*us_chk[None, :] - C2*(us_chk[None, :]**2)
    mx_u = np.max(tot_u, axis=1, keepdims=True)
    pr_u = np.exp((tot_u - mx_u)/0.015); pr_u /= np.sum(pr_u, axis=1, keepdims=True)
    ga_idx = (np.round(((ga_u.reshape(Na*Nb, 121) % (2*np.pi))/(2*np.pi))*Nb).astype(int)) % Nb
    al_idx = np.repeat(np.arange(Na), Nb)[:, None]
    np.add.at(w_ag, (al_idx, ga_idx), pr_u)
    c_W = B_W.T @ w_ag.reshape(-1)
    res_W = linprog(c_W, A_ub=-B_W, b_ub=-(max_phi.reshape(-1) + 0.00035), bounds=(None, None), method='highs')
    w_sol = res_W.x

    # 2. Evaluate max_{u in [-9, 9]} (W(al, be+u) + B1*u - C2*u^2 + Phi0) AND enforce tail at u0=9!
    W_u = np.full((Na, Nb, 121), w_sol[0])
    for coeff, (ma, ng, kd) in zip(w_sol[1:], w_specs[1:]):
        ang = ma*al_g[:, None, None] + ng*ga_u
        W_u += coeff * (np.cos(ang) if kd=='c' else np.sin(ang))
    W_l1 = abs(float(w_sol[0])) + float(np.sum(np.abs(w_sol[1:])))
    tail_9 = W_l1 + 9.0*np.abs(B1_ab) - 81.0*C2 + Phi0_ab
    rhs_P = np.maximum(np.max(W_u.reshape(Na*Nb, 121) + B1_ab[:, None]*us_chk[None, :] - C2*(us_chk[None, :]**2), axis=1) + Phi0_ab, tail_9) + 0.00035

    # Exact symbolic Fourier integral of P_upper(k*t + a0*pi, d*t + b0*pi) for all 41 modes!
    # Notice P_upper has ONLY modes (ma, nb) with |ma|<=MA_P=6, |nb|<=NB_P=3, so W_BP = W_ex @ B_P IS EXACT!
    Qg = np.einsum('mij,j->mi', Q_ex, gc)
    n2g = 0.5 * np.einsum('mi,i->m', Qg, gc)
    # L1-regularized LP: split p_sol = p_pos - p_neg (for non-constant modes 1..Np_v-1) so unused harmonics never blow up!
    Np_v = B_P.shape[1]
    if active_modes is None:
        base_c = W_BP[0]
    else:
        base_c = np.mean(W_BP[active_modes], axis=0)
    reg = 1e-6
    # Variables: [p0, p_pos[1:], p_neg[1:]] of length 1 + 2*(Np_v - 1)
    c_P = np.concatenate([[base_c[0]], base_c[1:] + reg, -base_c[1:] + reg])
    A_ub_P = np.hstack([-B_P[:, :1], -B_P[:, 1:], B_P[:, 1:]])
    bnds_P = [(None, None)] + [(0.0, None)] * (2 * (Np_v - 1))
    res_P = linprog(c_P, A_ub=A_ub_P, b_ub=-rhs_P, bounds=bnds_P, method='highs')
    x_P = res_P.x
    p_sol = np.concatenate([[x_P[0]], x_P[1:Np_v] - x_P[Np_v:]])
    U_m = W_BP @ p_sol
    lhs = eval_lhs_compact(build_compact_basis(np.array([0.0]), pk0, a_v, b_v, ca0, cb0)[2], cn, S_arr, a_v, b_v, ca0, cb0)
    Ms, Elos, Ehis, pks, hks, Phiks, _ = state_schur_helpers(S_arr, a_v, b_v)
    bvar = 2.0*C2*Elos + 2.0*(C2 + lam)*(Ehis + (pks - pk0)**2)
    marg = (lhs - bvar)[None, :] - (U_m + n2g/(4.0*lam))[:, None]
    return w_sol, p_sol, marg

def opt_smooth_cert(S_arr, a_v, b_v, s_i, m_idxs, rng):
    Ms, Elos, Ehis, pks, hks, Phiks, _ = state_schur_helpers(S_arr[[s_i]], a_v, b_v)
    M, Elo, Ehi, pk, hk, Phik = Ms[0], Elos[0], Ehis[0], pks[0], hks[0], Phiks[0]
    pk0 = round(float(pk)*1000)/1000.0
    ca0 = round(float((hk + a_v)/(M**2 - 1.0))*1000)/1000.0
    cb0 = round(float((hk + b_v)/(M**2 - 1.0))*1000)/1000.0
    T_o, sl, specs, pos_idxs, Nm = build_compact_basis(ns['xs_o'], pk0, a_v, b_v, ca0, cb0)
    dl_vec = np.array([float(eval_lhs_compact([sp], [1.0], S_arr[[s_i]], a_v, b_v, ca0, cb0)[0]) for sp in specs])
    W_sub = W_ex[m_idxs]; Q_sub = Q_ex[m_idxs]
    Elo_o = max(float(Elo), 0.001); Ehi_o = max(float(Ehi) + (float(pk) - pk0)**2, 0.001)
    pos_set = set(pos_idxs)
    bnds = [(0.0, 1.0) if i in pos_set else (-1.0, 1.0) for i in range(Nm)] + [(-1.8, 0.8), (-2.3, 1.0)] + [(-0.35, 0.35)]*Ng
    tau_s = 0.004 # Gently smoothed softmax avoids sharp kinks without losing sharpness!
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
        mmx = float(np.max(mp)); mex = np.exp((mp - mmx)/0.002); msm = float(np.sum(mex)); mw = mex/msm
        W_eff = mw @ W_sub; Qg_eff = mw @ Qg_m; n2g_eff = float(np.dot(mw, n2g_m))
        rhs = (mmx + 0.002*np.log(msm)) + 2.0*C2*Elo_o + 2.0*(C2+lam)*Ehi_o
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
    C2 = round(float(np.exp(ap[Nm])), 6)
    lam = round(float(np.exp(ap[Nm+1])), 6)
    gc = np.round(ap[Nm+2:], 6)
    return (pk0, ca0, cb0, cn, gc, C2, lam)

with open('/tmp/compact_certs_41mode_w1e4a.pkl', 'rb') as f:
    d = pickle.load(f)

def build_sos_verified_pool(S_arr, a_v, b_v, seed_certs, lbl, target=0.0045):
    t0 = time.time()
    entries = [] # list of (cert, w_sol, p_sol, marg)
    # First evaluate seed certs with mode-0 P_upper:
    for j, c in enumerate(seed_certs):
        # Round cert to 6 decimals (exact rationals N / 10^6!) right away!
        pk0, ca0, cb0, cn, gc, C2, lam = c
        specs = build_compact_basis(np.array([0.0]), pk0, a_v, b_v, ca0, cb0)[3]
        cn_r = np.round(cn, 6)
        for pi in specs: cn_r[pi] = max(0.0, cn_r[pi])
        c_r = (round(pk0,3), round(ca0,3), round(cb0,3), cn_r, np.round(gc, 6), round(C2, 6), round(lam, 6))
        w_s, p_s, mg = fit_stageAB_and_eval(S_arr, a_v, b_v, c_r, active_modes=[0])
        entries.append((c_r, w_s, p_s, mg))
    cb = np.max(np.stack([e[3] for e in entries], axis=0), axis=0)
    print(f"[{lbl}] Seed ({len(entries)} certs) EXACT StageA(5,3)+StageB(6,3) 41-mode min = {float(np.min(cb)):+.6f} (neg={int(np.sum(cb < 0.0))}, <{target}={int(np.sum(cb < target))}) in {time.time()-t0:.1f}s", flush=True)
    rng = np.random.default_rng(2027)
    for step in range(28):
        flat_i = int(np.argmin(cb))
        m_i, s_i = divmod(flat_i, cb.shape[1])
        wv = float(cb[m_i, s_i])
        if wv >= target: break
        # Group ALL deficient modes at s_i together so ONE smooth cert covers all 41 modes at s_i!
        act = [m for m in range(len(W_ex)) if cb[m, s_i] < target + 0.005]
        if 0 not in act: act = [0] + act
        print(f"  [{lbl} SOS-step {step}] mode={labels[m_i]} s_i={s_i} worst={wv:+.6f} (neg={int(np.sum(cb < 0.0))}, <{target}={int(np.sum(cb < target))})", flush=True)
        c_new = opt_smooth_cert(S_arr, a_v, b_v, s_i, np.array(act), rng)
        w_s, p_s, mg = fit_stageAB_and_eval(S_arr, a_v, b_v, c_new, active_modes=act)
        entries.append((c_new, w_s, p_s, mg))
        cb = np.maximum(cb, mg)
        print(f"     -> new StageAB marg at (m_i,s_i)={float(mg[m_i, s_i]):+.6f}, global StageAB min={float(np.min(cb)):+.6f}", flush=True)
    # Greedy prune!
    prune_t = target - 0.0005
    rem = list(range(len(entries))); keep = []; cb_p = np.full_like(cb, -1e9)
    while float(np.min(cb_p)) < prune_t and rem:
        best_j = max(rem, key=lambda j: (
            -int(np.sum(np.maximum(cb_p, entries[j][3]) < prune_t)),
            float(np.min(np.maximum(cb_p, entries[j][3])))
        ))
        keep.append(best_j); rem.remove(best_j)
        cb_p = np.maximum(cb_p, entries[best_j][3])
        print(f"  [{lbl} pruned {len(keep)}] EXACT StageAB 41-mode min={float(np.min(cb_p)):+.6f} (<{prune_t}={int(np.sum(cb_p < prune_t))})", flush=True)
    return [(entries[j][0], entries[j][1], entries[j][2]) for j in keep], float(np.min(cb_p))

if __name__ == '__main__':
    outA, minA = build_sos_verified_pool(SA, 1.0, 1.0, d['A'], 'A2', target=0.0120)
    outB, minB = build_sos_verified_pool(SB, 1.0, 0.0, d['B'], 'B',  target=0.0045)
    with open('/tmp/sos_ready_certs_w1e4a.pkl', 'wb') as f:
        pickle.dump({'A': outA, 'B': outB, 'w_specs': w_specs, 'p_specs': p_specs, 'g_specs': g_specs}, f)
    print(f"ALL DONE! A2={len(outA)} certs (StageAB min={minA:+.6f}), B={len(outB)} certs (StageAB min={minB:+.6f})!", flush=True)
