import numpy as np
from math import gcd
from scipy.optimize import minimize

with open('/tmp/polish_certs_w1e4a.py') as f:
    src = f.read().split('# Seed Branch B')[0]
ns = {}
exec(src, ns)
d = np.load('/tmp/certs_polished_all_w1e4a.npz')

# Optimize on FINE grid (Na=24, Nb=24, Nx=97 on [-7.2, 7.2] dx=0.15, Nphi=48 dphi=0.131) with bounded |gc|!
Na, Nb, Nx_f, Np_f = 24, 24, 97, 48
alphas, betas = ns['alphas'], ns['betas']
AA, BB = np.meshgrid(alphas, betas, indexing='ij')
Em, G_flat, Ng = ns['Em'], ns['G_flat'], ns['Ng']
xs_f = np.linspace(-7.2, 7.2, Nx_f); x2_f = xs_f**2
phis_f = np.linspace(0, 2*np.pi, Np_f, endpoint=False)
Ephi_f = {n: np.exp(1j * n * phis_f)[None, None, :] for n in range(1, 6)}

def build_basis_grid(pk0, a_v, b_v, xs_arr):
    ab_diff = a_v - b_v
    Ep_w = np.exp(-1j * (BB[:, :, None] + xs_arr[None, None, :] + 2.0 * pk0 * np.sin(AA[:, :, None])))
    O1 = np.ones_like(Ep_w)
    by_n = {n: [] for n in range(6)}; specs_by_n = {n: [] for n in range(6)}
    def add_Z(n_phi, Z_arr, spec):
        by_n[n_phi].append(Z_arr.reshape(Na*Nb, len(xs_arr))); specs_by_n[n_phi].append(spec)
    add_Z(1, O1, ('invM', 1, 1.0)); add_Z(1, Em[-1][:,:,None]*O1, ('hk_a', 1.0))
    for m in range(1, 7): add_Z(1, Em[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(1, Ep_w, ('invM', 1, 1.0)); add_Z(1, Em[1][:,:,None]*Ep_w, ('hk_b', 1.0))
    for m in range(1, 7): add_Z(1, Em[-m][:,:,None]*Ep_w, ('zero', 0.0))
    for r in (1, 2):
        Pr = np.conj(Ep_w)**r; Qr1 = Ep_w**(r+1)
        add_Z(1, Pr, ('invM', 2*r+1, 1.0)); add_Z(1, Qr1, ('invM', 2*r+1, 1.0))
        add_Z(1, Em[-1][:,:,None]*Pr - Em[1][:,:,None]*Qr1, ('invM', 2*r+1, ab_diff))
        for m in range(1, 5): add_Z(1, Em[m][:,:,None]*Pr, ('zero', 0.0)); add_Z(1, Em[-m][:,:,None]*Qr1, ('zero', 0.0))
    Ep2 = Ep_w**2
    add_Z(2, O1, ('invM', 2, 1.0)); add_Z(2, Em[-1][:,:,None]*O1, ('B1sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(2, Ep2, ('invM', 2, 1.0)); add_Z(2, Em[1][:,:,None]*Ep2, ('B2sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em[-m][:,:,None]*Ep2, ('zero', 0.0))
    Pr1 = np.conj(Ep_w); Qr3 = Ep_w**3
    add_Z(2, Pr1, ('invM', 4, 1.0)); add_Z(2, Qr3, ('invM', 4, 1.0))
    add_Z(2, Em[-1][:,:,None]*Pr1 - Em[1][:,:,None]*Qr3, ('invM', 4, 2.0*ab_diff))
    for m in range(1, 5): add_Z(2, Em[m][:,:,None]*Pr1, ('zero', 0.0)); add_Z(2, Em[-m][:,:,None]*Qr3, ('zero', 0.0))
    for n in (3, 4, 5):
        Epn = Ep_w**n
        add_Z(n, O1, ('invM', n, 1.0)); add_Z(n, Epn, ('invM', n, 1.0))
        add_Z(n, Em[-1][:,:,None]*O1 - Em[1][:,:,None]*Epn, ('invM', n, float(n)*ab_diff))
        for m in range(1, 6): add_Z(n, Em[m][:,:,None]*O1, ('zero', 0.0)); add_Z(n, Em[-m][:,:,None]*Epn, ('zero', 0.0))
    for md, sp in [(np.ones_like(AA), ('invM', 2, 1.0)), (Em[1], ('Phik', 1.0))] + [(Em[-m], ('zero', 0.0)) for m in range(1, 7)]:
        by_n[0].append(np.real(md[:,:,None]*Ep_w).reshape(Na*Nb, len(xs_arr))); specs_by_n[0].append(sp)
    for r in (2, 3, 4):
        Epr = Ep_w**r; by_n[0].append(np.real(Epr).reshape(Na*Nb, len(xs_arr))); specs_by_n[0].append(('invM', 2*r, 1.0))
        for m in range(1, 6): by_n[0].append(np.real(Em[-m][:,:,None]*Epr).reshape(Na*Nb, len(xs_arr))); specs_by_n[0].append(('zero', 0.0))
    T_f = {}; sl = {}; specs = []; cur = 0
    for n in range(6):
        T_f[n] = np.stack(by_n[n], axis=-1); kn = T_f[n].shape[-1]; sl[n] = (cur, cur+kn); cur += kn; specs.extend(specs_by_n[n])
    return T_f, sl, specs, cur

def slope_W_Q(p, q, eps):
    if p is None:
        Q = np.eye(Ng); Q[0, 0] = 0.0
        return np.full(Na*Nb, 1.0/(Na*Nb)), Q
    K = np.zeros((Na, Nb), dtype=np.complex128)
    for n in range(-11, 12):
        if (n * p) % q == 0:
            m = -(n * p) // q
            if -11 <= m <= 11: K[m % Na, n % Nb] = eps ** abs(n)
    W = np.real(np.fft.ifft2(K)).reshape(Na * Nb)
    rows_g = {}
    idx = 1
    for m in range(2, 8):
        idx += 1; j = m * q; v = rows_g.setdefault(j, np.zeros(Ng)); v[idx] += 1.0; idx += 1
    for n in range(1, 6):
        for m in range(-7, 2*n):
            idx += 1; j = n * p - m * q; v = rows_g.setdefault(j, np.zeros(Ng)); v[idx] -= (eps ** n); idx += 1
    Q = sum((np.outer(v, v) for v in rows_g.values()), np.zeros((Ng, Ng)))
    return W, Q

def opt_fine_multi(st, target_modes, rng):
    M, E_low, E_tail, pk, hk, Phi_k = st
    pk0 = round(float(pk) * 1000.0) / 1000.0
    T_f, sl, specs, Nm = build_basis_grid(pk0, 1.0, 0.0, xs_f)
    dl_pt = np.array([float(ns['eval_lhs_vec']([sp], [1.0], np.array([M]), np.array([hk]), np.array([Phi_k]), 1.0, 0.0)[0]) for sp in specs])
    W_list, Q_list = [], []
    for md in target_modes:
        W, Q = slope_W_Q(*((None, None, None) if md == 'gen' else md))
        W_list.append(W); Q_list.append(Q)
    E_low_opt = max(float(E_low), 0.0015)
    E_tail_opt = max(float(E_tail) + (float(pk) - pk0)**2, 0.0015)
    # Bounds: c in [-1, 1], log_C2 in [-2.0, 0.7], log_lam in [-2.5, 0.8], gc[0]=0, gc[1:] in [-0.35, 0.35] (so ||gs||_inf <= 2.0 ALWAYS!)
    bnds = [(-1.0, 1.0)]*Nm + [(-2.0, 0.7), (-2.5, 0.8), (0.0, 0.0)] + [(-0.35, 0.35)]*(Ng - 1)
    def vg(all_p):
        c = all_p[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6; cn = c / sc
        C2 = float(np.exp(all_p[Nm])); lam_hi = float(np.exp(all_p[Nm+1]))
        gc = all_p[Nm+2:]
        gs = G_flat @ gc
        H3 = ((T_f[0] @ cn[sl[0][0]:sl[0][1]]) - gs[:, None]*xs_f[None, :] - C2*x2_f[None, :])[:, :, None]
        for n in range(1, 6): H3 = H3 + np.real((T_f[n] @ cn[sl[n][0]:sl[n][1]])[:, :, None] * Ephi_f[n])
        H_flat = H3.reshape(Na*Nb, Nx_f*Np_f)
        tau = 0.0008
        mx = np.max(H_flat, axis=1, keepdims=True); ex = np.exp((H_flat - mx)/tau); sm = np.sum(ex, axis=1, keepdims=True)
        u_pt = np.squeeze(mx, 1) + tau*np.log(np.squeeze(sm, 1))
        ex_sm = ex / sm
        lhs = float(np.dot(dl_pt, cn))
        base_v = 2*C2*E_low_opt + 2*(C2+lam_hi)*E_tail_opt
        # Softmax over the target_modes so a SINGLE cert simultaneously beats gen + (3,1,1) + (4,1,1)!
        losses = []
        for W_m, Q_m in zip(W_list, Q_list):
            n2g = 0.5 * float(gc @ (Q_m @ gc))
            rhs = float(np.dot(W_m, u_pt)) + n2g/(4*lam_hi) + base_v
            losses.append(-(lhs - rhs))
        tau_m = 0.0010
        lmx = max(losses); lex = np.array([np.exp((L - lmx)/tau_m) for L in losses]); lsm = float(np.sum(lex)); lw = lex / lsm
        obj = lmx + tau_m * np.log(lsm) + 0.01*(sc - 1.0)**2 + 0.0005*float(np.sum(gc**2))
        W_eff = sum(lw[k]*W_list[k] for k in range(len(lw)))
        Q_eff = sum(lw[k]*Q_list[k] for k in range(len(lw)))
        w = (ex_sm * W_eff[:, None]).reshape(Na*Nb, Nx_f, Np_f)
        dr_cn = np.zeros(Nm); wx = np.sum(w, axis=2)
        dr_cn[sl[0][0]:sl[0][1]] = np.einsum('ij,ijk->k', wx, T_f[0])
        for n in range(1, 6): dr_cn[sl[n][0]:sl[n][1]] = np.real(np.einsum('ij,ijk->k', np.sum(w * Ephi_f[n], axis=2), T_f[n]))
        g_cn = -(dl_pt - dr_cn)
        grad = np.zeros_like(all_p)
        grad[:Nm] = (g_cn - float(np.dot(g_cn, cn)) * cn) / sc + 0.02 * (sc - 1.0) * cn
        n2g_eff = 0.5 * sum(lw[k]*float(gc @ (Q_list[k] @ gc)) for k in range(len(lw)))
        grad[Nm] = C2 * (-float(np.sum(wx * x2_f[None,:])) + 2*(E_low_opt + E_tail_opt))
        grad[Nm+1] = lam_hi * (-n2g_eff/(4*lam_hi**2) + 2*E_tail_opt)
        grad[Nm+2:] = -(G_flat.T @ (wx @ xs_f)) + (Q_eff @ gc)/(4*lam_hi) + 0.001*gc
        grad[Nm+2] = 0.0
        return obj, grad
    # Warm-start from best existing cert nr 18!
    x0 = np.concatenate([d['cs_B'][-1], [np.log(0.28), np.log(0.22)], np.clip(d['gcs_B'][-1], -0.35, 0.35)])
    x0[Nm+2] = 0.0
    r1 = minimize(vg, x0, jac=True, method='L-BFGS-B', bounds=bnds, options={'maxiter': 140})
    x1 = np.concatenate([rng.normal(scale=0.12, size=Nm), [-1.1, -1.1, 0.0], np.zeros(Ng-1)])
    r2 = minimize(vg, x1, jac=True, method='L-BFGS-B', bounds=bnds, options={'maxiter': 140})
    best_r = r1 if r1.fun <= r2.fun else r2
    ap = best_r.x; c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6
    gc_out = ap[Nm+2:].copy(); gc_out[0] = 0.0
    return pk0, c/sc, gc_out, float(np.exp(ap[Nm])), float(np.exp(ap[Nm+1]))

SB = ns['build_dense_states'](1.0, 0.0, ns['M_min_B'])
Ms, Elos, Ehis, pks, hks, Phiks = [SB[:,i] for i in range(6)]
modes = [(p, q, eps) for q in range(1, 7) for p in range(2*q+1, 25) if gcd(p, q) == 1 for eps in (1, -1)]

# Fine verification grid: 161 x 64
xs_v = np.linspace(-8.0, 8.0, 161); x2_v = xs_v**2
phis_v = np.linspace(0, 2*np.pi, 64, endpoint=False)
Ephi_v = {n: np.exp(1j * n * phis_v)[None, None, :] for n in range(1, 6)}

def eval_cert_verif(pk0, c, gc, C2, lam_hi):
    T_v, sl_v, specs, _ = build_basis_grid(float(pk0), 1.0, 0.0, xs_v)
    gs = G_flat @ gc
    H3 = ((T_v[0] @ c[sl_v[0][0]:sl_v[0][1]]) - gs[:, None]*xs_v[None, :] - C2*x2_v[None, :])[:, :, None]
    for n in range(1, 6): H3 = H3 + np.real((T_v[n] @ c[sl_v[n][0]:sl_v[n][1]])[:, :, None] * Ephi_v[n])
    U2d = np.max(H3.reshape(Na*Nb, len(xs_v)*len(phis_v)), axis=1).reshape(Na, Nb)
    U_fft = np.fft.fft2(U2d) / (Na * Nb)
    lhs = ns['eval_lhs_vec'](specs, c, Ms, hks, Phiks, 1.0, 0.0)
    base_var = 2*C2*Elos + 2*(C2+lam_hi)*(Ehis + (pks - pk0)**2)
    out = {'gen': lhs - (float(np.real(U_fft[0, 0])) + 0.5*float(np.sum(gc[1:]**2))/(4.0*lam_hi) + base_var)}
    for (p, q, eps) in modes:
        avg_U = 0.0
        for n in range(-11, 12):
            if (n * p) % q == 0:
                m = -(n * p) // q
                if -11 <= m <= 11: avg_U += float(np.real(U_fft[m % Na, n % Nb])) * (eps ** abs(n))
        freq_sin = {}
        idx = 1
        for m in range(2, 8): idx += 1; j = m * q; freq_sin[j] = freq_sin.get(j, 0.0) + gc[idx]; idx += 1
        for n in range(1, 6):
            for m in range(-7, 2*n): idx += 1; j = n * p - m * q; freq_sin[j] = freq_sin.get(j, 0.0) - (eps ** n) * gc[idx]; idx += 1
        out[(p, q, eps)] = lhs - (avg_U + 0.5 * sum(v*v for v in freq_sin.values())/(4.0*lam_hi) + base_var)
    return out, float(np.mean(U2d)), float(np.max(np.abs(gs)))

pks_B = list(d['pks_B']); cs_B = list(d['cs_B']); gcs_B = list(d['gcs_B']); C2s_B = list(d['C2s_B']); lams_B = list(d['lams_B'])
cert_margs = [eval_cert_verif(pks_B[j], cs_B[j], gcs_B[j], C2s_B[j], lams_B[j])[0] for j in range(len(pks_B))]
print("Evaluated 19 initial certs on 161x64 verification grid!", flush=True)

rng = np.random.default_rng(20261219)
for step in range(8):
    worst_per_md = []
    for md in ['gen'] + modes:
        bm = np.max(np.stack([cm[md] for cm in cert_margs], axis=0), axis=0)
        idx = int(np.argmin(bm))
        worst_per_md.append((float(bm[idx]), md, idx))
    worst_per_md.sort(key=lambda t: t[0])
    w_val, w_md, w_idx = worst_per_md[0]
    print(f"Step {step}: TRUE 161x64 global worst = {w_val:+.6f} at mode={w_md} idx={w_idx}", flush=True)
    if w_val >= 0.0022: break
    # Target 'gen', (3,1,1), (4,1,1), and w_md simultaneously!
    t_mds = ['gen', (3, 1, 1), (4, 1, 1)]
    if w_md not in t_mds: t_mds.append(w_md)
    pk0, c, gc, C2, lam = opt_fine_multi(SB[w_idx], t_mds, rng)
    cm, um, gmax = eval_cert_verif(pk0, c, gc, C2, lam)
    print(f"   -> added fine multi-slope cert: pk0={pk0:+.3f}, ||gc||2={np.linalg.norm(gc):.3f}, max|g|={gmax:.3f}, C2={C2:.4f}, lam={lam:.4f}, U_mean={um:.4f}, at_w={cm[w_md][w_idx]:+.6f}", flush=True)
    pks_B.append(pk0); cs_B.append(c); gcs_B.append(gc); C2s_B.append(C2); lams_B.append(lam)
    cert_margs.append(cm)

keep = []; rem = list(range(len(cert_margs)))
cur_best = {md: np.full(len(SB), -1e9) for md in ['gen'] + modes}
while True:
    worst_val = min(float(v.min()) for v in cur_best.values())
    if worst_val >= 0.0020 or not rem: break
    best_j = max(rem, key=lambda j: (
        -sum(int(np.sum(np.maximum(cur_best[md], cert_margs[j][md]) < 0.0020)) for md in ['gen'] + modes),
        min(float(np.maximum(cur_best[md], cert_margs[j][md]).min()) for md in ['gen'] + modes)
    ))
    keep.append(best_j); rem.remove(best_j)
    for md in ['gen'] + modes: cur_best[md] = np.maximum(cur_best[md], cert_margs[best_j][md])
    print(f"  Pruned keep={len(keep)}: TRUE 161x64 global_min={min(float(v.min()) for v in cur_best.values()):+.6f} (||gc||2={np.linalg.norm(gcs_B[best_j]):.3f}, C2={C2s_B[best_j]:.4f}, lam={lams_B[best_j]:.4f})", flush=True)

np.savez('/tmp/certs_true_verified_w1e4a.npz',
         pks_B=np.array([pks_B[j] for j in keep]), cs_B=np.array([cs_B[j] for j in keep]),
         gcs_B=np.array([gcs_B[j] for j in keep]), C2s_B=np.array([C2s_B[j] for j in keep]), lams_B=np.array([lams_B[j] for j in keep]),
         pks_A=d['pks_A'], cs_A=d['cs_A'], gcs_A=d['gcs_A'], C2s_A=d['C2s_A'], lams_A=d['lams_A'])
print(f"SAVED /tmp/certs_true_verified_w1e4a.npz with {len(keep)} TRUE B-certs and 4 A-certs!", flush=True)
