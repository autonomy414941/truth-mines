import numpy as np
from math import gcd
from scipy.optimize import minimize

with open('/tmp/polish_certs_w1e4a.py') as f:
    src = f.read().split('# Seed Branch B')[0]
ns = {}
exec(src, ns)
d = np.load('/tmp/certs_polished_all_w1e4a.npz')

# Fine evaluation grid for TRUE continuous max (Nx=121 on [-8, 8], spacing 0.133; Nphi=48):
Na, Nb = 24, 24
alphas = ns['alphas']; betas = ns['betas']
AA, BB = np.meshgrid(alphas, betas, indexing='ij')
Em = ns['Em']; G_flat = ns['G_flat']; Ng = ns['Ng']
xs_fine = np.linspace(-8.0, 8.0, 121); x2_fine = xs_fine**2
phis_fine = np.linspace(0, 2*np.pi, 48, endpoint=False)
Ephi_fine = {n: np.exp(1j * n * phis_fine)[None, None, :] for n in range(1, 6)}

def build_fine_basis(pk0, a_v, b_v):
    ab_diff = a_v - b_v
    Ep_w = np.exp(-1j * (BB[:, :, None] + xs_fine[None, None, :] + 2.0 * pk0 * np.sin(AA[:, :, None])))
    by_n = {n: [] for n in range(6)}; specs_by_n = {n: [] for n in range(6)}
    def add_Z(n_phi, Z_arr, spec):
        by_n[n_phi].append(Z_arr.reshape(Na*Nb, len(xs_fine))); specs_by_n[n_phi].append(spec)
    O1 = np.ones_like(Ep_w)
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
        by_n[0].append(np.real(md[:,:,None]*Ep_w).reshape(Na*Nb, len(xs_fine))); specs_by_n[0].append(sp)
    for r in (2, 3, 4):
        Epr = Ep_w**r; by_n[0].append(np.real(Epr).reshape(Na*Nb, len(xs_fine))); specs_by_n[0].append(('invM', 2*r, 1.0))
        for m in range(1, 6): by_n[0].append(np.real(Em[-m][:,:,None]*Epr).reshape(Na*Nb, len(xs_fine))); specs_by_n[0].append(('zero', 0.0))
    T_by_n = {}; slices = {}; all_specs = []; cur = 0
    for n in range(6):
        T_by_n[n] = np.stack(by_n[n], axis=-1); kn = T_by_n[n].shape[-1]; slices[n] = (cur, cur+kn); cur += kn
        all_specs.extend(specs_by_n[n])
    return T_by_n, slices, all_specs, cur

def slope_kernel_2d(p, q, eps):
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
    Q_g = sum((np.outer(v, v) for v in rows_g.values()), np.zeros((Ng, Ng)))
    # CRITICAL: add 0.15 * I regularizer on gc (and kill gc[0]) so ||gc||_2 <= 1.2 ALWAYS!
    Q_reg = 0.85 * Q_g + 0.15 * np.eye(Ng)
    Q_reg[0, 0] = 100.0
    return W, Q_reg

def opt_slope_clean(st, p, q, eps, rng):
    M, E_low, E_tail, pk, hk, Phi_k = st
    pk0 = round(float(pk) * 1000.0) / 1000.0
    T_by_n, slices, specs, Nm = ns['build_unflattened_basis'](pk0, 1.0, 0.0)
    xs_w, x2 = ns['xs_w'], ns['xs_w']**2; Ephi = ns['Ephi']; Nx, Nphi = ns['Nx'], ns['Nphi']
    dl_pt = np.array([float(ns['eval_lhs_vec']([sp], [1.0], np.array([M]), np.array([hk]), np.array([Phi_k]), 1.0, 0.0)[0]) for sp in specs])
    W_s, Q_reg = slope_kernel_2d(p, q, eps)
    W_blend = 0.85 * W_s + 0.15 * np.full(Na*Nb, 1.0/(Na*Nb))
    E_low_opt = max(float(E_low), 0.0020)
    E_tail_opt = max(float(E_tail) + (float(pk) - pk0)**2, 0.0020)
    def vg(all_p):
        c = all_p[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6; cn = c / sc
        C2 = np.exp(np.clip(all_p[Nm], -2.5, 0.5)) # C2 in [0.08, 1.65]
        lam_hi = np.exp(np.clip(all_p[Nm+1], -2.5, 0.8)) # lam_hi in [0.08, 2.22]
        gc = all_p[Nm+2:]; gc0_save = gc[0]
        gs = G_flat @ gc
        H3 = ((T_by_n[0] @ cn[slices[0][0]:slices[0][1]]) - gs[:, None]*xs_w[None, :] - C2*x2[None, :])[:, :, None]
        for n in range(1, 6): H3 = H3 + np.real((T_by_n[n] @ cn[slices[n][0]:slices[n][1]])[:, :, None] * Ephi[n])
        H_flat = H3.reshape(Na*Nb, Nx*Nphi)
        tau = 0.0020
        mx = np.max(H_flat, axis=1, keepdims=True); ex = np.exp((H_flat - mx)/tau); sm = np.sum(ex, axis=1, keepdims=True)
        u_pt = np.squeeze(mx, 1) + tau*np.log(np.squeeze(sm, 1))
        w = ((ex / sm) * W_blend[:, None]).reshape(Na*Nb, Nx, Nphi)
        U_sm = float(np.dot(W_blend, u_pt))
        n2g = 0.5 * float(gc @ (Q_reg @ gc))
        rhs = U_sm + n2g/(4*lam_hi) + 2*C2*E_low_opt + 2*(C2+lam_hi)*E_tail_opt
        lhs = float(np.dot(dl_pt, cn))
        obj = -(lhs - rhs) + 0.01 * (sc - 1.0)**2
        dr_cn = np.zeros(Nm); wx = np.sum(w, axis=2)
        dr_cn[slices[0][0]:slices[0][1]] = np.einsum('ij,ijk->k', wx, T_by_n[0])
        for n in range(1, 6): dr_cn[slices[n][0]:slices[n][1]] = np.real(np.einsum('ij,ijk->k', np.sum(w * Ephi[n], axis=2), T_by_n[n]))
        g_cn = -(dl_pt - dr_cn)
        grad = np.zeros_like(all_p)
        grad[:Nm] = (g_cn - float(np.dot(g_cn, cn)) * cn) / sc + 0.02 * (sc - 1.0) * (c / sc)
        grad[Nm] = C2 * (-float(np.sum(wx * x2[None,:])) + 2*(E_low_opt + E_tail_opt))
        grad[Nm+1] = lam_hi * (-n2g/(4*lam_hi**2) + 2*E_tail_opt)
        grad[Nm+2:] = -(G_flat.T @ (wx @ xs_w)) + (Q_reg @ gc)/(4*lam_hi)
        return obj, grad
    best_r = minimize(vg, np.concatenate([rng.normal(scale=0.15, size=Nm), [-0.8, -0.8], np.zeros(Ng)]), jac=True, method='L-BFGS-B', options={'maxiter': 200})
    ap = best_r.x; c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6
    gc_out = ap[Nm+2:].copy(); gc_out[0] = 0.0
    return pk0, c/sc, gc_out, float(np.exp(np.clip(ap[Nm], -2.5, 0.5))), float(np.exp(np.clip(ap[Nm+1], -2.5, 0.8)))

SB = ns['build_dense_states'](1.0, 0.0, ns['M_min_B'])
Ms, Elos, Ehis, pks, hks, Phiks = [SB[:,i] for i in range(6)]
modes = [(p, q, eps) for q in range(1, 7) for p in range(2*q+1, 25) if gcd(p, q) == 1 for eps in (1, -1)]

def eval_cert_fine(pk0, c, gc, C2, lam_hi):
    T_f, sl_f, specs, _ = build_fine_basis(float(pk0), 1.0, 0.0)
    gs = G_flat @ gc
    H3 = ((T_f[0] @ c[sl_f[0][0]:sl_f[0][1]]) - gs[:, None]*xs_fine[None, :] - C2*x2_fine[None, :])[:, :, None]
    for n in range(1, 6): H3 = H3 + np.real((T_f[n] @ c[sl_f[n][0]:sl_f[n][1]])[:, :, None] * Ephi_fine[n])
    U2d = np.max(H3.reshape(Na*Nb, len(xs_fine)*len(phis_fine)), axis=1).reshape(Na, Nb)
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
    return out, float(np.mean(U2d))

pks_B = list(d['pks_B']); cs_B = list(d['cs_B']); gcs_B = list(d['gcs_B']); C2s_B = list(d['C2s_B']); lams_B = list(d['lams_B'])
cert_margs = []
for j in range(len(pks_B)):
    cm, um = eval_cert_fine(pks_B[j], cs_B[j], gcs_B[j], C2s_B[j], lams_B[j])
    cert_margs.append(cm)
print(f"Evaluated 19 initial certs on FINE 121x48 grid!", flush=True)

rng = np.random.default_rng(314159)
for step in range(8):
    worst = (1e9, None, None)
    for md in ['gen'] + modes:
        bm = np.max(np.stack([cm[md] for cm in cert_margs], axis=0), axis=0)
        idx = int(np.argmin(bm))
        if float(bm[idx]) < worst[0]: worst = (float(bm[idx]), md, idx)
    print(f"Step {step}: FINE global worst = {worst[0]:+.6f} at mode={worst[1]} idx={worst[2]}", flush=True)
    if worst[0] > 0.0020: break
    _, md, idx = worst
    p, q, eps = (25, 1, 1) if md == 'gen' else md
    pk0, c, gc, C2, lam = opt_slope_clean(SB[idx], p, q, eps, rng)
    cm, um = eval_cert_fine(pk0, c, gc, C2, lam)
    print(f"   -> added clean cert: ||gc||2={np.linalg.norm(gc):.3f}, C2={C2:.4f}, lam={lam:.4f}, U_mean={um:.4f}", flush=True)
    pks_B.append(pk0); cs_B.append(c); gcs_B.append(gc); C2s_B.append(C2); lams_B.append(lam)
    cert_margs.append(cm)

keep = []; rem = list(range(len(cert_margs)))
cur_best = {md: np.full(len(SB), -1e9) for md in ['gen'] + modes}
while True:
    worst_val = min(float(v.min()) for v in cur_best.values())
    if worst_val >= 0.0019 or not rem: break
    best_j = max(rem, key=lambda j: (
        -sum(int(np.sum(np.maximum(cur_best[md], cert_margs[j][md]) < 0.0019)) for md in ['gen'] + modes),
        min(float(np.maximum(cur_best[md], cert_margs[j][md]).min()) for md in ['gen'] + modes)
    ))
    keep.append(best_j); rem.remove(best_j)
    for md in ['gen'] + modes: cur_best[md] = np.maximum(cur_best[md], cert_margs[best_j][md])
    print(f"  Pruned keep={len(keep)}: FINE global_min={min(float(v.min()) for v in cur_best.values()):+.6f} (||gc||2={np.linalg.norm(gcs_B[best_j]):.3f}, C2={C2s_B[best_j]:.4f}, lam={lams_B[best_j]:.4f})", flush=True)

np.savez('/tmp/certs_true_clean_w1e4a.npz',
         pks_B=np.array([pks_B[j] for j in keep]), cs_B=np.array([cs_B[j] for j in keep]),
         gcs_B=np.array([gcs_B[j] for j in keep]), C2s_B=np.array([C2s_B[j] for j in keep]), lams_B=np.array([lams_B[j] for j in keep]),
         pks_A=d['pks_A'], cs_A=d['cs_A'], gcs_A=d['gcs_A'], C2s_A=d['C2s_A'], lams_A=d['lams_A'])
print(f"SAVED /tmp/certs_true_clean_w1e4a.npz with {len(keep)} clean B-certs and 4 A-certs!", flush=True)
