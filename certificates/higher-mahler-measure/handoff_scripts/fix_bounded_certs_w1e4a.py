import numpy as np
from math import gcd
from scipy.optimize import minimize

with open('/tmp/polish_certs_w1e4a.py') as f:
    src = f.read().split('# Seed Branch B')[0]
ns = {}
exec(src, ns)

d = np.load('/tmp/certs_polished_all_w1e4a.npz')
Na, Nb, Nx, Nphi = ns['Na'], ns['Nb'], ns['Nx'], ns['Nphi']
xs_w, x2 = ns['xs_w'], ns['xs_w']**2
Ng = ns['Ng']; G_flat = ns['G_flat']; Ephi = ns['Ephi']

def slope_kernel_2d(p, q, eps):
    K = np.zeros((Na, Nb), dtype=np.complex128)
    for n in range(-11, 12):
        if (n * p) % q == 0:
            m = -(n * p) // q
            if -11 <= m <= 11:
                K[m % Na, n % Nb] = eps ** abs(n)
    W = np.real(np.fft.ifft2(K)).reshape(Na * Nb)
    rows_g = {}
    idx = 1
    for m in range(2, 8):
        idx += 1; j = m * q
        v = rows_g.setdefault(j, np.zeros(Ng)); v[idx] += 1.0; idx += 1
    for n in range(1, 6):
        for m in range(-7, 2*n):
            idx += 1; j = n * p - m * q
            v = rows_g.setdefault(j, np.zeros(Ng)); v[idx] -= (eps ** n); idx += 1
    Q_g = sum((np.outer(v, v) for v in rows_g.values()), np.zeros((Ng, Ng)))
    return W, Q_g

def opt_for_slope_bounded(st, p, q, eps, rng):
    M, E_low, E_tail, pk, hk, Phi_k = st
    pk0 = round(float(pk) * 1000.0) / 1000.0
    T_by_n, slices, specs, Nm = ns['build_unflattened_basis'](pk0, 1.0, 0.0)
    dl_pt = np.array([float(ns['eval_lhs_vec']([sp], [1.0], np.array([M]), np.array([hk]), np.array([Phi_k]), 1.0, 0.0)[0]) for sp in specs])
    W_s, Q_g = slope_kernel_2d(p, q, eps)
    W_blend = 0.85 * W_s + 0.15 * np.full(Na*Nb, 1.0/(Na*Nb))
    # CRITICAL: enforce E_low_opt >= 0.002, E_tail_opt >= 0.002 so C2, lam_hi stay gentle (~0.2 - 1.5) and cover wide interval boxes!
    E_low_opt = max(float(E_low), 0.0020)
    E_tail_opt = max(float(E_tail) + (float(pk) - pk0)**2, 0.0020)
    def vg(all_p):
        c = all_p[:Nm]
        sc = float(np.sqrt(np.sum(c**2))) + 1e-6
        cn = c / sc
        # Parameterize C2, lam_hi ALREADY normalized (relative to ||cn||=1), clipped to [0.05, 2.5]!
        C2 = np.exp(np.clip(all_p[Nm], -3.0, 0.9))
        lam_hi = np.exp(np.clip(all_p[Nm+1], -3.0, 0.9))
        gc = all_p[Nm+2:]
        gs = G_flat @ gc
        H3 = ((T_by_n[0] @ cn[slices[0][0]:slices[0][1]]) - gs[:, None]*xs_w[None, :] - C2*x2[None, :])[:, :, None]
        for n in range(1, 6): H3 = H3 + np.real((T_by_n[n] @ cn[slices[n][0]:slices[n][1]])[:, :, None] * Ephi[n])
        H_flat = H3.reshape(Na*Nb, Nx*Nphi)
        tau = 0.0020
        mx = np.max(H_flat, axis=1, keepdims=True); ex = np.exp((H_flat - mx)/tau); sm = np.sum(ex, axis=1, keepdims=True)
        u_pt = np.squeeze(mx, 1) + tau*np.log(np.squeeze(sm, 1))
        w = ((ex / sm) * W_blend[:, None]).reshape(Na*Nb, Nx, Nphi)
        U_sm = float(np.dot(W_blend, u_pt))
        n2g = 0.5 * float(gc @ (Q_g @ gc))
        rhs = U_sm + n2g/(4*lam_hi) + 2*C2*E_low_opt + 2*(C2+lam_hi)*E_tail_opt
        lhs = float(np.dot(dl_pt, cn))
        obj = -(lhs - rhs) + 0.01 * (sc - 1.0)**2
        dr_cn = np.zeros(Nm)
        wx = np.sum(w, axis=2)
        dr_cn[slices[0][0]:slices[0][1]] = np.einsum('ij,ijk->k', wx, T_by_n[0])
        for n in range(1, 6):
            wn = np.sum(w * Ephi[n], axis=2)
            dr_cn[slices[n][0]:slices[n][1]] = np.real(np.einsum('ij,ijk->k', wn, T_by_n[n]))
        g_cn = -(dl_pt - dr_cn)
        # d(cn)/dc = (I - cn cn^T) / sc
        grad = np.zeros_like(all_p)
        grad[:Nm] = (g_cn - float(np.dot(g_cn, cn)) * cn) / sc + 0.02 * (sc - 1.0) * (c / sc)
        grad[Nm] = C2 * (-float(np.sum(wx * x2[None,:])) + 2*(E_low_opt + E_tail_opt))
        grad[Nm+1] = lam_hi * (-n2g/(4*lam_hi**2) + 2*E_tail_opt)
        grad[Nm+2:] = -(G_flat.T @ (wx @ xs_w)) + (Q_g @ gc)/(4*lam_hi)
        return obj, grad
    best_r = min((minimize(vg, np.concatenate([rng.normal(scale=0.15, size=Nm), [-1.2, -1.2], np.zeros(Ng)]), jac=True, method='L-BFGS-B', options={'maxiter': 120}) for _ in range(1)), key=lambda r: r.fun)
    ap = best_r.x; c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6
    return pk0, c/sc, ap[Nm+2:], float(np.exp(np.clip(ap[Nm], -3.0, 0.9))), float(np.exp(np.clip(ap[Nm+1], -3.0, 0.9)))

SB = ns['build_dense_states'](1.0, 0.0, ns['M_min_B'])
Ms, Elos, Ehis, pks, hks, Phiks = [SB[:,i] for i in range(6)]

# Keep ONLY seeded/polished certs that ALREADY have gentle C2 <= 5.0 and lam_hi <= 5.0!
pks_B, cs_B, gcs_B, C2s_B, lams_B = [], [], [], [], []
for pk0, c, gc, C2, lam in zip(d['pks_B'], d['cs_B'], d['gcs_B'], d['C2s_B'], d['lams_B']):
    if float(C2) <= 5.0 and float(lam) <= 5.0:
        pks_B.append(float(pk0)); cs_B.append(c); gcs_B.append(gc); C2s_B.append(float(C2)); lams_B.append(float(lam))
print(f"Kept {len(pks_B)} gentle certs from polished pool (max C2={max(C2s_B):.4f}, max lam={max(lams_B):.4f})", flush=True)

def eval_cert_all_modes(pk0, c, gc, C2, lam_hi, modes):
    T_by_n, slices, specs, _ = ns['build_unflattened_basis'](float(pk0), 1.0, 0.0)
    gs = G_flat @ gc
    H3 = ((T_by_n[0] @ c[slices[0][0]:slices[0][1]]) - gs[:, None]*xs_w[None, :] - C2*x2[None, :])[:, :, None]
    for n in range(1, 6): H3 = H3 + np.real((T_by_n[n] @ c[slices[n][0]:slices[n][1]])[:, :, None] * Ephi[n])
    U2d = np.max(H3.reshape(Na*Nb, Nx*Nphi), axis=1).reshape(Na, Nb)
    U_fft = np.fft.fft2(U2d) / (Na * Nb)
    lhs = ns['eval_lhs_vec'](specs, c, Ms, hks, Phiks, 1.0, 0.0)
    base_var = 2*C2*Elos + 2*(C2+lam_hi)*(Ehis + (pks - pk0)**2)
    out = {}
    out['gen'] = lhs - (float(np.real(U_fft[0, 0])) + 0.5*float(np.sum(gc[1:]**2))/(4.0*lam_hi) + base_var)
    for (p, q, eps) in modes:
        avg_U = 0.0
        for n in range(-11, 12):
            if (n * p) % q == 0:
                m = -(n * p) // q
                if -11 <= m <= 11:
                    avg_U += float(np.real(U_fft[m % Na, n % Nb])) * (eps ** abs(n))
        freq_sin = {}
        idx = 1
        for m in range(2, 8):
            idx += 1; j = m * q; freq_sin[j] = freq_sin.get(j, 0.0) + gc[idx]; idx += 1
        for n in range(1, 6):
            for m in range(-7, 2*n):
                idx += 1; j = n * p - m * q; freq_sin[j] = freq_sin.get(j, 0.0) - (eps ** n) * gc[idx]; idx += 1
        n2g_s = 0.5 * sum(v*v for v in freq_sin.values())
        out[(p, q, eps)] = lhs - (avg_U + n2g_s/(4.0*lam_hi) + base_var)
    return out

modes = [(p, q, eps) for q in range(1, 7) for p in range(2*q+1, 25) if gcd(p, q) == 1 for eps in (1, -1)]
cert_margs = [eval_cert_all_modes(pk0, c, gc, C2, lam, modes) for pk0, c, gc, C2, lam in zip(pks_B, cs_B, gcs_B, C2s_B, lams_B)]

rng = np.random.default_rng(271828)
for step in range(10):
    worst = (1e9, None, None)
    for md in ['gen'] + modes:
        bm = np.max(np.stack([cm[md] for cm in cert_margs], axis=0), axis=0)
        idx = int(np.argmin(bm))
        if float(bm[idx]) < worst[0]:
            worst = (float(bm[idx]), md, idx)
    print(f"Step {step}: global worst = {worst[0]:+.6f} at mode={worst[1]} idx={worst[2]}", flush=True)
    if worst[0] > 0.0022:
        break
    _, md, idx = worst
    p, q, eps = (25, 1, 1) if md == 'gen' else md
    pk0, c, gc, C2, lam = opt_for_slope_bounded(SB[idx], p, q, eps, rng)
    print(f"   -> added bounded cert: C2={C2:.4f}, lam={lam:.4f}", flush=True)
    pks_B.append(pk0); cs_B.append(c); gcs_B.append(gc); C2s_B.append(C2); lams_B.append(lam)
    cert_margs.append(eval_cert_all_modes(pk0, c, gc, C2, lam, modes))

keep = []; rem = list(range(len(cert_margs)))
cur_best = {md: np.full(len(SB), -1e9) for md in ['gen'] + modes}
while True:
    worst_val = min(float(v.min()) for v in cur_best.values())
    if worst_val >= 0.0020 or not rem:
        break
    best_j = max(rem, key=lambda j: (
        -sum(int(np.sum(np.maximum(cur_best[md], cert_margs[j][md]) < 0.0020)) for md in ['gen'] + modes),
        min(float(np.maximum(cur_best[md], cert_margs[j][md]).min()) for md in ['gen'] + modes)
    ))
    keep.append(best_j); rem.remove(best_j)
    for md in ['gen'] + modes:
        cur_best[md] = np.maximum(cur_best[md], cert_margs[best_j][md])
    print(f"  Pruned keep={len(keep)}: global_min={min(float(v.min()) for v in cur_best.values()):+.6f} (C2={C2s_B[best_j]:.4f}, lam={lams_B[best_j]:.4f})", flush=True)

np.savez('/tmp/certs_bounded_final_w1e4a.npz',
         pks_B=np.array([pks_B[j] for j in keep]), cs_B=np.array([cs_B[j] for j in keep]),
         gcs_B=np.array([gcs_B[j] for j in keep]), C2s_B=np.array([C2s_B[j] for j in keep]), lams_B=np.array([lams_B[j] for j in keep]),
         pks_A=d['pks_A'], cs_A=d['cs_A'], gcs_A=d['gcs_A'], C2s_A=d['C2s_A'], lams_A=d['lams_A'])
print(f"SAVED /tmp/certs_bounded_final_w1e4a.npz with {len(keep)} gentle B-certs!", flush=True)
