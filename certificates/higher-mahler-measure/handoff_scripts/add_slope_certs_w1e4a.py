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
    # Weight matrix W[ia, ib] >= 0 with mean 1 whose 2D inner product with U2d equals sum_{m*q + n*p == 0} eps^|n| U_hat[m, n]!
    # By Poisson summation on Z/Na x Z/Nb (or dense L=lcm(p,q)*48 sampling mapped onto 2D Fourier modes of U2d):
    # Exact 2D Fourier kernel K(a, b) = (1/(Na*Nb)) * sum_{n=-11..11, (n*p)%q==0, |m|<=11} eps^|n| exp(i*(m*a + n*b))!
    # Wait: even simpler & exact positive measure! Sample t_l = 2*pi*l / Nt (Nt = 96) along (q*t_l, p*t_l + pi*(eps==-1))!
    # Wait: if we optimize directly on 2D U2d, its Fourier kernel K_2d is real:
    K = np.zeros((Na, Nb), dtype=np.complex128)
    for n in range(-11, 12):
        if (n * p) % q == 0:
            m = -(n * p) // q
            if -11 <= m <= 11:
                K[m % Na, n % Nb] = eps ** abs(n)
    # Since U_fft = fft2(U2d)/(Na*Nb), sum_{m,n} K[m,n] U_fft[m,n] = mean(U2d * conj(ifft2(K)*Na*Nb))?
    # Check: sum_{a,b} U2d[a,b] * W[a,b] where W[a,b] = (1/(Na*Nb)) * sum_{m,n} K[m,n] exp(-2pi i (m a/Na + n b/Nb)) = np.real(np.fft.ifft2(K)) * 1 ?
    # Wait: ifft2(K)[a,b] = (1/(Na*Nb)) sum_{m,n} K[m,n] exp(+2pi i (m a/Na + n b/Nb)). Since K[-m,-n] = K[m,n], ifft2(K) is REAL and sum_{a,b} U2d[a,b] * ifft2(K)[a,b] = sum_{m,n} K[m,n] U_fft[m,n]!!
    W = np.real(np.fft.ifft2(K)).reshape(Na * Nb)
    # Also build exact quadratic form Q_g (Ng x Ng) so 0.5 * gc.T @ Q_g @ gc == n2g_slope!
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

def opt_for_slope(st, p, q, eps, rng):
    M, E_low, E_tail, pk, hk, Phi_k = st
    pk0 = round(float(pk) * 1000.0) / 1000.0
    T_by_n, slices, specs, Nm = ns['build_unflattened_basis'](pk0, 1.0, 0.0)
    dl_pt = np.array([float(ns['eval_lhs_vec']([sp], [1.0], np.array([M]), np.array([hk]), np.array([Phi_k]), 1.0, 0.0)[0]) for sp in specs])
    W_s, Q_g = slope_kernel_2d(p, q, eps)
    # Blend 0.85 * W_slope + 0.15 * W_uniform during smooth opt so off-curve spikes stay controlled, and evaluate TRUE W_s at end!
    W_blend = 0.85 * W_s + 0.15 * np.full(Na*Nb, 1.0/(Na*Nb))
    E_tail_eff = E_tail + (pk - pk0)**2
    def vg(all_p):
        c = all_p[:Nm]; C2, lam_hi = np.exp(np.clip(all_p[Nm], -5, 2)), np.exp(np.clip(all_p[Nm+1], -5, 2)); gc = all_p[Nm+2:]
        gs = G_flat @ gc
        H3 = ((T_by_n[0] @ c[slices[0][0]:slices[0][1]]) - gs[:, None]*xs_w[None, :] - C2*x2[None, :])[:, :, None]
        for n in range(1, 6): H3 = H3 + np.real((T_by_n[n] @ c[slices[n][0]:slices[n][1]])[:, :, None] * Ephi[n])
        H_flat = H3.reshape(Na*Nb, Nx*Nphi)
        tau = 0.0022
        mx = np.max(H_flat, axis=1, keepdims=True); ex = np.exp((H_flat - mx)/tau); sm = np.sum(ex, axis=1, keepdims=True)
        u_pt = np.squeeze(mx, 1) + tau*np.log(np.squeeze(sm, 1))
        w = ((ex / sm) * W_blend[:, None]).reshape(Na*Nb, Nx, Nphi)
        U_sm = float(np.dot(W_blend, u_pt))
        n2g = 0.5 * float(gc @ (Q_g @ gc))
        rhs = U_sm + n2g/(4*lam_hi) + 2*C2*E_low + 2*(C2+lam_hi)*E_tail_eff
        lhs = float(np.dot(dl_pt, c)); sc = float(np.sqrt(np.sum(c**2))) + 0.1
        obj = -(lhs - rhs)/sc
        dl = np.zeros_like(all_p); dl[:Nm] = dl_pt; dr = np.zeros_like(all_p)
        wx = np.sum(w, axis=2)
        dr[slices[0][0]:slices[0][1]] = np.einsum('ij,ijk->k', wx, T_by_n[0])
        for n in range(1, 6):
            wn = np.sum(w * Ephi[n], axis=2)
            dr[slices[n][0]:slices[n][1]] = np.real(np.einsum('ij,ijk->k', wn, T_by_n[n]))
        dr[Nm] = C2*(-float(np.sum(wx * x2[None,:])) + 2*(E_low + E_tail_eff))
        dr[Nm+1] = lam_hi*(-n2g/(4*lam_hi**2) + 2*E_tail_eff)
        dr[Nm+2:] = -(G_flat.T @ (wx @ xs_w)) + (Q_g @ gc)/(4*lam_hi)
        dn = -(dl - dr); dsc = np.zeros_like(all_p); nrm = float(np.sqrt(np.sum(c**2)))
        if nrm > 1e-12: dsc[:Nm] = c/nrm
        return obj, dn/sc - (-(lhs-rhs))*dsc/(sc**2)
    best_r = min((minimize(vg, np.concatenate([rng.normal(scale=0.12, size=Nm), [-1.5, -1.2], np.zeros(Ng)]), jac=True, method='L-BFGS-B', options={'maxiter': 300}) for _ in range(4)), key=lambda r: r.fun)
    ap = best_r.x; c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2)))
    return pk0, c/sc, ap[Nm+2:]/sc, float(np.exp(np.clip(ap[Nm], -5, 2))/sc), float(np.exp(np.clip(ap[Nm+1], -5, 2))/sc)

SB = ns['build_dense_states'](1.0, 0.0, ns['M_min_B'])
Ms, Elos, Ehis, pks, hks, Phiks = [SB[:,i] for i in range(6)]

pks_B = list(d['pks_B']); cs_B = list(d['cs_B']); gcs_B = list(d['gcs_B']); C2s_B = list(d['C2s_B']); lams_B = list(d['lams_B'])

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
    # Mode 'gen' = (0, 1, 1) (only n=0, m=0):
    n2g_gen = 0.5 * float(np.sum(gc[1:]**2))
    C0_gen = float(np.real(U_fft[0, 0])) + n2g_gen / (4.0 * lam_hi)
    out['gen'] = lhs - (C0_gen + base_var)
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
        C0_s = avg_U + n2g_s / (4.0 * lam_hi)
        out[(p, q, eps)] = lhs - (C0_s + base_var)
    return out

modes = [(p, q, eps) for q in range(1, 7) for p in range(2*q+1, 25) if gcd(p, q) == 1 for eps in (1, -1)]
cert_margs = [eval_cert_all_modes(pk0, c, gc, C2, lam, modes) for pk0, c, gc, C2, lam in zip(pks_B, cs_B, gcs_B, C2s_B, lams_B)]

rng = np.random.default_rng(31415)
for step in range(6):
    # Find worst (mode, state_idx):
    worst = (1e9, None, None)
    for md in ['gen'] + modes:
        bm = np.max(np.stack([cm[md] for cm in cert_margs], axis=0), axis=0)
        idx = int(np.argmin(bm))
        if float(bm[idx]) < worst[0]:
            worst = (float(bm[idx]), md, idx)
    print(f"Step {step}: global worst across gen + {len(modes)} slopes = {worst[0]:+.6f} at mode={worst[1]} idx={worst[2]}", flush=True)
    if worst[0] > 0.0020:
        break
    _, md, idx = worst
    p, q, eps = (25, 1, 1) if md == 'gen' else md
    pk0, c, gc, C2, lam = opt_for_slope(SB[idx], p, q, eps, rng)
    pks_B.append(pk0); cs_B.append(c); gcs_B.append(gc); C2s_B.append(C2); lams_B.append(lam)
    cert_margs.append(eval_cert_all_modes(pk0, c, gc, C2, lam, modes))

# Greedy set-cover pruning keeping global worst >= +0.0020 across ALL modes & 55,992 states!
keep = []
rem = list(range(len(cert_margs)))
cur_best = {md: np.full(len(SB), -1e9) for md in ['gen'] + modes}
while True:
    worst_val = min(float(v.min()) for v in cur_best.values())
    if worst_val >= 0.0020:
        break
    # Pick cert in rem that reduces count of (<= 0.0020) across all modes the most (tie-break by raising worst_val):
    best_j = max(rem, key=lambda j: (
        -sum(int(np.sum(np.maximum(cur_best[md], cert_margs[j][md]) < 0.0020)) for md in ['gen'] + modes),
        min(float(np.maximum(cur_best[md], cert_margs[j][md]).min()) for md in ['gen'] + modes)
    ))
    keep.append(best_j); rem.remove(best_j)
    for md in ['gen'] + modes:
        cur_best[md] = np.maximum(cur_best[md], cert_margs[best_j][md])
    print(f"  Pruned keep={len(keep)}: global_min={min(float(v.min()) for v in cur_best.values()):+.6f}", flush=True)

np.savez('/tmp/certs_final_unified_w1e4a.npz',
         pks_B=np.array([pks_B[j] for j in keep]), cs_B=np.array([cs_B[j] for j in keep]),
         gcs_B=np.array([gcs_B[j] for j in keep]), C2s_B=np.array([C2s_B[j] for j in keep]), lams_B=np.array([lams_B[j] for j in keep]),
         pks_A=d['pks_A'], cs_A=d['cs_A'], gcs_A=d['gcs_A'], C2s_A=d['C2s_A'], lams_A=d['lams_A'])
print(f"SAVED /tmp/certs_final_unified_w1e4a.npz with {len(keep)} B-certs and {len(d['pks_A'])} A-certs!", flush=True)
