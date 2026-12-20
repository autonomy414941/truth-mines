import numpy as np
from scipy.special import spence
from scipy.optimize import minimize

phi = (1 + np.sqrt(5)) / 2
M_min_B = (1 + np.sqrt(17)) / 4
def li2(x):
    return float(spence(1.0 - float(x)))

Na, Nb = 24, 24
alphas = np.linspace(0, 2*np.pi, Na, endpoint=False)
betas = np.linspace(0, 2*np.pi, Nb, endpoint=False)
AA, BB = np.meshgrid(alphas, betas, indexing='ij')
Em = {k: np.exp(1j*k*AA) for k in range(-5, 6)}
xs_w = np.linspace(-2.5*np.pi, 2.5*np.pi, 51)
Ep_base = np.exp(-1j * (BB[:, :, None] + xs_w[None, None, :]))

g_basis = []
for m in range(1, 7):
    g_basis += [np.cos(m*AA), np.sin(m*AA)]
for n in range(1, 5):
    for m in range(-6, 2*n):
        g_basis += [np.cos(m*AA - n*BB), np.sin(m*AA - n*BB)]
Ng = len(g_basis)
G_tens = np.stack(g_basis, axis=-1)

def build_states_sym(a_v, b_v, M_lo):
    rows = []
    ab_diff = abs(a_v - b_v)
    for M in np.linspace(M_lo, phi - 1e-4, 26):
        if np.log(M)**2 + 0.5 * li2(M**(-4)) >= 0.30738:
            continue
        E_budget = 2.0 * (0.30738 - np.log(M)**2)
        R1_sq = M**2 - 1.0
        R2_sq = M**4 - 1.0
        if R2_sq < ab_diff**2:
            continue
        base_dl = np.sqrt(li2(M**(-4)))
        dls = [(sq_a, (base_dl - np.sqrt(li2((sq_a**4)*(M**(-4)))))**2) for sq_a in (0.35, 0.55, 0.70, 0.82, 0.90)]
        Ws = np.linspace(0.0, R2_sq - ab_diff**2, 13)
        rem2s = np.sqrt(np.maximum(0.0, R2_sq - Ws)) - ab_diff
        for E_low in np.linspace(0.0, E_budget, 10):
            wks = 2.0 * np.sqrt(E_low * Ws)
            for H_low in np.linspace(0.0, R1_sq, 9):
                max_dh = np.sqrt(E_low * H_low)
                rem1 = np.sqrt(max(0.0, R1_sq - H_low))
                hk_min = max(-a_v - rem1, -b_v - rem1)
                hk_max = min(-a_v + rem1, -b_v + rem1)
                if hk_min > hk_max:
                    continue
                for hk in np.linspace(hk_min, hk_max, 7):
                    for pk in np.linspace(hk - max_dh, hk + max_dh, 5):
                        E_lek = E_low + pk**2
                        et_min = max(0.0, max(rhs - ((1.0 - sq_a)**2)*E_lek for sq_a, rhs in dls))
                        if E_lek + et_min > E_budget:
                            continue
                        E_tail_max = E_budget - E_lek
                        dh = hk - pk
                        if E_low < 1e-12 or 2.0 * (dh**2) <= E_low * H_low:
                            sig_cap = H_low
                        else:
                            ex = 2.0 * (dh**2) / E_low - H_low
                            if ex > H_low + 1e-12:
                                continue
                            sig_cap = np.sqrt(max(0.0, H_low**2 - ex**2))
                        lo_arr = np.maximum(-rem2s, np.maximum(2*hk+a_v+b_v - sig_cap, 2*pk+a_v+b_v - wks))
                        hi_arr = np.minimum( rem2s, np.minimum(2*hk+a_v+b_v + sig_cap, 2*pk+a_v+b_v + wks))
                        ok_w = lo_arr <= hi_arr + 1e-12
                        if not np.any(ok_w):
                            continue
                        phik_lo = float(np.min(lo_arr[ok_w])) / (M**2)
                        phik_hi = float(np.max(hi_arr[ok_w])) / (M**2)
                        for Phi_k in (phik_lo, 0.5*(phik_lo+phik_hi), phik_hi):
                            rows.append((M, E_low, E_tail_max, pk, hk, Phi_k))
    return np.array(rows)

def optimize_point(a_v, b_v, M, E_low, E_tail, pk, hk, Phi_k, rng):
    pk0 = float(pk)
    Ep_w = Ep_base * np.exp(-2j * pk0 * np.sin(AA[:, :, None]))
    tau = 0.003
    Npts = float(Na * Nb)
    f1_modes = [np.ones_like(AA), Em[-1], Em[1], Em[2], Em[3], Em[4], Em[5]]
    g1_modes = [np.ones_like(AA), Em[1], Em[-1], Em[-2], Em[-3], Em[-4], Em[-5]]

    # Test WITH n2 = 0 FIRST (21 mult params, n_x = 1 ONLY!!):
    def vg(all_p):
        u = all_p[0:7]; v = all_p[7:14]; m = all_p[14:21]
        C2, lam_hi = np.exp(np.clip(all_p[21], -5, 2)), np.exp(np.clip(all_p[22], -5, 2))
        gc = all_p[23:]
        f1 = u[0] + u[1]*Em[-1] + sum(u[1+r]*Em[r] for r in range(1, 6))
        f2 = v[0] + v[1]*Em[-1] + sum(v[1+r]*Em[r] for r in range(1, 6))
        g1 = m[0] + m[1]*Em[1]  + sum(m[1+r]*Em[-r] for r in range(1, 6))
        gs = G_tens @ gc
        Z = f1[:,:,None] + np.conj(f2)[:,:,None]*Ep_w
        Z_abs = np.sqrt(np.abs(Z)**2 + 1e-7)
        Fv = Z_abs + np.real(g1[:,:,None]*Ep_w) - gs[:,:,None]*xs_w[None,None,:] - C2*(xs_w[None,None,:]**2)
        mx = np.max(Fv, axis=2, keepdims=True)
        ex = np.exp((Fv - mx) / tau)
        sm_ex = np.sum(ex, axis=2, keepdims=True)
        w_x = ex / sm_ex
        U_sm = np.squeeze(mx, 2) + tau * np.log(np.squeeze(sm_ex, 2))
        norm2_gs = 0.5 * float(np.sum(gc**2))
        rhs = float(np.mean(U_sm)) + norm2_gs/(4*lam_hi) + 2*C2*E_low + 2*(C2+lam_hi)*E_tail
        lhs = (u[0] + v[0] + u[1]*(hk + a_v) + v[1]*(hk + b_v)) / M + m[0]/(M**2) + m[1]*Phi_k
        sc = float(np.sqrt(np.sum(all_p[:21]**2))) + 0.1
        obj = -(lhs - rhs) / sc

        d_lhs = np.zeros_like(all_p)
        d_lhs[0]=1/M; d_lhs[1]=(hk+a_v)/M; d_lhs[7]=1/M; d_lhs[8]=(hk+b_v)/M; d_lhs[14]=1/(M**2); d_lhs[15]=Phi_k
        d_rhs = np.zeros_like(all_p)
        Z_unit = Z / Z_abs
        wZ = np.sum(w_x * np.conj(Z_unit), axis=2) / Npts
        for i, fm in enumerate(f1_modes):
            d_rhs[i] = float(np.sum(np.real(wZ * fm)))
        wZ2 = np.sum(w_x * np.conj(Z_unit) * Ep_w, axis=2) / Npts
        for i, fm in enumerate(f1_modes):
            d_rhs[7 + i] = float(np.sum(np.real(wZ2 * np.conj(fm))))
        wEp1 = np.sum(w_x * Ep_w, axis=2) / Npts
        for i, gm in enumerate(g1_modes):
            d_rhs[14 + i] = float(np.sum(np.real(wEp1 * gm)))
        d_rhs[21] = C2 * (-float(np.sum(w_x * (xs_w[None,None,:]**2)) / Npts) + 2.0*(E_low + E_tail))
        d_rhs[22] = lam_hi * (-norm2_gs/(4.0*lam_hi**2) + 2.0*E_tail)
        wx_mean = np.sum(w_x * xs_w[None,None,:], axis=2) / Npts
        d_rhs[23:] = -np.tensordot(wx_mean, G_tens, axes=([0,1],[0,1])) + gc / (4.0 * lam_hi)
        d_num = -(d_lhs - d_rhs)
        d_sc = np.zeros_like(all_p)
        nrm = float(np.sqrt(np.sum(all_p[:21]**2)))
        if nrm > 1e-12:
            d_sc[:21] = all_p[:21] / nrm
        return obj, d_num / sc - (-(lhs - rhs)) * d_sc / (sc**2)

    best_r = min((minimize(vg, np.concatenate([rng.normal(scale=0.35, size=21), [-1.5, -1.2], np.zeros(Ng)]), jac=True, method='L-BFGS-B', options={'maxiter': 250}) for _ in range(5)), key=lambda r: r.fun)
    all_p = best_r.x
    sc = float(np.sqrt(np.sum(all_p[:21]**2)))
    u = all_p[0:7]/sc; v = all_p[7:14]/sc; m = all_p[14:21]/sc
    C2, lam_hi = np.exp(np.clip(all_p[21], -5, 2))/sc, np.exp(np.clip(all_p[22], -5, 2))/sc
    gc = all_p[23:]/sc
    f1 = u[0] + u[1]*Em[-1] + sum(u[1+r]*Em[r] for r in range(1, 6))
    f2 = v[0] + v[1]*Em[-1] + sum(v[1+r]*Em[r] for r in range(1, 6))
    g1 = m[0] + m[1]*Em[1]  + sum(m[1+r]*Em[-r] for r in range(1, 6))
    gs = G_tens @ gc
    Fv = np.abs(f1[:,:,None] + np.conj(f2)[:,:,None]*Ep_w) + np.real(g1[:,:,None]*Ep_w) - gs[:,:,None]*xs_w[None,None,:] - C2*(xs_w[None,None,:]**2)
    U_true_mean = float(np.mean(np.max(Fv, axis=2)))
    norm2_gs = 0.5 * float(np.sum(gc**2))
    C0 = U_true_mean + norm2_gs / (4.0 * lam_hi)
    return (u[0], u[1], v[0], v[1], m[0], m[1], pk0, C0, 2.0*C2, 2.0*(C2+lam_hi), all_p)

for bname, a_v, b_v, M_lo in [("Branch A2 (a=1,b=1)", 1.0, 1.0, 1.01), ("Branch B (a=1,b=0)", 1.0, 0.0, M_min_B)]:
    S = build_states_sym(a_v, b_v, M_lo)
    print(f"\n=== ANALYTIC L-BFGS-B GREEDY COVER (n2=0, n_x=1 ONLY!) for {bname}: {len(S)} states ===", flush=True)
    bm = np.full(len(S), -1e9)
    rng = np.random.default_rng(2026)
    for step in range(30):
        idx = int(np.argmin(bm))
        if bm[idx] > 0.004:
            print(f"  *** 100.000% COVERED IN {step} CERTIFICATES!! Global min margin = {bm.min():+.6f} ***", flush=True)
            break
        M, E_low, E_tail, pk, hk, Phi_k = S[idx]
        u0, uk, v0, vk, m0, mk, pk0, C0, C_lo, C_hi, _ = optimize_point(a_v, b_v, M, E_low, E_tail, pk, hk, Phi_k, rng)
        Ms, Elos, Ehis, pks, hks, Phiks = S[:,0], S[:,1], S[:,2], S[:,3], S[:,4], S[:,5]
        margins = (u0 + v0 + uk*(hks + a_v) + vk*(hks + b_v)) / Ms + m0/(Ms**2) + mk*Phiks - (C0 + C_lo*Elos + C_hi*(Ehis + (pks - pk0)**2))
        if margins[idx] <= 0.001:
            print(f"  STOP at step {step}: state {np.round(S[idx],4)} margin={margins[idx]:+.6f}", flush=True)
            break
        bm = np.maximum(bm, margins)
        print(f"  Cert {step+1:2d} (M={M:.3f}, E_lo={E_low:.3f}, pk={pk:+.3f}, hk={hk:+.3f}): pt={margins[idx]:+.5f} | left={int(np.sum(bm<=0.004))}/{len(S)}", flush=True)
