import numpy as np
from scipy.special import spence
from scipy.optimize import minimize

phi = (1 + np.sqrt(5)) / 2; M_min_B = (1 + np.sqrt(17)) / 4
def li2(x): return float(spence(1.0 - float(x)))

def build_states_no_dls_B():
    rows = []
    for M in np.linspace(M_min_B, phi - 1e-4, 22):
        if np.log(M)**2 + 0.5 * li2(M**(-4)) >= 0.30738: continue
        E_budget = 2.0 * (0.30738 - np.log(M)**2)
        R1_sq = M**2 - 1.0; R2_sq = M**4 - 1.0
        fac1 = (M**2) / R1_sq; fac2 = (M**4) / R2_sq
        if R2_sq < fac2: continue
        Ws = np.linspace(0.0, R2_sq - fac2, 11)
        rem2s = np.sqrt(np.maximum(0.0, (R2_sq - Ws) / fac2)) - 1.0
        for E_low in np.linspace(0.0, E_budget, 8):
            wks = 2.0 * np.sqrt(E_low * Ws)
            for H_low in np.linspace(0.0, R1_sq, 7):
                max_dh = np.sqrt(E_low * H_low)
                rem1 = np.sqrt(max(0.0, (R1_sq - H_low) / fac1))
                hk_min = max(-1.0 - rem1, -rem1); hk_max = min(-1.0 + rem1, rem1)
                if hk_min > hk_max: continue
                for hk in np.linspace(hk_min, hk_max, 6):
                    for pk in np.linspace(hk - max_dh, hk + max_dh, 5):
                        E_lek = E_low + pk**2
                        if E_lek > E_budget: continue
                        E_tail_max = E_budget - E_lek
                        dh = hk - pk
                        if E_low < 1e-12 or 2.0 * (dh**2) <= E_low * H_low: sig_cap = H_low
                        else:
                            ex = 2.0 * (dh**2) / E_low - H_low
                            if ex > H_low + 1e-12: continue
                            sig_cap = np.sqrt(max(0.0, H_low**2 - ex**2))
                        lo_arr = np.maximum(-rem2s, np.maximum(2*hk+1.0 - sig_cap, 2*pk+1.0 - wks))
                        hi_arr = np.minimum( rem2s, np.minimum(2*hk+1.0 + sig_cap, 2*pk+1.0 + wks))
                        ok_w = lo_arr <= hi_arr + 1e-12
                        if not np.any(ok_w): continue
                        phik_lo = float(np.min(lo_arr[ok_w])) / (M**2); phik_hi = float(np.max(hi_arr[ok_w])) / (M**2)
                        for Phi_k in (phik_lo, 0.5*(phik_lo+phik_hi), phik_hi):
                            rows.append((M, E_low, E_tail_max, pk, hk, Phi_k))
    return np.array(rows)

Na, Nb, Nx, Nphi = 24, 24, 37, 28
alphas = np.linspace(0, 2*np.pi, Na, endpoint=False); betas = np.linspace(0, 2*np.pi, Nb, endpoint=False)
AA, BB = np.meshgrid(alphas, betas, indexing='ij')
Em = {k: np.exp(1j*k*AA) for k in range(-7, 8)}
xs_w = np.linspace(-2.5*np.pi, 2.5*np.pi, Nx)
phis = np.linspace(0, 2*np.pi, Nphi, endpoint=False)
Ep_base = np.exp(-1j * (BB[:, :, None] + xs_w[None, None, :]))
Ephi = {n: np.exp(1j * n * phis)[None, None, :] for n in range(1, 6)} # (1, 1, Nphi)

g_basis = []
for m in range(1, 8): g_basis += [np.cos(m*AA), np.sin(m*AA)]
for n in range(1, 6):
    for m in range(-7, 2*n): g_basis += [np.cos(m*AA - n*BB), np.sin(m*AA - n*BB)]
G_flat = np.stack(g_basis, axis=-1).reshape(Na*Nb, -1); Ng = G_flat.shape[1]

def build_unflattened_basis(pk0):
    Ep_w = Ep_base * np.exp(-2j * pk0 * np.sin(AA[:,:,None]))
    # Group complex basis tensors by n_phi in {1..5} and real basis for n_phi=0! Size is 28x smaller!!
    by_n = {n: [] for n in range(0, 6)}
    specs_by_n = {n: [] for n in range(0, 6)}
    def add_Z(n_phi, Z_arr, spec):
        by_n[n_phi].append(Z_arr.reshape(Na*Nb, Nx))
        specs_by_n[n_phi].append(spec)
    # n=1:
    add_Z(1, np.ones_like(Ep_w), ('invM', 1, 1.0))
    add_Z(1, Em[-1][:,:,None]*np.ones_like(Ep_w), ('hk_a', 1.0))
    for m in range(1, 7): add_Z(1, Em[m][:,:,None]*np.ones_like(Ep_w), ('zero', 0.0))
    add_Z(1, Ep_w, ('invM', 1, 1.0))
    add_Z(1, Em[1][:,:,None]*Ep_w, ('hk_b', 1.0))
    for m in range(1, 7): add_Z(1, Em[-m][:,:,None]*Ep_w, ('zero', 0.0))
    for r in (1, 2):
        Pr = np.conj(Ep_w)**r; Qr1 = Ep_w**(r+1)
        add_Z(1, Pr, ('invM', 2*r+1, 1.0)); add_Z(1, Qr1, ('invM', 2*r+1, 1.0))
        add_Z(1, Em[-1][:,:,None]*Pr - Em[1][:,:,None]*Qr1, ('invM', 2*r+1, 1.0))
        for m in range(1, 5):
            add_Z(1, Em[m][:,:,None]*Pr, ('zero', 0.0)); add_Z(1, Em[-m][:,:,None]*Qr1, ('zero', 0.0))
    # n=2:
    Ep2 = Ep_w**2
    add_Z(2, np.ones_like(Ep_w), ('invM', 2, 1.0))
    add_Z(2, Em[-1][:,:,None]*np.ones_like(Ep_w), ('B1sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em[m][:,:,None]*np.ones_like(Ep_w), ('zero', 0.0))
    add_Z(2, Ep2, ('invM', 2, 1.0))
    add_Z(2, Em[1][:,:,None]*Ep2, ('B2sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em[-m][:,:,None]*Ep2, ('zero', 0.0))
    Pr1 = np.conj(Ep_w); Qr3 = Ep_w**3
    add_Z(2, Pr1, ('invM', 4, 1.0)); add_Z(2, Qr3, ('invM', 4, 1.0))
    add_Z(2, Em[-1][:,:,None]*Pr1 - Em[1][:,:,None]*Qr3, ('invM', 4, 2.0))
    for m in range(1, 5):
        add_Z(2, Em[m][:,:,None]*Pr1, ('zero', 0.0)); add_Z(2, Em[-m][:,:,None]*Qr3, ('zero', 0.0))
    # n=3, 4, 5:
    for n in (3, 4, 5):
        Epn = Ep_w**n
        add_Z(n, np.ones_like(Ep_w), ('invM', n, 1.0))
        add_Z(n, Epn, ('invM', n, 1.0))
        add_Z(n, Em[-1][:,:,None]*np.ones_like(Ep_w) - Em[1][:,:,None]*Epn, ('invM', n, float(n)))
        for m in range(1, 6):
            add_Z(n, Em[m][:,:,None]*np.ones_like(Ep_w), ('zero', 0.0)); add_Z(n, Em[-m][:,:,None]*Epn, ('zero', 0.0))
    # n=0 (real):
    for md, sp in [(np.ones_like(AA), ('invM', 2, 1.0)), (Em[1], ('Phik', 1.0))] + [(Em[-m], ('zero', 0.0)) for m in range(1, 7)]:
        by_n[0].append(np.real(md[:,:,None]*Ep_w).reshape(Na*Nb, Nx)); specs_by_n[0].append(sp)
    for r in (2, 3, 4):
        Epr = Ep_w**r
        by_n[0].append(np.real(Epr).reshape(Na*Nb, Nx)); specs_by_n[0].append(('invM', 2*r, 1.0))
        for m in range(1, 6):
            by_n[0].append(np.real(Em[-m][:,:,None]*Epr).reshape(Na*Nb, Nx)); specs_by_n[0].append(('zero', 0.0))
    T_by_n = {}; slices = {}; all_specs = []; cur = 0
    for n in range(0, 6):
        T_by_n[n] = np.stack(by_n[n], axis=-1) # (Npts, Nx, K_n) — TINY (only ~700 KB each)!!
        kn = T_by_n[n].shape[-1]
        slices[n] = (cur, cur + kn); cur += kn
        all_specs.extend(specs_by_n[n])
    return T_by_n, slices, all_specs, cur

def eval_lhs_vec(specs, c, Ms, hks, Phiks):
    out = np.zeros_like(Ms)
    for ci, sp in zip(c, specs):
        if ci == 0.0 or sp[0] == 'zero': continue
        kind = sp[0]
        if kind == 'invM': out += ci * sp[2] / (Ms ** sp[1])
        elif kind == 'hk_a': out += ci * (hks + 1.0) / Ms
        elif kind == 'hk_b': out += ci * hks / Ms
        elif kind == 'B1sq_k': out += ci * (Phiks + 1.0/(Ms**2))
        elif kind == 'B2sq_k': out += ci * (Phiks - 1.0/(Ms**2))
        elif kind == 'Phik': out += ci * Phiks
    return out

def opt_state_fast(st, rng):
    M, E_low, E_tail, pk, hk, Phi_k = st
    pk0 = float(pk)
    T_by_n, slices, specs, Nm = build_unflattened_basis(pk0)
    dl_pt = np.array([float(eval_lhs_vec([sp], [1.0], np.array([M]), np.array([hk]), np.array([Phi_k]))[0]) for sp in specs])
    Npts = float(Na*Nb); x2 = xs_w**2

    def vg(all_p):
        c = all_p[:Nm]
        C2, lam_hi = np.exp(np.clip(all_p[Nm], -5, 2)), np.exp(np.clip(all_p[Nm+1], -5, 2))
        gc = all_p[Nm+2:]
        gs = G_flat @ gc # (Npts,)
        base_x = (T_by_n[0] @ c[slices[0][0]:slices[0][1]]) - gs[:, None]*xs_w[None, :] - C2*x2[None, :] # (Npts, Nx)
        H3 = base_x[:, :, None]
        for n in range(1, 6):
            Zn = T_by_n[n] @ c[slices[n][0]:slices[n][1]] # (Npts, Nx) complex
            H3 = H3 + np.real(Zn[:, :, None] * Ephi[n])
        H_flat = H3.reshape(Na*Nb, Nx*Nphi)
        tau = 0.0022
        mx = np.max(H_flat, axis=1, keepdims=True); ex = np.exp((H_flat - mx)/tau); sm = np.sum(ex, axis=1, keepdims=True)
        w = (ex / sm).reshape(Na*Nb, Nx, Nphi)
        U_sm = float(np.mean(np.squeeze(mx, 1) + tau*np.log(np.squeeze(sm, 1))))
        n2g = 0.5*float(np.sum(gc**2))
        rhs = U_sm + n2g/(4*lam_hi) + 2*C2*E_low + 2*(C2+lam_hi)*E_tail
        lhs = float(np.dot(dl_pt, c))
        sc = float(np.sqrt(np.sum(c**2))) + 0.1
        obj = -(lhs - rhs)/sc

        dl = np.zeros_like(all_p); dl[:Nm] = dl_pt
        dr = np.zeros_like(all_p)
        wx = np.sum(w, axis=2) / Npts # (Npts, Nx)
        dr[slices[0][0]:slices[0][1]] = np.einsum('ij,ijk->k', wx, T_by_n[0])
        for n in range(1, 6):
            wn = np.sum(w * Ephi[n], axis=2) / Npts # (Npts, Nx) complex
            dr[slices[n][0]:slices[n][1]] = np.real(np.einsum('ij,ijk->k', wn, T_by_n[n]))
        dr[Nm] = C2*(-float(np.sum(wx * x2[None,:])) + 2*(E_low+E_tail))
        dr[Nm+1] = lam_hi*(-n2g/(4*lam_hi**2) + 2*E_tail)
        dr[Nm+2:] = -(G_flat.T @ (wx @ xs_w)) + gc/(4*lam_hi)
        dn = -(dl - dr); dsc = np.zeros_like(all_p); nrm = float(np.sqrt(np.sum(c**2)))
        if nrm > 1e-12: dsc[:Nm] = c/nrm
        return obj, dn/sc - (-(lhs-rhs))*dsc/(sc**2)

    best_r = min((minimize(vg, np.concatenate([rng.normal(scale=0.12, size=Nm), [-1.5, -1.2], np.zeros(Ng)]), jac=True, method='L-BFGS-B', options={'maxiter': 320}) for _ in range(4)), key=lambda r: r.fun)
    ap = best_r.x; c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2)))
    c = c/sc; C2 = np.exp(np.clip(ap[Nm], -5, 2))/sc; lam_hi = np.exp(np.clip(ap[Nm+1], -5, 2))/sc; gc = ap[Nm+2:]/sc
    gs = G_flat @ gc
    H3 = ((T_by_n[0] @ c[slices[0][0]:slices[0][1]]) - gs[:, None]*xs_w[None, :] - C2*x2[None, :])[:, :, None]
    for n in range(1, 6):
        Zn = T_by_n[n] @ c[slices[n][0]:slices[n][1]]
        H3 = H3 + np.real(Zn[:, :, None] * Ephi[n])
    C0 = float(np.mean(np.max(H3.reshape(Na*Nb, Nx*Nphi), axis=1))) + 0.5*float(np.sum(gc**2))/(4*lam_hi)
    return pk0, specs, c, C0, 2*C2, 2*(C2+lam_hi), gc, C2, lam_hi

SB = build_states_no_dls_B()
print(f"NO-dls Branch B states: {len(SB)}", flush=True)
rng = np.random.default_rng(2026)
pk0_t, sp_t, c_t, C0_t, Clo_t, Chi_t, _, _, _ = opt_state_fast((1.4966, 0.0966, 0.1754, -0.1333, -0.3451, 0.1383), rng)
m_test = float(eval_lhs_vec(sp_t, c_t, np.array([1.4966]), np.array([-0.3451]), np.array([0.1383]))[0]) - (C0_t + Clo_t*0.0966 + Chi_t*0.1754)
print(f"HARDEST POINT [1.4966, 0.0966, 0.1754, -0.1333, -0.3451, 0.1383] MARGIN = {m_test:+.6f}", flush=True)

bm = np.full(len(SB), -1e9)
certs = []
for step in range(25):
    idx = int(np.argmin(bm))
    if bm[idx] > 0.0015:
        print(f"*** 100.000% OF NO-dls BRANCH B COVERED IN {step} CERTS!! Global min margin = {bm.min():+.6f} ***", flush=True)
        break
    pk0, specs, c, C0, C_lo, C_hi, gc, C2, lam_hi = opt_state_fast(SB[idx], rng)
    Ms, Elos, Ehis, pks, hks, Phiks = SB[:,0], SB[:,1], SB[:,2], SB[:,3], SB[:,4], SB[:,5]
    marg = eval_lhs_vec(specs, c, Ms, hks, Phiks) - (C0 + C_lo*Elos + C_hi*(Ehis + (pks - pk0)**2))
    print(f"  Cert {step+1:2d} {np.round(SB[idx],4)}: pt={marg[idx]:+.6f} | left={int(np.sum(np.maximum(bm, marg)<=0.0015))}/{len(SB)}", flush=True)
    if marg[idx] <= 0.0001:
        print("  STOPPED!", flush=True); break
    bm = np.maximum(bm, marg)
    certs.append((pk0, c, C0, C_lo, C_hi, gc, C2, lam_hi))
np.savez('/tmp/certs_B_coupled_w1e4a.npz', pks=np.array([x[0] for x in certs]), cs=np.array([x[1] for x in certs]),
         C0s=np.array([x[2] for x in certs]), Clos=np.array([x[3] for x in certs]), Chis=np.array([x[4] for x in certs]),
         gcs=np.array([x[5] for x in certs]), C2s=np.array([x[6] for x in certs]), lam_his=np.array([x[7] for x in certs]))
