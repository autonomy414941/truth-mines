import numpy as np
from scipy.special import spence
from scipy.optimize import minimize

phi = (1 + np.sqrt(5)) / 2; M_min_B = (1 + np.sqrt(17)) / 4
def li2(x): return float(spence(1.0 - float(x)))

Na, Nb, Nx, Nphi = 24, 24, 37, 28
alphas = np.linspace(0, 2*np.pi, Na, endpoint=False); betas = np.linspace(0, 2*np.pi, Nb, endpoint=False)
AA, BB = np.meshgrid(alphas, betas, indexing='ij')
Em = {k: np.exp(1j*k*AA) for k in range(-7, 8)}
xs_w = np.linspace(-2.5*np.pi, 2.5*np.pi, Nx)
phis = np.linspace(0, 2*np.pi, Nphi, endpoint=False)
Ep_base = np.exp(-1j * (BB[:, :, None] + xs_w[None, None, :]))
Ephi = {n: np.exp(1j * n * phis)[None, None, :] for n in range(1, 6)}

# SAFE g_basis: EXCLUDE m=1, n=0 sin(AA) completely! Only cos(1*AA) (pairs with 0!) + m>=2, n=0 + n>=1, m<=2n-1!
g_basis = [np.cos(1*AA)] # index 0: orthogonal to ALL sin(n*t) for ALL n >= 1!!
for m in range(2, 8): g_basis += [np.cos(m*AA), np.sin(m*AA)]
for n in range(1, 6):
    for m in range(-7, 2*n): g_basis += [np.cos(m*AA - n*BB), np.sin(m*AA - n*BB)]
G_flat = np.stack(g_basis, axis=-1).reshape(Na*Nb, -1); Ng = G_flat.shape[1]

def build_dense_states(a_v, b_v, M_lo):
    rows = []
    ab_diff = abs(a_v - b_v)
    for M in np.linspace(M_lo, phi - 1e-4, 30):
        if np.log(M)**2 + 0.5 * li2(M**(-4)) >= 0.307375: continue
        E_budget = 2.0 * (0.307375 - np.log(M)**2)
        R1_sq = M**2 - 1.0; R2_sq = M**4 - 1.0
        fac1 = (M**2) / R1_sq; fac2 = (M**4) / R2_sq
        if R2_sq < fac2 * (ab_diff**2): continue
        Ws = np.linspace(0.0, R2_sq - fac2 * (ab_diff**2), 13)
        rem2s = np.sqrt(np.maximum(0.0, (R2_sq - Ws) / fac2)) - ab_diff
        for E_low in np.linspace(0.0, E_budget, 10):
            wks = 2.0 * np.sqrt(E_low * Ws)
            for H_low in np.linspace(0.0, R1_sq, 9):
                max_dh = np.sqrt(E_low * H_low)
                rem1 = np.sqrt(max(0.0, (R1_sq - H_low) / fac1))
                hk_min = max(-a_v - rem1, -b_v - rem1); hk_max = min(-a_v + rem1, -b_v + rem1)
                if hk_min > hk_max: continue
                for hk in np.linspace(hk_min, hk_max, 7):
                    for pk in np.linspace(hk - max_dh, hk + max_dh, 6):
                        E_lek = E_low + pk**2
                        if E_lek > E_budget: continue
                        E_tail_max = E_budget - E_lek
                        dh = hk - pk
                        if E_low < 1e-12 or 2.0 * (dh**2) <= E_low * H_low: sig_cap = H_low
                        else:
                            ex = 2.0 * (dh**2) / E_low - H_low
                            if ex > H_low + 1e-12: continue
                            sig_cap = np.sqrt(max(0.0, H_low**2 - ex**2))
                        lo_arr = np.maximum(-rem2s, np.maximum(2*hk+a_v+b_v - sig_cap, 2*pk+a_v+b_v - wks))
                        hi_arr = np.minimum( rem2s, np.minimum(2*hk+a_v+b_v + sig_cap, 2*pk+a_v+b_v + wks))
                        ok_w = lo_arr <= hi_arr + 1e-12
                        if not np.any(ok_w): continue
                        phik_lo = float(np.min(lo_arr[ok_w])) / (M**2); phik_hi = float(np.max(hi_arr[ok_w])) / (M**2)
                        for Phi_k in (phik_lo, 0.5*(phik_lo+phik_hi), phik_hi):
                            rows.append((M, E_low, E_tail_max, pk, hk, Phi_k))
    return np.array(rows)

def build_unflattened_basis(pk0, a_v, b_v):
    ab_diff = a_v - b_v
    Ep_w = Ep_base * np.exp(-2j * pk0 * np.sin(AA[:,:,None]))
    by_n = {n: [] for n in range(0, 6)}; specs_by_n = {n: [] for n in range(0, 6)}
    def add_Z(n_phi, Z_arr, spec):
        by_n[n_phi].append(Z_arr.reshape(Na*Nb, Nx)); specs_by_n[n_phi].append(spec)
    add_Z(1, np.ones_like(Ep_w), ('invM', 1, 1.0))
    add_Z(1, Em[-1][:,:,None]*np.ones_like(Ep_w), ('hk_a', 1.0))
    for m in range(1, 7): add_Z(1, Em[m][:,:,None]*np.ones_like(Ep_w), ('zero', 0.0))
    add_Z(1, Ep_w, ('invM', 1, 1.0))
    add_Z(1, Em[1][:,:,None]*Ep_w, ('hk_b', 1.0))
    for m in range(1, 7): add_Z(1, Em[-m][:,:,None]*Ep_w, ('zero', 0.0))
    for r in (1, 2):
        Pr = np.conj(Ep_w)**r; Qr1 = Ep_w**(r+1)
        add_Z(1, Pr, ('invM', 2*r+1, 1.0)); add_Z(1, Qr1, ('invM', 2*r+1, 1.0))
        add_Z(1, Em[-1][:,:,None]*Pr - Em[1][:,:,None]*Qr1, ('invM', 2*r+1, ab_diff))
        for m in range(1, 5):
            add_Z(1, Em[m][:,:,None]*Pr, ('zero', 0.0)); add_Z(1, Em[-m][:,:,None]*Qr1, ('zero', 0.0))
    Ep2 = Ep_w**2
    add_Z(2, np.ones_like(Ep_w), ('invM', 2, 1.0))
    add_Z(2, Em[-1][:,:,None]*np.ones_like(Ep_w), ('B1sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em[m][:,:,None]*np.ones_like(Ep_w), ('zero', 0.0))
    add_Z(2, Ep2, ('invM', 2, 1.0))
    add_Z(2, Em[1][:,:,None]*Ep2, ('B2sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em[-m][:,:,None]*Ep2, ('zero', 0.0))
    Pr1 = np.conj(Ep_w); Qr3 = Ep_w**3
    add_Z(2, Pr1, ('invM', 4, 1.0)); add_Z(2, Qr3, ('invM', 4, 1.0))
    add_Z(2, Em[-1][:,:,None]*Pr1 - Em[1][:,:,None]*Qr3, ('invM', 4, 2.0*ab_diff))
    for m in range(1, 5):
        add_Z(2, Em[m][:,:,None]*Pr1, ('zero', 0.0)); add_Z(2, Em[-m][:,:,None]*Qr3, ('zero', 0.0))
    for n in (3, 4, 5):
        Epn = Ep_w**n
        add_Z(n, np.ones_like(Ep_w), ('invM', n, 1.0))
        add_Z(n, Epn, ('invM', n, 1.0))
        add_Z(n, Em[-1][:,:,None]*np.ones_like(Ep_w) - Em[1][:,:,None]*Epn, ('invM', n, float(n)*ab_diff))
        for m in range(1, 6):
            add_Z(n, Em[m][:,:,None]*np.ones_like(Ep_w), ('zero', 0.0)); add_Z(n, Em[-m][:,:,None]*Epn, ('zero', 0.0))
    for md, sp in [(np.ones_like(AA), ('invM', 2, 1.0)), (Em[1], ('Phik', 1.0))] + [(Em[-m], ('zero', 0.0)) for m in range(1, 7)]:
        by_n[0].append(np.real(md[:,:,None]*Ep_w).reshape(Na*Nb, Nx)); specs_by_n[0].append(sp)
    for r in (2, 3, 4):
        Epr = Ep_w**r
        by_n[0].append(np.real(Epr).reshape(Na*Nb, Nx)); specs_by_n[0].append(('invM', 2*r, 1.0))
        for m in range(1, 6):
            by_n[0].append(np.real(Em[-m][:,:,None]*Epr).reshape(Na*Nb, Nx)); specs_by_n[0].append(('zero', 0.0))
    T_by_n = {}; slices = {}; all_specs = []; cur = 0
    for n in range(0, 6):
        T_by_n[n] = np.stack(by_n[n], axis=-1)
        kn = T_by_n[n].shape[-1]; slices[n] = (cur, cur + kn); cur += kn
        all_specs.extend(specs_by_n[n])
    return T_by_n, slices, all_specs, cur

def eval_lhs_vec(specs, c, Ms, hks, Phiks, a_v, b_v):
    ab_diff = a_v - b_v
    out = np.zeros_like(Ms)
    for ci, sp in zip(c, specs):
        if ci == 0.0 or sp[0] == 'zero': continue
        knd = sp[0]
        if knd == 'invM': out += ci * sp[2] / (Ms ** sp[1])
        elif knd == 'hk_a': out += ci * (hks + a_v) / Ms
        elif knd == 'hk_b': out += ci * (hks + b_v) / Ms
        elif knd == 'B1sq_k': out += ci * (Phiks + ab_diff/(Ms**2))
        elif knd == 'B2sq_k': out += ci * (Phiks - ab_diff/(Ms**2))
        elif knd == 'Phik': out += ci * Phiks
    return out

def opt_clean(st, a_v, b_v, rng):
    M, E_low, E_tail, pk, hk, Phi_k = st
    pk0 = round(float(pk) * 1000.0) / 1000.0 # EXACT 3-DECIMAL RATIONAL pk0!!
    T_by_n, slices, specs, Nm = build_unflattened_basis(pk0, a_v, b_v)
    dl_pt = np.array([float(eval_lhs_vec([sp], [1.0], np.array([M]), np.array([hk]), np.array([Phi_k]), a_v, b_v)[0]) for sp in specs])
    Npts = float(Na*Nb); x2 = xs_w**2
    E_tail_eff = E_tail + (pk - pk0)**2
    def vg(all_p):
        c = all_p[:Nm]; C2, lam_hi = np.exp(np.clip(all_p[Nm], -5, 2)), np.exp(np.clip(all_p[Nm+1], -5, 2)); gc = all_p[Nm+2:]
        gs = G_flat @ gc
        H3 = ((T_by_n[0] @ c[slices[0][0]:slices[0][1]]) - gs[:, None]*xs_w[None, :] - C2*x2[None, :])[:, :, None]
        for n in range(1, 6):
            Zn = T_by_n[n] @ c[slices[n][0]:slices[n][1]]
            H3 = H3 + np.real(Zn[:, :, None] * Ephi[n])
        H_flat = H3.reshape(Na*Nb, Nx*Nphi)
        tau = 0.0022
        mx = np.max(H_flat, axis=1, keepdims=True); ex = np.exp((H_flat - mx)/tau); sm = np.sum(ex, axis=1, keepdims=True)
        w = (ex / sm).reshape(Na*Nb, Nx, Nphi)
        U_sm = float(np.mean(np.squeeze(mx, 1) + tau*np.log(np.squeeze(sm, 1))))
        # Note: gc[0] is cos(1*AA), which is orthogonal to ALL sin(n*t), so it costs ZERO norm!!
        n2g = 0.5*float(np.sum(gc[1:]**2))
        rhs = U_sm + n2g/(4*lam_hi) + 2*C2*E_low + 2*(C2+lam_hi)*E_tail_eff
        lhs = float(np.dot(dl_pt, c)); sc = float(np.sqrt(np.sum(c**2))) + 0.1
        obj = -(lhs - rhs)/sc
        dl = np.zeros_like(all_p); dl[:Nm] = dl_pt; dr = np.zeros_like(all_p)
        wx = np.sum(w, axis=2)/Npts
        dr[slices[0][0]:slices[0][1]] = np.einsum('ij,ijk->k', wx, T_by_n[0])
        for n in range(1, 6):
            wn = np.sum(w * Ephi[n], axis=2)/Npts
            dr[slices[n][0]:slices[n][1]] = np.real(np.einsum('ij,ijk->k', wn, T_by_n[n]))
        dr[Nm] = C2*(-float(np.sum(wx * x2[None,:])) + 2*(E_low + E_tail_eff))
        dr[Nm+1] = lam_hi*(-n2g/(4*lam_hi**2) + 2*E_tail_eff)
        gc_grad = np.zeros_like(gc); gc_grad[1:] = gc[1:]/(4*lam_hi)
        dr[Nm+2:] = -(G_flat.T @ (wx @ xs_w)) + gc_grad
        dn = -(dl - dr); dsc = np.zeros_like(all_p); nrm = float(np.sqrt(np.sum(c**2)))
        if nrm > 1e-12: dsc[:Nm] = c/nrm
        return obj, dn/sc - (-(lhs-rhs))*dsc/(sc**2)
    best_r = min((minimize(vg, np.concatenate([rng.normal(scale=0.12, size=Nm), [-1.5, -1.2], np.zeros(Ng)]), jac=True, method='L-BFGS-B', options={'maxiter': 320}) for _ in range(4)), key=lambda r: r.fun)
    ap = best_r.x; c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2)))
    c = c/sc; C2 = np.exp(np.clip(ap[Nm], -5, 2))/sc; lam_hi = np.exp(np.clip(ap[Nm+1], -5, 2))/sc; gc = ap[Nm+2:]/sc
    gs = G_flat @ gc
    H3 = ((T_by_n[0] @ c[slices[0][0]:slices[0][1]]) - gs[:, None]*xs_w[None, :] - C2*x2[None, :])[:, :, None]
    for n in range(1, 6): H3 = H3 + np.real((T_by_n[n] @ c[slices[n][0]:slices[n][1]])[:, :, None] * Ephi[n])
    C0 = float(np.mean(np.max(H3.reshape(Na*Nb, Nx*Nphi), axis=1))) + 0.5*float(np.sum(gc[1:]**2))/(4*lam_hi)
    return pk0, specs, c, C0, 2*C2, 2*(C2+lam_hi), gc, C2, lam_hi

# Seed Branch B with the 11 existing certs (removing gc[1] = sin(1*AA)!) so we ONLY optimize the tiny gap (<3 certs!):
SB = build_dense_states(1.0, 0.0, M_min_B)
print(f"Dense SB: {len(SB)}", flush=True)
dB = np.load('/tmp/certs_B_coupled_w1e4a.npz')
bm = np.full(len(SB), -1e9)
Ms, Elos, Ehis, pks, hks, Phiks = [SB[:,i] for i in range(6)]
x2 = xs_w**2
certs_B = []
for i in range(len(dB['pks'])):
    pk0 = round(float(dB['pks'][i]) * 1000.0) / 1000.0
    c = dB['cs'][i]; C2 = float(dB['C2s'][i]); lam_hi = float(dB['lam_his'][i])
    gc_old = dB['gcs'][i]
    gc = np.concatenate([[gc_old[0]], gc_old[2:]]) # drop sin(1*AA) at index 1!
    T_by_n, slices, specs, _ = build_unflattened_basis(pk0, 1.0, 0.0)
    gs = G_flat @ gc
    H3 = ((T_by_n[0] @ c[slices[0][0]:slices[0][1]]) - gs[:, None]*xs_w[None, :] - C2*x2[None, :])[:, :, None]
    for n in range(1, 6): H3 = H3 + np.real((T_by_n[n] @ c[slices[n][0]:slices[n][1]])[:, :, None] * Ephi[n])
    C0 = float(np.mean(np.max(H3.reshape(Na*Nb, Nx*Nphi), axis=1))) + 0.5*float(np.sum(gc[1:]**2))/(4*lam_hi)
    C_lo, C_hi = 2*C2, 2*(C2+lam_hi)
    marg = eval_lhs_vec(specs, c, Ms, hks, Phiks, 1.0, 0.0) - (C0 + C_lo*Elos + C_hi*(Ehis + (pks - pk0)**2))
    bm = np.maximum(bm, marg)
    certs_B.append((pk0, c, C0, C_lo, C_hi, gc, C2, lam_hi))
print(f"After seeding 11 certs (zero sin1 drift, rational pk0): min={bm.min():+.6f}, left(<=0.004)={int(np.sum(bm<=0.004))}/{len(SB)}", flush=True)

rng = np.random.default_rng(2027)
for step in range(8):
    idx = int(np.argmin(bm))
    if bm[idx] > 0.004:
        print(f"*** DENSE SB 100.000% COVERED (> +0.0040) WITH {len(certs_B)} CERTS!! min={bm.min():+.6f} ***", flush=True)
        break
    pk0, specs, c, C0, C_lo, C_hi, gc, C2, lam_hi = opt_clean(SB[idx], 1.0, 0.0, rng)
    marg = eval_lhs_vec(specs, c, Ms, hks, Phiks, 1.0, 0.0) - (C0 + C_lo*Elos + C_hi*(Ehis + (pks - pk0)**2))
    bm = np.maximum(bm, marg)
    certs_B.append((pk0, c, C0, C_lo, C_hi, gc, C2, lam_hi))
    print(f"  Polish {step+1}: pt={marg[idx]:+.6f} | min={bm.min():+.6f} | left(<=0.004)={int(np.sum(bm<=0.004))}", flush=True)

# Also run same unified representation on Dense Branch A2 (3 certs, +0.067+ margin!):
SA = build_dense_states(1.0, 1.0, 1.01)
MsA, ElosA, EhisA, pksA, hksA, PhiksA = [SA[:,i] for i in range(6)]
bmA = np.full(len(SA), -1e9); certs_A = []
for step in range(6):
    idx = int(np.argmin(bmA))
    if bmA[idx] > 0.025:
        print(f"*** DENSE SA 100.000% COVERED (> +0.0250) WITH {len(certs_A)} CERTS!! min={bmA.min():+.6f} ***", flush=True)
        break
    pk0, specs, c, C0, C_lo, C_hi, gc, C2, lam_hi = opt_clean(SA[idx], 1.0, 1.0, rng)
    marg = eval_lhs_vec(specs, c, MsA, hksA, PhiksA, 1.0, 1.0) - (C0 + C_lo*ElosA + C_hi*(EhisA + (pksA - pk0)**2))
    bmA = np.maximum(bmA, marg)
    certs_A.append((pk0, c, C0, C_lo, C_hi, gc, C2, lam_hi))
    print(f"  SA Cert {step+1}: pt={marg[idx]:+.6f} | min={bmA.min():+.6f} | left={int(np.sum(bmA<=0.025))}", flush=True)

np.savez('/tmp/certs_polished_all_w1e4a.npz',
         pks_B=np.array([x[0] for x in certs_B]), cs_B=np.array([x[1] for x in certs_B]),
         gcs_B=np.array([x[5] for x in certs_B]), C2s_B=np.array([x[6] for x in certs_B]), lams_B=np.array([x[7] for x in certs_B]),
         pks_A=np.array([x[0] for x in certs_A]), cs_A=np.array([x[1] for x in certs_A]),
         gcs_A=np.array([x[5] for x in certs_A]), C2s_A=np.array([x[6] for x in certs_A]), lams_A=np.array([x[7] for x in certs_A]))
print("SAVED /tmp/certs_polished_all_w1e4a.npz!", flush=True)
