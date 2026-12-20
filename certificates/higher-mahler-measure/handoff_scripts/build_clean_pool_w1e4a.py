import os, pickle
import numpy as np
from math import gcd
from scipy.special import spence
from scipy.optimize import minimize

phi = (1 + np.sqrt(5)) / 2; M_min_B = (1 + np.sqrt(17)) / 4
def li2(x): return float(spence(1.0 - float(x)))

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

if os.path.exists('/tmp/SA_SB_cached_w1e4a.npz'):
    c_dat = np.load('/tmp/SA_SB_cached_w1e4a.npz')
    SA, SB = c_dat['SA'], c_dat['SB']
else:
    SA = build_dense_states(1.0, 1.0, 1.005)
    SB = build_dense_states(1.0, 0.0, M_min_B)
    np.savez('/tmp/SA_SB_cached_w1e4a.npz', SA=SA, SB=SB)
print(f"Loaded SA={len(SA)}, SB={len(SB)}!", flush=True)

# Compact harmonic basis: n_phi in {0, 1, 2, 3}, |m_alpha| <= 4, |n_gamma| <= 3, g(alpha, beta) with |m|<=4, n in {0,1,2,3}!
# Then Stage A 3D SOS is (5 x 4 x 2) = 40 monomials, and Stage B 3D SOS is (3 x 2 x 7) = 42 monomials!
Na = 24; Nb = 24
alphas = np.linspace(0, 2*np.pi, Na, endpoint=False); betas = np.linspace(0, 2*np.pi, Nb, endpoint=False)
AA, BB = np.meshgrid(alphas, betas, indexing='ij')
Em = {k: np.exp(1j*k*AA) for k in range(-5, 6)}

# Compact g_basis: m in {2, 3, 4} for n=0, plus n in {1, 2, 3} with -4 <= m <= min(4, 2*n - 1)!
g_specs = [] # list of (m, n, kind) where kind in ('cos', 'sin'), evaluating cos/sin(m*alpha - n*beta)
g_basis = []
for m in range(2, 5):
    g_specs.append((m, 0, 'cos')); g_basis.append(np.cos(m*AA))
    g_specs.append((m, 0, 'sin')); g_basis.append(np.sin(m*AA))
for n in range(1, 4):
    for m in range(-4, min(4, 2*n - 1) + 1):
        g_specs.append((m, n, 'cos')); g_basis.append(np.cos(m*AA - n*BB))
        g_specs.append((m, n, 'sin')); g_basis.append(np.sin(m*AA - n*BB))
G_flat = np.stack(g_basis, axis=-1).reshape(Na*Nb, -1); Ng = G_flat.shape[1]
print(f"Compact Ng = {Ng}", flush=True)

modes = [(p, q, eps) for q in range(1, 7) for p in range(2*q+1, 25) if gcd(p, q) == 1 for eps in (1, -1)]
all_mds = ['gen'] + modes

W_rows = [np.full(Na*Nb, 1.0/(Na*Nb))]
Q_list = [np.eye(Ng)]
for (p, q, eps) in modes:
    K = np.zeros((Na, Nb), dtype=np.complex128)
    for n in range(-11, 12):
        if (n * p) % q == 0:
            m = -(n * p) // q
            if -11 <= m <= 11: K[m % Na, n % Nb] = eps ** abs(n)
    W_rows.append(np.real(np.fft.ifft2(K)).reshape(Na * Nb))
    rows_g = {}
    for idx, (m, n, knd) in enumerate(g_specs):
        if knd == 'sin':
            if n == 0:
                jj = m * q; v = rows_g.setdefault(jj, np.zeros(Ng)); v[idx] += 1.0
            else:
                jj = n * p - m * q; v = rows_g.setdefault(jj, np.zeros(Ng)); v[idx] -= (eps ** n)
    Q_list.append(sum((np.outer(v, v) for v in rows_g.values()), np.zeros((Ng, Ng))))
W_mat = np.stack(W_rows, axis=0); Q_arr = np.stack(Q_list, axis=0)

def state_schur_helpers(S_arr, a_v, b_v):
    Ms, Elos, Ehis, pks, hks, Phiks = S_arr.T
    sig = np.abs(Ms**2 * Phiks - (2.0 * hks + a_v + b_v))
    dh2 = (hks - pks)**2
    H_min = np.where(
        Elos <= 1e-12,
        np.where(dh2 > 1e-15, Ms**2 - 1.0, sig),
        np.where(sig >= 2.0 * dh2 / np.maximum(Elos, 1e-12), sig,
                 dh2 / np.maximum(Elos, 1e-12) + np.maximum(Elos, 1e-12) * (sig**2) / np.maximum(4.0 * dh2, 1e-18))
    )
    return Ms, Elos, Ehis, pks, hks, Phiks, H_min

def build_compact_basis(xs_grid, pk0, a_v, b_v, ca0, cb0):
    ab_diff = a_v - b_v
    Ep_w = np.exp(-1j * (BB[:, :, None] + xs_grid[None, None, :] + 2.0 * pk0 * np.sin(AA[:, :, None])))
    O1 = np.ones_like(Ep_w)
    by_n = {n: [] for n in range(4)}; specs_by_n = {n: [] for n in range(4)}; pos_list = []
    def add_Z(n_phi, Z_arr, spec, is_pos=False):
        if is_pos: pos_list.append((n_phi, len(by_n[n_phi])))
        by_n[n_phi].append(Z_arr.reshape(Na*Nb, len(xs_grid))); specs_by_n[n_phi].append(spec)
    # n = 1:
    add_Z(1, O1, ('invM', 1, 1.0)); add_Z(1, Em[-1][:,:,None]*O1, ('hk_a', 1.0))
    for m in range(1, 5): add_Z(1, Em[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(1, Ep_w, ('invM', 1, 1.0)); add_Z(1, Em[1][:,:,None]*Ep_w, ('hk_b', 1.0))
    for m in range(1, 5): add_Z(1, Em[-m][:,:,None]*Ep_w, ('zero', 0.0))
    # r = 1 in n = 1 (|n_gamma| <= 2!):
    Pr = np.conj(Ep_w); Qr1 = Ep_w**2
    add_Z(1, Pr, ('invM', 3, 1.0)); add_Z(1, Qr1, ('invM', 3, 1.0))
    add_Z(1, Em[-1][:,:,None]*Pr - Em[1][:,:,None]*Qr1, ('invM', 3, ab_diff))
    for m in range(1, 4): add_Z(1, Em[m][:,:,None]*Pr, ('zero', 0.0)); add_Z(1, Em[-m][:,:,None]*Qr1, ('zero', 0.0))
    # Shifted B1 Schur recurrence modes m = 1, 2, 3 (|m_alpha| <= 4!):
    for m in (1, 2, 3):
        Zm = (Em[-(m+1)] + ca0 * Em[-m])[:, :, None] * O1
        for Zd in (Zm, -Zm, -1j*Zm, 1j*Zm): add_Z(1, Zd, ('sch_shift',), True)
    # n = 2 (|n_gamma| <= 3!):
    Ep2 = Ep_w**2
    add_Z(2, O1, ('invM', 2, 1.0)); add_Z(2, Em[-1][:,:,None]*O1, ('B1sq_k', 1.0))
    for m in range(1, 5): add_Z(2, Em[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(2, Ep2, ('invM', 2, 1.0)); add_Z(2, Em[1][:,:,None]*Ep2, ('B2sq_k', 1.0))
    for m in range(1, 5): add_Z(2, Em[-m][:,:,None]*Ep2, ('zero', 0.0))
    Pr1 = np.conj(Ep_w); Qr3 = Ep_w**3
    add_Z(2, Pr1, ('invM', 4, 1.0)); add_Z(2, Qr3, ('invM', 4, 1.0))
    add_Z(2, Em[-1][:,:,None]*Pr1 - Em[1][:,:,None]*Qr3, ('invM', 4, 2.0*ab_diff))
    for m in range(1, 4): add_Z(2, Em[m][:,:,None]*Pr1, ('zero', 0.0)); add_Z(2, Em[-m][:,:,None]*Qr3, ('zero', 0.0))
    Z_sch = ((1.0 + ca0*cb0) + ca0*Em[1] + cb0*Em[-1])[:, :, None] * Ep_w
    add_Z(2, Z_sch, ('sch_lb',), True); add_Z(2, -Z_sch, ('sch_ub',), True)
    add_Z(2, -1j*Z_sch, ('sch_rad',), True); add_Z(2, 1j*Z_sch, ('sch_rad',), True)
    # n = 3 (|n_gamma| <= 3!):
    Ep3 = Ep_w**3
    add_Z(3, O1, ('invM', 3, 1.0)); add_Z(3, Ep3, ('invM', 3, 1.0))
    add_Z(3, Em[-1][:,:,None]*O1 - Em[1][:,:,None]*Ep3, ('invM', 3, 3.0*ab_diff))
    for m in range(1, 5): add_Z(3, Em[m][:,:,None]*O1, ('zero', 0.0)); add_Z(3, Em[-m][:,:,None]*Ep3, ('zero', 0.0))
    # n = 0 (|n_gamma| <= 3!):
    for md_a, sp in [(np.ones_like(AA), ('invM', 2, 1.0)), (Em[1], ('Phik', 1.0))] + [(Em[-m], ('zero', 0.0)) for m in range(1, 5)]:
        by_n[0].append(np.real(md_a[:,:,None]*Ep_w).reshape(Na*Nb, len(xs_grid))); specs_by_n[0].append(sp)
    for r in (2, 3):
        Epr = Ep_w**r; by_n[0].append(np.real(Epr).reshape(Na*Nb, len(xs_grid))); specs_by_n[0].append(('invM', 2*r, 1.0))
        for m in range(1, 5): by_n[0].append(np.real(Em[-m][:,:,None]*Epr).reshape(Na*Nb, len(xs_grid))); specs_by_n[0].append(('zero', 0.0))
    T_d = {}; sl = {}; specs = []; pos_idxs = []; cur = 0
    for n in range(4):
        T_d[n] = np.stack(by_n[n], axis=-1); kn = T_d[n].shape[-1]; sl[n] = (cur, cur+kn)
        for (nn, off) in pos_list:
            if nn == n: pos_idxs.append(cur + off)
        cur += kn; specs.extend(specs_by_n[n])
    return T_d, sl, specs, pos_idxs, cur

def eval_lhs_compact(specs, cn, S_arr, a_v, b_v, ca0, cb0):
    Ms, Elos, Ehis, pks, hks, Phiks, H_min = state_schur_helpers(S_arr, a_v, b_v)
    ab_diff = a_v - b_v
    D1 = np.sqrt(np.maximum(0.0, (Ms**2)*(1.0 + ca0**2) - 1.0 - H_min - ((hks + a_v + ca0)**2)))
    D2 = np.sqrt(np.maximum(0.0, (Ms**2)*(1.0 + cb0**2) - 1.0 - H_min - ((hks + b_v + cb0)**2)))
    rad_cross = (D1 * D2) / (Ms**2)
    cen_cross = (1.0 + H_min + (hks + a_v + ca0)*(hks + b_v + cb0)) / (Ms**2)
    rad_shift = D1 / Ms
    out = np.zeros_like(Ms)
    for ci, sp in zip(cn, specs):
        if ci == 0.0 or sp[0] == 'zero': continue
        knd = sp[0]
        if knd == 'invM': out += ci * sp[2] / (Ms ** sp[1])
        elif knd == 'hk_a': out += ci * (hks + a_v) / Ms
        elif knd == 'hk_b': out += ci * (hks + b_v) / Ms
        elif knd == 'B1sq_k': out += ci * (Phiks + ab_diff/(Ms**2))
        elif knd == 'B2sq_k': out += ci * (Phiks - ab_diff/(Ms**2))
        elif knd == 'Phik': out += ci * Phiks
        elif knd == 'sch_lb': out += ci * (cen_cross - rad_cross)
        elif knd == 'sch_ub': out -= ci * (cen_cross + rad_cross)
        elif knd == 'sch_rad': out -= ci * rad_cross
        elif knd == 'sch_shift': out -= ci * rad_shift
    return out

xs_v = np.linspace(-8.0, 8.0, 161); x2_v = xs_v**2
phs_v = np.linspace(0, 2*np.pi, 64, endpoint=False)
Ephi_v = {n: np.exp(1j * n * phs_v)[None, None, :] for n in range(1, 4)}

xs_o = np.linspace(-8.0, 8.0, 81); x2_o = xs_o**2
phs_o = np.linspace(0, 2*np.pi, 36, endpoint=False)
Ephi_o = {n: np.exp(1j * n * phs_o)[None, None, :] for n in range(1, 4)}

def eval_compact_cert(S_arr, a_v, b_v, pk0, ca0, cb0, cn, gc, C2, lam):
    Ms, Elos, Ehis, pks, hks, Phiks, _ = state_schur_helpers(S_arr, a_v, b_v)
    T_v, sl, specs, _, _ = build_compact_basis(xs_v, pk0, a_v, b_v, ca0, cb0)
    H3 = ((T_v[0] @ cn[sl[0][0]:sl[0][1]]) - (G_flat @ gc)[:, None]*xs_v[None, :] - C2*x2_v[None, :])[:, :, None]
    for n in range(1, 4): H3 = H3 + np.real((T_v[n] @ cn[sl[n][0]:sl[n][1]])[:, :, None] * Ephi_v[n])
    U2d = np.max(H3.reshape(Na*Nb, 161*64), axis=1).reshape(Na, Nb)
    U_fft = np.fft.fft2(U2d) / (Na * Nb)
    lhs = eval_lhs_compact(specs, cn, S_arr, a_v, b_v, ca0, cb0)
    bvar = 2.0*C2*Elos + 2.0*(C2 + lam)*(Ehis + (pks - pk0)**2)
    U_137 = W_mat @ U2d.reshape(-1) # WAIT: check W_mat @ U2d vs Fourier formula!
    # Wait: W_mat was defined by ifft2(K), so W_mat @ U2d.reshape(-1) == EXACT Fourier formula!!
    Qg = np.einsum('mij,j->mi', Q_arr, gc)
    n2g = 0.5 * np.einsum('mi,i->m', Qg, gc)
    mode_rhs = U_137 + n2g / (4.0 * lam) # (137,)
    return (lhs - bvar)[None, :] - mode_rhs[:, None] # shape (137, N_states)!!

def opt_compact_cert(S_arr, a_v, b_v, idx_seed, m_idxs, rng):
    Ms, Elos, Ehis, pks, hks, Phiks, H_min = state_schur_helpers(S_arr[[idx_seed]], a_v, b_v)
    M, Elo, Ehi, pk, hk, Phik, Hm = Ms[0], Elos[0], Ehis[0], pks[0], hks[0], Phiks[0], H_min[0]
    pk0 = round(float(pk)*1000)/1000.0
    ca0 = round(float((hk + a_v)/(M**2 - 1.0))*1000)/1000.0
    cb0 = round(float((hk + b_v)/(M**2 - 1.0))*1000)/1000.0
    T_o, sl, specs, pos_idxs, Nm = build_compact_basis(xs_o, pk0, a_v, b_v, ca0, cb0)
    dl_vec = np.array([float(eval_lhs_compact([sp], [1.0], S_arr[[idx_seed]], a_v, b_v, ca0, cb0)[0]) for sp in specs])
    W_sub = W_mat[m_idxs]; Q_sub = Q_arr[m_idxs]
    Elo_o = max(float(Elo), 0.0015); Ehi_o = max(float(Ehi) + (float(pk) - pk0)**2, 0.0015)
    pos_set = set(pos_idxs)
    bnds = [(0.0, 1.0) if i in pos_set else (-1.0, 1.0) for i in range(Nm)] + [(-2.0, 0.8), (-2.5, 1.0)] + [(-0.4, 0.4)]*Ng
    def vg(ap):
        c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6; cn = c / sc
        C2 = float(np.exp(ap[Nm])); lam = float(np.exp(ap[Nm+1])); gc = ap[Nm+2:]
        H3 = ((T_o[0] @ cn[sl[0][0]:sl[0][1]]) - (G_flat @ gc)[:, None]*xs_o[None, :] - C2*x2_o[None, :])[:, :, None]
        for n in range(1, 4): H3 = H3 + np.real((T_o[n] @ cn[sl[n][0]:sl[n][1]])[:, :, None] * Ephi_o[n])
        Hf = H3.reshape(Na*Nb, 81*36)
        tau_s = 0.0006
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
        for n in range(1, 4): dr[sl[n][0]:sl[n][1]] = np.real(np.einsum('ij,ijk->k', np.sum(w * Ephi_o[n], axis=2), T_o[n]))
        g_cn = -(dl_vec - dr)
        grad = np.zeros_like(ap)
        grad[:Nm] = (g_cn - float(np.dot(g_cn, cn))*cn)/sc + 0.02*(sc - 1.0)*cn
        grad[Nm] = C2*(-float(np.sum(wx * x2_o[None,:])) + 2.0*(Elo_o + Ehi_o))
        grad[Nm+1] = lam*(-n2g_eff/(4.0*lam**2) + 2.0*Ehi_o)
        grad[Nm+2:] = -(G_flat.T @ (wx @ xs_o)) + Qg_eff/(4.0*lam)
        return -(lhs - rhs) + 0.01*(sc - 1.0)**2, grad
    x0 = np.concatenate([np.where(np.isin(np.arange(Nm), pos_idxs), 0.05, rng.normal(scale=0.04, size=Nm)), [-1.0, -1.0], np.zeros(Ng)])
    r = minimize(vg, x0, jac=True, method='L-BFGS-B', bounds=bnds, options={'maxiter': 150})
    ap = r.x
    for i in pos_idxs: ap[i] = max(0.0, ap[i])
    cn = ap[:Nm]/np.linalg.norm(ap[:Nm]); C2 = float(np.exp(ap[Nm])); lam = float(np.exp(ap[Nm+1])); gc = ap[Nm+2:].copy()
    return (pk0, ca0, cb0, cn, gc, C2, lam)

def build_branch_cover(S_arr, a_v, b_v, label, target=0.0050):
    rng = np.random.default_rng(2026)
    pool = []; margs = []
    cur_best = np.full((len(all_mds), len(S_arr)), -1e9)
    # Phase 1: 'gen' + low-order modes [0, (3,1,1), (3,1,-1), (4,1,1), (4,1,-1)] together!
    core_m = [0] + [all_mds.index(md) for md in [(3,1,1), (3,1,-1), (4,1,1), (4,1,-1), (5,1,1), (5,1,-1), (5,2,1), (5,2,-1)]]
    for step in range(32):
        if step < 22:
            # First cover 'gen' + core modes cleanly:
            w_sub = np.min(cur_best[core_m], axis=0)
            idx = int(np.argmin(w_sub))
            wv = float(w_sub[idx])
            if wv >= target:
                w_all = np.min(cur_best, axis=0); idx = int(np.argmin(w_all)); wv = float(w_all[idx])
                if wv >= target: break
                act = [0, int(np.argmin(cur_best[:, idx]))]
            else:
                act = [m for m in core_m if cur_best[m, idx] < target + 0.002]
                if 0 not in act: act = [0] + act
        else:
            w_all = np.min(cur_best, axis=0); idx = int(np.argmin(w_all)); wv = float(w_all[idx])
            if wv >= target: break
            act = [0, int(np.argmin(cur_best[:, idx]))]
        neg_tot = int(np.sum(np.min(cur_best, axis=0) < 0.0))
        low_tot = int(np.sum(np.min(cur_best, axis=0) < target))
        print(f"[{label}] Step {step}: worst={wv:+.6f} at idx={idx} (neg={neg_tot}, <{target}={low_tot}, act={len(act)})", flush=True)
        cert = opt_compact_cert(S_arr, a_v, b_v, idx, np.array(act), rng)
        cm = eval_compact_cert(S_arr, a_v, b_v, *cert)
        pool.append(cert); margs.append(cm)
        cur_best = np.maximum(cur_best, cm)
        print(f"   -> added compact cert: at_idx_all137={float(np.min(cm[:, idx])):+.6f}, new global worst={float(np.min(cur_best)):+.6f}", flush=True)
    # Greedy prune!
    keep = []; rem = list(range(len(pool)))
    cb = np.full((len(all_mds), len(S_arr)), -1e9)
    prune_t = target - 0.0008
    while True:
        if float(np.min(cb)) >= prune_t or not rem: break
        best_j = max(rem, key=lambda j: (
            -int(np.sum(np.min(np.maximum(cb, margs[j]), axis=0) < prune_t)),
            float(np.min(np.maximum(cb, margs[j])))
        ))
        keep.append(best_j); rem.remove(best_j)
        cb = np.maximum(cb, margs[best_j])
        print(f"  [{label}] Pruned keep={len(keep)}: ALL-137-MODE global_min={float(np.min(cb)):+.6f}", flush=True)
    return [pool[j] for j in keep]

certs_A = build_branch_cover(SA, 1.0, 1.0, 'A2', target=0.0120)
certs_B = build_branch_cover(SB, 1.0, 0.0, 'B',  target=0.0048)
with open('/tmp/compact_certs_final_w1e4a.pkl', 'wb') as f:
    pickle.dump({'A': certs_A, 'B': certs_B, 'g_specs': g_specs}, f)
print(f"DONE! Saved {len(certs_A)} compact A2-certs and {len(certs_B)} compact B-certs!", flush=True)
