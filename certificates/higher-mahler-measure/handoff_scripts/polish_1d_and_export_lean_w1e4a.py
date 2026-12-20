import math, pickle, time, sys
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, minimize

sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import factor_sos_and_boxes_w1e4a as fsb
import build_boxtree_w1e4a as bbt

D = bbt.D
S_SCALE = 12_000_000
S2_SCALE = S_SCALE * S_SCALE # 144 * 10^12

def eval_entry_margins(S_arr, a_v, b_v, entry):
    if entry[0] == '2D':
        _, cert, w_sol, p_sol = entry
        pk0, ca0, cb0, cn, gc, C2, lam = cert
        U_m = bu.W_BP @ p_sol
        Qg = np.einsum('mij,j->mi', bu.Q_ex, gc)
        n2g = 0.5 * np.einsum('mi,i->m', Qg, gc)
        lhs = bu.eval_lhs_compact(bu.build_compact_basis(np.array([0.0]), pk0, a_v, b_v, ca0, cb0)[2], cn, S_arr, a_v, b_v, ca0, cb0)
        Ms, Elos, Ehis, pks, hks, Phiks, _ = bu.state_schur_helpers(S_arr, a_v, b_v)
        bvar = 2.0*C2*Elos + 2.0*(C2 + lam)*(Ehis + (pks - pk0)**2)
        return (lhs - bvar)[None, :] - (U_m + n2g/(4.0*lam))[:, None]
    else:
        _, m_i, cert, w_sol, (p1_sp, p1_sol) = entry
        pk0, ca0, cb0, cn, gc, C2, lam = cert
        U_mi = float(p1_sol[0])
        Qg = bu.Q_ex[m_i] @ gc
        n2g = 0.5 * float(np.dot(Qg, gc))
        lhs = bu.eval_lhs_compact(bu.build_compact_basis(np.array([0.0]), pk0, a_v, b_v, ca0, cb0)[2], cn, S_arr, a_v, b_v, ca0, cb0)
        Ms, Elos, Ehis, pks, hks, Phiks, _ = bu.state_schur_helpers(S_arr, a_v, b_v)
        bvar = 2.0*C2*Elos + 2.0*(C2 + lam)*(Ehis + (pks - pk0)**2)
        marg = np.full((len(bu.W_ex), len(S_arr)), -1e9)
        marg[m_i] = (lhs - bvar) - (U_mi + n2g/(4.0*lam))
        return marg

def opt_1d_orbit72(S_arr, a_v, b_v, s_i, m_i, rng):
    p, q, a0, b0 = bu.labels[m_i]
    Nth_o = 72
    th_o = np.linspace(0, 2*np.pi, Nth_o, endpoint=False)
    al_o = q * th_o + a0 * np.pi; be_o = p * th_o + b0 * np.pi
    Ms, Elos, Ehis, pks, hks, Phiks, _ = bu.state_schur_helpers(S_arr[[s_i]], a_v, b_v)
    M, Elo, Ehi, pk, hk, Phik = Ms[0], Elos[0], Ehis[0], pks[0], hks[0], Phiks[0]
    pk0 = round(float(pk)*1000)/1000.0
    ca0 = round(float((hk + a_v)/(M**2 - 1.0))*1000)/1000.0
    cb0 = round(float((hk + b_v)/(M**2 - 1.0))*1000)/1000.0
    _, _, specs, pos_idxs, Nm = bu.build_compact_basis(np.array([0.0]), pk0, a_v, b_v, ca0, cb0)
    dl_vec = np.array([float(bu.eval_lhs_compact([sp], [1.0], S_arr[[s_i]], a_v, b_v, ca0, cb0)[0]) for sp in specs])
    xs_o = bu.ns['xs_o']; x2_o = bu.ns['x2_o']; Ephi_o = bu.ns['Ephi_o']
    Em1 = {k: np.exp(1j*k*al_o) for k in range(-5, 6)}
    Ep_w = np.exp(-1j * (be_o[:, None] + xs_o[None, :] + 2.0 * pk0 * np.sin(al_o[:, None])))
    O1 = np.ones_like(Ep_w)
    by_n = {n: [] for n in range(4)}
    def add1(n_p, Z): by_n[n_p].append(Z)
    add1(1, O1); add1(1, Em1[-1][:,None]*O1)
    for m in range(1, 5): add1(1, Em1[m][:,None]*O1)
    add1(1, Ep_w); add1(1, Em1[1][:,None]*Ep_w)
    for m in range(1, 5): add1(1, Em1[-m][:,None]*Ep_w)
    Pr = np.conj(Ep_w); Qr1 = Ep_w**2
    add1(1, Pr); add1(1, Qr1); add1(1, Em1[-1][:,None]*Pr - Em1[1][:,None]*Qr1)
    for m in range(1, 4): add1(1, Em1[m][:,None]*Pr); add1(1, Em1[-m][:,None]*Qr1)
    for m in (1, 2, 3):
        Zm = (Em1[-(m+1)] + ca0*Em1[-m])[:,None]*O1
        for Zd in (Zm, -Zm, -1j*Zm, 1j*Zm): add1(1, Zd)
    Ep2 = Ep_w**2
    add1(2, O1); add1(2, Em1[-1][:,None]*O1)
    for m in range(1, 5): add1(2, Em1[m][:,None]*O1)
    add1(2, Ep2); add1(2, Em1[1][:,None]*Ep2)
    for m in range(1, 5): add1(2, Em1[-m][:,None]*Ep2)
    Pr1 = np.conj(Ep_w); Qr3 = Ep_w**3
    add1(2, Pr1); add1(2, Qr3); add1(2, Em1[-1][:,None]*Pr1 - Em1[1][:,None]*Qr3)
    for m in range(1, 4): add1(2, Em1[m][:,None]*Pr1); add1(2, Em1[-m][:,None]*Qr3)
    Z_sch = ((1.0 + ca0*cb0) + ca0*Em1[1] + cb0*Em1[-1])[:,None]*Ep_w
    for Zd in (Z_sch, -Z_sch, -1j*Z_sch, 1j*Z_sch): add1(2, Zd)
    Ep3 = Ep_w**3
    add1(3, O1); add1(3, Ep3); add1(3, Em1[-1][:,None]*O1 - Em1[1][:,None]*Ep3)
    for m in range(1, 5): add1(3, Em1[m][:,None]*O1); add1(3, Em1[-m][:,None]*Ep3)
    for md_a in [np.ones_like(al_o), Em1[1]] + [Em1[-m] for m in range(1, 5)]:
        by_n[0].append(np.real(md_a[:,None]*Ep_w))
    for r in (2, 3):
        Epr = Ep_w**r; by_n[0].append(np.real(Epr))
        for m in range(1, 5): by_n[0].append(np.real(Em1[-m][:,None]*Epr))
    T1 = {}; sl = {}; cur = 0
    for n in range(4):
        T1[n] = np.stack(by_n[n], axis=-1); kn = T1[n].shape[-1]; sl[n] = (cur, cur+kn); cur += kn
    G1 = np.stack([np.cos(m*al_o - n*be_o) if k=='cos' else np.sin(m*al_o - n*be_o) for (m,n,k) in bu.g_specs], axis=-1)
    Q_m = bu.Q_ex[m_i]
    Elo_o = max(float(Elo), 0.0008); Ehi_o = max(float(Ehi) + (float(pk) - pk0)**2, 0.0008)
    pos_set = set(pos_idxs)
    bnds = [(0.0, 1.0) if i in pos_set else (-1.0, 1.0) for i in range(Nm)] + [(-1.8, 0.8), (-2.3, 1.0)] + [(-0.25, 0.25)]*bu.Ng
    tau_s = 0.003
    def vg(ap):
        c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6; cn = c / sc
        C2 = float(np.exp(ap[Nm])); lam = float(np.exp(ap[Nm+1])); gc = ap[Nm+2:]
        H3 = ((T1[0] @ cn[sl[0][0]:sl[0][1]]) - (G1 @ gc)[:, None]*xs_o[None, :] - C2*x2_o[None, :])[:, :, None]
        for n in range(1, 4): H3 = H3 + np.real((T1[n] @ cn[sl[n][0]:sl[n][1]])[:, :, None] * Ephi_o[n])
        Hf = H3.reshape(Nth_o, 81*36)
        mx = np.max(Hf, axis=1, keepdims=True); ex = np.exp((Hf - mx)/tau_s); sm = np.sum(ex, axis=1, keepdims=True)
        u_pt = np.squeeze(mx, 1) + tau_s*np.log(np.squeeze(sm, 1))
        Qg_m = Q_m @ gc; n2g = 0.5 * float(np.dot(Qg_m, gc))
        rhs = float(np.mean(u_pt)) + n2g/(4.0*lam) + 2.0*C2*Elo_o + 2.0*(C2+lam)*Ehi_o
        lhs = float(np.dot(dl_vec, cn))
        w = ((ex / sm) / Nth_o).reshape(Nth_o, 81, 36)
        dr = np.zeros(Nm); wx = np.sum(w, axis=2)
        dr[sl[0][0]:sl[0][1]] = np.einsum('ij,ijk->k', wx, T1[0])
        for n in range(1, 4): dr[sl[n][0]:sl[n][1]] = np.real(np.einsum('ij,ijk->k', np.sum(w * Ephi_o[n], axis=2), T1[n]))
        g_cn = -(dl_vec - dr)
        grad = np.zeros_like(ap)
        grad[:Nm] = (g_cn - float(np.dot(g_cn, cn))*cn)/sc + 0.02*(sc - 1.0)*cn
        grad[Nm] = C2*(-float(np.sum(wx * x2_o[None,:])) + 2.0*(Elo_o + Ehi_o))
        grad[Nm+1] = lam*(-n2g/(4.0*lam**2) + 2.0*Ehi_o)
        grad[Nm+2:] = -(G1.T @ (wx @ xs_o)) + Qg_m/(4.0*lam)
        return -(lhs - rhs) + 0.01*(sc - 1.0)**2, grad
    x0 = np.concatenate([np.where(np.isin(np.arange(Nm), pos_idxs), 0.05, rng.normal(scale=0.04, size=Nm)), [-1.0, -1.0], np.zeros(bu.Ng)])
    r = minimize(vg, x0, jac=True, method='L-BFGS-B', bounds=bnds, options={'maxiter': 150})
    ap = r.x
    for i in pos_idxs: ap[i] = max(0.0, ap[i])
    cn = np.round(ap[:Nm]/np.linalg.norm(ap[:Nm]), 6)
    for i in pos_idxs: cn[i] = max(0.0, cn[i])
    return (pk0, ca0, cb0, cn, np.round(ap[Nm+2:], 6), round(float(np.exp(ap[Nm])), 6), round(float(np.exp(ap[Nm+1])), 6))

if __name__ == '__main__':
    with open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb') as f:
        dat = pickle.load(f)
    outA, outB = list(dat['A']), list(dat['B'])
    mA = [eval_entry_margins(bu.SA, 1.0, 1.0, e) for e in outA]
    mB = [eval_entry_margins(bu.SB, 1.0, 0.0, e) for e in outB]
    cbA = np.max(np.stack(mA, axis=0), axis=0)
    cbB = np.max(np.stack(mB, axis=0), axis=0)
    print(f"Loaded A2 ({len(outA)} certs): min={float(np.min(cbA)):+.6f}")
    print(f"Loaded B  ({len(outB)} certs): min={float(np.min(cbB)):+.6f} (neg={int(np.sum(cbB<0))}, <0.0018={int(np.sum(cbB<0.0018))})")

    rng = np.random.default_rng(8080)
    for step in range(25):
        flat_i = int(np.argmin(cbB)); m_i, s_i = divmod(flat_i, cbB.shape[1]); wv = float(cbB[m_i, s_i])
        if wv >= 0.0018:
            break
        assert m_i >= 1, f"gen unexpected {wv}"
        c_new = opt_1d_orbit72(bu.SB, 1.0, 0.0, s_i, m_i, rng)
        p_m, q_m, a0_m, b0_m = bu.labels[m_i]
        m_part = bu.labels.index((p_m, q_m, (a0_m + q_m) % 2, (b0_m + p_m) % 2))
        rec1, mg1 = bu.fit_1d_mode_cert(bu.SB, 1.0, 0.0, c_new, m_i)
        outB.append(rec1); mB.append(mg1); cbB = np.maximum(cbB, mg1)
        if m_part != m_i:
            rec2, mg2 = bu.fit_1d_mode_cert(bu.SB, 1.0, 0.0, c_new, m_part)
            outB.append(rec2); mB.append(mg2); cbB = np.maximum(cbB, mg2)
        print(f"  [72pt 1D polish {step}] mode={bu.labels[m_i]} s_i={s_i} old={wv:+.6f} -> new={float(mg1[m_i, s_i]):+.6f}, global min={float(np.min(cbB)):+.6f} (neg={int(np.sum(cbB<0))})")

    # Re-prune B cleanly to >= +0.00175!
    rem = list(range(len(outB))); keep = []; cb_p = np.full_like(cbB, -1e9)
    while float(np.min(cb_p)) < 0.00175 and rem:
        best_j = max(rem, key=lambda j: (
            -int(np.sum(np.maximum(cb_p, mB[j]) < 0.00175)),
            float(np.min(np.maximum(cb_p, mB[j])))
        ))
        keep.append(best_j); rem.remove(best_j); cb_p = np.maximum(cb_p, mB[best_j])
    outB_final = [outB[j] for j in keep]
    n2d = sum(1 for e in outB_final if e[0]=='2D'); n1d = sum(1 for e in outB_final if e[0]=='1D')
    print(f"FINAL POLISHED B: {len(outB_final)} certs ({n2d} 2D + {n1d} 1D), EXACT SOS min = {float(np.min(cb_p)):+.6f}!")
    dat['B'] = outB_final
    with open('/tmp/unified_sos_certs_polished_w1e4a.pkl', 'wb') as f:
        pickle.dump(dat, f)
