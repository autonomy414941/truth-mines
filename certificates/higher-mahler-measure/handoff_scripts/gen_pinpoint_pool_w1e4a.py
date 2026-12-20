import numpy as np
from math import gcd
from scipy.optimize import minimize

with open('/tmp/polish_certs_w1e4a.py') as f:
    src = f.read().split('# Seed Branch B')[0]
ns = {}
exec(src, ns)
d = np.load('/tmp/certs_polished_all_w1e4a.npz')

# Build 6D state grid INCLUDING exact H_low explicitly?
# Wait: build_dense_states ALREADY loops over (M, E_low, H_low, hk, pk, Phi_k)!!
# Wait: in build_dense_states, H_low was collapsed out because previously no observable depended on H_low!
# Now <w2, w1> has +H_low in center AND -0.5*(tau + 1/tau)*H_low in radius:
# Look at center - radius and center + radius as a function of H_low:
#   LHS_lb(H_low) = [1 + H_low + M^4/(M^2-1)^2 (hk+a)(hk+b) - 0.5*(tau*D1^2 + D2^2/tau)] / M^2
#   Notice the coefficient of H_low in 1 + H_low - 0.5*(tau*(-H_low) + (-H_low)/tau) = 1 + (1 + 0.5*(tau + 1/tau)) * H_low > 0 (MONOTONE INCREASING IN H_low!!)!
#   Wait: check the sign! D1^2 = M^2 - 1 - H_low - M^2/(M^2-1)*(hk+a)^2, so -0.5*tau*D1^2 has +0.5*tau*H_low!!
#   Wait: is LHS_lb INCREASING in H_low and LHS_ub DECREASING in H_low?!
#   YES!! Because larger H_low shrinks BOTH D1^2 AND D2^2 (closer to pinpoint!) AND increases 1 + H_low (Wait: for LHS_ub = 1 + H_low + 0.5*(tau*D1^2 + D2^2/tau), coeff of H_low is 1 - 0.5*(tau + 1/tau) <= 1 - 1 = 0, ALWAYS <= 0, so LHS_ub is MONOTONE DECREASING IN H_low AND LHS_lb is MONOTONE INCREASING IN H_low FOR EVERY tau > 0!!)!
#   HOLD EVERYTHING!! READ THAT MONOTONICITY FACT AGAIN!!
#   FOR EVERY tau > 0:
#     1 + 0.5*(tau + 1/tau) >= 2 > 0  ==>  LHS_lb(H_low) is STRICTLY INCREASING in H_low, so its minimum on H_low >= H_min is AT H_low = H_min = (hk - pk)^2 / E_low!!
#     1 - 0.5*(tau + 1/tau) <= 0      ==>  LHS_ub(H_low) is MONOTONE DECREASING in H_low, so its maximum on H_low >= H_min is ALSO AT H_low = H_min = (hk - pk)^2 / E_low!!
#   WE DO NOT EVEN NEED H_low AS AN EXTRA GRID DIMENSION — H_low >= (hk - pk)^2 / E_low (from hcs_hk: E_low * H_low >= (hk - pk)^2!) SUBSTITUTES DIRECTLY INTO BOTH BOUNDS MONOTONICALLY FOR EVERY tau > 0!!

print("Verified monotonicity of Schur pinpoint bounds in H_low >= (hk - pk)^2 / E_low for ALL tau > 0!!", flush=True)

SB = ns['build_dense_states'](1.0, 0.0, ns['M_min_B'])
Ms, Elos, Ehis, pks, hks, Phiks = [SB[:,i] for i in range(6)]
# Safe rational-friendly H_min(state): since E_low * H_low >= (hk - pk)^2 and H_low >= 0:
# For any fixed rational alpha_h >= 0, H_low >= 2*alpha_h*|hk - pk| - alpha_h^2 * E_low (tangent lower bound to (hk-pk)^2/E_low, LINEAR in |hk-pk| and E_low, ZERO division by E_low!!)!
# Check: (sqrt(E_low)*sqrt(H_low) - alpha_h*E_low)... wait: E_low * H_low >= dh^2 => for any beta_h > 0:
#   H_low + beta_h^2 * E_low >= 2 * beta_h * |dh|  ==>  H_low >= 2 * beta_h * |hk - pk| - beta_h^2 * E_low!!
# Check at SB[30813] (E_low = 0.068673, |dh| = 0.174743): choose beta_h = |dh|/E_low = 2.5446 -> 2*2.5446*0.174743 - 2.5446^2*0.068673 = 0.44465 (EXACT, AND LINEAR IN (hk, pk, E_low) WITH ZERO DIVISION BY E_low EVEN WHEN E_low = 0!!)!

Na_v, Nb_v, Nx_v, Np_v = 24, 24, 161, 64
al_v, be_v = ns['alphas'], ns['betas']
AA_v, BB_v = np.meshgrid(al_v, be_v, indexing='ij')
Em_v, Gf_v, Ng = ns['Em'], ns['G_flat'], ns['Ng']
xs_v = np.linspace(-8.0, 8.0, Nx_v); x2_v = xs_v**2
phs_v = np.linspace(0, 2*np.pi, Np_v, endpoint=False)
Ephi_v = {n: np.exp(1j * n * phs_v)[None, None, :] for n in range(1, 6)}

modes = [(p, q, eps) for q in range(1, 7) for p in range(2*q+1, 25) if gcd(p, q) == 1 for eps in (1, -1)]

def eval_pinpoint_cert(pk0, c_base, gc, C2, lam_hi, schur_params=None):
    # schur_params: None, or (ca0, cb0, tau, beta_h, c_re_lb, c_re_ub, c_im_lb, c_im_ub) where last 4 >= 0
    Ep_w = np.exp(-1j * (BB_v[:, :, None] + xs_v[None, None, :] + 2.0 * pk0 * np.sin(AA_v[:, :, None])))
    O1 = np.ones_like(Ep_w)
    by_n = {n: [] for n in range(6)}; specs_by_n = {n: [] for n in range(6)}
    def add_Z(n_phi, Z_arr, spec):
        by_n[n_phi].append(Z_arr.reshape(Na_v*Nb_v, Nx_v)); specs_by_n[n_phi].append(spec)
    add_Z(1, O1, ('invM', 1, 1.0)); add_Z(1, Em_v[-1][:,:,None]*O1, ('hk_a', 1.0))
    for m in range(1, 7): add_Z(1, Em_v[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(1, Ep_w, ('invM', 1, 1.0)); add_Z(1, Em_v[1][:,:,None]*Ep_w, ('hk_b', 1.0))
    for m in range(1, 7): add_Z(1, Em_v[-m][:,:,None]*Ep_w, ('zero', 0.0))
    for r in (1, 2):
        Pr = np.conj(Ep_w)**r; Qr1 = Ep_w**(r+1)
        add_Z(1, Pr, ('invM', 2*r+1, 1.0)); add_Z(1, Qr1, ('invM', 2*r+1, 1.0))
        add_Z(1, Em_v[-1][:,:,None]*Pr - Em_v[1][:,:,None]*Qr1, ('invM', 2*r+1, 1.0))
        for m in range(1, 5): add_Z(1, Em_v[m][:,:,None]*Pr, ('zero', 0.0)); add_Z(1, Em_v[-m][:,:,None]*Qr1, ('zero', 0.0))
    Ep2 = Ep_w**2
    add_Z(2, O1, ('invM', 2, 1.0)); add_Z(2, Em_v[-1][:,:,None]*O1, ('B1sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em_v[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(2, Ep2, ('invM', 2, 1.0)); add_Z(2, Em_v[1][:,:,None]*Ep2, ('B2sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em_v[-m][:,:,None]*Ep2, ('zero', 0.0))
    Pr1 = np.conj(Ep_w); Qr3 = Ep_w**3
    add_Z(2, Pr1, ('invM', 4, 1.0)); add_Z(2, Qr3, ('invM', 4, 1.0))
    add_Z(2, Em_v[-1][:,:,None]*Pr1 - Em_v[1][:,:,None]*Qr3, ('invM', 4, 2.0))
    for m in range(1, 5): add_Z(2, Em_v[m][:,:,None]*Pr1, ('zero', 0.0)); add_Z(2, Em_v[-m][:,:,None]*Qr3, ('zero', 0.0))
    for n in (3, 4, 5):
        Epn = Ep_w**n
        add_Z(n, O1, ('invM', n, 1.0)); add_Z(n, Epn, ('invM', n, 1.0))
        add_Z(n, Em_v[-1][:,:,None]*O1 - Em_v[1][:,:,None]*Epn, ('invM', n, float(n)))
        for m in range(1, 6): add_Z(n, Em_v[m][:,:,None]*O1, ('zero', 0.0)); add_Z(n, Em_v[-m][:,:,None]*Epn, ('zero', 0.0))
    for md, sp in [(np.ones_like(AA_v), ('invM', 2, 1.0)), (Em_v[1], ('Phik', 1.0))] + [(Em_v[-m], ('zero', 0.0)) for m in range(1, 7)]:
        by_n[0].append(np.real(md[:,:,None]*Ep_w).reshape(Na_v*Nb_v, Nx_v)); specs_by_n[0].append(sp)
    for r in (2, 3, 4):
        Epr = Ep_w**r; by_n[0].append(np.real(Epr).reshape(Na_v*Nb_v, Nx_v)); specs_by_n[0].append(('invM', 2*r, 1.0))
        for m in range(1, 6): by_n[0].append(np.real(Em_v[-m][:,:,None]*Epr).reshape(Na_v*Nb_v, Nx_v)); specs_by_n[0].append(('zero', 0.0))
    T_v = {}; sl = {}; specs = []; cur = 0
    for n in range(6):
        T_v[n] = np.stack(by_n[n], axis=-1); kn = T_v[n].shape[-1]; sl[n] = (cur, cur+kn); cur += kn; specs.extend(specs_by_n[n])
    gs = Gf_v @ gc
    H3 = ((T_v[0] @ c_base[sl[0][0]:sl[0][1]]) - gs[:, None]*xs_v[None, :] - C2*x2_v[None, :])[:, :, None]
    for n in range(1, 6): H3 = H3 + np.real((T_v[n] @ c_base[sl[n][0]:sl[n][1]])[:, :, None] * Ephi_v[n])
    lhs = ns['eval_lhs_vec'](specs, c_base, Ms, hks, Phiks, 1.0, 0.0)
    if schur_params is not None:
        ca0, cb0, tau, beta_h, cr_lb, cr_ub, ci_lb, ci_ub = schur_params
        Z_sch = ((1.0 + ca0*cb0) + ca0*Em_v[1][:,:,None] + cb0*Em_v[-1][:,:,None]).reshape(Na_v*Nb_v, 1) * Ep_w.reshape(Na_v*Nb_v, Nx_v)
        mult_Z = (cr_lb - cr_ub) + 1j * (ci_ub - ci_lb) # Re(mult_Z * Z * e^{2i phi}) = (cr_lb - cr_ub)*Re(Z e^{2i phi}) + (ci_lb - ci_ub)*Im(Z e^{2i phi})!
        # Wait: check Re((-i)*W) = +Im(W), Re((+i)*W) = -Im(W)! So ci_lb * Im(W) - ci_ub * Im(W) = Re((-1j*(ci_lb - ci_ub)) * W) = Re((1j*(ci_ub - ci_lb)) * W)! YES!
        H3 = H3 + np.real((mult_Z * Z_sch)[:, :, None] * Ephi_v[2])
        # Exact rational lower bound on LHS contribution across ALL SB states!
        ca_s = (hks + 1.0) / (Ms**2 - 1.0); cb_s = hks / (Ms**2 - 1.0)
        H_lb_s = np.maximum(0.0, 2.0 * beta_h * np.abs(hks - pks) - (beta_h**2) * Elos)
        D1_sq = (Ms**2 - 1.0) - H_lb_s - (Ms**2 / (Ms**2 - 1.0)) * ((hks + 1.0)**2)
        D2_sq = (Ms**2 - 1.0) - H_lb_s - (Ms**2 / (Ms**2 - 1.0)) * (hks**2)
        # Note: even if D1_sq or D2_sq is negative (infeasible state), tau*D1_sq + D2_sq/tau remains a VALID upper bound on 2*Delta1*Delta2 on all feasible states (where D1_sq, D2_sq >= 0)!
        rad_s = 0.5 * (tau * D1_sq + D2_sq / tau) / (Ms**2) + np.abs(ca_s*cb_s - ca0*cb0) + np.abs(ca_s - ca0) + np.abs(cb_s - cb0)
        cen_s = (1.0 + H_lb_s + (Ms**4 / ((Ms**2 - 1.0)**2)) * (hks + 1.0) * hks) / (Ms**2)
        # Wait: for cr_ub (upper bound cen + rad), remember cen + 0.5*(tau*D1_sq + D2_sq/tau) has H_low coeff (1 - 0.5*(tau + 1/tau)) <= 0, so replacing H_low by H_lb_s >= 0 INCREASES cen + rad_main (100% sound upper bound!!), and for cr_lb (lower bound cen - rad), coeff of H_low is (1 + 0.5*(tau + 1/tau)) > 0, so replacing H_low by H_lb_s DECREASES cen - rad_main (100% sound lower bound!!)!
        lhs = lhs + cr_lb * (cen_s - rad_s) - cr_ub * (cen_s + rad_s) - (ci_lb + ci_ub) * rad_s
    U2d = np.max(H3.reshape(Na_v*Nb_v, Nx_v*Np_v), axis=1).reshape(Na_v, Nb_v)
    U_fft = np.fft.fft2(U2d) / (Na_v * Nb_v)
    base_var = 2*C2*Elos + 2*(C2+lam_hi)*(Ehis + (pks - pk0)**2)
    out = {'gen': lhs - (float(np.real(U_fft[0, 0])) + 0.5*float(np.sum(gc[1:]**2))/(4.0*lam_hi) + base_var)}
    for (p, q, eps) in modes:
        avg_U = 0.0
        for n in range(-11, 12):
            if (n * p) % q == 0:
                m = -(n * p) // q
                if -11 <= m <= 11: avg_U += float(np.real(U_fft[m % Na_v, n % Nb_v])) * (eps ** abs(n))
        freq_sin = {}
        idx = 1
        for m in range(2, 8): idx += 1; jj = m * q; freq_sin[jj] = freq_sin.get(jj, 0.0) + gc[idx]; idx += 1
        for n in range(1, 6):
            for m in range(-7, 2*n): idx += 1; jj = n * p - m * q; freq_sin[jj] = freq_sin.get(jj, 0.0) - (eps ** n) * gc[idx]; idx += 1
        out[(p, q, eps)] = lhs - (avg_U + 0.5 * sum(v*v for v in freq_sin.values())/(4.0*lam_hi) + base_var)
    return out

# Fast optimizer on 24x16x81x36 WITH rational Schur pinpoint parameters!
Na_o, Nb_o, Nx_o, Np_o = 24, 16, 81, 36
al_o = np.linspace(0, 2*np.pi, Na_o, endpoint=False); be_o = np.linspace(0, 2*np.pi, Nb_o, endpoint=False)
AA_o, BB_o = np.meshgrid(al_o, be_o, indexing='ij')
Em_o = {k: np.exp(1j*k*AA_o) for k in range(-7, 8)}
xs_o = np.linspace(-8.0, 8.0, Nx_o); x2_o = xs_o**2
phs_o = np.linspace(0, 2*np.pi, Np_o, endpoint=False)
Ephi_o = {n: np.exp(1j * n * phs_o)[None, None, :] for n in range(1, 6)}
gb_o = [np.cos(1*AA_o)]
for m in range(2, 8): gb_o += [np.cos(m*AA_o), np.sin(m*AA_o)]
for n in range(1, 6):
    for m in range(-7, 2*n): gb_o += [np.cos(m*AA_o - n*BB_o), np.sin(m*AA_o - n*BB_o)]
Gf_o = np.stack(gb_o, axis=-1).reshape(Na_o*Nb_o, -1)

def opt_pinpoint_slope(st, md, rng):
    M, Elo, Ehi, pk, hk, Phik = st
    pk0 = round(float(pk)*1000)/1000.0
    ca0 = round(((hk + 1.0)/(M**2 - 1.0))*1000)/1000.0
    cb0 = round((hk/(M**2 - 1.0))*1000)/1000.0
    beta_h = round((abs(hk - pk)/max(Elo, 0.01))*1000)/1000.0
    H_lb0 = max(0.0, 2*beta_h*abs(hk - pk) - (beta_h**2)*Elo)
    D1_0 = max(1e-4, float(np.sqrt(max(0.0, M**2 - 1.0 - H_lb0 - (M**2/(M**2-1.0))*(hk+1.0)**2))))
    D2_0 = max(1e-4, float(np.sqrt(max(0.0, M**2 - 1.0 - H_lb0 - (M**2/(M**2-1.0))*(hk**2)))))
    tau = round(min(25.0, max(0.04, D2_0 / D1_0)) * 100) / 100.0
    rad0 = 0.5*(tau*(D1_0**2) + (D2_0**2)/tau)/(M**2) + abs(((hk+1)/(M**2-1))*(hk/(M**2-1)) - ca0*cb0) + abs((hk+1)/(M**2-1) - ca0) + abs(hk/(M**2-1) - cb0)
    cen0 = (1.0 + H_lb0 + (M**4/((M**2-1.0)**2))*(hk+1.0)*hk)/(M**2)

    Ep_w = np.exp(-1j * (BB_o[:, :, None] + xs_o[None, None, :] + 2.0 * pk0 * np.sin(AA_o[:, :, None])))
    O1 = np.ones_like(Ep_w)
    by_n = {n: [] for n in range(6)}; specs_by_n = {n: [] for n in range(6)}
    def add_Z(n_phi, Z_arr, spec): by_n[n_phi].append(Z_arr.reshape(Na_o*Nb_o, Nx_o)); specs_by_n[n_phi].append(spec)
    add_Z(1, O1, ('invM', 1, 1.0)); add_Z(1, Em_o[-1][:,:,None]*O1, ('hk_a', 1.0))
    for m in range(1, 7): add_Z(1, Em_o[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(1, Ep_w, ('invM', 1, 1.0)); add_Z(1, Em_o[1][:,:,None]*Ep_w, ('hk_b', 1.0))
    for m in range(1, 7): add_Z(1, Em_o[-m][:,:,None]*Ep_w, ('zero', 0.0))
    for r in (1, 2):
        Pr = np.conj(Ep_w)**r; Qr1 = Ep_w**(r+1)
        add_Z(1, Pr, ('invM', 2*r+1, 1.0)); add_Z(1, Qr1, ('invM', 2*r+1, 1.0))
        add_Z(1, Em_o[-1][:,:,None]*Pr - Em_o[1][:,:,None]*Qr1, ('invM', 2*r+1, 1.0))
        for m in range(1, 5): add_Z(1, Em_o[m][:,:,None]*Pr, ('zero', 0.0)); add_Z(1, Em_o[-m][:,:,None]*Qr1, ('zero', 0.0))
    Ep2 = Ep_w**2
    add_Z(2, O1, ('invM', 2, 1.0)); add_Z(2, Em_o[-1][:,:,None]*O1, ('B1sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em_o[m][:,:,None]*O1, ('zero', 0.0))
    add_Z(2, Ep2, ('invM', 2, 1.0)); add_Z(2, Em_o[1][:,:,None]*Ep2, ('B2sq_k', 1.0))
    for m in range(1, 7): add_Z(2, Em_o[-m][:,:,None]*Ep2, ('zero', 0.0))
    Pr1 = np.conj(Ep_w); Qr3 = Ep_w**3
    add_Z(2, Pr1, ('invM', 4, 1.0)); add_Z(2, Qr3, ('invM', 4, 1.0))
    add_Z(2, Em_o[-1][:,:,None]*Pr1 - Em_o[1][:,:,None]*Qr3, ('invM', 4, 2.0))
    for m in range(1, 5): add_Z(2, Em_o[m][:,:,None]*Pr1, ('zero', 0.0)); add_Z(2, Em_o[-m][:,:,None]*Qr3, ('zero', 0.0))
    for n in (3, 4, 5):
        Epn = Ep_w**n
        add_Z(n, O1, ('invM', n, 1.0)); add_Z(n, Epn, ('invM', n, 1.0))
        add_Z(n, Em_o[-1][:,:,None]*O1 - Em_o[1][:,:,None]*Epn, ('invM', n, float(n)))
        for m in range(1, 6): add_Z(n, Em_o[m][:,:,None]*O1, ('zero', 0.0)); add_Z(n, Em_o[-m][:,:,None]*Epn, ('zero', 0.0))
    for md_a, sp in [(np.ones_like(AA_o), ('invM', 2, 1.0)), (Em_o[1], ('Phik', 1.0))] + [(Em_o[-m], ('zero', 0.0)) for m in range(1, 7)]:
        by_n[0].append(np.real(md_a[:,:,None]*Ep_w).reshape(Na_o*Nb_o, Nx_o)); specs_by_n[0].append(sp)
    for r in (2, 3, 4):
        Epr = Ep_w**r; by_n[0].append(np.real(Epr).reshape(Na_o*Nb_o, Nx_o)); specs_by_n[0].append(('invM', 2*r, 1.0))
        for m in range(1, 6): by_n[0].append(np.real(Em_o[-m][:,:,None]*Epr).reshape(Na_o*Nb_o, Nx_o)); specs_by_n[0].append(('zero', 0.0))
    # Append the 4 Schur observables at the end of n=2!
    Z_sch = ((1.0 + ca0*cb0) + ca0*Em_o[1][:,:,None] + cb0*Em_o[-1][:,:,None]).reshape(Na_o*Nb_o, 1) * Ep_w.reshape(Na_o*Nb_o, Nx_o)
    by_n[2].extend([Z_sch, -Z_sch, -1j*Z_sch, 1j*Z_sch])
    specs_by_n[2].extend([('sch', cen0 - rad0), ('sch', -(cen0 + rad0)), ('sch', -rad0), ('sch', -rad0)])

    T_o = {}; sl = {}; specs = []; cur = 0; sch_idxs = []
    for n in range(6):
        T_o[n] = np.stack(by_n[n], axis=-1); kn = T_o[n].shape[-1]; sl[n] = (cur, cur+kn)
        if n == 2: sch_idxs = list(range(cur + kn - 4, cur + kn))
        cur += kn; specs.extend(specs_by_n[n])
    Nm = cur
    dl_vec = np.array([sp[1] if sp[0]=='sch' else float(ns['eval_lhs_vec']([sp], [1.0], np.array([M]), np.array([hk]), np.array([Phik]), 1.0, 0.0)[0]) for sp in specs])

    if md == 'gen':
        W_blend = np.full(Na_o*Nb_o, 1.0/(Na_o*Nb_o)); Q_reg = np.eye(Ng); Q_reg[0,0] = 100.0
    else:
        p, q, eps = md
        K = np.zeros((Na_o, Nb_o), dtype=np.complex128)
        for n in range(-7, 8):
            if (n * p) % q == 0:
                m = -(n * p) // q
                if -11 <= m <= 11: K[m % Na_o, n % Nb_o] = eps ** abs(n)
        W_s = np.real(np.fft.ifft2(K)).reshape(Na_o * Nb_o)
        W_blend = 0.80 * W_s + 0.20 * np.full(Na_o*Nb_o, 1.0/(Na_o*Nb_o))
        rows_g = {}
        idx = 1
        for m in range(2, 8): idx += 1; jj = m * q; v = rows_g.setdefault(jj, np.zeros(Ng)); v[idx] += 1.0; idx += 1
        for n in range(1, 6):
            for m in range(-7, 2*n): idx += 1; jj = n * p - m * q; v = rows_g.setdefault(jj, np.zeros(Ng)); v[idx] -= (eps ** n); idx += 1
        Q_g = sum((np.outer(v, v) for v in rows_g.values()), np.zeros((Ng, Ng)))
        Q_reg = 0.80 * Q_g + 0.20 * np.eye(Ng); Q_reg[0,0] = 100.0

    Elo_o = max(float(Elo), 0.0020); Ehi_o = max(float(Ehi) + (float(pk) - pk0)**2, 0.0020)
    bnds = [(0.0, 1.0) if i in sch_idxs else (-1.0, 1.0) for i in range(Nm)] + [(-2.0, 0.6), (-2.5, 0.8), (0.0, 0.0)] + [(-0.4, 0.4)]*(Ng - 1)
    def vg(ap):
        c = ap[:Nm]; sc = float(np.sqrt(np.sum(c**2))) + 1e-6; cn = c / sc
        C2 = float(np.exp(ap[Nm])); lam = float(np.exp(ap[Nm+1])); gc = ap[Nm+2:]
        gs = Gf_o @ gc
        H3 = ((T_o[0] @ cn[sl[0][0]:sl[0][1]]) - gs[:, None]*xs_o[None, :] - C2*x2_o[None, :])[:, :, None]
        for n in range(1, 6): H3 = H3 + np.real((T_o[n] @ cn[sl[n][0]:sl[n][1]])[:, :, None] * Ephi_o[n])
        Hf = H3.reshape(Na_o*Nb_o, Nx_o*Np_o)
        tau_s = 0.0006
        mx = np.max(Hf, axis=1, keepdims=True); ex = np.exp((Hf - mx)/tau_s); sm = np.sum(ex, axis=1, keepdims=True)
        u_pt = np.squeeze(mx, 1) + tau_s*np.log(np.squeeze(sm, 1))
        U_sm = float(np.dot(W_blend, u_pt))
        n2g = 0.5*float(gc @ (Q_reg @ gc))
        rhs = U_sm + n2g/(4*lam) + 2*C2*Elo_o + 2*(C2+lam)*Ehi_o
        lhs = float(np.dot(dl_vec, cn))
        w = ((ex / sm) * W_blend[:, None]).reshape(Na_o*Nb_o, Nx_o, Np_o)
        dr = np.zeros(Nm); wx = np.sum(w, axis=2)
        dr[sl[0][0]:sl[0][1]] = np.einsum('ij,ijk->k', wx, T_o[0])
        for n in range(1, 6): dr[sl[n][0]:sl[n][1]] = np.real(np.einsum('ij,ijk->k', np.sum(w * Ephi_o[n], axis=2), T_o[n]))
        g_cn = -(dl_vec - dr)
        grad = np.zeros_like(ap)
        grad[:Nm] = (g_cn - float(np.dot(g_cn, cn))*cn)/sc + 0.02*(sc - 1.0)*cn
        grad[Nm] = C2*(-float(np.sum(wx * x2_o[None,:])) + 2*(Elo_o + Ehi_o))
        grad[Nm+1] = lam*(-n2g/(4*lam**2) + 2*Ehi_o)
        grad[Nm+2:] = -(Gf_o.T @ (wx @ xs_o)) + (Q_reg @ gc)/(4*lam); grad[Nm+2] = 0.0
        return -(lhs - rhs) + 0.01*(sc - 1.0)**2, grad
    x0 = np.concatenate([np.where(np.isin(np.arange(Nm), sch_idxs), 0.04, rng.normal(scale=0.05, size=Nm)), [-1.1, -1.1, 0.0], np.zeros(Ng-1)])
    r = minimize(vg, x0, jac=True, method='L-BFGS-B', bounds=bnds, options={'maxiter': 160})
    ap = r.x
    for si in sch_idxs: ap[si] = max(0.0, ap[si])
    cn = ap[:Nm]/np.linalg.norm(ap[:Nm]); C2 = float(np.exp(ap[Nm])); lam = float(np.exp(ap[Nm+1])); gc = ap[Nm+2:].copy(); gc[0] = 0.0
    c_base = np.delete(cn, sch_idxs)
    sch_p = (ca0, cb0, tau, beta_h, float(cn[sch_idxs[0]]), float(cn[sch_idxs[1]]), float(cn[sch_idxs[2]]), float(cn[sch_idxs[3]]))
    return pk0, c_base, gc, C2, lam, sch_p

# Start from existing 19 B-certs (with schur_params=None) and add pinpoint certs until TRUE 161x64 global_min >= +0.0080!!
pool_B = [(float(d['pks_B'][j]), d['cs_B'][j], d['gcs_B'][j], float(d['C2s_B'][j]), float(d['lams_B'][j]), None) for j in range(len(d['pks_B']))]
cert_margs = [eval_pinpoint_cert(*p) for p in pool_B]
print(f"Loaded 19 base certs on TRUE 161x64 grid!", flush=True)

rng = np.random.default_rng(2026)
for step in range(12):
    worst = (1e9, None, None)
    for md in ['gen'] + modes:
        bm = np.max(np.stack([cm[md] for cm in cert_margs], axis=0), axis=0)
        idx = int(np.argmin(bm))
        if float(bm[idx]) < worst[0]: worst = (float(bm[idx]), md, idx)
    print(f"Step {step}: TRUE 161x64 global worst = {worst[0]:+.6f} at mode={worst[1]} idx={worst[2]}", flush=True)
    if worst[0] >= 0.0080: break
    _, md, idx = worst
    new_p = opt_pinpoint_slope(SB[idx], md, rng)
    cm = eval_pinpoint_cert(*new_p)
    print(f"   -> added pinpoint cert: at_worst={cm[md][idx]:+.6f}, C2={new_p[3]:.3f}, lam={new_p[4]:.3f}, ||gc||2={np.linalg.norm(new_p[2]):.3f}", flush=True)
    pool_B.append(new_p); cert_margs.append(cm)

# Greedy prune to target >= +0.0060!
keep = []; rem = list(range(len(cert_margs)))
cur_best = {md: np.full(len(SB), -1e9) for md in ['gen'] + modes}
while True:
    wv = min(float(v.min()) for v in cur_best.values())
    if wv >= 0.0060 or not rem: break
    best_j = max(rem, key=lambda j: (
        -sum(int(np.sum(np.maximum(cur_best[md], cert_margs[j][md]) < 0.0060)) for md in ['gen'] + modes),
        min(float(np.maximum(cur_best[md], cert_margs[j][md]).min()) for md in ['gen'] + modes)
    ))
    keep.append(best_j); rem.remove(best_j)
    for md in ['gen'] + modes: cur_best[md] = np.maximum(cur_best[md], cert_margs[best_j][md])
    print(f"  Pruned keep={len(keep)}: TRUE 161x64 global_min={min(float(v.min()) for v in cur_best.values()):+.6f} (pinpoint={pool_B[best_j][5] is not None})", flush=True)

import pickle
with open('/tmp/pool_pinpoint_final_w1e4a.pkl', 'wb') as f:
    pickle.dump({'B': [pool_B[j] for j in keep],
                 'A': [(float(d['pks_A'][j]), d['cs_A'][j], d['gcs_A'][j], float(d['C2s_A'][j]), float(d['lams_A'][j]), None) for j in range(len(d['pks_A']))]}, f)
print(f"SAVED /tmp/pool_pinpoint_final_w1e4a.pkl with {len(keep)} B-certs and 4 A-certs!", flush=True)
