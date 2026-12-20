import numpy as np
from scipy.special import spence
from scipy.optimize import minimize, linprog

phi = (1 + np.sqrt(5)) / 2
M_min_B = (1 + np.sqrt(17)) / 4
def li2(x):
    return float(spence(1.0 - float(x)))
c_gold = np.log(phi)**2 + 0.5 * li2(phi**(-4))

Na, Nb = 32, 32
alphas = np.linspace(0, 2*np.pi, Na, endpoint=False)
betas = np.linspace(0, 2*np.pi, Nb, endpoint=False)
AA, BB = np.meshgrid(alphas, betas, indexing='ij')
Em3, Em2, Em1, Ep1, Ep2, Ep3 = [np.exp(1j*k*AA) for k in (-3, -2, -1, 1, 2, 3)]
E_beta = np.exp(1j * BB)
ms = np.fft.fftfreq(Na, d=1.0/Na).astype(int)
ns = np.fft.fftfreq(Nb, d=1.0/Nb).astype(int)
MM, NN = np.meshgrid(ms, ns, indexing='ij')

# TINY degree-2 R1 (|m|<=3, |n|<=2 => PW1 has |m|<=6, |n|<=4!) and LP U (|m|<=5, |n|<=3)!
R1_mask = (np.abs(MM) <= 5) & (np.abs(NN) <= 2)
gs_mask = ((np.abs(MM) <= 5) & (np.abs(NN) <= 2)) & (
    ((NN == 0) & (MM != 0)) | ((NN > 0) & (MM >= -(2*NN - 1))) | ((NN < 0) & (MM <= 2*(-NN) - 1))
)
xs_w = np.linspace(-4.2, 4.2, 85)
cos_m1 = np.cos(xs_w)[None, None, :] - 1.0
sin_x  = np.sin(xs_w)[None, None, :]
x_lin  = xs_w[None, None, :]
x_sq   = (xs_w**2)[None, None, :]

# Prebuild LP basis for U(|m|<=5, |n|<=3):
U_modes = [np.ones(Na*Nb)]
for m in range(1, 10):
    U_modes += [np.cos(m*AA).ravel(), np.sin(m*AA).ravel()]
for n in range(1, 6):
    for m in range(-9, 10):
        U_modes += [np.cos(m*AA + n*BB).ravel(), np.sin(m*AA + n*BB).ravel()]
B_U = np.column_stack(U_modes)
c_U = np.zeros(B_U.shape[1]); c_U[0] = 1.0

def build_states_sym(a_v, b_v, M_lo):
    rows = []
    ab_diff = abs(a_v - b_v)
    for M in np.linspace(M_lo, phi - 1e-4, 28):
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
        for E_low in np.linspace(0.0, E_budget, 11):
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

def make_cert_LP(pk0, raw, use_lp=False):
    mult = raw[:15] / (np.linalg.norm(raw[:15]) + 1e-9)
    u0, uk, u1, u2, u3, v0, vk, v1, v2, v3, m0, mk, m1, m2_c, m3_c = mult
    C2, lam_hi, g_sc = np.exp(np.clip(raw[15], -4, 2)), np.exp(np.clip(raw[16], -4, 2)), raw[17]
    u_sin = 2.0 * pk0 * np.sin(AA)
    T3 = 1.0 + 1j*u_sin - 0.5*(u_sin**2) - (1j/6.0)*(u_sin**3)
    rem_T3 = ((2.0 * abs(pk0))**4) / 24.0
    f1 = u0 + uk*Em1 + u1*Ep1 + u2*Ep2 + u3*Ep3
    f2 = v0 + vk*Em1 + v1*Ep1 + v2*Ep2 + v3*Ep3
    g  = m0 + mk*Ep1 + m1*Em1 + m2_c*Em2 + m3_c*Em3
    D = np.abs(f1)**2 + np.abs(f2)**2
    W = f1 * f2
    Z0_sq = np.abs(f1 + np.conj(f2) * np.conj(E_beta * T3))**2
    s1 = float(np.sqrt(np.mean(Z0_sq) + 1e-6))
    R1 = np.real(np.fft.ifft2(np.where(R1_mask, np.fft.fft2(0.5 * np.log(Z0_sq / (s1**2) + 0.02)), 0.0)))
    # DEGREE-2 p2(R1)*q2(R1): 4*PW1*QW1 = 1 + R1^4/4 >= 1!!
    PW1 = (0.5 / s1) * (1.0 - R1 + 0.5*(R1**2) - (R1**3)/6.0 + (R1**4)/24.0)
    QW1 = (0.5 * s1) * (1.0 + R1 + 0.5*(R1**2) + (R1**3)/6.0 + (R1**4)/24.0)
    PreM = 2.0 * PW1 * W + np.conj(g)
    M1_poly = PreM * E_beta * T3
    PreM_sq_l1_sqrt = float(np.sum(np.abs(np.fft.fft2(np.abs(PreM)**2) / (Na * Nb)))) ** 0.5
    T3_err = PreM_sq_l1_sqrt * rem_T3
    A = np.real(M1_poly)
    G1 = np.real(1j * M1_poly)
    G1_fft = np.where(gs_mask, np.fft.fft2(g_sc * G1), 0.0)
    gs = np.real(np.fft.ifft2(G1_fft))
    norm2_gs = float(np.sum(np.abs(G1_fft / (Na * Nb))**2))
    fx = A[:,:,None]*cos_m1 + G1[:,:,None]*sin_x - gs[:,:,None]*x_lin - C2*x_sq
    if not use_lp:
        mx = np.max(fx, axis=2, keepdims=True)
        sup_fx = np.squeeze(mx, 2) + 0.004 * np.log(np.sum(np.exp((fx - mx)/0.004), 2))
        U_mean = float(np.mean(sup_fx))
    else:
        sup_fx = np.max(fx, axis=2)
        rlp = linprog(c_U, A_ub=-B_U, b_ub=-sup_fx.ravel(), method='highs')
        U_mean = float(rlp.fun)
    C0 = float(np.mean(QW1 + PW1*D + A)) + U_mean + T3_err + norm2_gs/(4.0*lam_hi)
    return (u0, uk, v0, vk, m0, mk, pk0, C0, 2.0 * C2, 2.0 * (C2 + lam_hi))

def run_lp_cover(bname, a_v, b_v, M_lo):
    S = build_states_sym(a_v, b_v, M_lo)
    print(f"\n=== DEG-2 p2*q2 + LP U(|m|<=5,|n|<=3) COVER for {bname}: {len(S)} states ===", flush=True)
    best_margins = np.full(len(S), -1e9)
    rng = np.random.default_rng(77)
    for step in range(25):
        idx = int(np.argmin(best_margins))
        if best_margins[idx] > 0.003:
            print(f"  *** 100.000% COVERED IN {step} CERTIFICATES!! Global min margin = {best_margins.min():+.6f} ***", flush=True)
            return step
        M, E_low, E_tail, pk, hk, Phi_k = S[idx]
        pk0 = float(pk)
        def neg_sm(raw):
            u0, uk, v0, vk, m0, mk, _, C0, C_lo, C_hi = make_cert_LP(pk0, raw, use_lp=False)
            lhs = (u0 + v0 + uk*(hk + a_v) + vk*(hk + b_v)) / M + m0/(M**2) + mk*Phi_k
            return -(lhs - (C0 + C_lo*E_low + C_hi*E_tail))
        best_r = min((minimize(neg_sm, np.concatenate([rng.normal(size=15), [-1.2, -1.2, 0.85]]), method='BFGS', options={'maxiter': 55}) for _ in range(5)), key=lambda r: r.fun)
        u0, uk, v0, vk, m0, mk, pk0, C0, C_lo, C_hi = make_cert_LP(pk0, best_r.x, use_lp=True)
        Ms, Elos, Ehis, pks, hks, Phiks = S[:,0], S[:,1], S[:,2], S[:,3], S[:,4], S[:,5]
        lhs_all = (u0 + v0 + uk*(hks + a_v) + vk*(hks + b_v)) / Ms + m0/(Ms**2) + mk*Phiks
        rhs_all = C0 + C_lo*Elos + C_hi*(Ehis + (pks - pk0)**2)
        margins = lhs_all - rhs_all
        if margins[idx] <= 0.0005:
            print(f"  STOP at step {step}: state {np.round(S[idx],4)} LP_margin={margins[idx]:+.6f} (smooth={-best_r.fun:+.6f})", flush=True)
            return -1
        best_margins = np.maximum(best_margins, margins)
        uncov = int(np.sum(best_margins <= 0.003))
        print(f"  Cert {step+1:2d} (M={M:.3f}, E_lo={E_low:.3f}, pk={pk:+.3f}, hk={hk:+.3f}): LP_pt={margins[idx]:+.5f} | left={uncov}/{len(S)}", flush=True)
    print(f"After 25 certs: min={best_margins.min():+.6f}, left={int(np.sum(best_margins<=0.003))}", flush=True)
    return 25

run_lp_cover("Branch A2 (a=1, b=1)", 1.0, 1.0, 1.01)
run_lp_cover("Branch B  (a=1, b=0)", 1.0, 0.0, M_min_B)
