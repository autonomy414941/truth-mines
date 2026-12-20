import math, pickle, time, sys
import numpy as np
from scipy.optimize import linprog

sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import test_sos_export_w1e4a as ts
import build_boxtree_w1e4a as bbt

D = 1_000_000
D2_BOX = D * D
S_SCALE = 1_200_000
S2 = S_SCALE * S_SCALE # 1_440_000_000_000 = 1.44 * 10^12 (notice 1440 divides S2 cleanly, so all /3, /8, /16, /32, /48, /64, /80, /384, /640 are EXACT INTEGERS!!)
KRON_BASE = 1 << 96

# Verify S2 clears 384 and 640 and 64 and 24 cleanly:
for denom in (3, 6, 8, 16, 24, 32, 48, 64, 80, 384, 640, 1000000):
    assert S2 % denom == 0, f"S2 not divisible by {denom}"
print("S2 = 1.44e12 clears ALL trigonometric and micro denominators to exact integers!")

def trig_env_int_terms(K_U: int):
    """Exact integer Fourier coefficients scaled by S2 for u = K_U * psi on |psi| <= 3/2!"""
    t1 = [(1, K_U * 75 * (S2 // 64)), (3, -K_U * 25 * (S2 // 384)), (5, K_U * 3 * (S2 // 640))]
    e1 = [(0, K_U * 55 * (S2 // 24)), (1, -K_U * 86 * (S2 // 24)), (2, K_U * 40 * (S2 // 24)),
          (3, -K_U * 10 * (S2 // 24)), (4, K_U * 1 * (S2 // 24))]
    K2 = K_U * K_U
    q2 = [(0, K2 * 5 * (S2 // 2)), (1, -K2 * 8 * (S2 // 3)), (2, K2 * (S2 // 6))]
    dc = [(0, -65 * (S2 // 32)), (1, 223 * (S2 // 64)), (2, -67 * (S2 // 32)),
          (3, 49 * (S2 // 64)), (4, -1 * (S2 // 8))]
    return t1, e1, q2, dc

def check_kron_sos_py(D1: int, D2: int, D3: int, r0_int: int, targ_dict, factors_list):
    """Exact 1-to-1 Python mirror of Lean's checkKronSOSList (including l1^2 < KRON_BASE no-carry check)!
       targ_dict: (da, db, dc) > (0,0,0) -> (ac_int, bs_int)
       factors_list: list of length J, each a flat list of 2*M ints [re_0, im_0, re_1, im_1, ...]
                     in lex order of (a, b, c) in [0..D1]x[0..D2]x[0..D3]."""
    M1, M2, M3 = D1 + 1, D2 + 1, D3 + 1
    M = M1 * M2 * M3
    S2_st = 2 * D2 + 1; S3_st = 2 * D3 + 1
    nMax = (D1 * S2_st + D2) * S3_st + D3

    # Build target Kronecker polynomials tReP, tReN, tImP, tImN (indexed 0 .. nMax-1 for slots 1 .. nMax):
    t_re = [0] * nMax
    t_im = [0] * nMax
    for (da, db, dc), (ac, bs) in targ_dict.items():
        assert (da, db, dc) > (0, 0, 0)
        assert abs(da) <= D1 and abs(db) <= D2 and abs(dc) <= D3
        slot = (da * S2_st + db) * S3_st + dc # in 1 .. nMax
        assert 1 <= slot <= nMax
        t_re[slot - 1] += int(ac)
        t_im[slot - 1] += int(bs)

    # Also check l1_bound < KRON_BASE:
    tot_re_p = sum(max(0, x) for x in t_re)
    tot_re_n = sum(max(0, -x) for x in t_re)
    tot_im_p = sum(max(0, x) for x in t_im)
    tot_im_n = sum(max(0, -x) for x in t_im)

    # Convolve factors via numpy / exact ints and verify exact match!
    # Since M <= 468 and J <= 65, we can do exact Python big-int Kronecker multiplication directly!
    tReP = sum((max(0, x) << (96 * i)) for i, x in enumerate(t_re))
    tReN = sum((max(0, -x) << (96 * i)) for i, x in enumerate(t_re))
    tImP = sum((max(0, x) << (96 * i)) for i, x in enumerate(t_im))
    tImN = sum((max(0, -x) << (96 * i)) for i, x in enumerate(t_im))

    sReP = sReN = sImP = sImN = 0
    coords_idx = [((a * S2_st + b) * S3_st + c) for a in range(M1) for b in range(M2) for c in range(M3)]
    sum_l1_re_p = sum_l1_re_n = sum_l1_im_p = sum_l1_im_n = 0

    for fac in factors_list:
        assert len(fac) == 2 * M
        xp = xm = yp = ym = rxp = rxm = ryp = rym = 0
        sxp = sxm = syp = sym = 0
        for m_i, idx_pos in enumerate(coords_idx):
            re_v = int(fac[2 * m_i])
            im_v = int(fac[2 * m_i + 1])
            sh_f = 96 * idx_pos
            sh_r = 96 * (nMax - idx_pos)
            if re_v >= 0:
                xp += re_v << sh_f; rxp += re_v << sh_r; sxp += re_v
            else:
                xm += (-re_v) << sh_f; rxm += (-re_v) << sh_r; sxm += (-re_v)
            if im_v >= 0:
                yp += im_v << sh_f; ryp += im_v << sh_r; syp += im_v
            else:
                ym += (-im_v) << sh_f; rym += (-im_v) << sh_r; sym += (-im_v)
        sReP += xp * rxp + xm * rxm + yp * ryp + ym * rym
        sReN += xp * rxm + xm * rxp + yp * rym + ym * ryp
        sImP += xp * ryp + xm * rym + yp * rxm + ym * rxp
        sImN += xp * rym + xm * ryp + yp * rxp + ym * rxm
        sum_l1_re_p += sxp * sxp + sxm * sxm + syp * syp + sym * sym
        sum_l1_re_n += 2 * sxp * sxm + 2 * syp * sym
        sum_l1_im_p += sxp * syp + sxm * sym + syp * sxm + sym * sxp
        sum_l1_im_n += sxp * sym + sxm * syp + syp * sxp + sym * sxm

    # Verify strict no-carry condition < KRON_BASE on all 4 streams!
    assert tot_re_p + 2 * sum_l1_re_n < KRON_BASE
    assert tot_re_n + 2 * sum_l1_re_p < KRON_BASE
    assert tot_im_p + 2 * sum_l1_im_n < KRON_BASE
    assert tot_im_n + 2 * sum_l1_im_p < KRON_BASE

    mask = KRON_BASE - 1
    shReP = sReP >> (96 * nMax); shReN = sReN >> (96 * nMax)
    shImP = sImP >> (96 * nMax); shImN = sImN >> (96 * nMax)
    c0SosP = shReP & mask; c0SosN = shReN & mask
    remReP = tReP + 2 * (shReN >> 96)
    remReN = tReN + 2 * (shReP >> 96)
    remImP = tImP + 2 * (shImN >> 96)
    remImN = tImN + 2 * (shImP >> 96)

    tail = 0
    for _ in range(nMax):
        rp = remReP & mask; rn = remReN & mask
        ip = remImP & mask; ineg = remImN & mask
        dRe = abs(rp - rn); dIm = abs(ip - ineg)
        s = dRe * dRe + dIm * dIm
        if s > 0:
            tail += math.isqrt(s - 1) + 1
        remReP >>= 96; remReN >>= 96; remImP >>= 96; remImN >>= 96

    r0Pos = max(0, r0_int); r0Neg = max(0, -r0_int)
    ok = (tail + r0Neg + c0SosP <= r0Pos + c0SosN)
    deficit = (tail + r0Neg + c0SosP) - (r0Pos + c0SosN)
    return ok, deficit

def factor_gram_dr_exact(r0_int: int, targ_int_dict, D1: int, D2: int, D3: int, target_min_f=0.0005, n_iter=150, eig_cut=2e-6):
    """Given exact integer target (scaled by S2):
       1. Checks fine-grid min and bumps r0_int if < target_min_f * S2.
       2. Runs Douglas-Rachford + exact affine projection + shift*I.
       3. Keeps eigenfactors > eig_cut, rounds at S_SCALE, and bumps r0_int by exact deficit if > 0
          so check_kron_sos_py passes with 100% mathematical certainty!"""
    def next_p2(n):
        p = 1
        while p < n: p *= 2
        return p
    N1 = max(64, next_p2(4 * D1 + 1))
    N2 = 1 if D2 == 0 else max(32, next_p2(4 * D2 + 1))
    N3 = 1 if D3 == 0 else max(32, next_p2(4 * D3 + 1))
    sp = np.zeros((N1, N2, N3), dtype=np.complex128)
    sp[0, 0, 0] = r0_int / S2
    for (d1, d2, d3), (ac_i, bs_i) in targ_int_dict.items():
        sp[d1 % N1, d2 % N2, d3 % N3] += 0.5 * (ac_i - 1j * bs_i) / S2
        sp[(-d1) % N1, (-d2) % N2, (-d3) % N3] += 0.5 * (ac_i + 1j * bs_i) / S2
    fmin = float(np.min(np.real(np.fft.ifftn(sp)) * (N1 * N2 * N3)))
    if fmin < target_min_f:
        r0_int += int(math.ceil((target_min_f - fmin) * S2))

    M1, M2, M3 = D1 + 1, D2 + 1, D3 + 1
    M = M1 * M2 * M3
    coords = np.array([(a, b, c) for a in range(M1) for b in range(M2) for c in range(M3)], dtype=np.int32)
    diff = coords[:, None, :] - coords[None, :, :]
    B2, B3 = 2 * D2 + 1, 2 * D3 + 1
    keys_mat = (diff[:, :, 0] + D1) * (B2 * B3) + (diff[:, :, 1] + D2) * B3 + (diff[:, :, 2] + D3)
    flat_keys = keys_mat.reshape(-1)
    n_keys = (2 * D1 + 1) * B2 * B3
    counts = np.bincount(flat_keys, minlength=n_keys).astype(np.float64)
    z_k = D1 * (B2 * B3) + D2 * B3 + D3

    t_key = np.zeros(n_keys, dtype=np.complex128)
    t_key[z_k] = r0_int / S2
    for (d1, d2, d3), (ac_i, bs_i) in targ_int_dict.items():
        kp = (d1 + D1) * (B2 * B3) + (d2 + D2) * B3 + (d3 + D3)
        kn = (-d1 + D1) * (B2 * B3) + (-d2 + D2) * B3 + (-d3 + D3)
        t_key[kp] = 0.5 * (ac_i - 1j * bs_i) / S2
        t_key[kn] = 0.5 * (ac_i + 1j * bs_i) / S2

    inv_cnt_mat = 1.0 / np.maximum(counts[keys_mat], 1.0)
    targ_mat = t_key[keys_mat] * inv_cnt_mat

    Z = targ_mat.copy()
    for _ in range(n_iter):
        zf = Z.reshape(-1)
        sr = np.bincount(flat_keys, weights=zf.real, minlength=n_keys)
        si = np.bincount(flat_keys, weights=zf.imag, minlength=n_keys)
        X_aff = Z + targ_mat - ((sr + 1j * si)[keys_mat]) * inv_cnt_mat
        R = 0.5 * ((2.0 * X_aff - Z) + (2.0 * X_aff - Z).conj().T)
        ev, vc = np.linalg.eigh(R)
        pm = ev > 0.0
        X_psd = (vc[:, pm] * ev[pm][None, :]) @ vc[:, pm].conj().T if np.any(pm) else np.zeros_like(Z)
        Z = Z + (X_psd - X_aff)

    pf = X_psd.reshape(-1)
    sr = np.bincount(flat_keys, weights=pf.real, minlength=n_keys)
    si = np.bincount(flat_keys, weights=pf.imag, minlength=n_keys)
    X_aff = X_psd + targ_mat - ((sr + 1j * si)[keys_mat]) * inv_cnt_mat
    X_aff = 0.5 * (X_aff + X_aff.conj().T)
    ev, vc = np.linalg.eigh(X_aff)
    shift = max(0.0, -float(ev[0]) + 1e-10)
    ev_sh = ev + shift
    r0_int += int(math.ceil(M * shift * S2))

    keep_idx = np.where(ev_sh > eig_cut)[0][::-1]
    if len(keep_idx) == 0:
        keep_idx = np.array([M - 1])

    factors_list = []
    for k_i in keep_idx:
        vec = vc[:, k_i] * math.sqrt(float(ev_sh[k_i])) * S_SCALE
        flat_f = []
        for idx_m in range(M):
            flat_f.append(int(round(float(vec[idx_m].real))))
            flat_f.append(int(round(float(vec[idx_m].imag))))
        if any(x != 0 for x in flat_f):
            factors_list.append(flat_f)

    ok, deficit = check_kron_sos_py(D1, D2, D3, r0_int, targ_int_dict, factors_list)
    if not ok:
        r0_int += deficit + 10
        ok2, _ = check_kron_sos_py(D1, D2, D3, r0_int, targ_int_dict, factors_list)
        assert ok2
    return r0_int, factors_list

if __name__ == '__main__':
    # Quick sanity test of factor_gram_dr_exact + check_kron_sos_py on A2[0] Stage A + Stage B!
    with open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb') as f:
        dat = pickle.load(f)
    _, certA, w_sol, p_sol = dat['A'][0]
    pk0, ca0, cb0, cn, gc, C2, lam = certA
    pk0_u = int(round(pk0*D)); ca0_u = int(round(ca0*D)); cb0_u = int(round(cb0*D))
    cn_u = [int(round(float(x)*D)) for x in cn]
    gc_u = [int(round(float(x)*D)) for x in gc]
    C2_u = int(round(C2*D)); lam_u = int(round(lam*D))

    t0 = time.time()
    F = ts.build_F_fourier(1.0, 1.0, ca0_u/D, cb0_u/D, [x/D for x in cn_u])
    # Refit W on FINE 48 x 48 x 64 grid with NG_W = 3, MA_W = 7!
    Na_f, Nb_f, Np_f = 48, 48, 64
    al_f = np.linspace(0, 2*np.pi, Na_f, endpoint=False)
    ga_f = np.linspace(0, 2*np.pi, Nb_f, endpoint=False)
    ph_f = np.linspace(0, 2*np.pi, Np_f, endpoint=False)
    F_arr = np.zeros((Na_f, Nb_f, Np_f))
    for (ma, ng, np_), v in F.items():
        if (ma, ng, np_) < (-ma, -ng, -np_): continue
        mult = 1.0 if (ma, ng, np_) == (0,0,0) else 2.0
        ang = ma*al_f[:,None,None] + ng*ga_f[None,:,None] + np_*ph_f[None,None,:]
        F_arr += mult * (v.real * np.cos(ang) - v.imag * np.sin(ang))
    max_phi = np.max(F_arr, axis=2)

    AA_wf, GG_wf = np.meshgrid(al_f, ga_f, indexing='ij')
    w_sp3 = [(0, 0, '1')]; w_cols3 = [np.ones((Na_f, Nb_f))]
    for ma in range(-7, 8):
        for ng in range(-3, 4):
            if (ma, ng) <= (0, 0): continue
            ang = ma*AA_wf + ng*GG_wf
            w_sp3.append((ma, ng, 'c')); w_cols3.append(np.cos(ang))
            w_sp3.append((ma, ng, 's')); w_cols3.append(np.sin(ang))
    B_W3 = np.stack(w_cols3, axis=-1).reshape(Na_f*Nb_f, -1)
    Nw3 = B_W3.shape[1]
    res_W = linprog(np.concatenate([[1.0], np.full(2*(Nw3-1), 1e-6)]),
                    A_ub=np.hstack([-B_W3[:,:1], -B_W3[:,1:], B_W3[:,1:]]),
                    b_ub=-(max_phi.reshape(-1) + 0.0005),
                    bounds=[(None,None)] + [(0.0,None)]*(2*(Nw3-1)), method='highs')
    xw = res_W.x; w_sol3 = np.concatenate([[xw[0]], xw[1:Nw3] - xw[Nw3:]])

    # Build exact integer W_int (scaled by S2) and F_int (scaled by S2)!
    # Wait: F_trig's coefficients with micro-integer cn_u, ca0_u, cb0_u have denominator D^3 = 10^18?
    # HOLD ON! CHECK DENOMINATOR OF ca0 * cb0 * cn_i!!
    # In Z_sch: (1 + ca0 * cb0) * cn_i has ca0_u * cb0_u * cn_u[i] / D^3!!
    # THANK GOODNESS WE JUST NOTICED THAT!!
    print(f"Fine W LP solved in {time.time()-t0:.2f}s! w0={w_sol3[0]:.6f} (old={w_sol[0]:.6f})")
