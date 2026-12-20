import math, pickle, time
import numpy as np
from scipy.optimize import minimize

# 1-to-1 Python mirror of Lean 4's `checkTrig3SOS` in /tmp/sec5_lean_w1e4a.lean!
def int_hypot_ceil(ac: int, bs: int) -> int:
    s = ac * ac + bs * bs
    if s == 0:
        return 0
    return math.isqrt(s - 1) + 1

def check_trig3_sos_py(poly_terms, qs_list):
    """Exact integer mirror of Lean's checkTrig3SOS!
       poly_terms: list of (da, db, dc, ac, bs) ints
       qs_list: list of q, each q is list of (a, b, c, re, im) ints (a,b,c >= 0)
       Returns (ok_bool, r0, tail_sum, margin)"""
    r0 = 0
    acc = {} # key (da, db, dc) > (0,0,0) -> [ac, bs]
    def add_term(da, db, dc, ac, bs):
        nonlocal r0
        if da == 0 and db == 0 and dc == 0:
            r0 += ac
            return
        if (da, db, dc) < (0, 0, 0):
            da, db, dc, bs = -da, -db, -dc, -bs
        if ac == 0 and bs == 0:
            return
        cur = acc.get((da, db, dc))
        if cur is None:
            acc[(da, db, dc)] = [ac, bs]
        else:
            cur[0] += ac; cur[1] += bs
            if cur[0] == 0 and cur[1] == 0:
                del acc[(da, db, dc)]

    for (da, db, dc, ac, bs) in poly_terms:
        add_term(int(da), int(db), int(dc), int(ac), int(bs))
    for q in qs_list:
        for (a1, b1, c1, re1, im1) in q:
            for (a2, b2, c2, re2, im2) in q:
                add_term(int(a1) - int(a2), int(b1) - int(b2), int(c1) - int(c2),
                         -(int(re1)*int(re2) + int(im1)*int(im2)),
                         -(int(re1)*int(im2) - int(im1)*int(re2)))
    tail_sum = sum(int_hypot_ceil(v[0], v[1]) for v in acc.values())
    return (tail_sum <= r0), r0, tail_sum, (r0 - tail_sum)

def factor_trig3_sos_fft(poly_terms_float, D1, D2, D3, scale_S=1000, J_rank=8, top_K=38, maxiter=140, seed=42):
    """Given real 3D trig poly [(da, db, dc, ac, bs)] (with values ~ O(1)),
       scales by scale_S^2 (so integer target poly has coeffs round(scale_S^2 * coeff), adding tiny constant bump if needed),
       and finds J_rank sparse integer polynomials (each <= top_K terms in {0..D1}x{0..D2}x{0..D3})
       guaranteed to pass check_trig3_sos_py!"""
    # Choose power-of-2 FFT sizes >= 2*Di + 1:
    def next_p2(n):
        p = 1
        while p < n: p *= 2
        return p
    N1 = next_p2(2 * D1 + 1)
    N2 = 1 if D2 == 0 else next_p2(2 * D2 + 1)
    N3 = 1 if D3 == 0 else next_p2(2 * D3 + 1)
    Ntot = N1 * N2 * N3

    # Canonicalize float target into r0 and dict of (da, db, dc) > (0,0,0) -> (ac, bs)
    S2 = scale_S * scale_S
    r0_int = 0
    targ = {}
    for (da, db, dc, ac, bs) in poly_terms_float:
        ac_i = int(round(ac * S2))
        bs_i = int(round(bs * S2))
        if da == 0 and db == 0 and dc == 0:
            r0_int += ac_i
        else:
            if (da, db, dc) < (0, 0, 0):
                da, db, dc, bs_i = -da, -db, -dc, -bs_i
            if ac_i != 0 or bs_i != 0:
                cur = targ.get((da, db, dc), [0, 0])
                targ[(da, db, dc)] = [cur[0] + ac_i, cur[1] + bs_i]
    # Remove any zero entries
    targ = {k: v for k, v in targ.items() if v[0] != 0 or v[1] != 0}

    # Check exact minimum of target on fine FFT grid to ensure strict positivity!
    grid_spec = np.zeros((N1, N2, N3), dtype=np.complex128)
    grid_spec[0, 0, 0] = r0_int / S2
    for (da, db, dc), (ac_i, bs_i) in targ.items():
        # ac * cos(w) + bs * sin(w) = 0.5*(ac - i*bs)*e^{i w} + 0.5*(ac + i*bs)*e^{-i w}
        grid_spec[da % N1, db % N2, dc % N3] += 0.5 * (ac_i - 1j * bs_i) / S2
        grid_spec[(-da) % N1, (-db) % N2, (-dc) % N3] += 0.5 * (ac_i + 1j * bs_i) / S2
    vals = np.real(np.fft.ifftn(grid_spec)) * Ntot
    vmin = float(np.min(vals))
    if vmin < 0.00012:
        bump = int(math.ceil((0.00015 - vmin) * S2))
        r0_int += bump
        vals = vals + (bump / S2)

    # Active positive frequencies in [-D1..D1] x [-D2..D2] x [-D3..D3]:
    pos_keys = []
    for da in range(-D1, D1 + 1):
        for db in range(-D2, D2 + 1):
            for dc in range(-D3, D3 + 1):
                if (da, db, dc) > (0, 0, 0):
                    pos_keys.append((da, db, dc))
    pk_arr = np.array(pos_keys, dtype=np.int64)
    idx1 = pk_arr[:, 0] % N1
    idx2 = pk_arr[:, 1] % N2
    idx3 = pk_arr[:, 2] % N3
    targ_ac = np.array([targ.get(k, (0, 0))[0] / S2 for k in pos_keys], dtype=np.float64)
    targ_bs = np.array([targ.get(k, (0, 0))[1] / S2 for k in pos_keys], dtype=np.float64)
    r0_f = r0_int / S2

    M_shape = (D1 + 1, D2 + 1, D3 + 1)
    M_cnt = (D1 + 1) * (D2 + 1) * (D3 + 1)
    eps_sm = 1e-9

    # Initialize Q from sqrt(vals) Fourier projection!
    rng = np.random.default_rng(seed)
    sq_fft = np.fft.fftn(np.sqrt(np.maximum(vals, 1e-6))) / Ntot
    q0 = sq_fft[:D1+1, :D2+1, :D3+1].copy()
    Q_init = np.zeros((J_rank, D1+1, D2+1, D3+1), dtype=np.complex128)
    Q_init[0] = q0
    for r in range(1, J_rank):
        Q_init[r] = (rng.normal(scale=0.015, size=M_shape) + 1j * rng.normal(scale=0.015, size=M_shape)) / np.sqrt(M_cnt)
    x0 = np.concatenate([Q_init.real.reshape(-1), Q_init.imag.reshape(-1)])

    def loss_and_grad(x_vec):
        half = J_rank * M_cnt
        Qr = (x_vec[:half] + 1j * x_vec[half:]).reshape(J_rank, D1+1, D2+1, D3+1)
        pad = np.zeros((J_rank, N1, N2, N3), dtype=np.complex128)
        pad[:, :D1+1, :D2+1, :D3+1] = Qr
        # Note: V(theta) = sum_{a,b,c} Q_{a,b,c} e^{i(a th1 + b th2 + c th3)} = Ntot * ifftn(pad)!
        V = np.fft.ifftn(pad, axes=(1, 2, 3)) * Ntot
        V_sq = np.sum(V.real**2 + V.imag**2, axis=0) # (N1, N2, N3)
        # Fourier coeff C(da, db, dc) = mean(V_sq * e^{-i(da th1 + ...)}) = fftn(V_sq)[da, db, dc] / Ntot!
        # Wait: V_sq = sum C(k) e^{i k.th}, and ac*cos + bs*sin has C(+k) = 0.5*(ac - i*bs),
        # so ac = 2 * Re(C(+k)) and bs = -2 * Im(C(+k))!
        C_spec = np.fft.fftn(V_sq) / Ntot
        c0_q = float(np.real(C_spec[0, 0, 0]))
        Ck = C_spec[idx1, idx2, idx3]
        rem_ac = targ_ac - 2.0 * Ck.real
        rem_bs = targ_bs + 2.0 * Ck.imag # targ_bs - (-2 * Ck.imag)
        hyps = np.sqrt(rem_ac**2 + rem_bs**2 + eps_sm)
        loss = c0_q + float(np.sum(hyps))

        # Backprop to C_spec -> V_sq -> V -> Qr!
        dC = np.zeros((N1, N2, N3), dtype=np.complex128)
        dC[0, 0, 0] = 1.0
        g_ac = rem_ac / hyps
        g_bs = rem_bs / hyps
        # d(loss)/d(Ck.real) = -2 * g_ac; d(loss)/d(Ck.imag) = +2 * g_bs
        dC[idx1, idx2, idx3] = -2.0 * g_ac + 2.0j * g_bs
        # V_sq -> C_spec = fftn(V_sq)/Ntot => d(loss)/d(V_sq) = Re(fftn_adjoint(dC)/Ntot) = Re(ifftn(dC)) * ...
        # Wait: sum_{k} Re(conj(dC_k) * C_k) with dC_k = dL/d(Re C_k) + i dL/d(Im C_k):
        # sum_k Re(conj(dC_k) * (1/Ntot) sum_n V_sq[n] e^{-2pi i k n / N})
        # = sum_n V_sq[n] * Re( (1/Ntot) sum_k conj(dC_k) e^{-2pi i k n / N} )
        # = sum_n V_sq[n] * Re( conj( (1/Ntot) sum_k dC_k e^{+2pi i k n / N} ) )
        # = sum_n V_sq[n] * Re( ifftn(dC)[n] )!
        dV_sq = np.real(np.fft.ifftn(dC)) # (N1, N2, N3)!
        # V = Ntot * ifftn(pad), V_sq = sum_r |V_r|^2 => dL/d(V_r) = 2 * dV_sq * V_r
        # sum_n Re(conj(2 dV_sq[n] V_r[n]) * Ntot * ifftn(dQr)[n])
        # = sum_m Re( conj( fftn(2 * dV_sq * V_r)[m] ) * dQr[m] )!
        dQr_full = np.fft.fftn(2.0 * dV_sq[None, :, :, :] * V, axes=(1, 2, 3))
        dQr = dQr_full[:, :D1+1, :D2+1, :D3+1]
        return loss, np.concatenate([dQr.real.reshape(-1), dQr.imag.reshape(-1)])

    res = minimize(loss_and_grad, x0, jac=True, method='L-BFGS-B', options={'maxiter': maxiter})
    half = J_rank * M_cnt
    Qr = (res.x[:half] + 1j * res.x[half:]).reshape(J_rank, D1+1, D2+1, D3+1)

    # Sparsify to top_K entries per factor and round to integers at scale_S!
    qs_int = []
    for r in range(J_rank):
        arr = Qr[r] * scale_S
        mags = np.abs(arr).reshape(-1)
        if top_K is not None and len(mags) > top_K:
            top_idx = np.argpartition(mags, -top_K)[-top_K:]
        else:
            top_idx = np.arange(len(mags))
        q_list = []
        for flat_i in sorted(top_idx.tolist()):
            a, rem = divmod(flat_i, (D2+1)*(D3+1))
            b, c = divmod(rem, D3+1)
            re_i = int(round(float(arr[a, b, c].real)))
            im_i = int(round(float(arr[a, b, c].imag)))
            if re_i != 0 or im_i != 0:
                q_list.append((a, b, c, re_i, im_i))
        if q_list:
            qs_int.append(q_list)

    poly_int = [(0, 0, 0, r0_int, 0)] + [(k[0], k[1], k[2], v[0], v[1]) for k, v in sorted(targ.items())]
    ok, r0_out, tail_out, marg_int = check_trig3_sos_py(poly_int, qs_int)
    if not ok:
        # Add exact minimal integer bump to r0_int so check_trig3_sos_py passes with +10 margin!
        add_r0 = (tail_out - r0_out) + 10
        r0_int += add_r0
        poly_int[0] = (0, 0, 0, r0_int, 0)
        ok, r0_out, tail_out, marg_int = check_trig3_sos_py(poly_int, qs_int)
    assert ok
    return poly_int, qs_int, r0_int / S2, marg_int
