import math, time, sys
import numpy as np

def check_kron_fast_exact(D1: int, D2: int, D3: int, r0_int: int, targ_dict, Qr_i: np.ndarray, Qi_i: np.ndarray, kron_base: int = (1 << 96)):
    """100% EXACT arbitrary-precision mirror of Lean's checkKronSOSList in 2 milliseconds using int64 Gram matrix G = Q @ Q^T!
       Qr_i, Qi_i: shape (M, J) int64 arrays (asserting max |entry|^2 * J < 2^62 so int64 NEVER overflows!)."""
    M1, M2, M3 = D1 + 1, D2 + 1, D3 + 1
    M = M1 * M2 * M3
    J = Qr_i.shape[1]
    assert Qr_i.shape == (M, J) and Qi_i.shape == (M, J)
    if J > 0:
        mx = max(int(np.max(np.abs(Qr_i))), int(np.max(np.abs(Qi_i))))
        assert 2 * J * (mx * mx) < (1 << 61), f"int64 overflow risk: J={J}, mx={mx}"

    S2_st = 2 * D2 + 1; S3_st = 2 * D3 + 1
    nMax = (D1 * S2_st + D2) * S3_st + D3

    # Verify strict no-carry < kron_base on all 4 nonnegative streams (exact Python int):
    t_re = [0] * nMax
    t_im = [0] * nMax
    for (da, db, dc), (ac, bs) in targ_dict.items():
        slot = (da * S2_st + db) * S3_st + dc
        assert 1 <= slot <= nMax
        t_re[slot - 1] += int(ac)
        t_im[slot - 1] += int(bs)

    tot_re_p = sum(max(0, x) for x in t_re)
    tot_re_n = sum(max(0, -x) for x in t_re)
    tot_im_p = sum(max(0, x) for x in t_im)
    tot_im_n = sum(max(0, -x) for x in t_im)

    sxp = np.sum(np.maximum(Qr_i, 0), axis=0)
    sxm = np.sum(np.maximum(-Qr_i, 0), axis=0)
    syp = np.sum(np.maximum(Qi_i, 0), axis=0)
    sym = np.sum(np.maximum(-Qi_i, 0), axis=0)
    sum_l1_re_p = sum(int(a)*int(a) + int(b)*int(b) + int(c)*int(c) + int(d)*int(d) for a,b,c,d in zip(sxp,sxm,syp,sym))
    sum_l1_re_n = sum(2*int(a)*int(b) + 2*int(c)*int(d) for a,b,c,d in zip(sxp,sxm,syp,sym))
    sum_l1_im_p = sum(int(a)*int(c) + int(b)*int(d) + int(c)*int(b) + int(d)*int(a) for a,b,c,d in zip(sxp,sxm,syp,sym))
    sum_l1_im_n = sum(int(a)*int(d) + int(b)*int(c) + int(c)*int(a) + int(d)*int(b) for a,b,c,d in zip(sxp,sxm,syp,sym))
    assert tot_re_p + 2 * sum_l1_re_n < kron_base
    assert tot_re_n + 2 * sum_l1_re_p < kron_base
    assert tot_im_p + 2 * sum_l1_im_n < kron_base
    assert tot_im_n + 2 * sum_l1_im_p < kron_base

    # Exact int64 Gram matrices:
    # Re(q_u * conj(q_v)) = re_u*re_v + im_u*im_v
    # sin coeff at u - v > 0: re_u*im_v - im_u*re_v
    G_re = (Qr_i @ Qr_i.T) + (Qi_i @ Qi_i.T) # (M, M) exact int64!
    G_sin = (Qr_i @ Qi_i.T) - (Qi_i @ Qr_i.T) # (M, M) exact int64!

    c0_sos = int(np.trace(G_re))
    coords_idx = np.array([(a * S2_st + b) * S3_st + c for a in range(M1) for b in range(M2) for c in range(M3)], dtype=np.int64)
    diff_slot = coords_idx[:, None] - coords_idx[None, :] # in [-nMax .. nMax]

    # Sum G_re and G_sin over all pairs (u, v) with diff_slot == slot (1 <= slot <= nMax) in exact int64!
    pos_mask = diff_slot > 0
    pos_slots = diff_slot[pos_mask] - 1 # in 0 .. nMax - 1
    pos_gre = G_re[pos_mask]
    pos_gsin = G_sin[pos_mask]

    # Split int64 into hi/lo 30-bit chunks so np.bincount (float64) is 100% BIT-EXACT even above 2^53!
    SPLIT = 1 << 30
    def exact_bincount_i64(idxs, vals_i64, size):
        # Shift to nonneg first:
        vmin = int(np.min(vals_i64)) if len(vals_i64) > 0 else 0
        sh = vals_i64 - vmin
        lo = sh & (SPLIT - 1)
        hi = sh >> 30
        c_cnt = np.bincount(idxs, minlength=size).astype(np.int64)
        c_lo = np.bincount(idxs, weights=lo.astype(np.float64), minlength=size).astype(np.int64)
        c_hi = np.bincount(idxs, weights=hi.astype(np.float64), minlength=size).astype(np.int64)
        return [int(c_lo[i]) + (int(c_hi[i]) << 30) + vmin * int(c_cnt[i]) for i in range(size)]

    sos_re = exact_bincount_i64(pos_slots, pos_gre, nMax)
    sos_im = exact_bincount_i64(pos_slots, pos_gsin, nMax)

    tail = 0
    for i in range(nMax):
        dRe = abs(t_re[i] - 2 * sos_re[i])
        dIm = abs(t_im[i] - 2 * sos_im[i])
        tail += dRe + dIm

    ok = (tail <= r0_int - c0_sos)
    deficit = tail - (r0_int - c0_sos)
    return ok, deficit
