import math, pickle, time, sys
import numpy as np
from scipy.optimize import linprog, minimize

sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import test_sos_export_w1e4a as ts
import build_boxtree_w1e4a as bbt

D = 1_000_000
D2_BOX = D * D
S_SCALE = 2_400_000
S2 = S_SCALE * S_SCALE # 5_760_000_000_000 = 576 * 10^10
KRON_BASE = 1 << 96

# Verify exact divisibility:
assert S2 == 576 * (10 ** 10)
assert (S2 % (2 * 640 * (10 ** 7))) == 0 # 5.76e12 / 1.28e10 = 450!
assert (S2 % (2 * 384 * (10 ** 7))) == 0 # 5.76e12 / 7.68e9 = 750!
assert (S2 % (10 ** 10)) == 0            # 5.76e12 / 1e10 = 576!

def trig_env_int_s2(K_U: int):
    """Exact integer Fourier coefficients scaled by S2 = 576 * 10^12!"""
    t1 = [(1, K_U * 75 * (S2 // 64)), (3, -K_U * 25 * (S2 // 384)), (5, K_U * 3 * (S2 // 640))]
    e1 = [(0, K_U * 55 * (S2 // 24)), (1, -K_U * 86 * (S2 // 24)), (2, K_U * 40 * (S2 // 24)),
          (3, -K_U * 10 * (S2 // 24)), (4, K_U * 1 * (S2 // 24))]
    K2 = K_U * K_U
    q2 = [(0, K2 * 5 * (S2 // 2)), (1, -K2 * 8 * (S2 // 3)), (2, K2 * (S2 // 6))]
    dc = [(0, -65 * (S2 // 32)), (1, 223 * (S2 // 64)), (2, -67 * (S2 // 32)),
          (3, 49 * (S2 // 64)), (4, -1 * (S2 // 8))]
    return t1, e1, q2, dc

def quantize_cert(cert, pos_idxs):
    """Quantize pk0, ca0, cb0 to milli (10^-3) and cn, gc, C2, lam to 10^-4!"""
    pk0, ca0, cb0, cn, gc, C2, lam = cert
    pk0_m = int(round(float(pk0) * 1000))
    ca0_m = int(round(float(ca0) * 1000))
    cb0_m = int(round(float(cb0) * 1000))
    cn_k = [int(round(float(x) * 10000)) for x in cn]
    for pi in pos_idxs:
        if cn_k[pi] < 0: cn_k[pi] = 0
    gc_k = [int(round(float(x) * 10000)) for x in gc]
    C2_k = max(1000, int(round(float(C2) * 10000)))
    lam_k = max(500, int(round(float(lam) * 10000)))
    return (pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k)

def qcert_to_float(qcert):
    pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k = qcert
    return (pk0_m / 1000.0, ca0_m / 1000.0, cb0_m / 1000.0,
            np.array(cn_k, dtype=np.float64) / 10000.0,
            np.array(gc_k, dtype=np.float64) / 10000.0,
            C2_k / 10000.0, lam_k / 10000.0)

def build_F_exact_s2(ca0_m: int, cb0_m: int, cn_k):
    """Builds EXACT integer dictionary of S2 * F_trig(alpha, gamma, phi):
       Returns (f000_s2, f_canon_s2) where f_canon_s2 maps (ma, ng, nph) > (0,0,0) -> [ac_s2, bs_s2]
       such that S2 * F_trig = f000_s2 + sum_{(ma,ng,nph)>0} (ac_s2 * cos + bs_s2 * sin)!
       Notice every term is an EXACT integer multiple of S2 / 10^10 = 57_600!"""
    U10 = S2 // (10 ** 10) # 57_600
    f000 = 0
    f_can = {}
    def add_term(ma, ng, nph, ac_s2, bs_s2):
        nonlocal f000
        if ma == 0 and ng == 0 and nph == 0:
            f000 += ac_s2; return
        if (ma, ng, nph) < (0, 0, 0):
            ma, ng, nph, bs_s2 = -ma, -ng, -nph, -bs_s2
        if ac_s2 == 0 and bs_s2 == 0: return
        cur = f_can.get((ma, ng, nph))
        if cur is None: f_can[(ma, ng, nph)] = [ac_s2, bs_s2]
        else: cur[0] += ac_s2; cur[1] += bs_s2

    # Mirror build_compact_basis / build_F_fourier in 100% exact integer arithmetic!
    # A basis element with n_phi in {1,2,3} and Z = sum (re_m + i im_m) e^{i(ma*al + ng*ga)}
    # contributes Re(c * Z * e^{i n_phi phi}) = c * sum [ re_m cos(ma*al + ng*ga + n_phi*phi) - im_m sin(...) ]!
    # Wait: check sign! Re((re + i im)*(cos w + i sin w)) = re * cos w - im * sin w! YES!
    # Here c = cn_k[idx] / 10^4, and (re_m, im_m) are scaled by 10^6 (since 1 + ca0*cb0 = (10^6 + ca0_m*cb0_m)/10^6)!
    # Product scale: 10^4 * 10^6 = 10^10, so multiplying by U10 = S2 // 10^10 gives EXACT S2-scaled integers!
    M6 = 1_000_000
    by_n = {0: [], 1: [], 2: [], 3: []}
    def az(np_, tlist): by_n[np_].append(tlist) # each item in tlist is (re_m6, im_m6, ma, ng)

    # n = 1:
    az(1, [(M6, 0, 0, 0)]); az(1, [(M6, 0, -1, 0)])
    for m in range(1, 5): az(1, [(M6, 0, m, 0)])
    az(1, [(M6, 0, 0, -1)]); az(1, [(M6, 0, 1, -1)])
    for m in range(1, 5): az(1, [(M6, 0, -m, -1)])
    az(1, [(M6, 0, 0, 1)]); az(1, [(M6, 0, 0, -2)])
    az(1, [(M6, 0, -1, 1), (-M6, 0, 1, -2)])
    for m in range(1, 4): az(1, [(M6, 0, m, 1)]); az(1, [(M6, 0, -m, -2)])
    for m in (1, 2, 3):
        Zm = [(M6, -(m+1), 0), (ca0_m * 1000, -m, 0)]
        az(1, [( c,  0, ma, ng) for (c, ma, ng) in Zm])
        az(1, [(-c,  0, ma, ng) for (c, ma, ng) in Zm])
        az(1, [( 0, -c, ma, ng) for (c, ma, ng) in Zm])
        az(1, [( 0,  c, ma, ng) for (c, ma, ng) in Zm])
    # n = 2:
    az(2, [(M6, 0, 0, 0)]); az(2, [(M6, 0, -1, 0)])
    for m in range(1, 5): az(2, [(M6, 0, m, 0)])
    az(2, [(M6, 0, 0, -2)]); az(2, [(M6, 0, 1, -2)])
    for m in range(1, 5): az(2, [(M6, 0, -m, -2)])
    az(2, [(M6, 0, 0, 1)]); az(2, [(M6, 0, 0, -3)])
    az(2, [(M6, 0, -1, 1), (-M6, 0, 1, -3)])
    for m in range(1, 4): az(2, [(M6, 0, m, 1)]); az(2, [(M6, 0, -m, -3)])
    Z_sch = [(M6 + ca0_m * cb0_m, 0, -1), (ca0_m * 1000, 1, -1), (cb0_m * 1000, -1, -1)]
    az(2, [( c,  0, ma, ng) for (c, ma, ng) in Z_sch])
    az(2, [(-c,  0, ma, ng) for (c, ma, ng) in Z_sch])
    az(2, [( 0, -c, ma, ng) for (c, ma, ng) in Z_sch])
    az(2, [( 0,  c, ma, ng) for (c, ma, ng) in Z_sch])
    # n = 3:
    az(3, [(M6, 0, 0, 0)]); az(3, [(M6, 0, 0, -3)])
    az(3, [(M6, 0, -1, 0), (-M6, 0, 1, -3)])
    for m in range(1, 5): az(3, [(M6, 0, m, 0)]); az(3, [(M6, 0, -m, -3)])
    # n = 0:
    for ma in [0, 1, -1, -2, -3, -4]: az(0, [(M6, 0, ma, -1)])
    for r in (2, 3):
        az(0, [(M6, 0, 0, -r)])
        for m in range(1, 5): az(0, [(M6, 0, -m, -r)])

    idx = 0
    for np_ in range(4):
        for tlist in by_n[np_]:
            ck = cn_k[idx]; idx += 1
            if ck == 0: continue
            for (re6, im6, ma, ng) in tlist:
                add_term(ma, ng, np_, ck * re6 * U10, -ck * im6 * U10)
    assert idx == 85
    f_can = {k: (v[0], v[1]) for k, v in f_can.items() if v[0] != 0 or v[1] != 0}
    return f000, f_can

# Quick cross-check of build_F_exact_s2 against ts.build_F_fourier!
if __name__ == '__main__':
    with open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb') as f: dat = pickle.load(f)
    pos_idxs = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 1.0, 0.0, 0.0)[3]
    qc = quantize_cert(dat['A'][0][1], pos_idxs)
    fc = qcert_to_float(qc)
    f0_i, fcan_i = build_F_exact_s2(qc[1], qc[2], qc[3])
    F_fl = ts.build_F_fourier(1.0, 1.0, fc[1], fc[2], fc[3])
    al, ga, ph = 0.71, 1.37, 2.09
    v_i = (f0_i + sum(ac*math.cos(ma*al+ng*ga+np_*ph) + bs*math.sin(ma*al+ng*ga+np_*ph) for (ma,ng,np_),(ac,bs) in fcan_i.items())) / S2
    v_f = float(np.real(sum(v * np.exp(1j*(ma*al+ng*ga+np_*ph)) for (ma,ng,np_), v in F_fl.items())))
    print(f"build_F_exact_s2 vs float diff: {abs(v_i - v_f):.3e}")
    assert abs(v_i - v_f) < 1e-15
