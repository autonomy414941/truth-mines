import math, os, pickle, time, sys
import numpy as np

sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import polish_1d_and_export_lean_w1e4a as pol
import exact_s2_builder_w1e4a as es2
import build_complete_verified_bundle_w1e4a as bcv
import test_sigma_boxtree_w1e4a as tsb

D = tsb.D
D2 = tsb.D2
CACHE_PATH = '/tmp/cert_item_cache_w1e4a.pkl'

if os.path.exists(CACHE_PATH):
    ITEM_CACHE = pickle.load(open(CACHE_PATH, 'rb'))
else:
    ITEM_CACHE = {}

def cached_build_2d(qcert, a_i: int, b_i: int):
    key = ('2D', 0, a_i, b_i, qcert[0], qcert[1], qcert[2], tuple(qcert[3]), tuple(qcert[4]), qcert[5], qcert[6])
    if key in ITEM_CACHE:
        print("  [cache hit 2D]", flush=True)
        return ITEM_CACHE[key]
    it = bcv.build_certified_2d(qcert, a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    ITEM_CACHE[key] = it
    pickle.dump(ITEM_CACHE, open(CACHE_PATH, 'wb'))
    return it

def cached_build_1d(qcert, mode_m: int, a_i: int, b_i: int):
    key = ('1D', mode_m, a_i, b_i, qcert[0], qcert[1], qcert[2], tuple(qcert[3]), tuple(qcert[4]), qcert[5], qcert[6])
    if key in ITEM_CACHE:
        print(f"  [cache hit 1D mode {bu.labels[mode_m]}]", flush=True)
        return ITEM_CACHE[key]
    it = bcv.build_certified_1d(qcert, mode_m, a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    ITEM_CACHE[key] = it
    pickle.dump(ITEM_CACHE, open(CACHE_PATH, 'wb'))
    return it

def state_margs_of_item(S_arr, a_v: float, b_v: float, item):
    fc = es2.qcert_to_float(item['qcert'])
    specs = bu.build_compact_basis(np.array([0.0]), fc[0], a_v, b_v, fc[1], fc[2])[2]
    lhs = bu.eval_lhs_compact(specs, fc[3], S_arr, a_v, b_v, fc[1], fc[2])
    Ms, Elos, Ehis, pks, hks, Phiks, _ = bu.state_schur_helpers(S_arr, a_v, b_v)
    bvar = 2.0 * fc[5] * Elos + 2.0 * (fc[5] + fc[6]) * (Ehis + (pks - fc[0]) ** 2)
    out = np.full((41, len(S_arr)), -1e9)
    for mm in range(41):
        r_d2 = item['gcert']['rhs_41_d2'][mm]
        if r_d2 is not None:
            out[mm] = (lhs - bvar) - (r_d2 / D2)
    return out

def isqrt_ceil(n: int) -> int:
    return 0 if n <= 0 else math.isqrt(n - 1) + 1

def check_sigma_tree_py(tree, b, a_i: int, b_i: int, gcerts) -> bool:
    """Exact 1-to-1 mirror of Lean's checkBoxTreeSigma!"""
    knd = tree[0]
    if knd == 'split':
        _, coord, mid, left, right = tree
        bl = list(b)
        if not (0 <= coord < 5 and bl[2*coord] <= mid <= bl[2*coord + 1]):
            return False
        b1 = list(b); b1[2*coord + 1] = mid
        b2 = list(b); b2[2*coord] = mid
        return (check_sigma_tree_py(left, tuple(b1), a_i, b_i, gcerts) and
                check_sigma_tree_py(right, tuple(b2), a_i, b_i, gcerts))
    elif knd == 'infeasible':
        _, r_claim = tree
        r_act, _ = tsb.box_aux_sigma(b, a_i, b_i)
        return r_act == r_claim
    elif knd == 'infeasible_tan':
        _, u_m, rho_m = tree
        if abs(u_m) > 1000: return False
        r_act, aux = tsb.box_aux_sigma(b, a_i, b_i)
        if aux is None: return False
        H_max = aux[3]
        return tsb.h_tan_box_int(b, u_m, rho_m) > H_max
    elif knd == 'cert':
        _, u_m, rho_m, modes = tree
        if abs(u_m) > 1000 or len(modes) != 41: return False
        r_act, aux = tsb.box_aux_sigma(b, a_i, b_i)
        if aux is None: return False
        hLb = max(0, tsb.h_tan_box_int(b, u_m, rho_m))
        for m_idx, (c_idx, tc, ts) in enumerate(modes):
            if not (0 <= c_idx < len(gcerts)): return False
            if tsb.eval_cert_sigma_margin_d2(gcerts[c_idx], m_idx, b, aux, hLb, tc, ts) <= 0:
                return False
        return True
    return False

def choose_tau_sigma(gc, b, aux, hLb: int):
    a_u = gc['a_i'] * D; b_u = gc['b_i'] * D
    al_p = b[4] + a_u + gc['ca0_u']; ah_p = b[5] + a_u + gc['ca0_u']
    bl_p = b[4] + b_u + gc['cb0_u']; bh_p = b[5] + b_u + gc['cb0_u']
    one_p_ca2_hi = D + (gc['ca0_u'] * gc['ca0_u'] + D - 1) // D
    one_p_cb2_hi = D + (gc['cb0_u'] * gc['cb0_u'] + D - 1) // D
    m2_hi = aux[2]
    d1_sq_hi = max(0, (one_p_ca2_hi * m2_hi + D - 1) // D - D - hLb - tsb.sq_min_int(al_p, ah_p))
    d2_sq_hi = max(0, (one_p_cb2_hi * m2_hi + D - 1) // D - D - hLb - tsb.sq_min_int(bl_p, bh_p))
    tc = max(1, min(100000, int(round(1000.0 * math.sqrt((d2_sq_hi + 1.0) / (d1_sq_hi + 1.0))))))
    ts = max(1, min(100000, int(round(1000.0 * math.sqrt(D / (d1_sq_hi + 1.0))))))
    return tc, ts

def try_clamp_split(b, aux, a_i: int, b_i: int):
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, s_lo, s_hi = b
    e_bud_hi, m2_lo, m2_hi, H_max, W_max = aux

    if e_hi - e_lo > 4000 and e_hi > e_bud_hi + 1000 and (e_hi - e_bud_hi) * 3 > (e_hi - e_lo):
        mid = max(e_lo + 1, e_bud_hi + 1)
        if e_lo < mid < e_hi:
            br = list(b); br[2] = mid
            if tsb.box_aux_sigma(tuple(br), a_i, b_i)[0] == 0:
                return (1, mid, 'right', ('infeasible', 0))

    denom1 = m2_hi - D
    if h_hi - h_lo > 8000 and m2_lo > 0:
        h_rad = isqrt_ceil((D * denom1 * denom1 + m2_lo - 1) // m2_lo) + 200
        ha_lo = max(-a_i*D - h_rad, -b_i*D - h_rad)
        ha_hi = min(-a_i*D + h_rad, -b_i*D + h_rad)
        if ha_lo > h_lo and (ha_lo - h_lo) * 3 > (h_hi - h_lo):
            mid = min(h_hi - 1, ha_lo)
            bl = list(b); bl[5] = mid
            if tsb.box_aux_sigma(tuple(bl), a_i, b_i)[0] == 1:
                return (2, mid, 'left', ('infeasible', 1))
        if ha_hi < h_hi and (h_hi - ha_hi) * 3 > (h_hi - h_lo):
            mid = max(h_lo + 1, ha_hi)
            br = list(b); br[4] = mid
            if tsb.box_aux_sigma(tuple(br), a_i, b_i)[0] == 1:
                return (2, mid, 'right', ('infeasible', 1))

    if s_hi - s_lo > 8000:
        if -H_max - 200 > s_lo and (-H_max - s_lo) * 3 > (s_hi - s_lo):
            mid = min(s_hi - 1, -H_max - 2)
            bl = list(b); bl[9] = mid
            if tsb.h_tan_box_int(tuple(bl), -1000, 0) > H_max:
                return (4, mid, 'left', ('infeasible_tan', -1000, 0))
        if H_max + 200 < s_hi and (s_hi - H_max) * 3 > (s_hi - s_lo):
            mid = max(s_lo + 1, H_max + 2)
            br = list(b); br[8] = mid
            if tsb.h_tan_box_int(tuple(br), 1000, 0) > H_max:
                return (4, mid, 'right', ('infeasible_tan', 1000, 0))

    if p_hi - p_lo > 8000:
        p_bud = isqrt_ceil(D * max(0, e_bud_hi - e_lo)) + 200
        dh_rad = isqrt_ceil(max(0, e_hi * H_max)) + 300
        pa_lo = max(-p_bud, h_lo - dh_rad)
        pa_hi = min( p_bud, h_hi + dh_rad)
        if pa_lo > p_lo and (pa_lo - p_lo) * 3 > (p_hi - p_lo):
            mid = min(p_hi - 1, pa_lo)
            bl = list(b); bl[7] = mid; bl_t = tuple(bl)
            if tsb.box_aux_sigma(bl_t, a_i, b_i)[0] == 0:
                return (3, mid, 'left', ('infeasible', 0))
            ht_v, (um, rm) = tsb.best_tan_params(bl_t)
            if ht_v > H_max:
                return (3, mid, 'left', ('infeasible_tan', um, rm))
        if pa_hi < p_hi and (p_hi - pa_hi) * 3 > (p_hi - p_lo):
            mid = max(p_lo + 1, pa_hi)
            br = list(b); br[6] = mid; br_t = tuple(br)
            if tsb.box_aux_sigma(br_t, a_i, b_i)[0] == 0:
                return (3, mid, 'right', ('infeasible', 0))
            ht_v, (um, rm) = tsb.best_tan_params(br_t)
            if ht_v > H_max:
                return (3, mid, 'right', ('infeasible_tan', um, rm))

    if s_hi - s_lo > 6000:
        m4_lo = (m2_lo * m2_lo) // D
        m4_hi = (m2_hi * m2_hi + D - 1) // D
        denom2 = m4_hi - D
        if m4_lo > 0 and denom2 > 0:
            w_rad = isqrt_ceil((D * denom2 * denom2 + m4_lo - 1) // m4_lo) + 200
            ab_s = (a_i + b_i) * D; ab_d = abs(a_i - b_i) * D
            sw_lo = -(2 * h_hi + ab_s) + ab_d - w_rad
            sw_hi = -(2 * h_lo + ab_s) - ab_d + w_rad
            if sw_lo > s_lo and (sw_lo - s_lo) * 4 > (s_hi - s_lo):
                mid = min(s_hi - 1, sw_lo)
                bl = list(b); bl[9] = mid
                if tsb.box_aux_sigma(tuple(bl), a_i, b_i)[0] == 2:
                    return (4, mid, 'left', ('infeasible', 2))
            if sw_hi < s_hi and (s_hi - sw_hi) * 4 > (s_hi - s_lo):
                mid = max(s_lo + 1, sw_hi)
                br = list(b); br[8] = mid
                if tsb.box_aux_sigma(tuple(br), a_i, b_i)[0] == 2:
                    return (4, mid, 'right', ('infeasible', 2))
        wk_rad = isqrt_ceil(4 * e_hi * W_max) + 200
        sk_lo = -2 * (h_hi - p_lo) - wk_rad
        sk_hi = -2 * (h_lo - p_hi) + wk_rad
        if sk_lo > s_lo and (sk_lo - s_lo) * 4 > (s_hi - s_lo):
            mid = min(s_hi - 1, sk_lo)
            bl = list(b); bl[9] = mid
            if tsb.box_aux_sigma(tuple(bl), a_i, b_i)[0] == 3:
                return (4, mid, 'left', ('infeasible', 3))
        if sk_hi < s_hi and (s_hi - sk_hi) * 4 > (s_hi - s_lo):
            mid = max(s_lo + 1, sk_hi)
            br = list(b); br[8] = mid
            if tsb.box_aux_sigma(tuple(br), a_i, b_i)[0] == 3:
                return (4, mid, 'right', ('infeasible', 3))
        dh_min = p_lo - h_hi if p_lo > h_hi else (h_lo - p_hi if h_lo > p_hi else 0)
        if dh_min > 0 and e_hi > 0:
            ex = (2 * dh_min * dh_min) // e_hi - H_max
            if 0 < ex <= H_max:
                st_rad = isqrt_ceil(max(0, H_max * H_max - ex * ex)) + 400
                if -st_rad > s_lo and (-st_rad - s_lo) * 4 > (s_hi - s_lo):
                    mid = min(s_hi - 1, -st_rad)
                    bl = list(b); bl[9] = mid; bl_t = tuple(bl)
                    ht_v, (um, rm) = tsb.best_tan_params(bl_t)
                    if ht_v > H_max:
                        return (4, mid, 'left', ('infeasible_tan', um, rm))
                if st_rad < s_hi and (s_hi - st_rad) * 4 > (s_hi - s_lo):
                    mid = max(s_lo + 1, st_rad)
                    br = list(b); br[8] = mid; br_t = tuple(br)
                    ht_v, (um, rm) = tsb.best_tan_params(br_t)
                    if ht_v > H_max:
                        return (4, mid, 'right', ('infeasible_tan', um, rm))
    return None

def feasible_point_box(b, a_i: int, b_i: int):
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, s_lo, s_hi = b
    best_sl = -10**18; best_pb = None
    for m_p in (m_hi, (m_lo + 3 * m_hi) // 4, (m_lo + m_hi) // 2):
        for e_p in (e_hi, (e_lo + 3 * e_hi) // 4, (e_lo + e_hi) // 2):
            for h_p in ((h_lo + h_hi) // 2, h_hi, h_lo):
                p_p = min(p_hi, max(p_lo, h_p))
                s_p = min(s_hi, max(s_lo, 0))
                pb = (m_p, m_p, e_p, e_p, h_p, h_p, p_p, p_p, s_p, s_p)
                r_inf, aux = tsb.box_aux_sigma(pb, a_i, b_i)
                if r_inf is not None:
                    continue
                ht_v, _ = tsb.best_tan_params(pb)
                sl = aux[3] - ht_v
                if sl >= 0 and sl > best_sl:
                    best_sl = sl; best_pb = (pb, aux, max(0, ht_v))
    return best_pb

def build_sigma_kdtree(root_box, a_i: int, b_i: int, gcerts, max_depth=46, max_splits=140000):
    weights = [6.5, 2.0, 2.8, 1.6, 1.0]
    stats = {'infeasible': 0, 'infeasible_tan': 0, 'cert': 0, 'cert1': 0, 'splits': 0, 'max_d': 0}
    n_gc = len(gcerts)
    # Precompute 2D universal certs' worst-mode index so 1 call checks all 41 modes!
    uni_2d = []
    for c_i, gc in enumerate(gcerts):
        rh = gc['rhs_41_d2']
        if all(x is not None for x in rh):
            wm_i = max(range(41), key=lambda m: rh[m])
            uni_2d.append((c_i, gc, wm_i, rh[wm_i]))

    def eval_all_certs_lv(b, aux, hLb):
        lv = [None] * n_gc
        taus = [None] * n_gc
        for c_i, gc in enumerate(gcerts):
            tc, ts = choose_tau_sigma(gc, b, aux, hLb)
            taus[c_i] = (tc, ts)
            # Find any non-None mode to extract lhs_d2 - var_d2_hi in 1 call:
            rh = gc['rhs_41_d2']
            m0 = 0 if rh[0] is not None else next(m for m, x in enumerate(rh) if x is not None)
            v0 = tsb.eval_cert_sigma_margin_d2(gc, m0, b, aux, hLb, tc, ts)
            lv[c_i] = v0 + rh[m0]
        return lv, taus

    def eval_box_full_fail(pb, p_aux, p_hLb):
        lv, _ = eval_all_certs_lv(pb, p_aux, p_hLb)
        p_wv = 10**18; p_wm = -1; p_nfail = 0
        for m_i in range(41):
            bv = -10**18
            for c_i, gc in enumerate(gcerts):
                r_m = gc['rhs_41_d2'][m_i]
                if r_m is None: continue
                v = lv[c_i] - r_m
                if v > bv:
                    bv = v
                    if v > 0: break
            if bv <= 0:
                p_nfail += 1
                if bv < p_wv: p_wv = bv; p_wm = m_i
        return p_nfail, p_wm, p_wv

    def rec(b, bdepth, clamp_fuel):
        if bdepth > stats['max_d']: stats['max_d'] = bdepth
        r_inf, aux = tsb.box_aux_sigma(b, a_i, b_i)
        if r_inf is not None:
            stats['infeasible'] += 1
            return ('infeasible', r_inf)

        H_max = aux[3]
        ht_v, (u_m, rho_m) = tsb.best_tan_params(b)
        if ht_v > H_max:
            stats['infeasible_tan'] += 1
            return ('infeasible_tan', u_m, rho_m)

        hLb = max(0, ht_v)
        # Fast path: check universal 2D certs at their single max-RHS mode (1 call checks all 41 modes!)
        taus = [None] * n_gc
        lv = [None] * n_gc
        for c_i, gc, wm_i, r_max in uni_2d:
            tc, ts = choose_tau_sigma(gc, b, aux, hLb)
            taus[c_i] = (tc, ts)
            v = tsb.eval_cert_sigma_margin_d2(gc, wm_i, b, aux, hLb, tc, ts)
            if v > 0:
                stats['cert'] += 1; stats['cert1'] += 1
                return ('cert', u_m, rho_m, [(c_i, tc, ts)] * 41)
            lv[c_i] = v + r_max

        # Multi-cert path: compute lv[c_i] ONCE per remaining cert, then O(1) subtraction per mode!
        for c_i, gc in enumerate(gcerts):
            if lv[c_i] is None:
                tc, ts = choose_tau_sigma(gc, b, aux, hLb)
                taus[c_i] = (tc, ts)
                rh = gc['rhs_41_d2']
                m0 = next(m for m, x in enumerate(rh) if x is not None)
                lv[c_i] = tsb.eval_cert_sigma_margin_d2(gc, m0, b, aux, hLb, tc, ts) + rh[m0]

        can_split = (bdepth < max_depth and stats['splits'] < max_splits)
        winners = []; all_ok = True; wv = 10**18; wm = -1; n_fail = 0
        for m_i in range(41):
            bv = -10**18; bt = None
            for c_i, gc in enumerate(gcerts):
                r_m = gc['rhs_41_d2'][m_i]
                if r_m is None: continue
                v = lv[c_i] - r_m
                if v > bv:
                    bv = v; bt = (c_i, taus[c_i][0], taus[c_i][1])
                    if v > 0:
                        break
            if bv <= 0:
                all_ok = False; n_fail += 1
                if bv < wv: wv = bv; wm = m_i
                if can_split:
                    break
            else:
                winners.append(bt)
        if all_ok:
            stats['cert'] += 1
            return ('cert', u_m, rho_m, winners)

        # Early zero-width point-box abort: if a feasible interior point itself fails, splitting cannot help!
        if bdepth in (24, 30, 36, 42):
            fp = feasible_point_box(b, a_i, b_i)
            if fp is not None:
                pb, p_aux, p_hLb = fp
                p_nf, p_wm, p_wv = eval_box_full_fail(pb, p_aux, p_hLb)
                if p_nf > 0:
                    raise RuntimeError((b, p_wm, p_wv, bdepth, stats['splits'], p_nf))

        if clamp_fuel > 0 and stats['splits'] < max_splits:
            cl_sp = try_clamp_split(b, aux, a_i, b_i)
            if cl_sp is not None:
                coord, mid, side, dead_leaf = cl_sp
                if dead_leaf[0] == 'infeasible': stats['infeasible'] += 1
                else: stats['infeasible_tan'] += 1
                stats['splits'] += 1
                if side == 'left':
                    br = list(b); br[2*coord] = mid
                    return ('split', coord, mid, dead_leaf, rec(tuple(br), bdepth, clamp_fuel - 1))
                else:
                    bl = list(b); bl[2*coord + 1] = mid
                    return ('split', coord, mid, rec(tuple(bl), bdepth, clamp_fuel - 1), dead_leaf)

        if bdepth >= max_depth or stats['splits'] >= max_splits:
            raise RuntimeError((b, wm, wv, bdepth, stats['splits'], n_fail))

        if b[8] < -20000 and b[9] > 20000 and (b[9] - b[8]) > 120000:
            best_c, mid = 4, 0
        else:
            best_c = max(range(5), key=lambda c: weights[c] * (b[2*c + 1] - b[2*c]))
            lo_c, hi_c = b[2*best_c], b[2*best_c + 1]
            if hi_c - lo_c <= 1:
                raise RuntimeError((b, wm, wv, bdepth, stats['splits'], n_fail))
            mid = (lo_c + hi_c) // 2
        bl = list(b); bl[2*best_c + 1] = mid
        br = list(b); br[2*best_c] = mid
        stats['splits'] += 1
        return ('split', best_c, mid, rec(tuple(bl), bdepth + 1, 8), rec(tuple(br), bdepth + 1, 8))

    tree = rec(root_box, 0, 16)
    assert check_sigma_tree_py(tree, root_box, a_i, b_i, gcerts)
    return tree, stats

def box_mid_to_state_row(b, a_v: float, b_v: float):
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, s_lo, s_hi = b
    best_slack = -1e18
    best_pt = None
    for qm in (0.5, 0.85, 1.0):
        M = (m_lo + qm * (m_hi - m_lo)) / D
        m2 = M * M
        for qe in (0.5, 0.85, 1.0):
            Elo = max(1e-5, (e_lo + qe * (e_hi - e_lo)) / D)
            for qh in (0.15, 0.5, 0.85, 1.0):
                hk = (h_lo + qh * (h_hi - h_lo)) / D
                pk = min(p_hi / D, max(p_lo / D, hk))
                sig = min(s_hi / D, max(s_lo / D, 0.0))
                H_ub = min(m2 - 1.0 - (m2 / (m2 - 1.0)) * (hk + a_v) ** 2,
                           m2 - 1.0 - (m2 / (m2 - 1.0)) * (hk + b_v) ** 2)
                c_cs = (hk - pk) ** 2 / Elo
                H_req = max(abs(sig), c_cs + (0.25 * sig * sig / c_cs if c_cs > 0.5 * abs(sig) else 0.0))
                slack = H_ub - H_req
                if slack > best_slack:
                    best_slack = slack
                    best_pt = (M, Elo, hk, pk, sig)
    M, Elo, hk, pk, sig = best_pt
    Phik = (2.0 * hk + a_v + b_v + sig) / (M * M)
    num = 5.0 * (M*M - 1.0) * (5.0*M*M + 32.0*M + 5.0)
    den = 6.0 * (M**4 + 16.0*(M**3) + 36.0*(M**2) + 16.0*M + 1.0)
    Ebud = max(0.0, 2.0 * (0.307370 - (num/den)**2))
    Ehi = max(0.0, Ebud - Elo - pk*pk)
    return np.array([[M, Elo, Ehi, pk, hk, Phik]], dtype=np.float64)

def prune_unused_from_tree(tree, certs, root_box, a_i, b_i):
    used = set()
    def scan(tr):
        if tr[0] == 'split': scan(tr[3]); scan(tr[4])
        elif tr[0] == 'cert':
            for (ci, _, _) in tr[3]: used.add(ci)
    scan(tree)
    used_sorted = sorted(used)
    remap = {old: new for new, old in enumerate(used_sorted)}
    def rebuild(tr):
        if tr[0] == 'split':
            return ('split', tr[1], tr[2], rebuild(tr[3]), rebuild(tr[4]))
        elif tr[0] == 'cert':
            return ('cert', tr[1], tr[2], [(remap[ci], tc, ts) for (ci, tc, ts) in tr[3]])
        return tr
    new_certs = [certs[i] for i in used_sorted]
    new_tree = rebuild(tree)
    assert check_sigma_tree_py(new_tree, root_box, a_i, b_i, [c['gcert_sig'] for c in new_certs])
    return new_certs, new_tree

if __name__ == '__main__':
    t0_all = time.time()
    dat = pickle.load(open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb'))
    pos_A = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 1.0, 0.0, 0.0)[3]
    pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]
    rng = np.random.default_rng(20261219)

    root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    print("=== Step 1: Certify, Grid-Polish & CEGIS-Complete Branch A2 (a=1, b=1) ===", flush=True)
    certs_A2 = [cached_build_2d(es2.quantize_cert(e[1], pos_A), 1, 1) for e in dat['A']]
    seen_A2 = {id(it) for it in certs_A2}
    for k_c, it_c in ITEM_CACHE.items():
        if k_c[2] == 1 and k_c[3] == 1 and id(it_c) not in seen_A2:
            certs_A2.append(it_c); seen_A2.add(id(it_c))
    print(f"  Preloaded {len(certs_A2)} cached A2 certs!", flush=True)
    cbA = np.max(np.stack([state_margs_of_item(bu.SA, 1.0, 1.0, it) for it in certs_A2], axis=0), axis=0)
    print(f"  Initial A2 certified grid min={float(np.min(cbA)):+.6f} (neg={int(np.sum(cbA <= 0))}, <0.0018={int(np.sum(cbA < 0.0018))})", flush=True)
    for g_step in range(12):
        flat_i = int(np.argmin(cbA)); m_i, s_i = divmod(flat_i, cbA.shape[1]); wv = float(cbA[m_i, s_i])
        if wv >= 0.0018:
            break
        print(f"  [A2 grid polish {g_step}] mode={bu.labels[m_i]} s_i={s_i} old={wv:+.6f}", flush=True)
        if m_i == 0:
            c_raw = bu.opt_cert_for_modes(bu.SA, 1.0, 1.0, s_i, np.arange(41), rng)
            it = cached_build_2d(es2.quantize_cert(c_raw, pos_A), 1, 1)
            certs_A2.append(it); cbA = np.maximum(cbA, state_margs_of_item(bu.SA, 1.0, 1.0, it))
        else:
            c_raw = pol.opt_1d_orbit72(bu.SA, 1.0, 1.0, s_i, m_i, rng)
            qc = es2.quantize_cert(c_raw, pos_A)
            it1 = cached_build_1d(qc, m_i, 1, 1)
            certs_A2.append(it1); cbA = np.maximum(cbA, state_margs_of_item(bu.SA, 1.0, 1.0, it1))
            pm, qm, a0m, b0m = bu.labels[m_i]
            m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
            if m_part != m_i:
                it2 = cached_build_1d(qc, m_part, 1, 1)
                certs_A2.append(it2); cbA = np.maximum(cbA, state_margs_of_item(bu.SA, 1.0, 1.0, it2))
        print(f"    -> new A2 grid min={float(np.min(cbA)):+.6f}", flush=True)

    for cegis_round in range(25):
        try:
            tree_A2, stats_A2 = build_sigma_kdtree(root_A2, 1, 1, [c['gcert_sig'] for c in certs_A2], max_depth=46, max_splits=140000)
            print(f"*** BRANCH A2 CERTIFIED! certs={len(certs_A2)}, stats={stats_A2} ***", flush=True)
            pickle.dump((certs_A2, tree_A2, stats_A2), open('/tmp/certified_A2_cache_w1e4a.pkl', 'wb'))
            break
        except RuntimeError as ex:
            bad_b, bad_m, bad_v, bad_d, bad_sp, n_fail = ex.args[0]
            print(f"  [A2 CEGIS {cegis_round}] d={bad_d} sp={bad_sp} n_fail={n_fail} box={bad_b}, mode={bu.labels[bad_m]}, v={bad_v/D2:+.6f} -> adding cert!", flush=True)
            st_row = box_mid_to_state_row(bad_b, 1.0, 1.0)
            if bad_m == 0 or n_fail >= 3:
                c_raw = bu.opt_cert_for_modes(st_row, 1.0, 1.0, 0, np.arange(41), rng)
                it = cached_build_2d(es2.quantize_cert(c_raw, pos_A), 1, 1)
                certs_A2.append(it)
            else:
                c_raw = pol.opt_1d_orbit72(st_row, 1.0, 1.0, 0, bad_m, rng)
                qc = es2.quantize_cert(c_raw, pos_A)
                it = cached_build_1d(qc, bad_m, 1, 1)
                certs_A2.append(it)
                pm, qm, a0m, b0m = bu.labels[bad_m]
                m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
                if m_part != bad_m:
                    certs_A2.append(cached_build_1d(qc, m_part, 1, 1))
    else:
        raise RuntimeError("Branch A2 CEGIS did not converge!")

    print("=== Step 2: Fast Float Prune & Certify Branch B (a=1, b=0) ===", flush=True)
    fl_margs_B = [pol.eval_entry_margins(bu.SB, 1.0, 0.0, e) for e in dat['B']]
    cb_fl = np.max(np.stack(fl_margs_B, axis=0), axis=0)
    print(f"  Raw float B pool ({len(dat['B'])} entries): min={float(np.min(cb_fl)):+.6f}", flush=True)
    rem = list(range(len(dat['B']))); keep_fl = []; cur_fl = np.full_like(cb_fl, -1e9)
    thr_fl = min(0.0020, float(np.min(cb_fl)) - 1e-5)
    while float(np.min(cur_fl)) < thr_fl and rem:
        bj = max(rem, key=lambda j: (
            -int(np.sum(np.maximum(cur_fl, fl_margs_B[j]) < thr_fl)),
            float(np.min(np.maximum(cur_fl, fl_margs_B[j])))
        ))
        keep_fl.append(bj); rem.remove(bj); cur_fl = np.maximum(cur_fl, fl_margs_B[bj])
    print(f"  Pruned float B pool: {len(keep_fl)} entries (min={float(np.min(cur_fl)):+.6f}): {[dat['B'][j][0] for j in keep_fl]}", flush=True)

    certs_B = []
    for j in keep_fl:
        e = dat['B'][j]
        if e[0] == '2D':
            it = cached_build_2d(es2.quantize_cert(e[1], pos_B), 1, 0)
        else:
            it = cached_build_1d(es2.quantize_cert(e[2], pos_B), e[1], 1, 0)
        certs_B.append(it)
    seen_B = {id(it) for it in certs_B}
    for k_c, it_c in ITEM_CACHE.items():
        if k_c[2] == 1 and k_c[3] == 0 and id(it_c) not in seen_B:
            certs_B.append(it_c); seen_B.add(id(it_c))
    print(f"  Preloaded {len(certs_B)} cached B certs!", flush=True)

    cbB = np.max(np.stack([state_margs_of_item(bu.SB, 1.0, 0.0, it) for it in certs_B], axis=0), axis=0)
    print(f"  Initial B certified grid min={float(np.min(cbB)):+.6f} (neg={int(np.sum(cbB <= 0))}, <0.0014={int(np.sum(cbB < 0.0014))})", flush=True)
    for g_step in range(15):
        flat_i = int(np.argmin(cbB)); m_i, s_i = divmod(flat_i, cbB.shape[1]); wv = float(cbB[m_i, s_i])
        if wv >= 0.0014:
            break
        print(f"  [B grid polish {g_step}] mode={bu.labels[m_i]} s_i={s_i} old={wv:+.6f}", flush=True)
        if m_i == 0:
            c_raw = bu.opt_cert_for_modes(bu.SB, 1.0, 0.0, s_i, np.array([0]), rng)
            it = cached_build_2d(es2.quantize_cert(c_raw, pos_B), 1, 0)
            certs_B.append(it); cbB = np.maximum(cbB, state_margs_of_item(bu.SB, 1.0, 0.0, it))
        else:
            c_raw = pol.opt_1d_orbit72(bu.SB, 1.0, 0.0, s_i, m_i, rng)
            qc = es2.quantize_cert(c_raw, pos_B)
            it1 = cached_build_1d(qc, m_i, 1, 0)
            certs_B.append(it1); cbB = np.maximum(cbB, state_margs_of_item(bu.SB, 1.0, 0.0, it1))
            pm, qm, a0m, b0m = bu.labels[m_i]
            m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
            if m_part != m_i:
                it2 = cached_build_1d(qc, m_part, 1, 0)
                certs_B.append(it2); cbB = np.maximum(cbB, state_margs_of_item(bu.SB, 1.0, 0.0, it2))
        print(f"    -> new B grid min={float(np.min(cbB)):+.6f}", flush=True)

    root_B = (1_280_776, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    for cegis_round in range(30):
        try:
            tree_B, stats_B = build_sigma_kdtree(root_B, 1, 0, [c['gcert_sig'] for c in certs_B], max_depth=46, max_splits=150000)
            print(f"*** BRANCH B CERTIFIED! certs={len(certs_B)}, stats={stats_B} ***", flush=True)
            break
        except RuntimeError as ex:
            bad_b, bad_m, bad_v, bad_d, bad_sp, n_fail = ex.args[0]
            print(f"  [B CEGIS {cegis_round}] d={bad_d} sp={bad_sp} n_fail={n_fail} box={bad_b}, mode={bu.labels[bad_m]}, v={bad_v/D2:+.6f} -> adding cert!", flush=True)
            st_row = box_mid_to_state_row(bad_b, 1.0, 0.0)
            if bad_m == 0 or n_fail >= 4:
                c_raw = bu.opt_cert_for_modes(st_row, 1.0, 0.0, 0, np.arange(41) if n_fail >= 4 else np.array([0]), rng)
                it = cached_build_2d(es2.quantize_cert(c_raw, pos_B), 1, 0)
                certs_B.append(it)
            else:
                c_raw = pol.opt_1d_orbit72(st_row, 1.0, 0.0, 0, bad_m, rng)
                qc = es2.quantize_cert(c_raw, pos_B)
                it = cached_build_1d(qc, bad_m, 1, 0)
                certs_B.append(it)
                pm, qm, a0m, b0m = bu.labels[bad_m]
                m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
                if m_part != bad_m:
                    certs_B.append(cached_build_1d(qc, m_part, 1, 0))
    else:
        raise RuntimeError("Branch B CEGIS did not converge!")

    certs_A2, tree_A2 = prune_unused_from_tree(tree_A2, certs_A2, root_A2, 1, 1)
    certs_B, tree_B = prune_unused_from_tree(tree_B, certs_B, root_B, 1, 0)
    print(f"FINAL USED CERTS: A2={len(certs_A2)}, B={len(certs_B)}! Total elapsed={time.time()-t0_all:.1f}s", flush=True)
    with open('/tmp/final_verified_bundle_w1e4a.pkl', 'wb') as f:
        pickle.dump({
            'certs_A2': certs_A2, 'tree_A2': tree_A2, 'root_A2': root_A2, 'stats_A2': stats_A2,
            'certs_B': certs_B, 'tree_B': tree_B, 'root_B': root_B, 'stats_B': stats_B
        }, f)
    print("SAVED /tmp/final_verified_bundle_w1e4a.pkl!", flush=True)
