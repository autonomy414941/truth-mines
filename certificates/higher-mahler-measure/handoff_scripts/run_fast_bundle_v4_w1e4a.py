import math, os, pickle, time, sys
import numpy as np

sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import polish_1d_and_export_lean_w1e4a as pol
import exact_s2_builder_w1e4a as es2
import test_sigma_boxtree_w1e4a as tsb
import generate_final_lean_bundle_w1e4a as gfb

D = tsb.D
D2 = tsb.D2

def isqrt_ceil(n: int) -> int:
    return 0 if n <= 0 else math.isqrt(n - 1) + 1

def check_dead_subbox(sub_b, a_i: int, b_i: int):
    """Exact 1-to-1 sound leaf constructor for a clamped-off dead subbox."""
    r_sub, aux_sub = tsb.box_aux_sigma(sub_b, a_i, b_i)
    if r_sub is not None:
        return ('infeasible', r_sub)
    ht_v, (um, rm) = tsb.best_tan_params(sub_b)
    if abs(um) <= 1000 and ht_v > aux_sub[3]:
        return ('infeasible_tan', um, rm)
    return None

def try_clamp_split_v4(b, aux, a_i: int, b_i: int):
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, s_lo, s_hi = b
    e_bud_hi, m2_lo, m2_hi, H_max, W_max = aux

    def attempt(coord: int, mid: int, side: str):
        lo_c, hi_c = b[2*coord], b[2*coord + 1]
        if not (lo_c < mid < hi_c):
            return None
        sub = list(b)
        if side == 'left': sub[2*coord + 1] = mid
        else: sub[2*coord] = mid
        dl = check_dead_subbox(tuple(sub), a_i, b_i)
        return (coord, mid, side, dl) if dl is not None else None

    if e_hi - e_lo > 4000 and e_hi > e_bud_hi + 1000 and (e_hi - e_bud_hi) * 3 > (e_hi - e_lo):
        res = attempt(1, max(e_lo + 1, e_bud_hi + 1), 'right')
        if res is not None: return res

    denom1 = m2_hi - D
    if h_hi - h_lo > 8000 and m2_lo > 0 and denom1 > 0:
        h_rad = isqrt_ceil((D * denom1 * denom1 + m2_lo - 1) // m2_lo) + 200
        ha_lo = max(-a_i*D - h_rad, -b_i*D - h_rad)
        ha_hi = min(-a_i*D + h_rad, -b_i*D + h_rad)
        if ha_lo > h_lo and (ha_lo - h_lo) * 3 > (h_hi - h_lo):
            res = attempt(2, min(h_hi - 1, ha_lo), 'left')
            if res is not None: return res
        if ha_hi < h_hi and (h_hi - ha_hi) * 3 > (h_hi - h_lo):
            res = attempt(2, max(h_lo + 1, ha_hi), 'right')
            if res is not None: return res

    if s_hi - s_lo > 8000:
        if -H_max - 200 > s_lo and (-H_max - s_lo) * 3 > (s_hi - s_lo):
            res = attempt(4, min(s_hi - 1, -H_max - 2), 'left')
            if res is not None: return res
        if H_max + 200 < s_hi and (s_hi - H_max) * 3 > (s_hi - s_lo):
            res = attempt(4, max(s_lo + 1, H_max + 2), 'right')
            if res is not None: return res

    if p_hi - p_lo > 8000:
        p_bud = isqrt_ceil(D * max(0, e_bud_hi - e_lo)) + 200
        dh_rad = isqrt_ceil(max(0, e_hi * H_max)) + 300
        pa_lo = max(-p_bud, h_lo - dh_rad)
        pa_hi = min( p_bud, h_hi + dh_rad)
        if pa_lo > p_lo and (pa_lo - p_lo) * 3 > (p_hi - p_lo):
            res = attempt(3, min(p_hi - 1, pa_lo), 'left')
            if res is not None: return res
        if pa_hi < p_hi and (p_hi - pa_hi) * 3 > (p_hi - p_lo):
            res = attempt(3, max(p_lo + 1, pa_hi), 'right')
            if res is not None: return res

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
                res = attempt(4, min(s_hi - 1, sw_lo), 'left')
                if res is not None: return res
            if sw_hi < s_hi and (s_hi - sw_hi) * 4 > (s_hi - s_lo):
                res = attempt(4, max(s_lo + 1, sw_hi), 'right')
                if res is not None: return res
        wk_rad = isqrt_ceil(4 * e_hi * W_max) + 200
        sk_lo = -2 * (h_hi - p_lo) - wk_rad
        sk_hi = -2 * (h_lo - p_hi) + wk_rad
        if sk_lo > s_lo and (sk_lo - s_lo) * 4 > (s_hi - s_lo):
            res = attempt(4, min(s_hi - 1, sk_lo), 'left')
            if res is not None: return res
        if sk_hi < s_hi and (s_hi - sk_hi) * 4 > (s_hi - s_lo):
            res = attempt(4, max(s_lo + 1, sk_hi), 'right')
            if res is not None: return res
        dh_min = p_lo - h_hi if p_lo > h_hi else (h_lo - p_hi if h_lo > p_hi else 0)
        if dh_min > 0 and e_hi > 0:
            ex = (2 * dh_min * dh_min) // e_hi - H_max
            if 0 < ex <= H_max:
                st_rad = isqrt_ceil(max(0, H_max * H_max - ex * ex)) + 400
                if -st_rad > s_lo and (-st_rad - s_lo) * 4 > (s_hi - s_lo):
                    res = attempt(4, min(s_hi - 1, -st_rad), 'left')
                    if res is not None: return res
                if st_rad < s_hi and (s_hi - st_rad) * 4 > (s_hi - s_lo):
                    res = attempt(4, max(s_lo + 1, st_rad), 'right')
                    if res is not None: return res
    return None

def find_any_feasible_pt(b, a_i: int, b_i: int):
    fp = gfb.feasible_point_box(b, a_i, b_i)
    if fp is not None: return fp
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, s_lo, s_hi = b
    for m_p in (m_hi, (m_lo + m_hi) // 2):
        for e_p in (e_hi, (e_lo + e_hi) // 2):
            for h_p in (h_hi, h_lo, (h_lo + h_hi) // 2):
                for p_p in (p_lo, p_hi, min(p_hi, max(p_lo, h_p))):
                    for s_p in (s_hi, s_lo, min(s_hi, max(s_lo, 0))):
                        pb = (m_p, m_p, e_p, e_p, h_p, h_p, p_p, p_p, s_p, s_p)
                        ri, ax = tsb.box_aux_sigma(pb, a_i, b_i)
                        if ri is not None: continue
                        ht, _ = tsb.best_tan_params(pb)
                        if ht <= ax[3]:
                            return (pb, ax, max(0, ht))
    return None

def build_sigma_kdtree_v4(root_box, a_i: int, b_i: int, gcerts, min_pt_margin_d2=1_500_000_000, max_depth=54, max_splits=450000):
    weights = [6.5, 2.2, 2.8, 2.2, 0.30]
    stats = {'infeasible': 0, 'infeasible_tan': 0, 'cert': 0, 'cert1': 0, 'splits': 0, 'max_d': 0}
    n_gc = len(gcerts)
    uni_2d = []
    for c_i, gc in enumerate(gcerts):
        rh = gc['rhs_41_d2']
        if all(x is not None for x in rh):
            wm_i = max(range(41), key=lambda m: rh[m])
            uni_2d.append((c_i, gc, wm_i, rh[wm_i]))

    def eval_pt_fail(pb, p_aux, p_hLb):
        lv = [None] * n_gc
        for c_i, gc in enumerate(gcerts):
            tc, ts = gfb.choose_tau_sigma(gc, pb, p_aux, p_hLb)
            rh = gc['rhs_41_d2']
            m0 = 0 if rh[0] is not None else next(m for m, x in enumerate(rh) if x is not None)
            lv[c_i] = tsb.eval_cert_sigma_margin_d2(gc, m0, pb, p_aux, p_hLb, tc, ts) + rh[m0]
        p_wv = 10**18; p_wm = -1; p_nfail = 0
        for m_i in range(41):
            bv = -10**18
            for c_i, gc in enumerate(gcerts):
                r_m = gc['rhs_41_d2'][m_i]
                if r_m is None: continue
                v = lv[c_i] - r_m
                if v > bv: bv = v
            if bv < min_pt_margin_d2:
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
        taus = [None] * n_gc
        lv = [None] * n_gc
        for c_i, gc, wm_i, r_max in uni_2d:
            tc, ts = gfb.choose_tau_sigma(gc, b, aux, hLb)
            taus[c_i] = (tc, ts)
            v = tsb.eval_cert_sigma_margin_d2(gc, wm_i, b, aux, hLb, tc, ts)
            if v > 0:
                stats['cert'] += 1; stats['cert1'] += 1
                return ('cert', u_m, rho_m, [(c_i, tc, ts)] * 41)
            lv[c_i] = v + r_max

        if len(uni_2d) < n_gc:
            for c_i, gc in enumerate(gcerts):
                if lv[c_i] is None:
                    tc, ts = gfb.choose_tau_sigma(gc, b, aux, hLb)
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
                        if v > 0: break
                if bv <= 0:
                    all_ok = False; n_fail += 1
                    if bv < wv: wv = bv; wm = m_i
                    if can_split: break
                else:
                    winners.append(bt)
            if all_ok:
                stats['cert'] += 1
                return ('cert', u_m, rho_m, winners)
        else:
            wm = 0; wv = -1; n_fail = 41

        if bdepth in (26, 34, 42):
            fp = find_any_feasible_pt(b, a_i, b_i)
            if fp is not None:
                pb, p_aux, p_hLb = fp
                p_nf, p_wm, p_wv = eval_pt_fail(pb, p_aux, p_hLb)
                if p_nf > 0:
                    raise RuntimeError(('low_margin_pt', pb, p_wm, p_wv, bdepth, stats['splits'], p_nf))

        if clamp_fuel > 0 and stats['splits'] < max_splits:
            cl_sp = try_clamp_split_v4(b, aux, a_i, b_i)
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
            fp = find_any_feasible_pt(b, a_i, b_i)
            pb_rep = fp[0] if fp is not None else b
            raise RuntimeError(('limit', pb_rep, wm, wv, bdepth, stats['splits'], n_fail))

        best_c = max(range(5), key=lambda c: weights[c] * (b[2*c + 1] - b[2*c]))
        lo_c, hi_c = b[2*best_c], b[2*best_c + 1]
        if hi_c - lo_c <= 1:
            raise RuntimeError(('atomic', b, wm, wv, bdepth, stats['splits'], n_fail))
        mid = 0 if (best_c == 4 and lo_c < -20000 and hi_c > 20000) else (lo_c + hi_c) // 2
        bl = list(b); bl[2*best_c + 1] = mid
        br = list(b); br[2*best_c] = mid
        stats['splits'] += 1
        if stats['splits'] % 50000 == 0:
            print(f"    [progress] splits={stats['splits']}, m_lo={b[0]}, max_d={stats['max_d']}", flush=True)
        return ('split', best_c, mid, rec(tuple(bl), bdepth + 1, 8), rec(tuple(br), bdepth + 1, 8))

    tree = rec(root_box, 0, 16)
    assert gfb.check_sigma_tree_py(tree, root_box, a_i, b_i, gcerts)
    return tree, stats

def pt_box_to_state_row(pb, a_v: float, b_v: float):
    M = 0.5 * (pb[0] + pb[1]) / D
    Elo = max(1e-6, 0.5 * (pb[2] + pb[3]) / D)
    hk = 0.5 * (pb[4] + pb[5]) / D
    pk = 0.5 * (pb[6] + pb[7]) / D
    sig = 0.5 * (pb[8] + pb[9]) / D
    Phik = (2.0 * hk + a_v + b_v + sig) / (M * M)
    num = 5.0 * (M*M - 1.0) * (5.0*M*M + 32.0*M + 5.0)
    den = 6.0 * (M**4 + 16.0*(M**3) + 36.0*(M**2) + 16.0*M + 1.0)
    Ebud = max(0.0, 2.0 * (0.307370 - (num/den)**2))
    Ehi = max(0.0, Ebud - Elo - pk*pk)
    return np.array([[M, Elo, Ehi, pk, hk, Phik]], dtype=np.float64)

if __name__ == '__main__':
    t0_all = time.time()
    # Reload fresh ITEM_CACHE including any newly built certs!
    gfb.ITEM_CACHE = pickle.load(open('/tmp/cert_item_cache_w1e4a.pkl', 'rb'))
    dat = pickle.load(open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb'))
    pos_A = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 1.0, 0.0, 0.0)[3]
    pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]
    rng = np.random.default_rng(20261219)

    print("=== Step 1: Branch A2 (a=1, b=1) ===", flush=True)
    certs_A2 = [gfb.cached_build_2d(es2.quantize_cert(e[1], pos_A), 1, 1) for e in dat['A']]
    seen_A2 = {id(it) for it in certs_A2}
    for k_c, it_c in list(gfb.ITEM_CACHE.items()):
        if k_c[0] == '2D' and k_c[2] == 1 and k_c[3] == 1 and id(it_c) not in seen_A2:
            certs_A2.append(it_c); seen_A2.add(id(it_c))
    # Order certs_A2 by coverage on SA so the fast-path hits on cert 0 or cert 1 95% of the time!!
    cov_counts = [int(np.sum(np.min(gfb.state_margs_of_item(bu.SA, 1.0, 1.0, it), axis=0) > 0.02)) for it in certs_A2]
    certs_A2 = [certs_A2[i] for i in np.argsort(-np.array(cov_counts))]
    print(f"  Loaded & frequency-sorted {len(certs_A2)} cached 2D A2 certs (top cov={max(cov_counts)}/{len(bu.SA)})!", flush=True)

    root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    for rnd in range(15):
        try:
            tree_A2, stats_A2 = build_sigma_kdtree_v4(root_A2, 1, 1, [c['gcert_sig'] for c in certs_A2], min_pt_margin_d2=2_000_000_000)
            print(f"*** BRANCH A2 CERTIFIED & VERIFIED! certs={len(certs_A2)}, stats={stats_A2}, t={time.time()-t0_all:.1f}s ***", flush=True)
            certs_A2, tree_A2 = gfb.prune_unused_from_tree(tree_A2, certs_A2, root_A2, 1, 1)
            print(f"  Pruned A2 to {len(certs_A2)} active certs!", flush=True)
            pickle.dump((certs_A2, tree_A2, stats_A2), open('/tmp/certified_A2_cache_w1e4a.pkl', 'wb'))
            break
        except RuntimeError as ex:
            tag, pb, bad_m, bad_v, bad_d, bad_sp, n_fail = ex.args[0]
            print(f"  [A2 CEGIS {rnd}] {tag} d={bad_d} sp={bad_sp} nf={n_fail} pt={pb[::2]} mode={bu.labels[bad_m]} v={bad_v/D2:+.6f}", flush=True)
            st_row = pt_box_to_state_row(pb, 1.0, 1.0)
            c_raw = bu.opt_cert_for_modes(st_row, 1.0, 1.0, 0, np.arange(41), rng)
            certs_A2.append(gfb.cached_build_2d(es2.quantize_cert(c_raw, pos_A), 1, 1))

    print("=== Step 2: Branch B (a=1, b=0) ===", flush=True)
    fl_margs_B = [pol.eval_entry_margins(bu.SB, 1.0, 0.0, e) for e in dat['B']]
    cb_fl = np.max(np.stack(fl_margs_B, axis=0), axis=0)
    rem = list(range(len(dat['B']))); keep_fl = []; cur_fl = np.full_like(cb_fl, -1e9)
    thr_fl = min(0.0020, float(np.min(cb_fl)) - 1e-5)
    while float(np.min(cur_fl)) < thr_fl and rem:
        bj = max(rem, key=lambda j: (
            -int(np.sum(np.maximum(cur_fl, fl_margs_B[j]) < thr_fl)),
            float(np.min(np.maximum(cur_fl, fl_margs_B[j])))
        ))
        keep_fl.append(bj); rem.remove(bj); cur_fl = np.maximum(cur_fl, fl_margs_B[bj])
    certs_B = []
    for j in keep_fl:
        e = dat['B'][j]
        it = gfb.cached_build_2d(es2.quantize_cert(e[1], pos_B), 1, 0) if e[0] == '2D' else gfb.cached_build_1d(es2.quantize_cert(e[2], pos_B), e[1], 1, 0)
        certs_B.append(it)
    seen_B = {id(it) for it in certs_B}
    for k_c, it_c in list(gfb.ITEM_CACHE.items()):
        if k_c[2] == 1 and k_c[3] == 0 and id(it_c) not in seen_B:
            certs_B.append(it_c); seen_B.add(id(it_c))
    # Put highest-coverage 2D certs FIRST so 95% of leaves hit on cert 0 or 1!
    cov_B = [int(np.sum(np.min(gfb.state_margs_of_item(bu.SB, 1.0, 0.0, it), axis=0) > 0.005)) if all(x is not None for x in it['gcert_sig']['rhs_41_d2']) else -1 for it in certs_B]
    certs_B = [certs_B[i] for i in np.argsort(-np.array(cov_B))]
    print(f"  Loaded & frequency-sorted {len(certs_B)} B certs!", flush=True)

    root_B = (1_280_776, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    for rnd in range(25):
        try:
            tree_B, stats_B = build_sigma_kdtree_v4(root_B, 1, 0, [c['gcert_sig'] for c in certs_B], min_pt_margin_d2=1_000_000_000, max_splits=450000)
            print(f"*** BRANCH B CERTIFIED & VERIFIED! certs={len(certs_B)}, stats={stats_B}, t={time.time()-t0_all:.1f}s ***", flush=True)
            certs_B, tree_B = gfb.prune_unused_from_tree(tree_B, certs_B, root_B, 1, 0)
            print(f"  Pruned B to {len(certs_B)} active certs!", flush=True)
            break
        except RuntimeError as ex:
            tag, pb, bad_m, bad_v, bad_d, bad_sp, n_fail = ex.args[0]
            print(f"  [B CEGIS {rnd}] {tag} d={bad_d} sp={bad_sp} nf={n_fail} pt={pb[::2]} mode={bu.labels[bad_m]} v={bad_v/D2:+.6f}", flush=True)
            st_row = pt_box_to_state_row(pb, 1.0, 0.0)
            if bad_m == 0 or n_fail >= 4:
                c_raw = bu.opt_cert_for_modes(st_row, 1.0, 0.0, 0, np.arange(41) if n_fail >= 4 else np.array([0]), rng)
                certs_B.append(gfb.cached_build_2d(es2.quantize_cert(c_raw, pos_B), 1, 0))
            else:
                c_raw = pol.opt_1d_orbit72(st_row, 1.0, 0.0, 0, bad_m, rng)
                qc = es2.quantize_cert(c_raw, pos_B)
                certs_B.append(gfb.cached_build_1d(qc, bad_m, 1, 0))
                pm, qm, a0m, b0m = bu.labels[bad_m]
                m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
                if m_part != bad_m:
                    certs_B.append(gfb.cached_build_1d(qc, m_part, 1, 0))

    with open('/tmp/final_verified_bundle_w1e4a.pkl', 'wb') as f:
        pickle.dump({
            'certs_A2': certs_A2, 'tree_A2': tree_A2, 'root_A2': root_A2, 'stats_A2': stats_A2,
            'certs_B': certs_B, 'tree_B': tree_B, 'root_B': root_B, 'stats_B': stats_B
        }, f)
    print(f"SAVED /tmp/final_verified_bundle_w1e4a.pkl! Total elapsed={time.time()-t0_all:.1f}s", flush=True)
