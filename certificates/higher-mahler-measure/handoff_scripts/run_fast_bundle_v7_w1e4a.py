import math, os, pickle, time, sys
import numpy as np

sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import polish_1d_and_export_lean_w1e4a as pol
import exact_s2_builder_w1e4a as es2
import test_sigma_boxtree_w1e4a as tsb
import generate_final_lean_bundle_w1e4a as gfb
import run_fast_bundle_v4_w1e4a as v4

D = tsb.D
D2 = tsb.D2

def build_sigma_kdtree_v7(root_box, a_i: int, b_i: int, gcerts, min_pt_margin_d2=150_000_000, max_depth=68, max_splits=300000):
    weights = [4.5, 2.2, 2.8, 2.2, 1.05]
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

        if bdepth >= 26 and bdepth % 4 == 2:
            fp = v4.find_any_feasible_pt(b, a_i, b_i)
            if fp is not None:
                pb, p_aux, p_hLb = fp
                p_nf, p_wm, p_wv = eval_pt_fail(pb, p_aux, p_hLb)
                if p_nf > 0:
                    raise RuntimeError(('low_margin_pt', pb, p_wm, p_wv, bdepth, stats['splits'], p_nf))

        if clamp_fuel > 0 and stats['splits'] < max_splits:
            cl_sp = v4.try_clamp_split_v4(b, aux, a_i, b_i)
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
            fp = v4.find_any_feasible_pt(b, a_i, b_i)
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
        if stats['splits'] % 25000 == 0:
            print(f"    [progress] splits={stats['splits']}, m_lo={b[0]}, max_d={stats['max_d']}", flush=True)
        return ('split', best_c, mid, rec(tuple(bl), bdepth + 1, 8), rec(tuple(br), bdepth + 1, 8))

    tree = rec(root_box, 0, 16)
    assert gfb.check_sigma_tree_py(tree, root_box, a_i, b_i, gcerts)
    return tree, stats

t0 = time.time()
gfb.ITEM_CACHE = pickle.load(open('/tmp/cert_item_cache_w1e4a.pkl', 'rb'))
dat = pickle.load(open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb'))
pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]
rng = np.random.default_rng(20261221)

root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
certs_A2, tree_A2, stats_A2 = pickle.load(open('/tmp/certified_A2_cache_w1e4a.pkl', 'rb'))
assert gfb.check_sigma_tree_py(tree_A2, root_A2, 1, 1, [c['gcert_sig'] for c in certs_A2])
print(f"Loaded verified A2 from cache: {len(certs_A2)} certs, stats={stats_A2} ({time.time()-t0:.2f}s)", flush=True)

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
cov_B = [int(np.sum(np.min(gfb.state_margs_of_item(bu.SB, 1.0, 0.0, it), axis=0) > 0.005)) if all(x is not None for x in it['gcert_sig']['rhs_41_d2']) else -1 for it in certs_B]
certs_B = [certs_B[i] for i in np.argsort(-np.array(cov_B))]
print(f"Loaded & frequency-sorted {len(certs_B)} cached B certs!", flush=True)

root_B = (1_280_776, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
for rnd in range(30):
    try:
        tree_B, stats_B = build_sigma_kdtree_v7(
            root_B, 1, 0, [c['gcert_sig'] for c in certs_B],
            min_pt_margin_d2=150_000_000, max_depth=68, max_splits=300000
        )
        print(f"*** BRANCH B CERTIFIED & VERIFIED! certs={len(certs_B)}, stats={stats_B}, t={time.time()-t0:.1f}s ***", flush=True)
        certs_B, tree_B = gfb.prune_unused_from_tree(tree_B, certs_B, root_B, 1, 0)
        print(f"Pruned B to {len(certs_B)} active certs!", flush=True)
        break
    except RuntimeError as ex:
        tag, pb, bad_m, bad_v, bad_d, bad_sp, n_fail = ex.args[0]
        print(f"  [B CEGIS {rnd}] {tag} d={bad_d} sp={bad_sp} nf={n_fail} pt={pb[::2]} mode={bu.labels[bad_m]} v={bad_v/D2:+.6f}", flush=True)
        st_row = v4.pt_box_to_state_row(pb, 1.0, 0.0)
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
        'certs_B': certs_B, 'tree_B': tree_B, 'root_B': root_B, 'stats_B': stats_B,
    }, f)
print(f"=== SAVED /tmp/final_verified_bundle_w1e4a.pkl (A2={len(certs_A2)}, B={len(certs_B)}) ===", flush=True)
