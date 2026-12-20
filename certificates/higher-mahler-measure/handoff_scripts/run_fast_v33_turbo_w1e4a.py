import math, os, pickle, signal, time, sys, inspect as _inspect
from concurrent.futures import ProcessPoolExecutor
import numpy as np

sys.setrecursionlimit(max(25000, sys.getrecursionlimit()))
sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import polish_1d_and_export_lean_w1e4a as pol
import exact_s2_builder_w1e4a as es2
import build_complete_verified_bundle_w1e4a as bcv
import test_sigma_boxtree_w1e4a as tsb
import generate_final_lean_bundle_w1e4a as gfb
import run_fast_bundle_v4_w1e4a as v4
import run_fast_v30_w1e4a as v30
import export_cert_modules_w1e4a as ecm

D = tsb.D
D2 = tsb.D2

_src_bm_lift = (_inspect.getsource(bcv.burer_monteiro_sos)
                .replace("J_rank = min(M, 20 if M <= 160 else (26 if M <= 320 else 36))",
                         "J_rank = min(M, 28 if M <= 160 else (40 if M <= 320 else 60))")
                .replace("maxiter = 550 if M <= 320 else 720",
                         "maxiter = 850 if M <= 320 else 1700"))
_ns_bcv_lift = dict(bcv.__dict__)
exec(_src_bm_lift, _ns_bcv_lift)

_src_lift_hi = _inspect.getsource(v30.build_1d_from_2d_opt).replace("bcv.burer_monteiro_sos", "_bm_lift_hi")
_ns_v30_lift = dict(v30.__dict__)
_ns_v30_lift['_bm_lift_hi'] = _ns_bcv_lift['burer_monteiro_sos']
exec(_src_lift_hi, _ns_v30_lift)
build_1d_lift_hi = _ns_v30_lift['build_1d_from_2d_opt']

def _worker_lift_hi(args):
    qc, mode_m, a_i, b_i = args
    it = build_1d_lift_hi(qc, int(mode_m), a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    ecm.exact_grouped_cert_lean(it, a_i, b_i)
    return it

def build_sigma_kdtree_fast(root_box, a_i: int, b_i: int, certs_B: list, pos_B, rng):
    weights = [4.5, 2.2, 2.8, 2.2, 1.05]
    stats = {'infeasible': 0, 'infeasible_tan': 0, 'cert': 0, 'cert1': 0, 'splits': 0, 'max_d': 0, 'inplace_certs': 0}
    gcerts = [c['gcert_sig'] for c in certs_B]
    uni_2d = []
    mode_1d = [[] for _ in range(41)]
    for c_i, gc in enumerate(gcerts):
        rh = gc['rhs_41_d2']
        if all(x is not None for x in rh):
            wm_i = max(range(41), key=lambda m: rh[m])
            uni_2d.append((c_i, gc, wm_i, rh[wm_i]))
        else:
            for m_i, r_m in enumerate(rh):
                if r_m is not None:
                    mode_1d[m_i].append((c_i, gc, r_m))
    for m_i in range(41):
        mode_1d[m_i].sort(key=lambda x: x[2])

    def append_for_pt(pb, tag_msg: str, bdepth: int, bad_m: int, bad_v: int):
        st_row = v4.pt_box_to_state_row(pb, float(a_i), float(b_i))
        if bad_m > 0:
            pm, qm, a0m, b0m = bu.labels[bad_m]
            m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
            m_pair = [bad_m] if m_part == bad_m else [bad_m, m_part]
            if qm >= 3:
                print(f"  [V33 INPLACE {stats['inplace_certs']} | {tag_msg} 1D_LIFT_HI] d={bdepth} sp={stats['splits']} pt={pb[::2]} mode={bu.labels[bad_m]} pair={m_pair} v={bad_v/D2:+.6f}", flush=True)
                c_raw = bu.opt_cert_for_modes(st_row, float(a_i), float(b_i), 0, np.array(m_pair), rng)
                qc = es2.quantize_cert(c_raw, pos_B)
                for m_use in m_pair:
                    it_new = _worker_lift_hi((qc, m_use, a_i, b_i))
                    c_new = len(certs_B); certs_B.append(it_new); gc_new = it_new['gcert_sig']; gcerts.append(gc_new)
                    mode_1d[m_use].insert(0, (c_new, gc_new, gc_new['rhs_41_d2'][m_use]))
            else:
                print(f"  [V33 INPLACE {stats['inplace_certs']} | {tag_msg} 1D_HI] d={bdepth} sp={stats['splits']} pt={pb[::2]} mode={bu.labels[bad_m]} pair={m_pair} v={bad_v/D2:+.6f}", flush=True)
                c_raw = pol.opt_1d_orbit72(st_row, float(a_i), float(b_i), 0, bad_m, rng)
                qc = es2.quantize_cert(c_raw, pos_B)
                for m_use in m_pair:
                    it_new = v30.build_certified_1d_hi(qc, m_use, a_i, b_i)
                    it_new['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it_new['qcert']), a_i, b_i, it_new['gcert']['rhs_41_d2'])
                    ecm.exact_grouped_cert_lean(it_new, a_i, b_i)
                    c_new = len(certs_B); certs_B.append(it_new); gc_new = it_new['gcert_sig']; gcerts.append(gc_new)
                    mode_1d[m_use].insert(0, (c_new, gc_new, gc_new['rhs_41_d2'][m_use]))
            stats['inplace_certs'] += 1
        else:
            print(f"  [V33 INPLACE {stats['inplace_certs']} | {tag_msg} 2D_HI] d={bdepth} sp={stats['splits']} pt={pb[::2]} mode=gen v={bad_v/D2:+.6f}", flush=True)
            c_raw = bu.opt_cert_for_modes(st_row, float(a_i), float(b_i), 0, np.array([0]), rng)
            it_new = v30.build_certified_2d_hi(es2.quantize_cert(c_raw, pos_B), a_i, b_i)
            it_new['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it_new['qcert']), a_i, b_i, it_new['gcert']['rhs_41_d2'])
            ecm.exact_grouped_cert_lean(it_new, a_i, b_i)
            c_new = len(certs_B); certs_B.append(it_new); gc_new = it_new['gcert_sig']; gcerts.append(gc_new)
            rh = gc_new['rhs_41_d2']; wm_i = max(range(41), key=lambda m: rh[m])
            uni_2d.insert(0, (c_new, gc_new, wm_i, rh[wm_i]))
            stats['inplace_certs'] += 1

    def box_mid_pt(b):
        pts = []
        for c in range(5):
            mc = (b[2*c] + b[2*c + 1]) // 2
            pts.extend([mc, mc + 1])
        return tuple(pts)

    synth_depth = 84
    max_depth = 128
    max_splits = 2500000

    def rec(b, bdepth, clamp_fuel, local_synths=0):
        if bdepth > stats['max_d']:
            stats['max_d'] = bdepth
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
        n_gc = len(gcerts)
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

        can_split = (bdepth < max_depth and stats['splits'] < max_splits)
        winners = []; all_ok = True; wv = 10**18; wm = 0
        for m_i in range(41):
            bv = -10**18; bt = None
            for c_i, gc, _, _ in uni_2d:
                v = lv[c_i] - gc['rhs_41_d2'][m_i]
                if v > bv:
                    bv = v; bt = (c_i, taus[c_i][0], taus[c_i][1])
                    if v > 0:
                        break
            if bv <= 0:
                for c_i, gc, _ in mode_1d[m_i]:
                    tc, ts = gfb.choose_tau_sigma(gc, b, aux, hLb)
                    v = tsb.eval_cert_sigma_margin_d2(gc, m_i, b, aux, hLb, tc, ts)
                    if v > bv:
                        bv = v; bt = (c_i, tc, ts)
                        if v > 0:
                            break
            if bv <= 0:
                all_ok = False
                if bv < wv:
                    wv = bv; wm = m_i
                if can_split and bdepth < synth_depth:
                    break
            else:
                winners.append(bt)
        if all_ok:
            stats['cert'] += 1
            return ('cert', u_m, rho_m, winners)

        if bdepth in (synth_depth, synth_depth + 12, synth_depth + 24) and local_synths == 0:
            fp = v4.find_any_feasible_pt(b, a_i, b_i)
            pb_rep = fp[0] if fp is not None else box_mid_pt(b)
            append_for_pt(pb_rep, "deep_box", bdepth, wm, wv)
            return rec(b, bdepth, clamp_fuel, local_synths + 1)

        if clamp_fuel > 0 and stats['splits'] < max_splits:
            cl_sp = v4.try_clamp_split_v4(b, aux, a_i, b_i)
            if cl_sp is not None:
                coord, mid, side, dead_leaf = cl_sp
                if dead_leaf[0] == 'infeasible':
                    stats['infeasible'] += 1
                else:
                    stats['infeasible_tan'] += 1
                stats['splits'] += 1
                if side == 'left':
                    br = list(b); br[2*coord] = mid
                    return ('split', coord, mid, dead_leaf, rec(tuple(br), bdepth, clamp_fuel - 1, local_synths))
                else:
                    bl = list(b); bl[2*coord + 1] = mid
                    return ('split', coord, mid, rec(tuple(bl), bdepth, clamp_fuel - 1, local_synths), dead_leaf)

        splittable = [c for c in range(5) if b[2*c + 1] - b[2*c] > 1]
        if (not splittable) or bdepth >= max_depth or stats['splits'] >= max_splits:
            if local_synths < 3:
                fp = v4.find_any_feasible_pt(b, a_i, b_i)
                pb_rep = fp[0] if fp is not None else box_mid_pt(b)
                append_for_pt(b if not splittable else pb_rep, "limit_rescue", bdepth, wm, wv)
                return rec(b, bdepth, clamp_fuel, local_synths + 1)
            raise RuntimeError(('unresolvable', b, wm, wv, bdepth, stats['splits']))

        best_c = max(splittable, key=lambda c: weights[c] * (b[2*c + 1] - b[2*c]))
        lo_c, hi_c = b[2*best_c], b[2*best_c + 1]
        mid = 0 if (best_c == 4 and lo_c < -20000 and hi_c > 20000) else (lo_c + hi_c) // 2
        bl = list(b); bl[2*best_c + 1] = mid
        br = list(b); br[2*best_c] = mid
        stats['splits'] += 1
        if stats['splits'] % 50000 == 0:
            print(f"    [v33 progress] splits={stats['splits']}, m_lo={b[0]}, max_d={stats['max_d']}, certs={len(certs_B)}", flush=True)
        return ('split', best_c, mid, rec(tuple(bl), bdepth + 1, 8, 0), rec(tuple(br), bdepth + 1, 8, 0))

    tree = rec(root_box, 0, 16, 0)
    assert gfb.check_sigma_tree_py(tree, root_box, a_i, b_i, [c['gcert_sig'] for c in certs_B])
    return tree, stats

if __name__ == '__main__':
    t0 = time.time()
    cache_ro = pickle.load(open('/tmp/cert_item_cache_w1e4a.pkl', 'rb'))
    dat = pickle.load(open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb'))
    pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]
    rng = np.random.default_rng(20261239)

    root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    certs_A2, tree_A2, stats_A2 = pickle.load(open('/tmp/certified_A2_cache_w1e4a.pkl', 'rb'))

    # Upgrade distinct representative 1D_LIFT qcerts with high-rank SOS (J_A=28, J_B=60):
    lift_by_mode = {}
    for k_c, it_c in cache_ro.items():
        if k_c[0] == '1D_LIFT' and k_c[2] == 1 and k_c[3] == 0:
            m_u = int(k_c[1])
            lift_by_mode.setdefault(m_u, []).append(it_c['qcert'])
    tasks = []
    for m_u, qlist in sorted(lift_by_mode.items()):
        # Keep representative qcerts across M slices for each 1D_LIFT mode
        if len(qlist) == 1:
            chosen = [qlist[0]]
        elif len(qlist) == 2:
            chosen = [qlist[0], qlist[1]]
        else:
            chosen = [qlist[0], qlist[1], qlist[-1]]
        for qc in chosen:
            tasks.append((qc, m_u, 1, 0))
    print(f"[v33] Upgrading {len(tasks)} representative 1D_LIFT certs across 3 cores...", flush=True)
    upgraded_items = []
    with ProcessPoolExecutor(max_workers=3) as ex:
        for it_up in ex.map(_worker_lift_hi, tasks):
            upgraded_items.append(it_up)
    print(f"[v33] Upgraded {len(upgraded_items)} 1D_LIFT_HI certs in {time.time()-t0:.1f}s!", flush=True)

    certs_B = []
    seen_sigs = set()
    def add_b_cert(it_c):
        gc = it_c['gcert_sig']
        if gc['a_i'] != 1 or gc['b_i'] != 0:
            return
        sig_key = (gc['pk0_u'], gc['ca0_u'], gc['cb0_u'], tuple(gc['rhs_41_d2']))
        if sig_key not in seen_sigs:
            certs_B.append(it_c)
            seen_sigs.add(sig_key)

    for it_up in upgraded_items:
        add_b_cert(it_up)

    for k_c, it_c in list(cache_ro.items()):
        if it_c['kind'] == '1D' and it_c.get('MW_th') == 23:
            continue
        if k_c[0] == '1D_HI' and k_c[1] in (22, 24):
            continue
        if it_c['gcert_sig']['a_i'] == 1 and it_c['gcert_sig']['b_i'] == 0:
            add_b_cert(it_c)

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
    for j in keep_fl:
        e = dat['B'][j]
        qc = es2.quantize_cert(e[1], pos_B) if e[0] == '2D' else es2.quantize_cert(e[2], pos_B)
        qk = ('2D' if e[0] == '2D' else '1D', 0 if e[0] == '2D' else int(e[1]), 1, 0, qc[0], qc[1], qc[2], tuple(qc[3]), tuple(qc[4]), qc[5], qc[6])
        if qk in cache_ro:
            add_b_cert(cache_ro[qk])

    cov_B = [
        int(np.sum(np.min(gfb.state_margs_of_item(bu.SB, 1.0, 0.0, it), axis=0) > 0.005))
        if all(x is not None for x in it['gcert_sig']['rhs_41_d2']) else -1
        for it in certs_B
    ]
    certs_B = [certs_B[i] for i in np.argsort(-np.array(cov_B))]
    print(f"[v33] Starting pure-integer K-d tree with {len(certs_B)} certs at t={time.time()-t0:.1f}s...", flush=True)

    root_B = (1_280_776, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    tree_B, stats_B = build_sigma_kdtree_fast(root_B, 1, 0, certs_B, pos_B, rng)
    print(f"*** [v33] BRANCH B CERTIFIED & VERIFIED! certs={len(certs_B)}, stats={stats_B}, t={time.time()-t0:.1f}s ***", flush=True)
    certs_B, tree_B = gfb.prune_unused_from_tree(tree_B, certs_B, root_B, 1, 0)
    assert gfb.check_sigma_tree_py(tree_B, root_B, 1, 0, [c['gcert_sig'] for c in certs_B])
    print(f"[v33] Pruned B to {len(certs_B)} active certs!", flush=True)

    tmp_out = '/tmp/final_verified_bundle_v33_tmp_w1e4a.pkl'
    with open(tmp_out, 'wb') as f:
        pickle.dump({
            'certs_A2': certs_A2, 'tree_A2': tree_A2, 'root_A2': root_A2, 'stats_A2': stats_A2,
            'certs_B': certs_B, 'tree_B': tree_B, 'root_B': root_B, 'stats_B': stats_B,
        }, f)
    os.replace(tmp_out, '/tmp/final_verified_bundle_w1e4a.pkl')
    print(f"=== [v33] SAVED /tmp/final_verified_bundle_w1e4a.pkl (A2={len(certs_A2)}, B={len(certs_B)}) ===", flush=True)
    try:
        os.kill(1303297, signal.SIGTERM)
        print("[v33] Signaled v30 (PID 1303297) after verified bundle write so PID 1303299 proceeds!", flush=True)
    except ProcessLookupError:
        pass
