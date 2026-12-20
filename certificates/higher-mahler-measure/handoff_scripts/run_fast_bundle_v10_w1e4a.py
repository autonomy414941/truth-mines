import math, os, pickle, time, sys
import numpy as np

sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import polish_1d_and_export_lean_w1e4a as pol
import exact_s2_builder_w1e4a as es2
import build_complete_verified_bundle_w1e4a as bcv
import test_sigma_boxtree_w1e4a as tsb
import generate_final_lean_bundle_w1e4a as gfb
import run_fast_bundle_v4_w1e4a as v4
import run_fast_bundle_v8_w1e4a as v8

D = tsb.D
D2 = tsb.D2

def cached_build_1d_v2(qcert, mode_m: int, a_i: int, b_i: int):
    key = ('1Dv2', mode_m, a_i, b_i, qcert[0], qcert[1], qcert[2], tuple(qcert[3]), tuple(qcert[4]), qcert[5], qcert[6])
    if key in gfb.ITEM_CACHE:
        print(f"  [cache hit 1Dv2 mode {bu.labels[mode_m]}]", flush=True)
        return gfb.ITEM_CACHE[key]
    it = bcv.build_certified_1d(qcert, mode_m, a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    gfb.ITEM_CACHE[key] = it
    pickle.dump(gfb.ITEM_CACHE, open('/tmp/cert_item_cache_w1e4a.pkl', 'wb'))
    return it

if __name__ == '__main__':
    t0 = time.time()
    gfb.ITEM_CACHE = pickle.load(open('/tmp/cert_item_cache_w1e4a.pkl', 'rb'))
    dat = pickle.load(open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb'))
    pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]
    rng = np.random.default_rng(20261225)

    root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    certs_A2, tree_A2, stats_A2 = pickle.load(open('/tmp/certified_A2_cache_w1e4a.pkl', 'rb'))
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

    # Pre-seed the known (4, 1, 0, 1) / (4, 1, 1, 1) pocket at m=1.449 right away!
    pt_seed = (1449073, 1449073, 113679, 113679, -496545, -496545, -250002, -250002, -227550, -227550)
    st_seed = v4.pt_box_to_state_row(pt_seed, 1.0, 0.0)
    m_seed = bu.labels.index((4, 1, 0, 1))
    qc_seed = es2.quantize_cert(pol.opt_1d_orbit72(st_seed, 1.0, 0.0, 0, m_seed, rng), pos_B)
    certs_B.append(cached_build_1d_v2(qc_seed, m_seed, 1, 0))
    certs_B.append(cached_build_1d_v2(qc_seed, bu.labels.index((4, 1, 1, 1)), 1, 0))

    cov_B = [int(np.sum(np.min(gfb.state_margs_of_item(bu.SB, 1.0, 0.0, it), axis=0) > 0.005)) if all(x is not None for x in it['gcert_sig']['rhs_41_d2']) else -1 for it in certs_B]
    certs_B = [certs_B[i] for i in np.argsort(-np.array(cov_B))]
    print(f"Loaded & frequency-sorted {len(certs_B)} B certs!", flush=True)

    root_B = (1_280_776, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    for rnd in range(25):
        try:
            tree_B, stats_B = v8.build_sigma_kdtree_v8(
                root_B, 1, 0, [c['gcert_sig'] for c in certs_B],
                min_pt_margin_d2=800_000_000, max_depth=72, max_splits=300000
            )
            print(f"*** BRANCH B CERTIFIED & VERIFIED! certs={len(certs_B)}, stats={stats_B}, t={time.time()-t0:.1f}s ***", flush=True)
            certs_B, tree_B = gfb.prune_unused_from_tree(tree_B, certs_B, root_B, 1, 0)
            print(f"Pruned B to {len(certs_B)} active certs!", flush=True)
            break
        except RuntimeError as ex:
            tag, pb, bad_m, bad_v, bad_d, bad_sp, n_fail = ex.args[0]
            print(f"  [B CEGIS {rnd}] {tag} d={bad_d} sp={bad_sp} nf={n_fail} pt={pb[::2]} mode={bu.labels[bad_m]} v={bad_v/D2:+.6f}", flush=True)
            st_row = v4.pt_box_to_state_row(pb, 1.0, 0.0)
            if bad_m == 0 or n_fail >= 6:
                c_raw = bu.opt_cert_for_modes(st_row, 1.0, 0.0, 0, np.arange(41) if n_fail >= 6 else np.array([0]), rng)
                certs_B.append(gfb.cached_build_2d(es2.quantize_cert(c_raw, pos_B), 1, 0))
            else:
                c_raw = pol.opt_1d_orbit72(st_row, 1.0, 0.0, 0, bad_m, rng)
                qc = es2.quantize_cert(c_raw, pos_B)
                certs_B.append(cached_build_1d_v2(qc, bad_m, 1, 0))
                pm, qm, a0m, b0m = bu.labels[bad_m]
                m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
                if m_part != bad_m:
                    certs_B.append(cached_build_1d_v2(qc, m_part, 1, 0))

    with open('/tmp/final_verified_bundle_w1e4a.pkl', 'wb') as f:
        pickle.dump({
            'certs_A2': certs_A2, 'tree_A2': tree_A2, 'root_A2': root_A2, 'stats_A2': stats_A2,
            'certs_B': certs_B, 'tree_B': tree_B, 'root_B': root_B, 'stats_B': stats_B,
        }, f)
    print(f"=== SAVED /tmp/final_verified_bundle_w1e4a.pkl (A2={len(certs_A2)}, B={len(certs_B)}) ===", flush=True)
