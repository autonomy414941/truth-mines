import math, os, pickle, signal, time, sys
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

def build_2d_mem(qcert, a_i: int, b_i: int, cache_ro: dict):
    qkey = ('2D', 0, a_i, b_i, qcert[0], qcert[1], qcert[2], tuple(qcert[3]), tuple(qcert[4]), qcert[5], qcert[6])
    if qkey in cache_ro:
        return cache_ro[qkey]
    it = bcv.build_certified_2d(qcert, a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    cache_ro[qkey] = it
    return it

if __name__ == '__main__':
    t0 = time.time()
    cache_ro = pickle.load(open('/tmp/cert_item_cache_w1e4a.pkl', 'rb'))
    dat = pickle.load(open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb'))
    pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]
    rng = np.random.default_rng(20261231)
    by_qcert = cache_ro

    root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    certs_A2, tree_A2, stats_A2 = pickle.load(open('/tmp/certified_A2_cache_w1e4a.pkl', 'rb'))
    print(f"[v15] Loaded verified A2: {len(certs_A2)} certs ({time.time()-t0:.2f}s)", flush=True)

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

    # 1. Include all 30 cached 2D certs for Branch B (including CEGIS 0..15):
    for it_c in cache_ro.values():
        if it_c['kind'] == '2D' and it_c['gcert_sig']['a_i'] == 1 and it_c['gcert_sig']['b_i'] == 0:
            add_b_cert(it_c)

    # 2. Include all keep_fl certs from unified_sos_certs_w1e4a.pkl:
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
        if e[0] == '2D':
            add_b_cert(build_2d_mem(qc, 1, 0, by_qcert))
        else:
            qk = ('1D', int(e[1]), 1, 0, qc[0], qc[1], qc[2], tuple(qc[3]), tuple(qc[4]), qc[5], qc[6])
            if qk in by_qcert:
                add_b_cert(by_qcert[qk])

    # 3. Also include tight cached 1D certs (p0 < 0.885), skipping loose p0 ~ 0.95 1D certs:
    for it_c in cache_ro.values():
        if it_c['kind'] == '1D' and it_c['gcert_sig']['a_i'] == 1 and it_c['gcert_sig']['b_i'] == 0:
            if float(it_c['p0_s2']) / (144.0 * 1e8) < 0.885:
                add_b_cert(it_c)

    n_2d = sum(1 for c in certs_B if c['kind'] == '2D')
    n_1d = sum(1 for c in certs_B if c['kind'] == '1D')
    cov_B = [
        int(np.sum(np.min(gfb.state_margs_of_item(bu.SB, 1.0, 0.0, it), axis=0) > 0.005))
        if all(x is not None for x in it['gcert_sig']['rhs_41_d2']) else -1
        for it in certs_B
    ]
    certs_B = [certs_B[i] for i in np.argsort(-np.array(cov_B))]
    print(f"[v15] Loaded {len(certs_B)} tight B certs ({n_2d} 2D + {n_1d} tight 1D)!", flush=True)

    # 4. Synthesize targeted 2-mode 2D cert specifically for (6, 1, 0, 0) & (6, 1, 1, 0) on the pocket:
    pockets = [
        (1427996, 1427997, 35718, 35719, -411323, -411322, -324250, -324249, -202263, -202262),
        (1427008, 1427009, 38421, 38422, -411407, -411406, -312654, -312653, -202263, -202262),
        (1428284, 1428285, 40521, 40522, -412073, -412072, -312531, -312530, -202263, -202262),
    ]
    st_pock = np.vstack([v4.pt_box_to_state_row(pb, 1.0, 0.0) for pb in pockets])
    m6_a = bu.labels.index((6, 1, 0, 0))
    m6_b = bu.labels.index((6, 1, 1, 0))
    modes_6 = np.array([m6_a, m6_b])
    print(f"[v15] Optimizing targeted 2D cert for modes (6, 1, *, 0) on 3 pocket points...", flush=True)
    c_raw6 = bu.opt_cert_for_modes(st_pock, 1.0, 0.0, 0, modes_6, rng)
    it6 = build_2d_mem(es2.quantize_cert(c_raw6, pos_B), 1, 0, by_qcert)
    certs_B.append(it6)
    print(f"[v15] Added targeted (6,1) 2D cert: rhs_m6={it6['gcert_sig']['rhs_41_d2'][m6_a]/D2:.6f}", flush=True)

    root_B = (1_280_776, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    for rnd in range(15):
        try:
            tree_B, stats_B = v8.build_sigma_kdtree_v8(
                root_B, 1, 0, [c['gcert_sig'] for c in certs_B],
                min_pt_margin_d2=1, max_depth=86, max_splits=350000
            )
            print(f"*** [v15] BRANCH B CERTIFIED & VERIFIED! certs={len(certs_B)}, stats={stats_B}, t={time.time()-t0:.1f}s ***", flush=True)
            certs_B, tree_B = gfb.prune_unused_from_tree(tree_B, certs_B, root_B, 1, 0)
            print(f"[v15] Pruned B to {len(certs_B)} active certs!", flush=True)
            break
        except RuntimeError as ex:
            tag, pb, bad_m, bad_v, bad_d, bad_sp, n_fail = ex.args[0]
            print(f"  [v15 CEGIS {rnd}] {tag} d={bad_d} sp={bad_sp} nf={n_fail} pt={pb[::2]} mode={bu.labels[bad_m]} v={bad_v/D2:+.6f}", flush=True)
            st_row = v4.pt_box_to_state_row(pb, 1.0, 0.0)
            if bad_m != 0 and n_fail <= 4:
                pm, qm, a0m, b0m = bu.labels[bad_m]
                m_part = bu.labels.index((pm, qm, (a0m + qm) % 2, (b0m + pm) % 2))
                modes_tgt = np.unique(np.array([bad_m, m_part]))
                c_raw = bu.opt_cert_for_modes(st_row, 1.0, 0.0, 0, modes_tgt, rng)
                certs_B.append(build_2d_mem(es2.quantize_cert(c_raw, pos_B), 1, 0, by_qcert))
            else:
                c_raw = bu.opt_cert_for_modes(st_row, 1.0, 0.0, 0, np.arange(41), rng)
                certs_B.insert(0, build_2d_mem(es2.quantize_cert(c_raw, pos_B), 1, 0, by_qcert))

    tmp_out = '/tmp/final_verified_bundle_v15_w1e4a.pkl'
    with open(tmp_out, 'wb') as f:
        pickle.dump({
            'certs_A2': certs_A2, 'tree_A2': tree_A2, 'root_A2': root_A2, 'stats_A2': stats_A2,
            'certs_B': certs_B, 'tree_B': tree_B, 'root_B': root_B, 'stats_B': stats_B,
        }, f)
    os.replace(tmp_out, '/tmp/final_verified_bundle_w1e4a.pkl')
    print(f"=== [v15] SAVED /tmp/final_verified_bundle_w1e4a.pkl (A2={len(certs_A2)}, B={len(certs_B)}) ===", flush=True)
    try:
        os.kill(1040917, signal.SIGKILL)
        print("[v15] Terminated paused v13 (PID 1040917) so auto_finish_b_and_build proceeds.", flush=True)
    except ProcessLookupError:
        pass
