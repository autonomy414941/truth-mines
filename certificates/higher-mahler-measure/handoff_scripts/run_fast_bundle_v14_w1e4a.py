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

def build_2d_noclash(qcert, a_i: int, b_i: int, cache_ro: dict):
    key = ('2D', a_i, b_i, qcert[0], qcert[1], qcert[2], tuple(qcert[3]), tuple(qcert[4]), qcert[5], qcert[6])
    if key in cache_ro:
        return cache_ro[key]
    it = bcv.build_certified_2d(qcert, a_i, b_i)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), a_i, b_i, it['gcert']['rhs_41_d2'])
    cache_ro[key] = it
    return it

def pt_box_to_cloud(pb, a_v: float, b_v: float, rng, n_pts=28):
    rows = [v4.pt_box_to_state_row(pb, a_v, b_v)[0]]
    c_m = 0.5 * (pb[0] + pb[1])
    c_e = 0.5 * (pb[2] + pb[3])
    c_h = 0.5 * (pb[4] + pb[5])
    c_p = 0.5 * (pb[6] + pb[7])
    c_s = 0.5 * (pb[8] + pb[9])
    radii = (14000, 12000, 14000, 20000, 18000)
    for _ in range(n_pts * 3):
        if len(rows) >= n_pts:
            break
        dm, de, dh, dp, ds = [rng.uniform(-r, r) for r in radii]
        m_v = int(np.clip(c_m + dm, 1_280_777, 1_618_034))
        e_v = int(np.clip(c_e + de, 10, 614_739))
        h_v = int(np.clip(c_h + dh, -2_099_999, 99_999))
        p_v = int(np.clip(c_p + dp, -999_999, 999_999))
        s_v = int(np.clip(c_s + ds, -1_618_099, 1_618_099))
        sub = (m_v, m_v + 1, e_v, e_v + 1, h_v, h_v + 1, p_v, p_v + 1, s_v, s_v + 1)
        r_sub, _ = tsb.box_aux_sigma(sub, int(a_v), int(b_v))
        if r_sub is None:
            rows.append(v4.pt_box_to_state_row(sub, a_v, b_v)[0])
    return np.array(rows, dtype=np.float64)

if __name__ == '__main__':
    t0 = time.time()
    cache_ro = pickle.load(open('/tmp/cert_item_cache_w1e4a.pkl', 'rb'))
    gfb.ITEM_CACHE = cache_ro
    dat = pickle.load(open('/tmp/unified_sos_certs_w1e4a.pkl', 'rb'))
    pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]
    rng = np.random.default_rng(20261229)

    root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    certs_A2, tree_A2, stats_A2 = pickle.load(open('/tmp/certified_A2_cache_w1e4a.pkl', 'rb'))
    print(f"[v14] Loaded verified A2: {len(certs_A2)} certs ({time.time()-t0:.2f}s)", flush=True)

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
    seen_sigs = set()
    def add_b_cert(it_c):
        rh = it_c['gcert_sig']['rhs_41_d2']
        sig_key = (it_c['gcert_sig']['pk0_u'], it_c['gcert_sig']['ca0_u'], tuple(rh))
        if sig_key not in seen_sigs:
            certs_B.append(it_c)
            seen_sigs.add(sig_key)

    for j in keep_fl:
        e = dat['B'][j]
        qc = es2.quantize_cert(e[1], pos_B) if e[0] == '2D' else es2.quantize_cert(e[2], pos_B)
        if e[0] == '2D':
            add_b_cert(build_2d_noclash(qc, 1, 0, cache_ro))
        else:
            key1 = ('1D', e[1], 1, 0, qc[0], qc[1], qc[2], tuple(qc[3]), tuple(qc[4]), qc[5], qc[6])
            if key1 in cache_ro:
                add_b_cert(cache_ro[key1])

    for k_c, it_c in list(cache_ro.items()):
        if len(k_c) >= 4 and (
            (k_c[0] == '2D' and k_c[1] == 1 and k_c[2] == 0) or
            (k_c[0] in ('1D', '1Dv2') and k_c[2] == 1 and k_c[3] == 0)
        ):
            add_b_cert(it_c)

    cov_B = [
        int(np.sum(np.min(gfb.state_margs_of_item(bu.SB, 1.0, 0.0, it), axis=0) > 0.005))
        if all(x is not None for x in it['gcert_sig']['rhs_41_d2']) else -1
        for it in certs_B
    ]
    certs_B = [certs_B[i] for i in np.argsort(-np.array(cov_B))]
    print(f"[v14] Loaded {len(certs_B)} tight B certs (filtered out loose >0.87 1D certs)!", flush=True)

    # Immediately synthesize one 28-point cloud 2D cert over the remaining (1427008, 38421, -411407, -312654, -202263) pocket:
    pocket_pb = (1427008, 1427009, 38421, 38422, -411407, -411406, -312654, -312653, -202263, -202262)
    st_cloud = pt_box_to_cloud(pocket_pb, 1.0, 0.0, rng, n_pts=28)
    print(f"[v14] Optimizing cloud 2D cert on {len(st_cloud)} neighborhood points...", flush=True)
    c_raw0 = bu.opt_cert_for_modes(st_cloud, 1.0, 0.0, 0, np.arange(41), rng)
    certs_B.insert(0, build_2d_noclash(es2.quantize_cert(c_raw0, pos_B), 1, 0, cache_ro))

    root_B = (1_280_776, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
    for rnd in range(15):
        try:
            tree_B, stats_B = v8.build_sigma_kdtree_v8(
                root_B, 1, 0, [c['gcert_sig'] for c in certs_B],
                min_pt_margin_d2=1, max_depth=76, max_splits=350000
            )
            print(f"*** [v14] BRANCH B CERTIFIED & VERIFIED! certs={len(certs_B)}, stats={stats_B}, t={time.time()-t0:.1f}s ***", flush=True)
            certs_B, tree_B = gfb.prune_unused_from_tree(tree_B, certs_B, root_B, 1, 0)
            print(f"[v14] Pruned B to {len(certs_B)} active certs!", flush=True)
            break
        except RuntimeError as ex:
            tag, pb, bad_m, bad_v, bad_d, bad_sp, n_fail = ex.args[0]
            print(f"  [v14 CEGIS {rnd}] {tag} d={bad_d} sp={bad_sp} nf={n_fail} pt={pb[::2]} mode={bu.labels[bad_m]} v={bad_v/D2:+.6f}", flush=True)
            st_cloud = pt_box_to_cloud(pb, 1.0, 0.0, rng, n_pts=28)
            c_raw = bu.opt_cert_for_modes(st_cloud, 1.0, 0.0, 0, np.arange(41), rng)
            certs_B.insert(0, build_2d_noclash(es2.quantize_cert(c_raw, pos_B), 1, 0, cache_ro))

    tmp_out = '/tmp/final_verified_bundle_v14_w1e4a.pkl'
    with open(tmp_out, 'wb') as f:
        pickle.dump({
            'certs_A2': certs_A2, 'tree_A2': tree_A2, 'root_A2': root_A2, 'stats_A2': stats_A2,
            'certs_B': certs_B, 'tree_B': tree_B, 'root_B': root_B, 'stats_B': stats_B,
        }, f)
    os.replace(tmp_out, '/tmp/final_verified_bundle_w1e4a.pkl')
    print(f"=== [v14] SAVED /tmp/final_verified_bundle_w1e4a.pkl (A2={len(certs_A2)}, B={len(certs_B)}) ===", flush=True)
