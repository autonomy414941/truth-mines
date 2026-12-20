import sys, pickle, time, inspect as _inspect
import numpy as np
sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import polish_1d_and_export_lean_w1e4a as pol
import exact_s2_builder_w1e4a as es2
import build_complete_verified_bundle_w1e4a as bcv
import test_sigma_boxtree_w1e4a as tsb
import generate_final_lean_bundle_w1e4a as gfb
import run_fast_bundle_v4_w1e4a as v4
import export_cert_modules_w1e4a as ecm

_src_1d = (_inspect.getsource(bcv.build_certified_1d)
           .replace("def build_certified_1d(", "def build_certified_1d_hi(")
           .replace("MW_th = 4 * q + 2", "MW_th = max(7 * q + 2, 2 * p + 1)")
           .replace("Nth_f, Nga_f, Np_f = 64, 48, 64", "Nth_f, Nga_f, Np_f = 128, 48, 64")
           .replace("Nth_B = 128 if MP_th <= 24 else 192", "Nth_B = 384")
           .replace("min(-int(2.50 * S2), hb0_est - int(2.50 * S2))", "min(-int(5.00 * S2), hb0_est - int(5.00 * S2))"))
_src_bm = (_inspect.getsource(bcv.burer_monteiro_sos)
           .replace("J_rank = min(M, 20 if M <= 160 else (26 if M <= 320 else 36))",
                    "J_rank = min(M, 26 if M <= 160 else (32 if M <= 320 else 50))")
           .replace("maxiter = 550 if M <= 320 else 720",
                    "maxiter = 650 if M <= 320 else 1200"))
_ns = dict(bcv.__dict__)
exec(_src_bm, _ns)
exec(_src_1d, _ns)
build_1d_hi = _ns['build_certified_1d_hi']

pos_B = bu.build_compact_basis(np.array([0.0]), 0.0, 1.0, 0.0, 0.0, 0.0)[3]
pb1 = (1446111, 1446112, 66930, 66931, -411323, -411322, -273500, -273499, -202263, -202262)
pb2 = (1446069, 1446070, 67061, 67062, -411323, -411322, -273454, -273453, -202263, -202262)
st_row = v4.pt_box_to_state_row(pb1, 1.0, 0.0)
rng = np.random.default_rng(2026)
c1d = pol.opt_1d_orbit72(st_row, 1.0, 0.0, 0, 38, rng)
qc = es2.quantize_cert(c1d, pos_B)
out = []
for m_u in (38, 40):
    it = build_1d_hi(qc, m_u, 1, 0)
    it['gcert_sig'] = tsb.group_cert_sigma(es2.qcert_to_float(it['qcert']), 1, 0, it['gcert']['rhs_41_d2'])
    ecm.exact_grouped_cert_lean(it, 1, 0)
    out.append(it)
    for tag, pb in [('pb1', pb1), ('pb2', pb2)]:
        _, aux = tsb.box_aux_sigma(pb, 1, 0)
        ht_v, _ = tsb.best_tan_params(pb)
        tc, ts = gfb.choose_tau_sigma(it['gcert_sig'], pb, aux, max(0, ht_v))
        v = tsb.eval_cert_sigma_margin_d2(it['gcert_sig'], m_u, pb, aux, max(0, ht_v), tc, ts)
        print(f"mode {m_u} margin at {tag}: {v} ({v/1e12:+.6f})", flush=True)
with open('/tmp/extra_8_3_cert_w1e4a.pkl', 'wb') as f:
    pickle.dump(out, f)
print("SAVED /tmp/extra_8_3_cert_w1e4a.pkl", flush=True)
