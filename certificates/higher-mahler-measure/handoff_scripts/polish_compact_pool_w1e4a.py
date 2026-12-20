import pickle
import numpy as np
from math import gcd
from scipy.special import spence
from scipy.optimize import minimize

with open('/tmp/build_clean_pool_w1e4a.py') as f:
    src = f.read().split('certs_A = build_branch_cover')[0]
ns = {}
exec(src, ns)

SA, SB = ns['SA'], ns['SB']
all_mds = ns['all_mds']
eval_compact_cert = ns['eval_compact_cert']
opt_compact_cert = ns['opt_compact_cert']

with open('/tmp/compact_certs_final_w1e4a.pkl', 'rb') as f:
    d = pickle.load(f)
certs_A, certs_B, g_specs = list(d['A']), list(d['B']), d['g_specs']

mA = np.stack([eval_compact_cert(SA, 1.0, 1.0, *c) for c in certs_A], axis=0)
print(f"A2 ({len(certs_A)} certs) min over (137, N_A): {float(np.min(np.max(mA, axis=0))):+.6f}", flush=True)

mB_list = [eval_compact_cert(SB, 1.0, 0.0, *c) for c in certs_B]
cur_best = np.max(np.stack(mB_list, axis=0), axis=0)
print(f"B initial ({len(certs_B)} certs) min over (137, N_B): {float(np.min(cur_best)):+.6f}, neg pairs={int(np.sum(cur_best < 0.0))}, <0.006 pairs={int(np.sum(cur_best < 0.006))}", flush=True)

rng = np.random.default_rng(777)
for step in range(12):
    flat_idx = int(np.argmin(cur_best))
    m_i, s_i = divmod(flat_idx, cur_best.shape[1])
    wv = float(cur_best[m_i, s_i])
    if wv >= 0.0065:
        break
    print(f"  [B single-mode polish {step}] mode={all_mds[m_i]} idx={s_i} worst={wv:+.6f} (<0.0065 pairs={int(np.sum(cur_best < 0.0065))})", flush=True)
    cert = opt_compact_cert(SB, 1.0, 0.0, s_i, np.array([m_i]), rng)
    cm = eval_compact_cert(SB, 1.0, 0.0, *cert)
    certs_B.append(cert); mB_list.append(cm)
    cur_best = np.maximum(cur_best, cm)
    print(f"     -> new at (m_i, s_i)={float(cm[m_i, s_i]):+.6f}, global min={float(np.min(cur_best)):+.6f}", flush=True)

# Greedy prune over ALL (137 * N_B) pairs to target >= +0.0058!
keep = []; rem = list(range(len(certs_B)))
cb = np.full_like(cur_best, -1e9)
prune_t = 0.0058
while True:
    if float(np.min(cb)) >= prune_t or not rem:
        break
    best_j = max(rem, key=lambda j: (
        -int(np.sum(np.maximum(cb, mB_list[j]) < prune_t)),
        float(np.min(np.maximum(cb, mB_list[j])))
    ))
    keep.append(best_j); rem.remove(best_j)
    cb = np.maximum(cb, mB_list[best_j])
    print(f"  [B pruned keep={len(keep)}] ALL-(137 x N_B) global_min={float(np.min(cb)):+.6f} (<{prune_t}={int(np.sum(cb < prune_t))})", flush=True)

certs_B_pruned = [certs_B[j] for j in keep]
with open('/tmp/compact_certs_polished_w1e4a.pkl', 'wb') as f:
    pickle.dump({'A': certs_A, 'B': certs_B_pruned, 'g_specs': g_specs}, f)
print(f"SAVED: A2={len(certs_A)} certs (min={float(np.min(np.max(mA, axis=0))):+.6f}), B={len(certs_B_pruned)} certs (min={float(np.min(cb)):+.6f})!", flush=True)
