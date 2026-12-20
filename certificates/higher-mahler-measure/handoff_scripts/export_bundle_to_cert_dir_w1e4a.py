#!/usr/bin/env python3
"""Export `(certs_A2, tree_A2, certs_B, tree_B)` into `certificates/higher-mahler-measure/`."""
import json, pickle, sys, time
sys.setrecursionlimit(max(25000, sys.getrecursionlimit()))

def to_json_cert(it, a_i: int, b_i: int) -> dict:
    pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k = it['qcert']
    is1d = (it['kind'] == '1D')
    QrA, QiA = it['QrA'], it['QiA']
    QrB, QiB = it['QrB'], it['QiB']
    MA, JA = QrA.shape
    MB, JB = QrB.shape
    cols_A = [[int(v) for u in range(MA) for v in (QrA[u, j], QiA[u, j])] for j in range(JA)]
    cols_B = [[int(v) for u in range(MB) for v in (QrB[u, j], QiB[u, j])] for j in range(JB)]
    if is1d:
        p_terms = [[int(mt), 0, int(ac), int(bs)] for (mt, ac, bs) in it['p_terms']]
    else:
        p_terms = [[int(ma), int(nb), int(ac), int(bs)] for (ma, nb, ac, bs) in it['p_terms']]
    w_terms = [[int(ma), int(ng), int(ac), int(bs)] for (ma, ng, ac, bs) in it['w_terms']]
    return {
        "is1d": is1d,
        "mode_m": int(it['mode_m']) if is1d else 0,
        "mw_th": int(it['MW_th']) if is1d else 7,
        "mp_th": int(it['MP_th']) if is1d else 8,
        "a_i": a_i, "b_i": b_i,
        "pk0_m": int(pk0_m), "ca0_m": int(ca0_m), "cb0_m": int(cb0_m),
        "cn_k": [int(x) for x in cn_k],
        "gc_k": [int(x) for x in gc_k],
        "C2_k": int(C2_k), "lam_k": int(lam_k),
        "K_U": int(it['K_U']), "cloc_d": int(it['cloc_d']),
        "w0_s2": int(it['w0_s2']), "w_terms": w_terms,
        "p0_s2": int(it['p0_s2']), "p_terms": p_terms,
        "cols_A": cols_A, "cols_B": cols_B,
    }

def emit_tree_lines(tree, certs, out_lines: list[str]) -> None:
    all41_ok = [all(r is not None for r in it['gcert_sig']['rhs_41_d2']) for it in certs]
    stk = [tree]
    while stk:
        t = stk.pop()
        knd = t[0]
        if knd == 'split':
            _, coord, mid, left, right = t
            out_lines.append(f"S {int(coord)} {int(mid)}")
            stk.append(right)
            stk.append(left)
        elif knd == 'infeasible':
            _, reason = t
            out_lines.append(f"I {int(reason)}")
        elif knd == 'infeasible_tan':
            _, u_m, rho_m = t
            out_lines.append(f"T {int(u_m)} {int(rho_m)}")
        elif knd == 'cert':
            _, u_m, rho_m, modes = t
            m0 = modes[0]
            if all(m == m0 for m in modes) and all41_ok[int(m0[0])]:
                out_lines.append(f"U {int(u_m)} {int(rho_m)} {int(m0[0])} {int(m0[1])} {int(m0[2])}")
            else:
                parts = [f"M {int(u_m)} {int(rho_m)}"]
                for c_i, tc, ts in modes:
                    parts.append(f"{int(c_i)} {int(tc)} {int(ts)}")
                out_lines.append(" ".join(parts))
        else:
            raise ValueError(f"unknown tree node kind: {knd}")

def main():
    mode = sys.argv[1]
    out_sos = sys.argv[2]
    out_kdt = sys.argv[3]
    t0 = time.time()
    if mode == 'a2_only':
        certs_A2, tree_A2, _ = pickle.load(open('/tmp/certified_A2_cache_w1e4a.pkl', 'rb'))
        root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
        j_a2 = [to_json_cert(it, 1, 1) for it in certs_A2]
        j_b = []
        lines = [
            "HEADER higher-mahler-subgolden-kdtree-v1",
            "BRANCH A2 1 1 " + " ".join(str(x) for x in root_A2),
        ]
        emit_tree_lines(tree_A2, certs_A2, lines)
        lines.append("END_BRANCH A2")
    else:
        bnd = pickle.load(open(mode, 'rb'))
        certs_A2, tree_A2, root_A2 = bnd['certs_A2'], bnd['tree_A2'], bnd['root_A2']
        certs_B, tree_B, root_B = bnd['certs_B'], bnd['tree_B'], bnd['root_B']
        j_a2 = [to_json_cert(it, 1, 1) for it in certs_A2]
        j_b = [to_json_cert(it, 1, 0) for it in certs_B]
        lines = [
            "HEADER higher-mahler-subgolden-kdtree-v1",
            "BRANCH A2 1 1 " + " ".join(str(x) for x in root_A2),
        ]
        emit_tree_lines(tree_A2, certs_A2, lines)
        lines.append("END_BRANCH A2")
        lines.append("BRANCH B 1 0 " + " ".join(str(x) for x in root_B))
        emit_tree_lines(tree_B, certs_B, lines)
        lines.append("END_BRANCH B")

    with open(out_sos, 'w', encoding='utf-8') as f:
        json.dump({"schema": "higher-mahler-subgolden-sos-v1", "A2": j_a2, "B": j_b}, f, separators=(',', ':'))
    with open(out_kdt, 'w', encoding='utf-8') as f:
        f.write("\n".join(lines) + "\n")
    print(f"Exported {out_sos} (A2={len(j_a2)}, B={len(j_b)}) and {out_kdt} ({len(lines)} lines) in {time.time()-t0:.2f}s")

if __name__ == '__main__':
    main()
