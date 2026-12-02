"""
Standalone pure-Python exact integer verifier for the Clean-Q4 Hypercube C_6
edge Turan certificate (pi_e(C_6) <= 179/500 = 0.358).

Uses Python standard library only (no NumPy/SciPy) and raises ValueError on
every failed check so verification remains active under `python3 -O -B`.
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def q_edges(d: int) -> List[Tuple[int, int]]:
    es: List[Tuple[int, int]] = []
    for b in range(d):
        for u in range(1 << d):
            if not ((u >> b) & 1):
                es.append((u, u | (1 << b)))
    return es


def q_edge_index(d: int) -> Tuple[List[Tuple[int, int]], Dict[Tuple[int, int], int]]:
    es = q_edges(d)
    e2i: Dict[Tuple[int, int], int] = {}
    for idx, (u, v) in enumerate(es):
        e2i[(u, v)] = idx
        e2i[(v, u)] = idx
    return es, e2i


def q_auts_v(d: int) -> List[Tuple[int, ...]]:
    n = 1 << d
    res: List[Tuple[int, ...]] = []
    for mask in range(n):
        for perm in itertools.permutations(range(d)):
            vp = [0] * n
            for v in range(n):
                nv = 0
                for i in range(d):
                    if (v >> perm[i]) & 1:
                        nv |= 1 << i
                vp[v] = nv ^ mask
            res.append(tuple(vp))
    return res


def q_auts_e(d: int) -> List[Tuple[int, ...]]:
    es, e2i = q_edge_index(d)
    return [tuple(e2i[(vp[u], vp[v])] for (u, v) in es) for vp in q_auts_v(d)]


def perm_mask(m: int, ep: Sequence[int]) -> int:
    out = 0
    for i, ni in enumerate(ep):
        if (m >> i) & 1:
            out |= 1 << ni
    return out


def find_c6_masks(d: int) -> List[int]:
    es, e2i = q_edge_index(d)
    adj: List[List[int]] = [[] for _ in range(1 << d)]
    for u, v in es:
        adj[u].append(v)
        adj[v].append(u)
    c6s = set()
    for v0 in range(1 << d):
        def dfs(path: List[int]) -> None:
            cur = path[-1]
            if len(path) == 6:
                if v0 in adj[cur] and path[1] < path[5]:
                    m = 0
                    for k in range(6):
                        m |= 1 << e2i[(path[k], path[(k + 1) % 6])]
                    c6s.add(m)
                return
            for nxt in adj[cur]:
                if nxt > v0 and nxt not in path:
                    dfs(path + [nxt])
        dfs([v0])
    return sorted(c6s)


def build_geometry() -> dict:
    es2, e2i2 = q_edge_index(2)
    es3, e2i3 = q_edge_index(3)
    es4, e2i4 = q_edge_index(4)
    c6_3 = find_c6_masks(3)
    auts2_v = q_auts_v(2)
    auts2_e = q_auts_e(2)
    auts3_v = q_auts_v(3)
    auts3_e = q_auts_e(3)

    q2_canon_map: Dict[int, int] = {}
    q2_reps: List[int] = []
    q2_stabs: List[List[int]] = []
    for m2 in range(16):
        cm = min(perm_mask(m2, ep) for ep in auts2_e)
        if cm not in q2_canon_map:
            q2_canon_map[cm] = len(q2_reps)
            q2_reps.append(cm)
            q2_stabs.append([k for k, ep in enumerate(auts2_e) if perm_mask(cm, ep) == cm])
    q2_type_of = [0] * 16
    q2_iso_of = [0] * 16
    for m2 in range(16):
        for g, ep in enumerate(auts2_e):
            pm = perm_mask(m2, ep)
            if pm in q2_canon_map:
                q2_type_of[m2] = q2_canon_map[pm]
                q2_iso_of[m2] = g
                break

    q2_in_q3 = [e2i3[(u, v)] for (u, v) in es2]
    ext_in_q3 = [i for i in range(12) if i not in q2_in_q3]
    ext_perms: List[Tuple[int, ...]] = []
    for vp in auts2_v:
        ep = []
        for idx in ext_in_q3:
            u, v = es3[idx]
            nu = vp[u & 3] | (u & 4)
            nv = vp[v & 3] | (v & 4)
            ep.append(ext_in_q3.index(e2i3[(nu, nv)]))
        ext_perms.append(tuple(ep))
    ext_perm_tab = [[perm_mask(em, ext_perms[g]) for em in range(256)] for g in range(8)]

    q3_faces: List[List[int]] = []
    q3_face_ext_map: List[Tuple[List[int], List[int]]] = []
    for d_fix in range(3):
        rem = [d for d in range(3) if d != d_fix]
        for b in (0, 1):
            base = b << d_fix
            v_q2 = [base | ((i & 1) << rem[0]) | (((i >> 1) & 1) << rem[1]) for i in range(4)]
            e_q2 = [e2i3[(v_q2[u], v_q2[v])] for (u, v) in es2]
            v_q3 = v_q2 + [v ^ (1 << d_fix) for v in v_q2]
            e_ext = [e2i3[(v_q3[es3[idx][0]], v_q3[es3[idx][1]])] for idx in ext_in_q3]
            q3_faces.append(e_q2)
            q3_face_ext_map.append((e_q2, e_ext))

    clean_exts: List[List[int]] = []
    ext_to_idx: List[List[int]] = [[-1] * 256 for _ in range(4)]
    for ti in range(4):
        m2 = q2_reps[ti]
        base_m3 = sum((1 << eidx) for k, eidx in enumerate(q2_in_q3) if (m2 >> k) & 1)
        exts: List[int] = []
        for em in range(256):
            m3 = base_m3 | sum((1 << eidx) for k, eidx in enumerate(ext_in_q3) if (em >> k) & 1)
            if any((m3 & c) == c for c in c6_3):
                continue
            if any(sum((m3 >> e) & 1 for e in f) > 2 for f in q3_faces):
                continue
            ext_to_idx[ti][em] = len(exts)
            exts.append(em)
        clean_exts.append(exts)

    q1_exts = [
        [m for m in range(8) if m.bit_count() <= 2],
        [m for m in range(8) if m.bit_count() <= 1],
    ]
    q1_to_idx = [[-1] * 8, [-1] * 8]
    for b in range(2):
        for i, m in enumerate(q1_exts[b]):
            q1_to_idx[b][m] = i

    q3_q1_pairs: List[Tuple[int, List[int], List[int]]] = []
    for d0 in range(3):
        rem = [d for d in range(3) if d != d0]
        for u in range(8):
            if (u >> d0) & 1:
                continue
            v = u | (1 << d0)
            eb = e2i3[(u, v)]
            eA = [e2i3[(u, u ^ (1 << rem[0]))], e2i3[(v, v ^ (1 << rem[0]))], e2i3[(u ^ (1 << rem[0]), v ^ (1 << rem[0]))]]
            eB = [e2i3[(u, u ^ (1 << rem[1]))], e2i3[(v, v ^ (1 << rem[1]))], e2i3[(u ^ (1 << rem[1]), v ^ (1 << rem[1]))]]
            q3_q1_pairs.append((eb, eA, eB))

    is_c6free3 = [all((m & c) != c for c in c6_3) for m in range(4096)]
    clean_q3 = [
        m for m in range(4096)
        if is_c6free3[m] and all(sum((m >> e) & 1 for e in f) <= 2 for f in q3_faces)
    ]
    q3_to_idx = {m: i for i, m in enumerate(clean_q3)}
    canon_q3 = sorted({min(perm_mask(m, ep) for ep in auts3_e) for m in clean_q3})

    facet_coords = [
        (0, 0, [1, 2, 3]), (0, 1, [1, 2, 3]),
        (1, 0, [0, 2, 3]), (1, 1, [0, 2, 3]),
        (2, 0, [0, 1, 3]), (2, 1, [0, 1, 3]),
        (3, 0, [0, 1, 2]), (3, 1, [0, 1, 2]),
    ]
    facet_e4: List[List[int]] = []
    for df, b, rem in facet_coords:
        vs = [
            (b << df) | ((i & 1) << rem[0]) | (((i >> 1) & 1) << rem[1]) | (((i >> 2) & 1) << rem[2])
            for i in range(8)
        ]
        facet_e4.append([e2i4[(vs[u], vs[v])] for (u, v) in es3])

    pairings24: List[Tuple[int, int, int, int]] = []
    for d1, d2 in itertools.combinations(range(4), 2):
        for b1 in (0, 1):
            for b2 in (0, 1):
                fa = 2 * d1 + b1
                fb = 2 * d2 + b2
                loc_fa = 2 * facet_coords[fa][2].index(d2) + b2
                loc_fb = 2 * facet_coords[fb][2].index(d1) + b1
                pairings24.append((fa, loc_fa, fb, loc_fb))

    lo_i4 = [e2i4[(u, v)] for (u, v) in es3]
    hi_i4 = [e2i4[(u + 8, v + 8)] for (u, v) in es3]
    pil_i4 = [e2i4[(v, v + 8)] for v in range(8)]
    lo_to_side: List[List[Tuple[int, int]]] = [[] for _ in range(6)]
    hi_to_side: List[List[Tuple[int, int]]] = [[] for _ in range(6)]
    pil_to_side: List[List[Tuple[int, int]]] = [[] for _ in range(6)]
    for s in range(6):
        for k, e4 in enumerate(facet_e4[s]):
            if e4 in lo_i4:
                lo_to_side[s].append((lo_i4.index(e4), k))
            elif e4 in hi_i4:
                hi_to_side[s].append((hi_i4.index(e4), k))
            else:
                pil_to_side[s].append((pil_i4.index(e4), k))

    return {
        "es2": es2, "es3": es3, "es4": es4, "e2i3": e2i3, "e2i4": e2i4,
        "c6_3": c6_3, "auts2_v": auts2_v, "auts2_e": auts2_e,
        "auts3_v": auts3_v, "auts3_e": auts3_e,
        "q2_reps": q2_reps, "q2_stabs": q2_stabs,
        "q2_type_of": q2_type_of, "q2_iso_of": q2_iso_of,
        "q2_in_q3": q2_in_q3, "ext_in_q3": ext_in_q3,
        "ext_perms": ext_perms, "ext_perm_tab": ext_perm_tab,
        "q3_faces": q3_faces, "q3_face_ext_map": q3_face_ext_map,
        "clean_exts": clean_exts, "ext_to_idx": ext_to_idx,
        "q1_exts": q1_exts, "q1_to_idx": q1_to_idx, "q3_q1_pairs": q3_q1_pairs,
        "clean_q3": clean_q3, "q3_to_idx": q3_to_idx, "canon_q3": canon_q3,
        "facet_coords": facet_coords, "facet_e4": facet_e4, "pairings24": pairings24,
        "lo_to_side": lo_to_side, "hi_to_side": hi_to_side, "pil_to_side": pil_to_side,
    }


EXPECTED_SCALE_S = 1024
EXPECTED_DIM_Q2 = 7
EXPECTED_TARGET_P = 179
EXPECTED_TARGET_Q = 500


def require_strict_int(val: object, name: str) -> int:
    if not isinstance(val, int) or isinstance(val, bool):
        raise ValueError(f"{name} must be an int, got {type(val).__name__}")
    return val


def dot_int(u: Sequence[int], v: Sequence[int]) -> int:
    require(len(u) == len(v), f"dot_int length mismatch: {len(u)} != {len(v)}")
    return sum(a * b for a, b in zip(u, v))


def verify_certificate_dict(cert: dict, check_full_bnb: bool = True) -> dict:
    geom = build_geometry()
    S = require_strict_int(cert["scale_S"], "scale_S")
    denom = require_strict_int(cert["denom"], "denom")
    target_num = require_strict_int(cert["target_num"], "target_num")
    target_p = require_strict_int(cert["target_p"], "target_p")
    target_q = require_strict_int(cert["target_q"], "target_q")
    dim_q2 = require_strict_int(cert["dim_q2"], "dim_q2")
    D2_int = require_strict_int(cert["D2_int"], "D2_int")
    D1_int = require_strict_int(cert["D1_int"], "D1_int")
    exact_max_num = require_strict_int(cert["exact_max_num"], "exact_max_num")

    require(S == EXPECTED_SCALE_S, f"scale_S must be {EXPECTED_SCALE_S}, got {S}")
    require(dim_q2 == EXPECTED_DIM_Q2, f"dim_q2 must be {EXPECTED_DIM_Q2}, got {dim_q2}")
    require(target_q > 0, f"target_q must be positive, got {target_q}")
    require(
        target_p == EXPECTED_TARGET_P and target_q == EXPECTED_TARGET_Q,
        f"target bound must be {EXPECTED_TARGET_P}/{EXPECTED_TARGET_Q}, got {target_p}/{target_q}",
    )
    require(denom == 96 * S * S, f"denom mismatch: {denom} != 96 * {S}^2")
    require(target_num * target_q < target_p * denom, "target_num / denom must be strictly < target_p / target_q")

    F2 = cert["F2"]
    F1 = cert["F1"]
    u2 = cert["u2"]
    require(isinstance(F2, list) and isinstance(F1, list) and isinstance(u2, list), "F2/F1/u2 must be lists")
    require(len(F2) == 4 and len(F1) == 2 and len(u2) == 4, "Invalid factor/u2 list lengths")

    # 1. Verify exact shapes, Stab(t) signed-column-perm invariance, u2 bounds, and D2/D1 bounds
    M2_int: List[List[List[int]]] = []
    max_d2 = 0
    for t in range(4):
        n_e = len(geom["clean_exts"][t])
        require(isinstance(F2[t], list) and len(F2[t]) == n_e, f"F2[{t}] row count mismatch")
        require(isinstance(u2[t], list) and len(u2[t]) == n_e, f"u2[{t}] length mismatch")
        for idx_u, val_u in enumerate(u2[t]):
            require_strict_int(val_u, f"u2[{t}][{idx_u}]")
        r = len(F2[t][0]) if n_e > 0 else 0
        require(r <= dim_q2, f"F2[{t}] rank {r} > dim_q2 {dim_q2}")
        for row in F2[t]:
            require(isinstance(row, list) and len(row) == r, f"Ragged row in F2[{t}]")
            for val in row:
                require_strict_int(val, f"F2[{t}] entry")
        Mt = [[dot_int(F2[t][a], F2[t][b]) for b in range(n_e)] for a in range(n_e)]
        for a in range(n_e):
            if Mt[a][a] > max_d2:
                max_d2 = Mt[a][a]
            for b in range(a, n_e):
                require(Mt[a][b] <= u2[t][a] + u2[t][b], f"u2 bound violated at t={t}, ({a},{b})")
        # Stab(t) invariance
        for g in geom["q2_stabs"][t]:
            p = [geom["ext_to_idx"][t][perm_mask(em, geom["ext_perms"][g])] for em in geom["clean_exts"][t]]
            for a in range(n_e):
                for b in range(a, n_e):
                    require(Mt[p[a]][p[b]] == Mt[a][b], f"M2[{t}] not Stab-invariant for g={g}")
        M2_int.append(Mt)
    require(max_d2 <= D2_int, f"max diag M2 {max_d2} > D2_int {D2_int}")

    # Verify Stab signed column permutation certificates explicitly
    for t_str, certs_t in cert["stab_col_certs"].items():
        t = int(t_str)
        r = len(F2[t][0])
        Fpad = [row + [0] * (dim_q2 - r) for row in F2[t]]
        for item in certs_t:
            g = require_strict_int(item["g"], "stab_col_certs.g")
            cp = item["col_perm"]
            cs = item["col_sign"]
            require(isinstance(cp, list) and all(isinstance(x, int) and not isinstance(x, bool) for x in cp),
                    f"non-int col_perm at t={t}, g={g}")
            require(isinstance(cs, list) and all(isinstance(s, int) and not isinstance(s, bool) and s in (-1, 1) for s in cs)
                    and len(cs) == dim_q2, f"invalid col_sign at t={t}, g={g}")
            require(sorted(cp) == list(range(dim_q2)), f"col_perm not a bijection at t={t}, g={g}")
            p = [geom["ext_to_idx"][t][perm_mask(em, geom["ext_perms"][g])] for em in geom["clean_exts"][t]]
            for a in range(len(Fpad)):
                for j in range(dim_q2):
                    require(
                        Fpad[p[a]][j] == cs[j] * Fpad[a][cp[j]],
                        f"Signed col perm mismatch at t={t}, g={g}, a={a}, j={j}",
                    )

    M1_int: List[List[List[int]]] = []
    max_d1 = 0
    for b in range(2):
        n_e = len(geom["q1_exts"][b])
        require(isinstance(F1[b], list) and len(F1[b]) == n_e, f"F1[{b}] row count mismatch")
        r1 = len(F1[b][0]) if n_e > 0 else 0
        for row in F1[b]:
            require(isinstance(row, list) and len(row) == r1, f"Ragged row in F1[{b}]")
            for val in row:
                require_strict_int(val, f"F1[{b}] entry")
        Mb = [[dot_int(F1[b][a], F1[b][c]) for c in range(n_e)] for a in range(n_e)]
        for a in range(n_e):
            if Mb[a][a] > max_d1:
                max_d1 = Mb[a][a]
        p_sw = [geom["q1_to_idx"][b][((m & 1) << 1) | ((m >> 1) & 1) | (m & 4)] for m in geom["q1_exts"][b]]
        for a in range(n_e):
            for c in range(a, n_e):
                require(Mb[p_sw[a]][p_sw[c]] == Mb[a][c], f"M1[{b}] not Z2-invariant")
        M1_int.append(Mb)
    require(max_d1 <= D1_int, f"max diag M1 {max_d1} > D1_int {D1_int}")

    # 2. Build clean Q_3 tables and verify Aut(Q_3) invariance of q3_ub
    clean_q3 = geom["clean_q3"]
    q3_to_idx = geom["q3_to_idx"]
    q3_ta: List[List[Tuple[int, int]]] = []
    base_q3: List[int] = []
    ub_q3: List[int] = []
    for m in clean_q3:
        ta_list: List[Tuple[int, int]] = []
        for e_q2, e_ext in geom["q3_face_ext_map"]:
            m2 = sum(((m >> e) & 1) << k for k, e in enumerate(e_q2))
            em = sum(((m >> e) & 1) << k for k, e in enumerate(e_ext))
            t = geom["q2_type_of"][m2]
            g = geom["q2_iso_of"][m2]
            a = geom["ext_to_idx"][t][geom["ext_perm_tab"][g][em]]
            require(a >= 0, f"Clean Q3 {m} produced invalid ext")
            ta_list.append((t, a))
        q3_ta.append(ta_list)
        v_e = (S * S) * m.bit_count()
        v_q1 = 0
        for eb, eA, eB in geom["q3_q1_pairs"]:
            b_e = (m >> eb) & 1
            mA = geom["q1_to_idx"][b_e][sum(((m >> e) & 1) << k for k, e in enumerate(eA))]
            mB = geom["q1_to_idx"][b_e][sum(((m >> e) & 1) << k for k, e in enumerate(eB))]
            v_q1 += M1_int[b_e][mA][mB]
        base_v = v_e + v_q1
        ub_v = base_v + 4 * sum(u2[t][a] for (t, a) in ta_list)
        base_q3.append(base_v)
        ub_q3.append(ub_v)

    for c, m in enumerate(clean_q3):
        for ep in geom["auts3_e"]:
            pm = perm_mask(m, ep)
            require(pm in q3_to_idx, f"Clean Q3 {m} not closed under Aut(Q3)")
            require(ub_q3[q3_to_idx[pm]] == ub_q3[c], f"ub_q3 not Aut(Q3)-invariant at {m}")

    # 3. Exhaustive Clean-Q4 verification via 8-facet + Aut(Q_3) + Stab(lo) + u2 BnB
    max_observed = -10**30
    total_sym = 0
    total_tight = 0
    surviving_roots: List[int] = []
    if check_full_bnb:
        es3 = geom["es3"]
        lo_to_side = geom["lo_to_side"]
        hi_to_side = geom["hi_to_side"]
        pil_to_side = geom["pil_to_side"]
        pairings24 = geom["pairings24"]
        for lo in geom["canon_q3"]:
            c_lo = q3_to_idx[lo]
            ub_lo = ub_q3[c_lo]
            if 8 * ub_lo <= target_num:
                continue
            surviving_roots.append(lo)
            stabs_v = [geom["auts3_v"][k] for k, ep in enumerate(geom["auts3_e"]) if perm_mask(lo, ep) == lo]
            canon_ps = sorted({min(sum(((p >> v) & 1) << vp[v] for v in range(8)) for vp in stabs_v) for p in range(256)})
            valid_ps = [
                p for p in canon_ps
                if all(((lo >> idx) & 1) + ((p >> u) & 1) + ((p >> v) & 1) <= 2 for idx, (u, v) in enumerate(es3))
            ]
            cand_his = [
                c_hi for c_hi in range(len(clean_q3))
                if ub_q3[c_hi] <= ub_lo and 7 * ub_lo + ub_q3[c_hi] > target_num
            ]
            for p in valid_ps:
                base_sides = [
                    sum(((lo >> ei) & 1) << k for (ei, k) in lo_to_side[s])
                    + sum(((p >> vi) & 1) << k for (vi, k) in pil_to_side[s])
                    for s in range(6)
                ]
                for c_hi in cand_his:
                    hi = clean_q3[c_hi]
                    tot_ub = ub_lo + ub_q3[c_hi]
                    f_idx = [0] * 8
                    f_idx[6] = c_lo
                    f_idx[7] = c_hi
                    ok = True
                    for s in range(6):
                        sm = base_sides[s] + sum(((hi >> ei) & 1) << k for (ei, k) in hi_to_side[s])
                        cs = q3_to_idx.get(sm, -1)
                        if cs < 0 or ub_q3[cs] > ub_lo:
                            ok = False
                            break
                        f_idx[s] = cs
                        tot_ub += ub_q3[cs]
                    if not ok:
                        continue
                    total_sym += 1
                    if tot_ub <= target_num:
                        continue
                    total_tight += 1
                    tot_base = sum(base_q3[c] for c in f_idx)
                    tot_m2 = 0
                    for fa, lfa, fb, lfb in pairings24:
                        t_a, a_i = q3_ta[f_idx[fa]][lfa]
                        t_b, b_i = q3_ta[f_idx[fb]][lfb]
                        require(t_a == t_b, "Face type mismatch in pairings24")
                        tot_m2 += M2_int[t_a][a_i][b_i]
                    score = tot_base + 4 * tot_m2
                    if score > max_observed:
                        max_observed = score
                    require(score <= target_num, f"Certificate violated: score={score} > target={target_num}")
        require(
            max_observed == exact_max_num,
            f"exact_max_num mismatch: observed {max_observed} != declared {exact_max_num}",
        )

    return {
        "scale_S": S,
        "denom": denom,
        "target_num": target_num,
        "target_p": target_p,
        "target_q": target_q,
        "max_observed": max_observed,
        "D2_int": max_d2,
        "D1_int": max_d1,
        "surviving_roots": len(surviving_roots),
        "total_sym": total_sym,
        "total_tight": total_tight,
    }


def main() -> None:
    cert_path = Path(__file__).resolve().parent / "certificate_data.json"
    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    summary = verify_certificate_dict(cert, check_full_bnb=True)
    print(
        f"VERIFIED OK: max_observed={summary['max_observed']}/{summary['denom']} "
        f"= {summary['max_observed']/summary['denom']:.8f} <= {summary['target_num']}/{summary['denom']} "
        f"< {summary['target_p']}/{summary['target_q']} "
        f"(roots={summary['surviving_roots']}, sym={summary['total_sym']}, tight={summary['total_tight']}, "
        f"D2={summary['D2_int']/(summary['scale_S']**2):.6f}, D1={summary['D1_int']/(summary['scale_S']**2):.6f})"
    )


if __name__ == "__main__":
    main()
