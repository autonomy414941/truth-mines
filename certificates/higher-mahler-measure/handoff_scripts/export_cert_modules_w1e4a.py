import glob, math, os, pickle, sys, textwrap, time

sys.setrecursionlimit(max(25000, sys.getrecursionlimit()))
sys.path.append('/tmp')
import build_unified_sos_pool_w1e4a as bu
import exact_s2_builder_w1e4a as es2
import build_complete_verified_bundle_w1e4a as bcv
import test_sigma_boxtree_w1e4a as tsb

def pack_sos_blobs(Qr, Qi):
    M, J = Qr.shape
    out = []
    for j in range(J):
        chunks = []
        for u in range(M - 1, -1, -1):
            re_u = int(Qr[u, j]) + 2147483648
            im_u = int(Qi[u, j]) + 2147483648
            assert 0 <= re_u < 4294967296 and 0 <= im_u < 4294967296
            chunks.append(f"{im_u:08x}{re_u:08x}")
        hx = "".join(chunks).lstrip("0") or "0"
        out.append("0x" + hx)
    return out

def pack_word_blobs_96(ws, chunk_words=256):
    blobs = []
    for i in range(0, len(ws), chunk_words):
        sub = ws[i:i + chunk_words]
        for w in sub:
            assert 0 <= int(w) < (1 << 96)
        hx = "".join(f"{int(w):024x}" for w in reversed(sub)).lstrip("0") or "0"
        blobs.append(f"({len(sub)}, 0x{hx})")
    return blobs

def fmt_pure_int(z: int) -> str:
    z = int(z)
    if z >= 0:
        return f"(Int.ofNat {z})"
    return f"(Int.negSucc {-z - 1})"

def fmt_pure_box(b) -> str:
    return "(PureBox5.mk " + " ".join(fmt_pure_int(x) for x in b) + ")"

def fmt_pure_cert_entry(gc) -> str:
    all_ok = all(r is not None for r in gc['rhs_41_d2'])
    mx_str = f"(some {fmt_pure_int(max(gc['rhs_41_d2']))})" if all_ok else "none"
    rhs_str = "[" + ", ".join(
        f"some {fmt_pure_int(r)}" if r is not None else "none"
        for r in gc['rhs_41_d2']
    ) + "]"
    flds = [
        gc['a_i'], gc['b_i'], gc['pk0_u'], gc['ca0_u'], gc['cb0_u'],
        gc['C2_u'], gc['lam_u'],
        gc['c_invM1'], gc['c_invM2'], gc['c_invM3'], gc['c_invM4'], gc['c_invM6'],
        gc['c_hka'], gc['c_hkb'], gc['c_Phik'],
        gc['c_sch_lb'], gc['c_sch_ub'], gc['c_sch_rad_tot'], gc['c_sch_shift_tot'],
    ]
    return "(PureCertEntry.mk " + " ".join(fmt_pure_int(x) for x in flds) + f" {mx_str} {rhs_str})"

def exact_grouped_cert_lean(it, a_i: int, b_i: int):
    pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k = it['qcert']
    assert len(cn_k) == 85 and len(gc_k) == 52
    for i in range(12): assert cn_k[37 + i] >= 0
    for i in range(4): assert cn_k[70 + i] >= 0
    cu = lambda i: int(cn_k[i]) * 100
    ab_d = a_i - b_i
    if it['kind'] == '2D':
        rhs_41 = []
        for mm in range(41):
            if mm == 0:
                u_m_s2 = int(it['p0_s2'])
            else:
                pm, qm, a0m, b0m = bu.labels[mm]
                u_m_s2 = int(it['p0_s2'])
                for ma, nb, ac_p, _ in it['p_terms']:
                    if ma * qm + nb * pm == 0:
                        u_m_s2 += bcv.parity_sgn(ma * a0m + nb * b0m) * int(ac_p)
            n2g = bcv.exact_n2g_num_k2(mm, gc_k)
            u_d2 = (25 * u_m_s2 + 143) // 144
            g_d2 = (100_000_000 * n2g + 8 * int(lam_k) - 1) // (8 * int(lam_k))
            rhs_41.append(u_d2 + g_d2)
    else:
        mm = int(it['mode_m'])
        n2g = bcv.exact_n2g_num_k2(mm, gc_k)
        u_d2 = (25 * int(it['p0_s2']) + 143) // 144
        g_d2 = (100_000_000 * n2g + 8 * int(lam_k) - 1) // (8 * int(lam_k))
        rhs_41 = [None] * 41
        rhs_41[mm] = u_d2 + g_d2

    gc = {
        'a_i': a_i,
        'b_i': b_i,
        'pk0_u': int(pk0_m) * 1000,
        'ca0_u': int(ca0_m) * 1000,
        'cb0_u': int(cb0_m) * 1000,
        'C2_u': int(C2_k) * 100,
        'lam_u': int(lam_k) * 100,
        'c_invM1': cu(16) + cu(22),
        'c_invM2': cu(0) + cu(49) + cu(50) * ab_d + cu(55) - cu(56) * ab_d,
        'c_invM3': cu(28) + cu(29) + cu(30) * ab_d + cu(74) + cu(75) + cu(76) * (3 * ab_d),
        'c_invM4': cu(6) + cu(61) + cu(62) + cu(63) * (2 * ab_d),
        'c_invM6': cu(11),
        'c_hka': cu(17),
        'c_hkb': cu(23),
        'c_Phik': cu(1) + cu(50) + cu(56),
        'c_sch_lb': cu(70),
        'c_sch_ub': cu(71),
        'c_sch_rad_tot': cu(70) + cu(71) + cu(72) + cu(73),
        'c_sch_shift_tot': sum(cu(37 + i) for i in range(12)),
        'rhs_41_d2': rhs_41,
    }
    assert gc == it['gcert_sig'], f"GroupedCertSigma mismatch: {gc} vs {it['gcert_sig']}"
    return gc

def subtree_stats(t):
    knd = t[0]
    if knd == 'split':
        nL, dL = subtree_stats(t[3])
        nR, dR = subtree_stats(t[4])
        return 1 + nL + nR, 1 + max(dL, dR)
    return 1, 1

def pack_subtree_words(t, out_words):
    knd = t[0]
    if knd == 'split':
        _, coord, mid, left, right = t
        assert 0 <= coord < 5
        mid_enc = int(mid) + 16777216
        assert 0 <= mid_enc < (1 << 26)
        w = 0 | (int(coord) << 3) | (mid_enc << 6)
        out_words.append(w)
        pack_subtree_words(left, out_words)
        pack_subtree_words(right, out_words)
    elif knd == 'infeasible':
        _, reason = t
        assert 0 <= reason < 16
        out_words.append(1 | (int(reason) << 3))
    elif knd == 'infeasible_tan':
        _, u_m, rho_m = t
        u_enc = int(u_m) + 4096
        r_enc = int(rho_m) + 8388608
        assert 0 <= u_enc < 8192 and 0 <= r_enc < 16777216
        out_words.append(2 | (u_enc << 3) | (r_enc << 16))
    elif knd == 'cert':
        _, u_m, rho_m, modes = t
        u_enc = int(u_m) + 4096
        r_enc = int(rho_m) + 8388608
        assert 0 <= u_enc < 8192 and 0 <= r_enc < 16777216
        assert len(modes) == 41
        m0 = modes[0]
        is_unif = all(m == m0 for m in modes)
        c0, tc0, ts0 = m0
        if is_unif and pack_subtree_words.all41_ok[c0]:
            assert 0 <= c0 < 1024 and 0 < tc0 < 1048576 and 0 < ts0 < 1048576
            w = 3 | (u_enc << 3) | (r_enc << 16) | (int(c0) << 40) | (int(tc0) << 50) | (int(ts0) << 70)
            out_words.append(w)
        else:
            out_words.append(4 | (u_enc << 3) | (r_enc << 16))
            for c_i, tc, ts in modes:
                assert 0 <= c_i < 1024 and 0 < tc < 1048576 and 0 < ts < 1048576
                mw = int(c_i) | (int(tc) << 10) | (int(ts) << 30)
                out_words.append(mw)
    else:
        raise ValueError(knd)

def fmt_box_lean(b):
    return (f"{{ m_lo := {b[0]}, m_hi := {b[1]}, e_lo := {b[2]}, e_hi := {b[3]}, "
            f"h_lo := {b[4]}, h_hi := {b[5]}, p_lo := {b[6]}, p_hi := {b[7]}, "
            f"s_lo := {b[8]}, s_hi := {b[9]} }}")

def emit_cert_lines(lines, tag, idx, it, gc, a_i, b_i):
    pk0_m, ca0_m, cb0_m, cn_k, gc_k, C2_k, lam_k = it['qcert']
    is1d = 'true' if it['kind'] == '1D' else 'false'
    mode_m = int(it['mode_m']) if it['kind'] == '1D' else 0
    mw_th = int(it['MW_th']) if it['kind'] == '1D' else 7
    mp_th = int(it['MP_th']) if it['kind'] == '1D' else 8
    blobs_A = pack_sos_blobs(it['QrA'], it['QiA'])
    blobs_B = pack_sos_blobs(it['QrB'], it['QiB'])
    w_str = ", ".join(f"({ma}, {ng}, {ac}, {bs})" for ma, ng, ac, bs in it['w_terms'])
    if it['kind'] == '2D':
        p_str = ", ".join(f"({ma}, {nb}, {ac}, {bs})" for ma, nb, ac, bs in it['p_terms'])
    else:
        p_str = ", ".join(f"({mt}, 0, {ac}, {bs})" for mt, ac, bs in it['p_terms'])
    cn_str = ", ".join(str(int(x)) for x in cn_k)
    gc_str = ", ".join(str(int(x)) for x in gc_k)
    bA_str = ",\n    ".join(blobs_A)
    bB_str = ",\n    ".join(blobs_B)
    rhs_str = ", ".join(f"some ({r})" if r is not None else "none" for r in gc['rhs_41_d2'])

    lines.append(f"def fc_{tag}_{idx} : FullCertData :=")
    lines.append(f"  {{ is1d := {is1d}, mode_m := {mode_m}, mw_th := {mw_th}, mp_th := {mp_th},")
    lines.append(f"    a_i := {a_i}, b_i := {b_i}, pk0_m := {pk0_m}, ca0_m := {ca0_m}, cb0_m := {cb0_m},")
    lines.append(f"    cn_k := [{cn_str}],")
    lines.append(f"    gc_k := [{gc_str}],")
    lines.append(f"    C2_k := {C2_k}, lam_k := {lam_k}, K_U := {it['K_U']}, cloc_d := {it['cloc_d']},")
    lines.append(f"    w0_s2 := {it['w0_s2']},")
    lines.append(f"    w_terms := [{w_str}],")
    lines.append(f"    p0_s2 := {it['p0_s2']},")
    lines.append(f"    p_terms := [{p_str}],")
    lines.append(f"    blobs_A := [\n    {bA_str}],")
    lines.append(f"    blobs_B := [\n    {bB_str}] }}")
    lines.append("")
    lines.append(f"def gc_{tag}_{idx} : GroupedCertSigma :=")
    lines.append(f"  {{ a_i := {gc['a_i']}, b_i := {gc['b_i']}, pk0_u := {gc['pk0_u']}, ca0_u := {gc['ca0_u']}, cb0_u := {gc['cb0_u']},")
    lines.append(f"    C2_u := {gc['C2_u']}, lam_u := {gc['lam_u']}, c_invM1 := {gc['c_invM1']}, c_invM2 := {gc['c_invM2']},")
    lines.append(f"    c_invM3 := {gc['c_invM3']}, c_invM4 := {gc['c_invM4']}, c_invM6 := {gc['c_invM6']},")
    lines.append(f"    c_hka := {gc['c_hka']}, c_hkb := {gc['c_hkb']}, c_Phik := {gc['c_Phik']},")
    lines.append(f"    c_sch_lb := {gc['c_sch_lb']}, c_sch_ub := {gc['c_sch_ub']},")
    lines.append(f"    c_sch_rad_tot := {gc['c_sch_rad_tot']}, c_sch_shift_tot := {gc['c_sch_shift_tot']},")
    lines.append(f"    rhs_41_d2 := #[{rhs_str}] }}")
    lines.append("")
    lines.append(f"theorem cert_{tag}_{idx}_ok : compileFullCert fc_{tag}_{idx} = some gc_{tag}_{idx} := by")
    lines.append(f"  exact compile_cert_of_fast fc_{tag}_{idx} gc_{tag}_{idx} (by decide +kernel)")
    lines.append("")

def export_branch_module(mod_name: str, tag: str, a_i: int, b_i: int, root_box, certs, tree,
                         num_parts=3, max_shard_nodes=2500, max_words_per_spine_file=45000,
                         base_import="TruthMines.HigherMahlerMeasure.SubgoldenFourTermPureBridge",
                         base_spine_import="TruthMines.HigherMahlerMeasure.SubgoldenFourTermPureStream",
                         spine_only=False, star_dag=False,
                         base_dir="./TruthMines/HigherMahlerMeasure"):
    gcerts = [exact_grouped_cert_lean(it, a_i, b_i) for it in certs]
    pack_subtree_words.all41_ok = [all(r is not None for r in gc['rhs_41_d2']) for gc in gcerts]

    # Remove stale S* (and C* if not spine_only) shards from any earlier layout:
    for old_s in glob.glob(f"{base_dir}/{mod_name}S*.lean"):
        os.remove(old_s)
    if not spine_only:
        for old_c in glob.glob(f"{base_dir}/{mod_name}C*.lean"):
            os.remove(old_c)

    # 1. Balance SOS certificates across num_parts sub-modules by weight (2D=10, 1D=2):
    weights = [10 if it['kind'] == '2D' else 2 for it in certs]
    tot_w = sum(weights)
    part_bins = [[] for _ in range(num_parts)]
    cur_p = 0
    acc_w = 0
    for idx, w in enumerate(weights):
        if star_dag and part_bins[cur_p] and acc_w + w > (tot_w * (cur_p + 1)) / num_parts and cur_p + 1 < num_parts:
            cur_p += 1
        part_bins[cur_p].append(idx)
        acc_w += w
        if not star_dag and acc_w >= (tot_w * (cur_p + 1)) / num_parts and cur_p + 1 < num_parts:
            cur_p += 1

    part_mods = []
    for p_idx, idxs in enumerate(part_bins):
        if not idxs:
            continue
        pmod = f"{mod_name}C{p_idx}"
        prev_import = (
            f"import {base_import}"
            if (star_dag or not part_mods) else
            f"import TruthMines.HigherMahlerMeasure.{part_mods[-1]}"
        )
        part_mods.append(pmod)
        if spine_only:
            continue
        plines = [
            prev_import,
            "",
            f"/-!",
            f"# Pure-Kernel SOS Certificates for Subgolden Branch `{tag}` (Shard `{p_idx}`)",
            f"",
            f"Kernel-verified `compileFullCert` certificates (`{len(idxs)}` certificates) for",
            f"normalized edge branch `(a_i, b_i) = ({a_i}, {b_i})`.",
            f"-/",
            "",
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "",
            "namespace TruthMines.HigherMahlerMeasure",
            "",
        ]
        for idx in idxs:
            emit_cert_lines(plines, tag, idx, certs[idx], gcerts[idx], a_i, b_i)
        plines.append("end TruthMines.HigherMahlerMeasure")
        plines.append("")
        ppath = f"{base_dir}/{pmod}.lean"
        with open(ppath, "w") as f:
            f.write("\n".join(plines))
        print(f"Wrote {ppath} ({len(idxs)} certs, {os.path.getsize(ppath)/1024:.1f} KB)", flush=True)

    # 2. Decompose K-d tree into zero-import PureStream shards across spine sub-modules:
    shards = []
    join_defs = []
    a_p = fmt_pure_int(a_i)
    b_p = fmt_pure_int(b_i)
    def build_pure_spine(t, b, indent="  ", is_root=False):
        n_nodes, max_d = subtree_stats(t)
        if n_nodes <= max_shard_nodes or t[0] != 'split':
            ws = []
            pack_subtree_words(t, ws)
            fuel = max_d + 2
            sh_idx = len(shards)
            shards.append((sh_idx, b, fuel, ws))
            return f"{indent}shard_{tag}_{sh_idx}_pspine", 0
        _, coord, mid, left, right = t
        bL = list(b); bL[2 * coord + 1] = mid; bL = tuple(bL)
        bR = list(b); bR[2 * coord] = mid; bR = tuple(bR)
        sL, cL = build_pure_spine(left, bL, indent + "  ", False)
        sR, cR = build_pure_spine(right, bR, indent + "  ", False)
        tot_c = 1 + cL + cR
        expr = (
            f"{indent}(@PureSpineProof.split pTbl_{tag} {a_p} {b_p} "
            f"{fmt_pure_box(b)} {fmt_pure_box(bL)} {fmt_pure_box(bR)} "
            f"{coord} {fmt_pure_int(mid)} (by decide +kernel) (by decide +kernel)\n{sL}\n{sR})"
        )
        if star_dag and (not is_root) and tot_c >= 24:
            j_idx = len(join_defs)
            j_name = f"pspine_{tag}_j{j_idx}"
            j_body = textwrap.indent(textwrap.dedent(expr), "  ")
            join_defs.append((j_name, b, j_body))
            return f"{indent}{j_name}", 0
        return expr, tot_c

    pure_spine_expr, _ = build_pure_spine(tree, root_box, "  ", True)
    tot_words = sum(len(s[3]) for s in shards)
    eff_max_words = max(max_words_per_spine_file, (tot_words + 23) // 24) if star_dag else max_words_per_spine_file

    spine_bins = []
    cur_bin = []
    cur_words = 0
    for sh in shards:
        wlen = len(sh[3])
        if cur_bin and cur_words + wlen > eff_max_words:
            spine_bins.append(cur_bin)
            cur_bin = []
            cur_words = 0
        cur_bin.append(sh)
        cur_words += wlen
    if cur_bin:
        spine_bins.append(cur_bin)

    spine_mods = []
    for s_idx, s_bin in enumerate(spine_bins):
        smod = f"{mod_name}S{s_idx}"
        if not spine_mods:
            prev_imp = f"import {base_spine_import}"
        elif star_dag:
            prev_imp = f"import TruthMines.HigherMahlerMeasure.{spine_mods[0]}"
        else:
            prev_imp = f"import TruthMines.HigherMahlerMeasure.{spine_mods[-1]}"
        spine_mods.append(smod)
        slines = [
            prev_imp,
            "",
            f"/-!",
            f"# Zero-Import K-d Tree Stream Proofs for Subgolden Branch `{tag}` (Spine Batch `{s_idx}`)",
            f"",
            f"Verifies `{len(s_bin)}` packed 5D K-d tree stream shards sequentially (`Elab.async = false`,",
            f"zero Mathlib imports) via `PureStream.checkPureStream`.",
            f"-/",
            "",
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxRecDepth 4096",
            "",
            "namespace TruthMines.HigherMahlerMeasure",
            "",
            "open PureStream",
            "",
        ]
        if s_idx == 0:
            entries_str = ",\n  ".join(fmt_pure_cert_entry(gc) for gc in gcerts)
            slines.append(f"def pTbl_{tag} : List PureCertEntry := [\n  {entries_str}]")
            slines.append("")

        for sh_idx, b_sh, fuel_sh, ws_sh in s_bin:
            wblobs = pack_word_blobs_96(ws_sh, chunk_words=256)
            wb_str = ",\n    ".join(wblobs)
            slines.append(f"theorem shard_{tag}_{sh_idx}_pspine :")
            slines.append(f"    PureSpineProof pTbl_{tag} {a_p} {b_p} {fmt_pure_box(b_sh)} :=")
            slines.append(f"  PureSpineProof.shard {fuel_sh} (uDivBlobs [\n    {wb_str}]) (by decide +kernel)")
            slines.append("")

        if (not star_dag) and s_idx == len(spine_bins) - 1:
            slines.append(f"theorem pspine_{tag}_root :")
            slines.append(f"    PureSpineProof pTbl_{tag} {a_p} {b_p} {fmt_pure_box(root_box)} :=")
            slines.append(pure_spine_expr)
            slines.append("")

        slines.append("end TruthMines.HigherMahlerMeasure")
        slines.append("")
        spath = f"{base_dir}/{smod}.lean"
        with open(spath, "w") as f:
            f.write("\n".join(slines))
        print(f"Wrote {spath} ({len(s_bin)} shards, {sum(len(x[3]) for x in s_bin)} words, {os.path.getsize(spath)/1024:.1f} KB)", flush=True)

    spine_top_mod = spine_mods[-1]
    if star_dag:
        join_mod = f"{mod_name}SJoin"
        jlines = [f"import TruthMines.HigherMahlerMeasure.{sm}" for sm in spine_mods] + [
            "",
            f"/-!",
            f"# Zero-Import K-d Tree Root Join for Subgolden Branch `{tag}`",
            f"-/",
            "",
            "set_option autoImplicit false",
            "set_option Elab.async false",
            "set_option maxRecDepth 4096",
            "",
            "namespace TruthMines.HigherMahlerMeasure",
            "",
            "open PureStream",
            "",
        ]
        for j_name, j_box, j_body in join_defs:
            jlines.extend([
                f"private theorem {j_name} :",
                f"    PureSpineProof pTbl_{tag} {a_p} {b_p} {fmt_pure_box(j_box)} :=",
                j_body,
                "",
            ])
        jlines += [
            f"theorem pspine_{tag}_root :",
            f"    PureSpineProof pTbl_{tag} {a_p} {b_p} {fmt_pure_box(root_box)} :=",
            pure_spine_expr,
            "",
            "end TruthMines.HigherMahlerMeasure",
            "",
        ]
        jpath = f"{base_dir}/{join_mod}.lean"
        with open(jpath, "w") as f:
            f.write("\n".join(jlines))
        print(f"Wrote {jpath} ({len(join_defs)} helper joins, {os.path.getsize(jpath)/1024:.1f} KB)", flush=True)
        spine_top_mod = join_mod

    # 3. Emit lightweight top-level branch bridge module:
    gc_list_str = ", ".join(f"gc_{tag}_{i}" for i in range(len(certs)))
    rmax_str = ", ".join(
        f"some ({max(gc['rhs_41_d2'])})" if all(r is not None for r in gc['rhs_41_d2']) else "none"
        for gc in gcerts
    )
    top_imports = (
        [f"import TruthMines.HigherMahlerMeasure.{pm}" for pm in part_mods]
        if star_dag else
        [f"import TruthMines.HigherMahlerMeasure.{part_mods[-1]}"]
    ) + [
        f"import TruthMines.HigherMahlerMeasure.{spine_top_mod}",
        "import TruthMines.HigherMahlerMeasure.SubgoldenFourTermPureBridge",
    ]
    lines = top_imports + [
        "",
        f"/-!",
        f"# Top-Level K-d Tree & SOS Bridge Assembly for Subgolden Branch `{tag}`",
        f"",
        f"Lifts the zero-import `PureSpineProof` covering `(a_i, b_i) = ({a_i}, {b_i})` across",
        f"`{len(shards)}` K-d tree shards and `{len(certs)}` kernel-verified SOS certificates to",
        f"`SpineProofSigma`.",
        f"-/",
        "",
        "set_option autoImplicit false",
        "set_option Elab.async false",
        "set_option maxRecDepth 4096",
        "",
        "namespace TruthMines.HigherMahlerMeasure",
        "",
        f"def gcerts_{tag} : Array GroupedCertSigma := #[{gc_list_str}]",
        f"def rhsMax_{tag} : Array (Option ℤ) := #[{rmax_str}]",
        "",
        f"theorem rhsMax_{tag}_eq : rhsMax_{tag} = gcerts_{tag}.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2) := by",
        "  apply Array.ext'",
        "  rw [Array.toList_map]",
        "  decide +kernel",
        "",
        f"private theorem pTbl_{tag}_eq :",
        f"    pTbl_{tag} = buildPureTbl gcerts_{tag}.toList rhsMax_{tag}.toList := by",
        "  decide +kernel",
        "",
        f"theorem gcerts_{tag}_meta :",
        f"    gcerts_{tag}.toList.all (fun gc ↦ checkGroupedCertMeta gc {a_i} {b_i}) = true := by",
        "  decide +kernel",
        "",
        f"theorem gcerts_{tag}_compiled (c_idx : Nat) (gc : GroupedCertSigma)",
        f"    (hget : gcerts_{tag}[c_idx]? = some gc) :",
        f"    ∃ fc : FullCertData, compileFullCert fc = some gc ∧ fc.a_i = {a_i} ∧ fc.b_i = {b_i} := by",
    ]
    def emit_bsearch_compiled(lo: int, hi: int, ind: str):
        if hi - lo == 1:
            lines.append(f"{ind}have hidx : c_idx = {lo} := by omega")
            lines.append(f"{ind}rw [hidx] at hget")
            lines.append(f"{ind}injection hget with hEq")
            lines.append(f"{ind}subst hEq")
            lines.append(f"{ind}exact ⟨fc_{tag}_{lo}, cert_{tag}_{lo}_ok, rfl, rfl⟩")
            return
        mid = (lo + hi) // 2
        lines.append(f"{ind}if hlt_{lo}_{hi} : c_idx < {mid} then")
        emit_bsearch_compiled(lo, mid, ind + "  ")
        lines.append(f"{ind}else")
        emit_bsearch_compiled(mid, hi, ind + "  ")

    if len(certs) == 0:
        lines += [
            f"  have hnone : gcerts_{tag}[c_idx]? = none := Array.getElem?_eq_none (by omega)",
            "  rw [hnone] at hget; cases hget",
        ]
    else:
        lines.append(f"  if hlt_top : c_idx < {len(certs)} then")
        emit_bsearch_compiled(0, len(certs), "    ")
        lines += [
            "  else",
            f"    have hnone : gcerts_{tag}[c_idx]? = none :=",
            f"      Array.getElem?_eq_none (by change {len(certs)} ≤ c_idx; omega)",
            "    rw [hnone] at hget; cases hget",
        ]
    lines += [
        "",
        f"theorem spine_{tag}_ok :",
        f"    SpineProofSigma gcerts_{tag} (gcerts_{tag}.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2)) {a_i} {b_i}",
        f"      {fmt_box_lean(root_box)} :=",
        f"  spineProofSigma_of_pure gcerts_{tag} rhsMax_{tag} pTbl_{tag} {a_i} {b_i}",
        f"    rfl pTbl_{tag}_eq rhsMax_{tag}_eq pspine_{tag}_root",
        "",
        "end TruthMines.HigherMahlerMeasure",
        "",
    ]

    out_path = f"{base_dir}/{mod_name}.lean"
    with open(out_path, "w") as f:
        f.write("\n".join(lines))
    print(f"[{tag}] Exported {len(certs)} certs ({len(part_mods)} C-parts) + {len(shards)} shards ({tot_words} words across {len(spine_mods)} S-parts) -> {out_path} ({os.path.getsize(out_path)/1024:.1f} KB)", flush=True)
    return spine_mods[-1]

def recompact_tree_with_pool(root_box, a_i: int, b_i: int, certs_pool: list, old_tree, max_splits_cap: int):
    import generate_final_lean_bundle_w1e4a as gfb
    import run_fast_bundle_v4_w1e4a as v4
    t0 = time.time()
    n_old, d_old = subtree_stats(old_tree)
    weights = [4.5, 2.2, 2.8, 2.2, 1.05]
    stats = {'splits': 0, 'max_d': 0}
    gcerts = [c['gcert_sig'] for c in certs_pool]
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

    def rec(b, bdepth, clamp_fuel):
        if bdepth > stats['max_d']:
            stats['max_d'] = bdepth
        r_inf, aux = tsb.box_aux_sigma(b, a_i, b_i)
        if r_inf is not None:
            return ('infeasible', r_inf)
        H_max = aux[3]
        ht_v, (u_m, rho_m) = tsb.best_tan_params(b)
        if ht_v > H_max:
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
                return ('cert', u_m, rho_m, [(c_i, tc, ts)] * 41)
            lv[c_i] = v + r_max

        winners = []
        all_ok = True
        for m_i in range(41):
            bv = -10**18
            bt = None
            for c_i, gc, _, _ in uni_2d:
                v = lv[c_i] - gc['rhs_41_d2'][m_i]
                if v > bv:
                    bv = v
                    bt = (c_i, taus[c_i][0], taus[c_i][1])
                    if v > 0:
                        break
            if bv <= 0:
                for c_i, gc, _ in mode_1d[m_i]:
                    tc, ts = gfb.choose_tau_sigma(gc, b, aux, hLb)
                    v = tsb.eval_cert_sigma_margin_d2(gc, m_i, b, aux, hLb, tc, ts)
                    if v > bv:
                        bv = v
                        bt = (c_i, tc, ts)
                        if v > 0:
                            break
            if bv <= 0:
                all_ok = False
                break
            winners.append(bt)
        if all_ok:
            return ('cert', u_m, rho_m, winners)

        if clamp_fuel > 0 and stats['splits'] < max_splits_cap:
            cl_sp = v4.try_clamp_split_v4(b, aux, a_i, b_i)
            if cl_sp is not None:
                coord, mid, side, dead_leaf = cl_sp
                stats['splits'] += 1
                if side == 'left':
                    br = list(b); br[2*coord] = mid
                    return ('split', coord, mid, dead_leaf, rec(tuple(br), bdepth, clamp_fuel - 1))
                else:
                    bl = list(b); bl[2*coord + 1] = mid
                    return ('split', coord, mid, rec(tuple(bl), bdepth, clamp_fuel - 1), dead_leaf)

        splittable = [c for c in range(5) if b[2*c + 1] - b[2*c] > 1]
        if (not splittable) or bdepth >= 128 or stats['splits'] >= max_splits_cap:
            raise RuntimeError(f"recompact hit limit at depth={bdepth}, splits={stats['splits']}")

        best_c = max(splittable, key=lambda c: weights[c] * (b[2*c + 1] - b[2*c]))
        lo_c, hi_c = b[2*best_c], b[2*best_c + 1]
        mid = 0 if (best_c == 4 and lo_c < -20000 and hi_c > 20000) else (lo_c + hi_c) // 2
        bl = list(b); bl[2*best_c + 1] = mid
        br = list(b); br[2*best_c] = mid
        stats['splits'] += 1
        return ('split', best_c, mid, rec(tuple(bl), bdepth + 1, 8), rec(tuple(br), bdepth + 1, 8))

    t_new = rec(root_box, 0, 16)
    if not gfb.check_sigma_tree_py(t_new, root_box, a_i, b_i, gcerts):
        raise RuntimeError("recompact check_sigma_tree_py failed")
    c_new, t_new = gfb.prune_unused_from_tree(t_new, certs_pool, root_box, a_i, b_i)
    if not gfb.check_sigma_tree_py(t_new, root_box, a_i, b_i, [c['gcert_sig'] for c in c_new]):
        raise RuntimeError("recompact pruned check_sigma_tree_py failed")
    n_new, d_new = subtree_stats(t_new)
    print(f"[recompact] {n_old} nodes (d={d_old}) -> {n_new} nodes (d={d_new}), certs {len(certs_pool)} -> {len(c_new)} in {time.time()-t0:.1f}s", flush=True)
    if n_new < n_old:
        return c_new, t_new
    return certs_pool, old_tree

if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if mode == 'a2_spine':
        certs_A2, tree_A2, stats_A2 = pickle.load(open('/tmp/certified_A2_cache_w1e4a.pkl', 'rb'))
        root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
        export_branch_module("SubgoldenFourTermCertA2", "A2", 1, 1, root_A2, certs_A2, tree_A2,
                             num_parts=3, max_shard_nodes=2500, max_words_per_spine_file=45000, spine_only=True)
    elif mode == 'a2':
        certs_A2, tree_A2, stats_A2 = pickle.load(open('/tmp/certified_A2_cache_w1e4a.pkl', 'rb'))
        root_A2 = (1_187_500, 1_618_035, 0, 614_740, -2_100_000, 100_000, -1_000_000, 1_000_000, -1_618_100, 1_618_100)
        export_branch_module("SubgoldenFourTermCertA2", "A2", 1, 1, root_A2, certs_A2, tree_A2,
                             num_parts=3, max_shard_nodes=2500, max_words_per_spine_file=45000)
    elif mode == 'b':
        bnd = pickle.load(open('/tmp/final_verified_bundle_w1e4a.pkl', 'rb'))
        certs_b_use, tree_b_use = bnd['certs_B'], bnd['tree_B']
        try:
            old_sp = int(bnd.get('stats_B', {}).get('splits', 2500000))
            certs_b_use, tree_b_use = recompact_tree_with_pool(
                bnd['root_B'], 1, 0, certs_b_use, tree_b_use, old_sp
            )
            with open('/tmp/final_verified_bundle_recompacted_w1e4a.pkl', 'wb') as f_rc:
                pickle.dump({**bnd, 'certs_B': certs_b_use, 'tree_B': tree_b_use}, f_rc)
        except Exception as exc:
            print(f"[recompact] Fallback to original tree_B ({exc})", flush=True)
            certs_b_use, tree_b_use = bnd['certs_B'], bnd['tree_B']
        tot_w_b = sum(10 if it['kind'] == '2D' else 2 for it in certs_b_use)
        n_parts_b = min(16, max(6, (tot_w_b + 15) // 16))
        export_branch_module("SubgoldenFourTermCertB", "B", 1, 0, bnd['root_B'], certs_b_use, tree_b_use,
                             num_parts=n_parts_b, max_shard_nodes=2500, max_words_per_spine_file=50000,
                             base_import="TruthMines.HigherMahlerMeasure.SubgoldenFourTermPureBridge",
                             base_spine_import="TruthMines.HigherMahlerMeasure.SubgoldenFourTermPureStream",
                             star_dag=True)
    else:
        bnd = pickle.load(open('/tmp/final_verified_bundle_w1e4a.pkl', 'rb'))
        last_s = export_branch_module("SubgoldenFourTermCertA2", "A2", 1, 1, bnd['root_A2'], bnd['certs_A2'], bnd['tree_A2'],
                                      num_parts=3, max_shard_nodes=2500, max_words_per_spine_file=45000)
        tot_w_b = sum(10 if it['kind'] == '2D' else 2 for it in bnd['certs_B'])
        n_parts_b = max(6, (tot_w_b + 19) // 20)
        export_branch_module("SubgoldenFourTermCertB", "B", 1, 0, bnd['root_B'], bnd['certs_B'], bnd['tree_B'],
                             num_parts=n_parts_b, max_shard_nodes=2500, max_words_per_spine_file=45000,
                             base_import="TruthMines.HigherMahlerMeasure.SubgoldenFourTermCertA2",
                             base_spine_import=f"TruthMines.HigherMahlerMeasure.{last_s}")
