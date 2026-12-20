import math, pickle, time
import numpy as np

D = 1_000_000
D2 = D * D

def sq_min_int(l: int, u: int) -> int:
    if u < 0:
        return (u * u) // D
    elif 0 < l:
        return (l * l) // D
    return 0

def sq_max_int(l: int, u: int) -> int:
    m = max(abs(l), abs(u))
    return (m * m + D - 1) // D

def mul_iv_int(al: int, ah: int, bl: int, bh: int):
    p1 = al * bl; p2 = al * bh; p3 = ah * bl; p4 = ah * bh
    lo = min(p1, p2, p3, p4) // D
    hi = (max(p1, p2, p3, p4) + D - 1) // D
    return lo, hi

def box_infeasible_reason(box, a_i: int, b_i: int):
    """Exact integer mirror of Lean's boxInfeasibleReason!
       box = (m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, f_lo, f_hi)
       Returns reason in 0..6 if provably infeasible, else None, plus helper tuple."""
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, f_lo, f_hi = box
    # 0. padeLog4 budget:
    num = 5 * (m_lo*m_lo - D2) * (5*m_lo*m_lo + 32*D*m_lo + 5*D2)
    den = 6 * (m_lo**4 + 16*D*(m_lo**3) + 36*D2*(m_lo**2) + 16*(D**3)*m_lo + (D**4))
    pade_sq_lo = (D * num * num) // (den * den)
    e_bud_hi = 2 * (307370 - pade_sq_lo)
    if e_lo + sq_min_int(p_lo, p_hi) > e_bud_hi:
        return 0, None

    # 1. H_max:
    m2_lo = (m_lo * m_lo) // D
    m2_hi = (m_hi * m_hi + D - 1) // D
    denom1 = m2_hi - D
    if denom1 <= 0:
        return 1, None
    H_max_a = denom1 - (m2_lo * sq_min_int(h_lo + a_i*D, h_hi + a_i*D)) // denom1
    H_max_b = denom1 - (m2_lo * sq_min_int(h_lo + b_i*D, h_hi + b_i*D)) // denom1
    H_max = min(H_max_a, H_max_b)
    if H_max < 0:
        return 1, None

    # 2. W_max:
    m4_lo = (m2_lo * m2_lo) // D
    m4_hi = (m2_hi * m2_hi + D - 1) // D
    denom2 = m4_hi - D
    if denom2 <= 0:
        return 2, None
    u_lo, u_hi = mul_iv_int(m2_lo, m2_hi, f_lo, f_hi)
    ab_d = (a_i - b_i) * D
    W_max_p = denom2 - (m4_lo * sq_min_int(u_lo + ab_d, u_hi + ab_d)) // denom2
    W_max_m = denom2 - (m4_lo * sq_min_int(u_lo - ab_d, u_hi - ab_d)) // denom2
    W_max = min(W_max_p, W_max_m)
    if W_max < 0:
        return 2, None

    # 3. (h_k - psi_k)^2 <= E_low * H_low:
    dh2_min = sq_min_int(h_lo - p_hi, h_hi - p_lo)
    if dh2_min * D > e_hi * H_max:
        return 3, None

    # 4. (M^2 Phi_k - (2 psi_k + a + b))^2 <= 4 E_low W_low:
    ab_s = (a_i + b_i) * D
    wk2_min = sq_min_int(u_lo - (2*p_hi + ab_s), u_hi - (2*p_lo + ab_s))
    if wk2_min * D > 4 * e_hi * W_max:
        return 4, None

    # 5. |sigma| <= H_low:
    sig_lo = u_lo - (2*h_hi + ab_s)
    sig_hi = u_hi - (2*h_lo + ab_s)
    sig_abs_min = (-sig_hi) if sig_hi < 0 else (sig_lo if 0 < sig_lo else 0)
    if sig_abs_min > H_max:
        return 5, None

    # 6. Coupled hcs_coupled:
    sig_abs_max = max(abs(sig_lo), abs(sig_hi))
    dh2_max = sq_max_int(h_lo - p_hi, h_hi - p_lo)
    if e_hi * sig_abs_max <= 2 * D * dh2_min:
        if 4 * ((dh2_min * D) ** 2) + ((e_lo * sig_abs_min) ** 2) > 4 * e_hi * dh2_max * H_max * D:
            return 6, None

    aux = (e_bud_hi, m2_lo, m2_hi, H_max, W_max, dh2_min, dh2_max, sig_abs_min, sig_abs_max)
    return None, aux

def best_hLb_on_box(box, aux):
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, f_lo, f_hi = box
    e_bud_hi, m2_lo, m2_hi, H_max, W_max, dh2_min, dh2_max, sig_abs_min, sig_abs_max = aux
    best_h, best_r = 0, 0
    if sig_abs_min > best_h:
        best_h, best_r = sig_abs_min, 1
    if e_hi > 0:
        h2 = (dh2_min * D) // e_hi
        if h2 > best_h:
            best_h, best_r = h2, 2
        if dh2_max > 0 and e_hi * sig_abs_max <= 2 * D * dh2_min:
            h3 = (4 * ((dh2_min * D) ** 2) + ((e_lo * sig_abs_min) ** 2)) // (4 * e_hi * dh2_max * D)
            if h3 > best_h:
                best_h, best_r = h3, 3
    return best_h, best_r

def verify_hLb_reason(box, aux, hLb: int, hReason: int) -> bool:
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, f_lo, f_hi = box
    e_bud_hi, m2_lo, m2_hi, H_max, W_max, dh2_min, dh2_max, sig_abs_min, sig_abs_max = aux
    if hLb < 0: return False
    if hReason == 0:
        return hLb == 0
    elif hReason == 1:
        return hLb <= sig_abs_min
    elif hReason == 2:
        return e_hi > 0 and hLb * e_hi <= dh2_min * D
    elif hReason == 3:
        return (e_hi > 0 and dh2_max > 0 and e_hi * sig_abs_max <= 2 * D * dh2_min and
                4 * e_hi * dh2_max * hLb * D <= 4 * ((dh2_min * D) ** 2) + ((e_lo * sig_abs_min) ** 2))
    return False

def group_cert_int(cert, a_i: int, b_i: int, rhs_const_41_u):
    """Pre-groups the 69 integer coeffs cn_u into exact micro-scaled integer scalars!
       rhs_const_41_u[m]: ceiling integer >= D^2 * (U_m + n2g_m / (4 * lam)) for mode m in 0..40!"""
    pk0, ca0, cb0, cn, gc, C2, lam = cert
    pk0_u = int(round(pk0 * D))
    ca0_u = int(round(ca0 * D))
    cb0_u = int(round(cb0 * D))
    cn_u = [int(round(float(x) * D)) for x in cn]
    C2_u = int(round(C2 * D))
    lam_u = int(round(lam * D))
    ab_d = a_i - b_i

    # Mirror build_compact_basis order (n = 0, 1, 2, 3) EXACTLY!
    c_invM = {1: 0, 2: 0, 3: 0, 4: 0, 6: 0}
    c_hka = 0; c_hkb = 0; c_Phik = 0
    c_sch_lb = 0; c_sch_ub = 0; c_sch_rad_tot = 0; c_sch_shift_tot = 0
    idx = 0
    # n = 0 (indices 0..15, 16 items):
    c_invM[2] += cn_u[idx]; idx += 1
    c_Phik += cn_u[idx]; idx += 1
    idx += 4
    for r in (2, 3):
        c_invM[2*r] += cn_u[idx]; idx += 1
        idx += 4
    assert idx == 16
    # n = 1 (indices 16..48, 33 items):
    c_invM[1] += cn_u[idx]; idx += 1
    c_hka += cn_u[idx]; idx += 1
    idx += 4 # zeros
    c_invM[1] += cn_u[idx]; idx += 1
    c_hkb += cn_u[idx]; idx += 1
    idx += 4 # zeros
    c_invM[3] += cn_u[idx]; idx += 1
    c_invM[3] += cn_u[idx]; idx += 1
    c_invM[3] += cn_u[idx] * ab_d; idx += 1
    idx += 6 # zeros
    for _ in range(12): # 3 * 4 sch_shift
        assert cn_u[idx] >= 0
        c_sch_shift_tot += cn_u[idx]; idx += 1
    assert idx == 49
    # n = 2 (indices 49..73, 25 items):
    c_invM[2] += cn_u[idx]; idx += 1
    c_Phik += cn_u[idx]; c_invM[2] += cn_u[idx] * ab_d; idx += 1 # B1sq_k
    idx += 4
    c_invM[2] += cn_u[idx]; idx += 1
    c_Phik += cn_u[idx]; c_invM[2] -= cn_u[idx] * ab_d; idx += 1 # B2sq_k
    idx += 4
    c_invM[4] += cn_u[idx]; idx += 1
    c_invM[4] += cn_u[idx]; idx += 1
    c_invM[4] += cn_u[idx] * (2 * ab_d); idx += 1
    idx += 6
    assert cn_u[idx] >= 0 and cn_u[idx+1] >= 0 and cn_u[idx+2] >= 0 and cn_u[idx+3] >= 0
    c_sch_lb = cn_u[idx]; c_sch_ub = cn_u[idx+1]
    c_sch_rad_tot = cn_u[idx] + cn_u[idx+1] + cn_u[idx+2] + cn_u[idx+3]; idx += 4
    assert idx == 74
    # n = 3 (indices 74..84, 11 items):
    c_invM[3] += cn_u[idx]; idx += 1
    c_invM[3] += cn_u[idx]; idx += 1
    c_invM[3] += cn_u[idx] * (3 * ab_d); idx += 1
    idx += 8
    assert idx == 85
    return {
        'a_i': a_i, 'b_i': b_i,
        'pk0_u': pk0_u, 'ca0_u': ca0_u, 'cb0_u': cb0_u,
        'C2_u': C2_u, 'lam_u': lam_u,
        'c_invM': c_invM, 'c_hka': c_hka, 'c_hkb': c_hkb, 'c_Phik': c_Phik,
        'c_sch_lb': c_sch_lb, 'c_sch_ub': c_sch_ub,
        'c_sch_rad_tot': c_sch_rad_tot, 'c_sch_shift_tot': c_sch_shift_tot,
        'rhs_41_d2': rhs_const_41_u # list of 41 ints (None/-1 if 1D cert not covering mode m)
    }

def eval_cert_box_margin_d2(gcert, mode_m: int, box, aux, hLb: int, tc: int, ts: int) -> int:
    """Exact integer lower bound on D^2 * (LHS - RHS) on `box`!
       tc, ts > 0 are in milli (tau = tc / 1000). Returns margin_d2 (valid if > 0)."""
    rhs_base = gcert['rhs_41_d2'][mode_m]
    if rhs_base is None or tc <= 0 or ts <= 0:
        return -10**18
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, f_lo, f_hi = box
    e_bud_hi, m2_lo, m2_hi, _, _, _, _, _, _ = aux
    a_u = gcert['a_i'] * D; b_u = gcert['b_i'] * D

    # Powers of 1/M in scale D:
    inv_lo = {}; inv_hi = {}
    inv_lo[1] = D2 // m_hi
    inv_hi[1] = (D2 + m_lo - 1) // m_lo
    for s in range(2, 7):
        inv_lo[s] = (inv_lo[s-1] * inv_lo[1]) // D
        inv_hi[s] = (inv_hi[s-1] * inv_hi[1] + D - 1) // D

    lhs_d2 = 0
    for s, c_s in gcert['c_invM'].items():
        lhs_d2 += c_s * (inv_lo[s] if c_s >= 0 else inv_hi[s])

    qa_lo, qa_hi = mul_iv_int(h_lo + a_u, h_hi + a_u, inv_lo[1], inv_hi[1])
    lhs_d2 += gcert['c_hka'] * (qa_lo if gcert['c_hka'] >= 0 else qa_hi)

    qb_lo, qb_hi = mul_iv_int(h_lo + b_u, h_hi + b_u, inv_lo[1], inv_hi[1])
    lhs_d2 += gcert['c_hkb'] * (qb_lo if gcert['c_hkb'] >= 0 else qb_hi)

    lhs_d2 += gcert['c_Phik'] * (f_lo if gcert['c_Phik'] >= 0 else f_hi)

    # Schur cross terms:
    ca0_u = gcert['ca0_u']; cb0_u = gcert['cb0_u']
    al_p = h_lo + a_u + ca0_u; ah_p = h_hi + a_u + ca0_u
    bl_p = h_lo + b_u + cb0_u; bh_p = h_hi + b_u + cb0_u
    ab_prod_lo, ab_prod_hi = mul_iv_int(al_p, ah_p, bl_p, bh_p)
    cen_lo = D + hLb + ab_prod_lo
    cen_hi = D + hLb + ab_prod_hi
    c_diff = gcert['c_sch_lb'] - gcert['c_sch_ub']
    cen_term_lo, cen_term_hi = mul_iv_int(cen_lo, cen_hi, inv_lo[2], inv_hi[2])
    lhs_d2 += c_diff * (cen_term_lo if c_diff >= 0 else cen_term_hi)

    # Delta_1^2 upper bound (in scale D): ((1 + ca0^2) * M^2 - 1 - hLb - (a'+ca0)^2)
    one_p_ca2_hi = D + (ca0_u * ca0_u + D - 1) // D
    one_p_cb2_hi = D + (cb0_u * cb0_u + D - 1) // D
    d1_sq_hi = max(0, (one_p_ca2_hi * m2_hi + D - 1) // D - D - hLb - sq_min_int(al_p, ah_p))
    d2_sq_hi = max(0, (one_p_cb2_hi * m2_hi + D - 1) // D - D - hLb - sq_min_int(bl_p, bh_p))
    # err_cross_num_hi >= (tc/1000 * d1_sq_hi + 1000/tc * d2_sq_hi) / 2 in scale D:
    err_cross_num_hi = ((tc * d1_sq_hi + 999) // 1000 + (1000 * d2_sq_hi + tc - 1) // tc + 1) // 2
    err_cross_hi = (err_cross_num_hi * inv_hi[2] + D - 1) // D
    lhs_d2 -= gcert['c_sch_rad_tot'] * err_cross_hi

    # Shifted B1 Schur error upper bound:
    err_sh_num_hi = ((ts * d1_sq_hi + 999) // 1000 + (1000 * D + ts - 1) // ts + 1) // 2
    err_sh_hi = (err_sh_num_hi * inv_hi[1] + D - 1) // D
    lhs_d2 -= gcert['c_sch_shift_tot'] * err_sh_hi

    # RHS variance upper bound (using E_tail <= E_bud - E_low - psi_k^2, so psi_k^2 cancels!):
    # 2(C2 + lam)(E_bud + pk0^2 - 2*pk0*psi_k) - 2*lam*E_low!
    C2_u = gcert['C2_u']; lam_u = gcert['lam_u']; pk0_u = gcert['pk0_u']
    pk0_sq_hi = (pk0_u * pk0_u + D - 1) // D
    lin_psi_hi = (-2 * pk0_u * p_lo) // D + 1 if pk0_u >= 0 else (-2 * pk0_u * p_hi + D - 1) // D
    # Exact upper bound on -2 * pk0 * psi_k in scale D:
    p_end = p_lo if pk0_u >= 0 else p_hi
    neg2_pk_psi_hi = (-2 * pk0_u * p_end + D - 1) // D
    var_d2_hi = 2 * (C2_u + lam_u) * (e_bud_hi + pk0_sq_hi + neg2_pk_psi_hi) - 2 * lam_u * e_lo
    rhs_d2_hi = rhs_base + var_d2_hi
    return lhs_d2 - rhs_d2_hi

def choose_tau_milli(gcert, box, hLb: int):
    m_lo, m_hi, e_lo, e_hi, h_lo, h_hi, p_lo, p_hi, f_lo, f_hi = box
    m_mid = 0.5 * (m_lo + m_hi) / D
    h_mid = 0.5 * (h_lo + h_hi) / D
    h_f = hLb / D
    ca0 = gcert['ca0_u'] / D; cb0 = gcert['cb0_u'] / D
    ap = h_mid + gcert['a_i'] + ca0
    bp = h_mid + gcert['b_i'] + cb0
    d1 = math.sqrt(max(1e-8, (1.0 + ca0*ca0)*(m_mid*m_mid) - 1.0 - h_f - ap*ap))
    d2 = math.sqrt(max(1e-8, (1.0 + cb0*cb0)*(m_mid*m_mid) - 1.0 - h_f - bp*bp))
    tc = max(1, min(50000, int(round(1000.0 * d2 / max(d1, 1e-4)))))
    ts = max(1, min(50000, int(round(1000.0 / max(d1, 1e-4)))))
    return tc, ts

def check_box_tree_py(tree, box, a_i: int, b_i: int, gcerts) -> bool:
    """Exact 1-to-1 Python mirror of Lean's `checkBoxTree`!"""
    kind = tree[0]
    if kind == 'split':
        _, coord, mid, left, right = tree
        b_list = list(box)
        if not (b_list[2*coord] <= mid <= b_list[2*coord + 1]):
            return False
        b_left = list(box); b_left[2*coord + 1] = mid
        b_right = list(box); b_right[2*coord] = mid
        return (check_box_tree_py(left, tuple(b_left), a_i, b_i, gcerts) and
                check_box_tree_py(right, tuple(b_right), a_i, b_i, gcerts))
    elif kind == 'infeasible':
        _, reason_claimed = tree
        r_actual, _ = box_infeasible_reason(box, a_i, b_i)
        return r_actual == reason_claimed
    elif kind == 'cert':
        _, hLb, hReason, mode_list = tree
        if len(mode_list) != 41:
            return False
        r_inf, aux = box_infeasible_reason(box, a_i, b_i)
        if aux is None:
            return False
        if not verify_hLb_reason(box, aux, hLb, hReason):
            return False
        for m_idx, (c_idx, tc, ts) in enumerate(mode_list):
            if c_idx < 0 or c_idx >= len(gcerts):
                return False
            if eval_cert_box_margin_d2(gcerts[c_idx], m_idx, box, aux, hLb, tc, ts) <= 0:
                return False
        return True
    return False

def build_kdtree_branch(root_box, a_i: int, b_i: int, gcerts, max_depth=26):
    weights = [4.0, 2.2, 2.4, 1.6, 0.9]
    stats = {'infeasible': 0, 'cert': 0, 'splits': 0, 'max_d': 0}

    # Precompute candidate tau pairs per cert on a box
    def rec(box, depth, active_modes=None):
        if depth > stats['max_d']:
            stats['max_d'] = depth
        r_inf, aux = box_infeasible_reason(box, a_i, b_i)
        if r_inf is not None:
            stats['infeasible'] += 1
            return ('infeasible', r_inf)
        hLb, hReason = best_hLb_on_box(box, aux)
        assert verify_hLb_reason(box, aux, hLb, hReason)

        taus = [choose_tau_milli(gc, box, hLb) for gc in gcerts]
        mode_winners = []
        all_ok = True
        worst_m_val = 10**18
        for m_i in range(41):
            best_v = -10**18; best_tup = None
            for c_i, gc in enumerate(gcerts):
                if gc['rhs_41_d2'][m_i] is None:
                    continue
                tc, ts = taus[c_i]
                v = eval_cert_box_margin_d2(gc, m_i, box, aux, hLb, tc, ts)
                if v > best_v:
                    best_v = v; best_tup = (c_i, tc, ts)
            if best_v <= 0:
                all_ok = False
                if best_v < worst_m_val:
                    worst_m_val = best_v
                break
            mode_winners.append(best_tup)
        if all_ok and len(mode_winners) == 41:
            stats['cert'] += 1
            return ('cert', hLb, hReason, mode_winners)

        if depth >= max_depth:
            raise RuntimeError(f"Max depth {max_depth} exceeded on box={box}, worst_m_val={worst_m_val}")

        # Pick best coordinate to split!
        best_c = max(range(5), key=lambda c: weights[c] * (box[2*c + 1] - box[2*c]))
        lo_c, hi_c = box[2*best_c], box[2*best_c + 1]
        if hi_c - lo_c <= 1:
            raise RuntimeError(f"Atomic box uncertified: {box}")
        mid = (lo_c + hi_c) // 2
        b_l = list(box); b_l[2*best_c + 1] = mid
        b_r = list(box); b_r[2*best_c] = mid
        stats['splits'] += 1
        return ('split', best_c, mid, rec(tuple(b_l), depth + 1), rec(tuple(b_r), depth + 1))

    tree = rec(root_box, 0)
    assert check_box_tree_py(tree, root_box, a_i, b_i, gcerts)
    return tree, stats
