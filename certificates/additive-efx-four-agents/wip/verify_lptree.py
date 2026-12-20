import os, sys, time, math, itertools, multiprocessing as mp
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import z3

sys.path.append(os.path.dirname(os.path.abspath(__file__)))
import verify_ccs_flat as vflat


def parse_z3_lin_expr(expr, var_idx_map, memo=None):
    """Parse a Z3 linear expression into (coeffs_dict {col: Fraction}, const_Fraction)."""
    if memo is None:
        memo = {}
    def rec(e):
        eid = e.get_id()
        if eid in memo:
            return memo[eid]
        if z3.is_rational_value(e):
            res = ({}, Fraction(e.numerator_as_long(), e.denominator_as_long()))
        elif z3.is_int_value(e):
            res = ({}, Fraction(e.as_long(), 1))
        elif e.num_args() == 0:
            name = e.decl().name()
            if name not in var_idx_map:
                var_idx_map[name] = (len(var_idx_map), e)
            col = var_idx_map[name][0]
            res = ({col: Fraction(1)}, Fraction(0))
        else:
            knd = e.decl().kind()
            chs = [rec(e.arg(i)) for i in range(e.num_args())]
            if knd == z3.Z3_OP_ADD:
                d = {}
                c = Fraction(0)
                for dc, cc in chs:
                    c += cc
                    for col, val in dc.items():
                        nv = d.get(col, Fraction(0)) + val
                        if nv == 0: d.pop(col, None)
                        else: d[col] = nv
                res = (d, c)
            elif knd == z3.Z3_OP_SUB:
                d = dict(chs[0][0])
                c = chs[0][1]
                for dc, cc in chs[1:]:
                    c -= cc
                    for col, val in dc.items():
                        nv = d.get(col, Fraction(0)) - val
                        if nv == 0: d.pop(col, None)
                        else: d[col] = nv
                res = (d, c)
            elif knd == z3.Z3_OP_UMINUS:
                d = {col: -val for col, val in chs[0][0].items()}
                res = (d, -chs[0][1])
            elif knd == z3.Z3_OP_MUL:
                assert len(chs) == 2
                if not chs[0][0]:
                    scale, (dc, cc) = chs[0][1], chs[1]
                elif not chs[1][0]:
                    scale, (dc, cc) = chs[1][1], chs[0]
                else:
                    raise ValueError(f"Nonlinear mul: {e}")
                if scale == 0:
                    res = ({}, Fraction(0))
                else:
                    res = ({col: val * scale for col, val in dc.items()}, cc * scale)
            else:
                raise ValueError(f"Unsupported Z3 op kind {knd} in {e}")
        memo[eid] = res
        return res
    return rec(expr)


def parse_z3_ineq(lit, var_idx_map, expr_memo=None, lit_memo=None):
    """
    Convert Z3 linear inequality lit into canonical integer tuple representing:
      sum_j coeff[j] * x_j >= rhs  (if strict=False)
      sum_j coeff[j] * x_j >  rhs  (if strict=True)
    Returns:
      ('CONST', True/False) if constant, else ('INEQ', canon_key, dict_int_coeffs, int_rhs, is_strict)
    """
    orig_id = lit.get_id()
    if lit_memo is not None and orig_id in lit_memo:
        return lit_memo[orig_id]
    is_neg = False
    if z3.is_not(lit):
        is_neg = True
        lit = lit.arg(0)
    if z3.is_true(lit):
        res = ('CONST', not is_neg)
        if lit_memo is not None: lit_memo[orig_id] = res
        return res
    if z3.is_false(lit):
        res = ('CONST', is_neg)
        if lit_memo is not None: lit_memo[orig_id] = res
        return res
    knd = lit.decl().kind()
    d0, c0 = parse_z3_lin_expr(lit.arg(0), var_idx_map, expr_memo)
    d1, c1 = parse_z3_lin_expr(lit.arg(1), var_idx_map, expr_memo)
    # Build lhs - rhs:
    # GE: a0 >= a1 <=> (a0 - a1) >= 0
    # GT: a0 >  a1 <=> (a0 - a1) >  0
    # LE: a0 <= a1 <=> (a1 - a0) >= 0
    # LT: a0 <  a1 <=> (a1 - a0) >  0
    if is_neg:
        # ~(a0 >= a1) <=> a0 < a1; ~(a0 > a1) <=> a0 <= a1; ~(a0 <= a1) <=> a0 > a1; ~(a0 < a1) <=> a0 >= a1
        flip_map = {
            z3.Z3_OP_GE: z3.Z3_OP_LT,
            z3.Z3_OP_GT: z3.Z3_OP_LE,
            z3.Z3_OP_LE: z3.Z3_OP_GT,
            z3.Z3_OP_LT: z3.Z3_OP_GE,
        }
        knd = flip_map[knd]
    if knd in (z3.Z3_OP_GE, z3.Z3_OP_GT):
        sign = 1
        is_strict = (knd == z3.Z3_OP_GT)
    elif knd in (z3.Z3_OP_LE, z3.Z3_OP_LT):
        sign = -1
        is_strict = (knd == z3.Z3_OP_LT)
    else:
        raise ValueError(f"Non-ineq literal: {lit}")

    # sum_j (sign*(d0[j]-d1[j])) * x_j >= sign*(c1 - c0)
    diff = {}
    for col in set(d0.keys()) | set(d1.keys()):
        v = sign * (d0.get(col, Fraction(0)) - d1.get(col, Fraction(0)))
        if v != 0:
            diff[col] = v
    rhs = sign * (c1 - c0)
    if not diff:
        val_ok = (0 > rhs) if is_strict else (0 >= rhs)
        return ('CONST', val_ok)

    # Clear denominators and divide by positive GCD for canonical dedup!
    lcm_den = 1
    for v in diff.values():
        lcm_den = math.lcm(lcm_den, v.denominator)
    lcm_den = math.lcm(lcm_den, rhs.denominator)
    int_d = {col: int(v * lcm_den) for col, v in diff.items()}
    int_rhs = int(rhs * lcm_den)
    g = abs(int_rhs)
    for iv in int_d.values():
        g = math.gcd(g, abs(iv))
    if g > 1:
        int_d = {col: iv // g for col, iv in int_d.items()}
        int_rhs //= g
    canon_key = (tuple(sorted(int_d.items())), int_rhs, is_strict)
    res = ('INEQ', canon_key, int_d, int_rhs, is_strict)
    if lit_memo is not None:
        lit_memo[orig_id] = res
    return res


def build_pure_lp_subcase(ccs, rc_map, ep_map):
    """
    Build a 100% disjunction-free QF_LRA base polytope + zenv for fixed:
      rc_map[k] in {0, 1, 2}  (|R_k| = 0, |R_k| = 1, |R_k| >= 2) for each k with ccs[k] == 3
      ep_map[k] in BELL4      (argmin leader tuple) for each k with ccs[k] == 3
    """
    s = z3.SolverFor("QF_LRA")
    V = [[None]*4 for _ in range(4)]
    rv = [[None]*4 for _ in range(4)]
    rv_ub_orig = [[[None] for _ in range(4)] for _ in range(4)]
    rv_lbs_orig = [[[None] for _ in range(4)] for _ in range(4)]
    mmin = [[None]*4 for _ in range(4)]
    mmax_ub_orig = [[None]*4 for _ in range(4)]
    items_in = [[] for _ in range(4)]
    item_guards = [[] for _ in range(4)]
    cand_min_items = [[] for _ in range(4)]
    same_pairs_k = [{} for _ in range(4)]
    Ek_vars = [None]*4
    Rk_vars = [None]*4

    for k, ck in enumerate(ccs):
        if ck == 0:
            for i in range(4):
                V[k][i] = z3.RealVal(0); rv[k][i] = z3.RealVal(0); mmin[k][i] = z3.RealVal(0)
                rv_ub_orig[k][i] = [z3.RealVal(0)]; rv_lbs_orig[k][i] = [z3.RealVal(0)]
                mmax_ub_orig[k][i] = [z3.RealVal(0)]
        elif ck == 1:
            e = [z3.Real(f"e_{k}_{i}") for i in range(4)]
            for i in range(4):
                s.add(e[i] > 0); V[k][i] = e[i]; rv[k][i] = z3.RealVal(0); mmin[k][i] = e[i]
                rv_ub_orig[k][i] = [z3.RealVal(0)]; rv_lbs_orig[k][i] = [z3.RealVal(0)]
                mmax_ub_orig[k][i] = [e[i]]
            items_in[k].append(e); item_guards[k].append(True)
            cand_min_items[k] = [e]
        elif ck == 2:
            x = [z3.Real(f"x_{k}_{i}") for i in range(4)]
            y = [z3.Real(f"y_{k}_{i}") for i in range(4)]
            items_in[k].extend([x, y]); item_guards[k].extend([True, True])
            cand_min_items[k] = [x, y]
            s.add(x[0] <= y[0])
            for i in range(4):
                s.add(x[i] > 0, y[i] > 0)
                V[k][i] = x[i] + y[i]
            rv[k][0] = y[0]; mmin[k][0] = x[0]
            rv_ub_orig[k][0] = [y[0]]; rv_lbs_orig[k][0] = [y[0]]; mmax_ub_orig[k][0] = [y[0]]
            for i in [1, 2, 3]:
                rv[k][i] = None; mmin[k][i] = None
                rv_ub_orig[k][i] = [x[i], y[i]]
                rv_lbs_orig[k][i] = [x[i], y[i]]
                mmax_ub_orig[k][i] = [x[i], y[i]]
            same_pairs_k[k][(0, 1)] = False
        else:  # ck == 3
            rc = rc_map.get(k, None)
            if rc is None:
                # Unconditional Boolean-free 3-piece linear relaxation of |B_k| >= 3:
                # u0 = emin_{k}_0 (1st min for agent 0), u1 = emin2_{k}_0 (2nd min for agent 0 in B_k \ {u0}),
                # R*_k = B_k \ {u0, u1} (nonempty!). Zero Booleans, 100% unconditional!
                for i in range(4):
                    V[k][i] = z3.Real(f"V_{k}_{i}")
                    s.add(V[k][i] > 0)
                emins = [[z3.Real(f"emin_{k}_{a}_{i}") for i in range(4)] for a in range(4)]
                for a in range(4):
                    for i in range(4): s.add(emins[a][i] > 0)
                    items_in[k].append(emins[a])
                    item_guards[k].append(True)
                    mmin[k][a] = emins[a][a]
                    rv[k][a] = V[k][a] - emins[a][a]
                    s.add(rv[k][a] > 0, V[k][a] >= 3 * emins[a][a])
                    rv_ub_orig[k][a] = [rv[k][a]]
                    rv_lbs_orig[k][a] = [rv[k][a]]
                    mmax_ub_orig[k][a] = [V[k][a] - 2 * emins[a][a]]
                cand_min_items[k] = [mmin[k], mmin[k]]
                for a in range(4):
                    for b in range(4):
                        s.add(emins[a][a] <= emins[b][a])
                    for i in range(4):
                        s.add(V[k][i] - emins[a][i] >= 2 * mmin[k][i])
                for p in range(4):
                    for q in range(p + 1, 4):
                        same_pairs_k[k][(p, q)] = True
                # Add u1 = 2nd-smallest item for agent k (or agent 0): use agent k's 2nd-min item u1!
                ak = k
                u0 = emins[ak]
                u1 = [z3.Real(f"emin2_{k}_{i}") for i in range(4)]
                for i in range(4):
                    s.add(u1[i] >= mmin[k][i])
                    s.add(V[k][i] - u1[i] >= 2 * mmin[k][i])
                    s.add(V[k][i] - u0[i] - u1[i] >= mmin[k][i])
                s.add(u1[ak] > u0[ak])
                s.add(V[k][ak] - u0[ak] - u1[ak] > u1[ak])
                if k in (1, 2, 3):
                    s.add(u1[0] < V[0][0])
                items_in[k].append(u1)
                item_guards[k].append(True)
                for p in range(4):
                    # u1 is guaranteed distinct from emins[ak] (p == ak); other emins[p] might coincide with u1
                    same_pairs_k[k][(p, 4)] = (p != ak)
                Ek_vars[k] = [u0[i] + u1[i] for i in range(4)]
                Rk_vars[k] = [V[k][i] - u0[i] - u1[i] for i in range(4)]
                continue
            ep_fixed = ep_map[k]
            leaders = [a for a in range(4) if ep_fixed[a] == a]
            for i in range(4):
                V[k][i] = z3.Real(f"V_{k}_{i}")
                s.add(V[k][i] > 0)
            emins = [None]*4
            for a in range(4):
                ld = ep_fixed[a]
                if ld == a:
                    ea = [z3.Real(f"emin_{k}_{a}_{i}") for i in range(4)]
                    for i in range(4): s.add(ea[i] > 0)
                    emins[a] = ea
                else:
                    emins[a] = emins[ld]
                items_in[k].append(emins[a])
                item_guards[k].append(ld == a)
                mmin[k][a] = emins[a][a]
                rv[k][a] = V[k][a] - emins[a][a]
                s.add(rv[k][a] > 0, V[k][a] >= 3 * emins[a][a])
                rv_ub_orig[k][a] = [rv[k][a]]
                rv_lbs_orig[k][a] = [rv[k][a]]
            cand_min_items[k] = [mmin[k], mmin[k]]
            for a in range(4):
                for b in leaders:
                    if ep_fixed[a] != b:
                        s.add(emins[a][a] < emins[b][a])
            for ld in leaders:
                for i in range(4):
                    s.add(V[k][i] - emins[ld][i] >= 2 * mmin[k][i])
            for p in range(4):
                for q in range(p + 1, 4):
                    same_pq = (ep_fixed[p] == ep_fixed[q])
                    same_pairs_k[k][(p, q)] = same_pq
                    if not same_pq and ep_fixed[p] == p and ep_fixed[q] == q:
                        for i in range(4):
                            s.add(V[k][i] - emins[p][i] - emins[q][i] >= mmin[k][i])

            sum_E = [sum((emins[ld][i] for ld in leaders), z3.RealVal(0)) for i in range(4)]
            if rc == 0:
                for i in range(4):
                    s.add(V[k][i] == sum_E[i])
                for a in range(4):
                    mmax_ub_orig[k][a] = [emins[b][a] for b in range(4)]
            elif rc == 1:
                VRk = [V[k][i] - sum_E[i] for i in range(4)]
                for i in range(4):
                    s.add(VRk[i] >= mmin[k][i], V[k][i] - VRk[i] >= 2 * mmin[k][i])
                if k in (1, 2, 3):
                    s.add(VRk[0] < V[0][0])
                items_in[k].append(VRk)
                item_guards[k].append(True)
                for p in range(4):
                    same_pairs_k[k][(p, 4)] = False
                for a in range(4):
                    mmax_ub_orig[k][a] = [emins[b][a] for b in range(4)] + [VRk[a]]
                Ek_vars[k] = sum_E
                Rk_vars[k] = VRk
            else:  # rc in (2, 20, 21, 22): |R_k| >= 2 (20: ==2, 21: ==3, 22: >=4)
                VRk = [V[k][i] - sum_E[i] for i in range(4)]
                rks = [[z3.Real(f"rk_{k}_{a}_{i}") for i in range(4)] for a in range(4)]
                rem_mult = 1 if rc in (2, 20) else (2 if rc == 21 else 3)
                for a in range(4):
                    rka = rks[a]
                    for i in range(4):
                        s.add(rka[i] > mmin[k][i], VRk[i] - rka[i] > rem_mult * mmin[k][i], V[k][i] - rka[i] >= (rem_mult + 1) * mmin[k][i])
                    if k in (1, 2, 3):
                        s.add(rka[0] < V[0][0])
                items_in[k].append(rks[0])
                item_guards[k].append(True)
                for p in range(4):
                    same_pairs_k[k][(p, 4)] = False
                for a in range(4):
                    for b in range(4):
                        if b != a:
                            s.add(rks[a][a] >= rks[b][a])
                extra_r_items = []
                if rc == 20:  # |R_k| == 2: R_k = {rks[0], r1}
                    r1_20 = [VRk[i] - rks[0][i] for i in range(4)]
                    s.add(rks[0][0] > r1_20[0])
                    for i in range(4):
                        s.add(r1_20[i] > mmin[k][i], r1_20[i] <= rks[i][i], V[k][i] - r1_20[i] >= 2 * mmin[k][i])
                    if k in (1, 2, 3):
                        s.add(r1_20[0] < V[0][0])
                    extra_r_items = [r1_20]
                    for a in range(4):
                        mmax_ub_orig[k][a] = [emins[b][a] for b in range(4)] + [rks[0][a], r1_20[a]]
                elif rc == 21:  # |R_k| == 3: R_k = {rks[0], r1, r2}
                    r1_21 = [z3.Real(f"rk2_{k}_{i}") for i in range(4)]
                    r2_21 = [VRk[i] - rks[0][i] - r1_21[i] for i in range(4)]
                    s.add(rks[0][0] > r1_21[0], r1_21[0] > r2_21[0])
                    for i in range(4):
                        s.add(r1_21[i] > mmin[k][i], r2_21[i] > mmin[k][i])
                        s.add(r1_21[i] <= rks[i][i], r2_21[i] <= rks[i][i])
                        s.add(V[k][i] - r1_21[i] >= 2 * mmin[k][i], V[k][i] - r2_21[i] >= 2 * mmin[k][i])
                    if k in (1, 2, 3):
                        s.add(r1_21[0] < V[0][0], r2_21[0] < V[0][0])
                    extra_r_items = [r1_21, r2_21]
                    for a in range(4):
                        mmax_ub_orig[k][a] = [emins[b][a] for b in range(4)] + [rks[0][a], r1_21[a], r2_21[a]]
                elif rc == 22:  # |R_k| >= 4: R_k = {rks[0], rk2, rkmin} ⊔ R'''_k (|R'''_k| >= 1)
                    rk2_22 = [z3.Real(f"rk2_{k}_{i}") for i in range(4)]
                    r1_22 = [z3.Real(f"rkmin_{k}_{i}") for i in range(4)]
                    VRppp = [VRk[i] - rks[0][i] - rk2_22[i] - r1_22[i] for i in range(4)]
                    s.add(rks[0][0] > rk2_22[0], rk2_22[0] > r1_22[0], VRppp[0] > r1_22[0])
                    for i in range(4):
                        s.add(rk2_22[i] > mmin[k][i], rk2_22[i] <= rks[i][i])
                        s.add(r1_22[i] > mmin[k][i], r1_22[i] <= rks[i][i])
                        s.add(VRppp[i] > mmin[k][i], VRppp[i] <= VRk[i])
                        s.add(V[k][i] - rk2_22[i] >= 3 * mmin[k][i], V[k][i] - r1_22[i] >= 3 * mmin[k][i])
                    if k in (1, 2, 3):
                        s.add(rk2_22[0] < V[0][0], r1_22[0] < V[0][0])
                    extra_r_items = [rk2_22, r1_22]
                    for a in range(4):
                        mmax_ub_orig[k][a] = [emins[b][a] for b in range(4)] + [rks[a][a]]
                else:
                    for a in range(4):
                        mmax_ub_orig[k][a] = [emins[b][a] for b in range(4)] + [rks[a][a]]
                for ex_it in extra_r_items:
                    cur_idx = len(items_in[k])
                    items_in[k].append(ex_it)
                    item_guards[k].append(True)
                    for p in range(cur_idx):
                        same_pairs_k[k][(p, cur_idx)] = False
                Ek_vars[k] = sum_E
                Rk_vars[k] = VRk

            if k in (0, 2, 3):
                ak = k
                u0_r = emins[ak]
                u1_r = [z3.Real(f"emin2_{k}_{i}") for i in range(4)]
                for i in range(4):
                    s.add(u1_r[i] >= mmin[k][i])
                    s.add(V[k][i] - u1_r[i] >= 2 * mmin[k][i])
                    s.add(V[k][i] - u0_r[i] - u1_r[i] >= mmin[k][i])
                s.add(u1_r[ak] > u0_r[ak])
                s.add(V[k][ak] - u0_r[ak] - u1_r[ak] > u1_r[ak])
                if k in (2, 3):
                    s.add(u1_r[0] < V[0][0])
                for ld in leaders:
                    if ld != ep_fixed[ak]:
                        s.add(emins[ld][ak] >= u1_r[ak])
                if rc == 1:
                    s.add(VRk[ak] >= u1_r[ak])
                elif rc in (2, 20, 21, 22):
                    for a in range(4):
                        s.add(rks[a][ak] >= u1_r[ak])
                    for ex_it in extra_r_items:
                        s.add(ex_it[ak] >= u1_r[ak])
                    mult_r = 2 if rc in (2, 20) else (3 if rc == 21 else 4)
                    s.add(VRk[ak] >= mult_r * u1_r[ak])

    for i in range(4):
        s.add(V[0][i] + V[1][i] + V[2][i] + V[3][i] == 1)
    for k in (1, 2, 3):
        for idx_e, e in enumerate(items_in[k]):
            if item_guards[k][idx_e]:
                s.add(e[0] < V[0][0])
    for k in (1, 2, 3):
        for ub in rv_ub_orig[0][k]: s.add(V[k][k] >= ub)
        for l in (1, 2, 3):
            if l != k:
                for ub in rv_ub_orig[l][k]: s.add(V[k][k] >= ub)
    s.add(rv[1][0] > V[0][0], rv[1][0] > rv[2][0], rv[1][0] > rv[3][0])
    if ccs[2] == ccs[3] and ccs[2] >= 2:
        s.add(rv[2][0] > rv[3][0])
    elif ccs[2] == ccs[3] == 1:
        s.add(V[2][0] > V[3][0])

    return s, V, rv, rv_ub_orig, rv_lbs_orig, mmin, mmax_ub_orig, items_in, item_guards, cand_min_items, same_pairs_k, Ek_vars, Rk_vars


def make_pure_zenv(ccs, rc_map, V, rv, rv_ub_orig, rv_lbs_orig, mmin, mmax_ub_orig, items_in, item_guards, cand_min_items, same_pairs_k, Ek_vars, Rk_vars):
    ONE = z3.RealVal(1)
    HALF = z3.RealVal("1/2")
    THIRD = z3.RealVal("1/3")
    FIFTH = z3.RealVal("1/5")
    ZERO = z3.RealVal(0)

    def get_rep(C):
        if 'rep_mmax' in C:
            return C['rep_mmax']
        if C.get('exact_card') in (0, 1, 2) or C.get('empty', False):
            return [[] for _ in range(4)]
        return C['mmax_list']

    def orig_b(k):
        ck = ccs[k]
        rc = rc_map.get(k, None)
        if ck < 3:
            ec = ck
            rep = [[] for _ in range(4)]
        elif rc is None:
            ec = None
            rep = [[HALF * rv[k][i]] for i in range(4)]
        elif rc in (0, 1, 20, 21):
            add_r = 0 if rc == 0 else (1 if rc == 1 else (2 if rc == 20 else 3))
            ec = sum(1 for g in item_guards[k][:4] if g) + add_r
            rep = [[] for _ in range(4)]
        else:
            ec = None
            rep = [[mmax_ub_orig[k][i][-1]] for i in range(4)]
        return {'V': V[k], 'rv_ub': rv_ub_orig[k],
                'rv_lb': [rv_lbs_orig[k][i][0] for i in range(4)],
                'rv_lbs': rv_lbs_orig[k],
                'card_ge2': (ck >= 2), 'exact_card': ec,
                'mmax_list': mmax_ub_orig[k], 'rep_mmax': rep,
                'mmin_lb': (mmin[k] if ck in (1, 3) else None),
                'cands': cand_min_items[k], 'nonempty': (ck >= 1), 'empty': (ck == 0),
                'is_B0': (k == 0), 'is_B1_unshrunk': (k == 1), 'can_beat_B0': (k in (1, 2, 3)),
                'b1_cnt': (99 if k == 1 else 0)}

    B = [orig_b(k) for k in range(4)]
    empty_B = {'V': [ZERO]*4, 'rv_ub': [[ZERO] for _ in range(4)], 'rv_lb': [ZERO]*4,
               'card_ge2': False, 'exact_card': 0, 'mmax_list': [[ZERO] for _ in range(4)],
               'rep_mmax': [[] for _ in range(4)], 'mmin_lb': None, 'cands': [],
               'nonempty': False, 'empty': True, 'is_B0': False, 'is_B1_unshrunk': False,
               'can_beat_B0': False, 'b1_cnt': 0}

    b1_ids = {id(e) for e in items_in[1]}
    def eb1(e): return 1 if id(e) in b1_ids else 0

    def sing_b(e):
        return {'V': e, 'rv_ub': [[ZERO] for _ in range(4)], 'rv_lb': [ZERO]*4,
                'card_ge2': False, 'exact_card': 1, 'mmax_list': [[e[i]] for i in range(4)],
                'rep_mmax': [[] for _ in range(4)], 'mmin_lb': e, 'cands': [e],
                'nonempty': True, 'empty': False, 'is_B0': False, 'is_B1_unshrunk': False,
                'can_beat_B0': False, 'b1_cnt': eb1(e)}

    def b_minus_1(k, idx_e):
        ck = ccs[k]; e = items_in[k][idx_e]
        if ck == 1: return empty_B
        if ck == 2: return sing_b(items_in[k][1 - idx_e])
        ec0 = B[k].get('exact_card')
        rc = rc_map.get(k, None)
        mx_l = ([[rv[k][i] - e[i]] for i in range(4)] if rc is None else mmax_ub_orig[k])
        rep = ([[HALF * (V[k][i] - e[i])] for i in range(4)] if rc is None else ([[mmax_ub_orig[k][i][-1]] for i in range(4)] if rc in (2, 22) else [[] for _ in range(4)]))
        return {'V': [V[k][i] - e[i] for i in range(4)],
                'rv_ub': [[rv[k][i] - e[i]] for i in range(4)],
                'rv_lb': [HALF * (V[k][i] - e[i]) for i in range(4)],
                'card_ge2': True, 'exact_card': (ec0 - 1 if ec0 is not None else None),
                'mmax_list': mx_l, 'rep_mmax': rep,
                'mmin_lb': mmin[k], 'cands': [mmin[k], mmin[k]],
                'nonempty': True, 'empty': False, 'is_B0': False, 'is_B1_unshrunk': False,
                'can_beat_B0': (k != 0), 'b1_cnt': (99 if k == 1 else 0)}

    def b_minus_2(k, idx_p, idx_q):
        if ccs[k] == 2: return empty_B
        ep, eq = items_in[k][idx_p], items_in[k][idx_q]
        ec0 = B[k].get('exact_card')
        rc = rc_map.get(k, None)
        mx_l = ([[V[k][i] - ep[i] - eq[i]] for i in range(4)] if rc is None else mmax_ub_orig[k])
        rep = ([[HALF * (V[k][i] - ep[i] - eq[i])] for i in range(4)] if rc is None else ([[mmax_ub_orig[k][i][-1]] for i in range(4)] if rc in (2, 22) else [[] for _ in range(4)]))
        return {'V': [V[k][i] - ep[i] - eq[i] for i in range(4)],
                'rv_ub': [[rv[k][i] - ep[i] - eq[i]] for i in range(4)],
                'rv_lb': [ZERO]*4,
                'card_ge2': (ec0 - 2 >= 2 if ec0 is not None else False),
                'exact_card': (ec0 - 2 if ec0 is not None else None),
                'mmax_list': mx_l, 'rep_mmax': rep,
                'mmin_lb': mmin[k], 'cands': [mmin[k]],
                'nonempty': True, 'empty': False, 'is_B0': False, 'is_B1_unshrunk': False,
                'can_beat_B0': (k != 0), 'b1_cnt': (99 if k == 1 else 0)}

    def b_plus_1(C, e):
        if C['empty']: return sing_b(e)
        c_lbs = C.get('rv_lbs', [[C['rv_lb'][i]] for i in range(4)])
        new_lbs = [[C['V'][i]] + [lb + e[i] for lb in c_lbs[i]] for i in range(4)]
        ec = C.get('exact_card')
        return {'V': [C['V'][i] + e[i] for i in range(4)],
                'rv_ub': [[C['V'][i]] + [ub + e[i] for ub in C['rv_ub'][i]] for i in range(4)],
                'rv_lb': C['V'], 'rv_lbs': new_lbs,
                'card_ge2': True, 'exact_card': (ec + 1 if ec is not None else None),
                'mmax_list': [C['mmax_list'][i] + [e[i]] for i in range(4)],
                'rep_mmax': get_rep(C), 'mmin_lb': None, 'cands': (C['cands'] + [e]),
                'nonempty': True, 'empty': False, 'is_B0': False,
                'is_B1_unshrunk': C.get('is_B1_unshrunk', False), 'can_beat_B0': True,
                'b1_cnt': C.get('b1_cnt', 99) + eb1(e)}

    def b_merge(C1, C2):
        if C1['empty']: return dict(C2)
        if C2['empty']: return dict(C1)
        lbs1 = C1.get('rv_lbs', [[C1['rv_lb'][i]] for i in range(4)])
        lbs2 = C2.get('rv_lbs', [[C2['rv_lb'][i]] for i in range(4)])
        new_lbs = [[lb1 + C2['V'][i] for lb1 in lbs1[i]] + [C1['V'][i] + lb2 for lb2 in lbs2[i]] for i in range(4)]
        ec1, ec2 = C1.get('exact_card'), C2.get('exact_card')
        r1, r2 = get_rep(C1), get_rep(C2)
        return {'V': [C1['V'][i] + C2['V'][i] for i in range(4)],
                'rv_ub': [[ub1 + C2['V'][i] for ub1 in C1['rv_ub'][i]] + [C1['V'][i] + ub2 for ub2 in C2['rv_ub'][i]] for i in range(4)],
                'rv_lb': [lbs1[i][0] + C2['V'][i] for i in range(4)], 'rv_lbs': new_lbs,
                'card_ge2': True, 'exact_card': (ec1 + ec2 if (ec1 is not None and ec2 is not None) else None),
                'mmax_list': [C1['mmax_list'][i] + C2['mmax_list'][i] for i in range(4)],
                'rep_mmax': [r1[i] + r2[i] for i in range(4)], 'mmin_lb': None,
                'cands': (C1['cands'] + C2['cands']), 'nonempty': True, 'empty': False,
                'is_B0': False, 'is_B1_unshrunk': (C1.get('is_B1_unshrunk', False) or C2.get('is_B1_unshrunk', False)),
                'can_beat_B0': True, 'b1_cnt': C1.get('b1_cnt', 99) + C2.get('b1_cnt', 99)}

    split_pairs = [[] for _ in range(4)]
    for k in range(4):
        if Ek_vars[k] is not None:
            vE, vR = Ek_vars[k], Rk_vars[k]
            rc = rc_map.get(k, None)
            if rc is None:
                u0_k, u1_k = items_in[k][k], items_in[k][4]
                Pair_b = b_plus_1(sing_b(u0_k), u1_k)
                Rst_b = {'V': vR, 'rv_ub': [[vR[i] - mmin[k][i]] for i in range(4)],
                         'rv_lb': [ZERO]*4, 'card_ge2': False, 'exact_card': None,
                         'mmax_list': [[vR[i]] for i in range(4)], 'rep_mmax': [[HALF * vR[i]] for i in range(4)],
                         'mmin_lb': mmin[k], 'cands': [mmin[k]],
                         'nonempty': True, 'empty': False, 'is_B0': False, 'is_B1_unshrunk': False,
                         'can_beat_B0': (k != 0), 'b1_cnt': (99 if k == 1 else 0)}
                split_pairs[k].append(('U2R', Pair_b, Rst_b))
                continue
            ec_E = sum(1 for g in item_guards[k][:4] if g)
            Ek_b = {'V': vE, 'rv_ub': [[vE[i] - mmin[k][i]] for i in range(4)],
                    'rv_lb': [vE[i] - mmin[k][i] for i in range(4)], 'card_ge2': (ec_E >= 2),
                    'exact_card': ec_E, 'mmax_list': [mmax_ub_orig[k][i][:4] for i in range(4)],
                    'rep_mmax': [[] for _ in range(4)], 'mmin_lb': mmin[k],
                    'cands': ([mmin[k], mmin[k]] if ec_E >= 2 else [mmin[k]]),
                    'nonempty': True, 'empty': False, 'is_B0': False, 'is_B1_unshrunk': False,
                    'can_beat_B0': (k != 0), 'b1_cnt': (ec_E if k == 1 else 0)}
            ec_R = 1 if rc == 1 else (2 if rc == 20 else (3 if rc == 21 else None))
            b1_R = (ec_R if (k == 1 and ec_R is not None) else (99 if k == 1 else 0))
            mx_R = ([[x for x in mmax_ub_orig[k][i][4:]] for i in range(4)] if rc in (20, 21) else [[mmax_ub_orig[k][i][-1]] for i in range(4)])
            Rk_b = {'V': vR, 'rv_ub': [([ZERO] if rc == 1 else [vR[i] - mmin[k][i]]) for i in range(4)],
                    'rv_lb': ([HALF * vR[i] for i in range(4)] if rc in (2, 20, 21, 22) else [ZERO]*4),
                    'card_ge2': (rc in (2, 20, 21, 22)), 'exact_card': ec_R,
                    'mmax_list': mx_R,
                    'rep_mmax': ([[mmax_ub_orig[k][i][-1]] for i in range(4)] if rc in (2, 22) else [[] for _ in range(4)]),
                    'mmin_lb': mmin[k], 'cands': ([mmin[k], mmin[k]] if rc in (2, 20, 21, 22) else [mmin[k]]),
                    'nonempty': True, 'empty': False, 'is_B0': False, 'is_B1_unshrunk': False,
                    'can_beat_B0': (k != 0), 'b1_cnt': b1_R}
            split_pairs[k].append(('ER', Ek_b, Rk_b))

    return locals()


def emit_move_lits_for_part(fam_name, Ds, zenv, ccs, rv, do_direct=True, do_pr2=False, do_uf=True):
    """Yield (fam_tag, list_of_z3_ineq_lits) for partition Ds."""
    B = zenv['B']
    ONE, HALF, THIRD, FIFTH = zenv['ONE'], zenv['HALF'], zenv['THIRD'], zenv['FIFTH']
    ZERO = zenv['ZERO']
    get_rep = zenv['get_rep']
    V00 = B[0]['V'][0]
    rv10 = rv[1][0]

    def cgr(expr, C, i):
        return [expr >= ub for ub in C['rv_ub'][i]]

    def clt1(C):
        le1 = (C.get('b1_cnt', 99) <= 1)
        return [(ub <= rv10 if le1 else ub < rv10) for ub in C['rv_ub'][0]]

    def psub(Cbig, Csm, i):
        if Csm['empty']:
            if Cbig.get('exact_card') == 2:
                return [ZERO]
            if Cbig['mmin_lb'] is not None:
                return [ub - Cbig['mmin_lb'][i] for ub in Cbig['rv_ub'][i]]
            return Cbig['rv_ub'][i]
        cands = Cbig.get('cands', []) + Csm.get('cands', [])
        VM_i = Cbig['V'][i] + Csm['V'][i]
        if len(cands) >= 3:
            return [VM_i - p1[i] - p2[i] for p1, p2 in itertools.combinations(cands, 2)]
        return [ub_b + Csm['V'][i] for ub_b in Cbig['rv_ub'][i]] + [Cbig['V'][i] + ub_s for ub_s in Csm['rv_ub'][i]]

    def get_lbs(C, u):
        return C['rv_lbs'][u] if 'rv_lbs' in C else [C['rv_lb'][u]]

    is_4p = (len(Ds) == 4 and fam_name != 'candD')
    r_iter = range(4) if is_4p else (0,)
    for r in r_iter:
        Dr = Ds[r]
        if Dr['empty']:
            continue
        others = [Ds[idx] for idx in range(len(Ds)) if idx != r]
        if is_4p and Dr.get('is_B0', False):
            if do_direct and not any(C.get('is_B1_unshrunk', False) for C in others):
                lt0 = clt1(others[0]) + clt1(others[1]) + clt1(others[2])
                for perm in itertools.permutations([1, 2, 3]):
                    conds = list(lt0)
                    for idx in range(3):
                        ag = perm[idx]
                        conds.extend(cgr(others[idx]['V'][ag], B[0], ag))
                        for jdx in range(3):
                            if jdx != idx:
                                conds.extend(cgr(others[idx]['V'][ag], others[jdx], ag))
                    yield (fam_name, conds)
            if do_pr2:
                for big_idx, sm_idx, fix_idx in itertools.permutations([0, 1, 2]):
                    Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                    if not Cbig['card_ge2'] or Cfix.get('is_B1_unshrunk', False):
                        continue
                    ub0_l = psub(Cbig, Csm, 0)
                    sp_le1 = (Cbig.get('b1_cnt', 99) + Csm.get('b1_cnt', 99) <= 1)
                    head0 = clt1(Cfix) + [(u0 <= rv10 if sp_le1 else u0 < rv10) for u0 in ub0_l]
                    for u, v, w in itertools.permutations([1, 2, 3]):
                        ubw_l = [Cfix['V'][w] >= ubw for ubw in psub(Cbig, Csm, w)]
                        vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                        mid = cgr(Cfix['V'][w], B[0], w) + ubw_l + cgr(vf, B[0], v) + cgr(vf, Cfix, v)
                        tailA = cgr(Csm['V'][u], B[0], u) + cgr(Csm['V'][u], Cfix, u)
                        VM_u = Cbig['V'][u] + Csm['V'][u]
                        mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                        tailB = cgr(THIRD * VM_u, B[0], u) + cgr(THIRD * VM_u, Cfix, u)
                        for mx in mxs:
                            tailB.extend(cgr(VM_u - mx, B[0], u))
                            tailB.extend(cgr(VM_u - mx, Cfix, u))
                        for lb_expr in get_lbs(Cbig, u):
                            b_all = head0 + [lb_expr >= Csm['V'][u]] + mid
                            if not Csm['empty']:
                                yield (fam_name + '_pr2', b_all + tailA)
                            yield (fam_name + '_pr2', b_all + tailB)
        elif Dr.get('can_beat_B0', True):
            if (Dr is B[2] and ccs[2] <= 1) or (Dr is B[3] and ccs[3] <= 1):
                continue
            if do_uf and (sum(1 for C in others if C['nonempty']) >= 2 or any(C['card_ge2'] for C in others)):
                n_oth = len(others)
                # Note: if an 'other' piece has >= 3 unknown items, wmode in {1, 2}; emit clean conjunctions!
                per_u_opts = []
                for u in (1, 2, 3):
                    VH_u = ONE - Dr['V'][u]
                    base_u = list(cgr(FIFTH * VH_u, Dr, u))
                    for C in others:
                        if not C['empty']:
                            for mx in C['mmax_list'][u]:
                                base_u.extend(cgr(THIRD * (VH_u - mx), Dr, u))
                    for a_i in range(n_oth):
                        if others[a_i]['empty']: continue
                        for b_i in range(a_i + 1, n_oth):
                            if others[b_i]['empty']: continue
                            for mx1 in others[a_i]['mmax_list'][u]:
                                for mx2 in others[b_i]['mmax_list'][u]:
                                    base_u.extend(cgr(VH_u - mx1 - mx2, Dr, u))
                    # Within-piece options (usually just 1 option because most pieces have exact_card <= 2 or wm2!)
                    ca_choices = [[]]
                    for a_i in range(n_oth):
                        Ca = others[a_i]
                        ec = Ca.get('exact_card')
                        if Ca['empty'] or ec in (0, 1):
                            continue
                        wm1 = cgr(VH_u - Ca['V'][u], Dr, u)
                        if ec == 2:
                            ca_choices = [ch + wm1 for ch in ca_choices]
                        else:
                            wm2 = []
                            for m1, m2 in itertools.combinations(Ca['mmax_list'][u], 2):
                                wm2.extend(cgr(VH_u - m1 - m2, Dr, u))
                            for mr in get_rep(Ca)[u]:
                                wm2.extend(cgr(VH_u - 2 * mr, Dr, u))
                            if wm2 and len(ca_choices) <= 2:
                                ca_choices = [ch + wm2 for ch in ca_choices] + [ch + wm1 for ch in ca_choices]
                            else:
                                ca_choices = [ch + (wm2 if wm2 else wm1) for ch in ca_choices]
                    per_u_opts.append([base_u + ch for ch in ca_choices])
                for u1_l in per_u_opts[0]:
                    for u2_l in per_u_opts[1]:
                        for u3_l in per_u_opts[2]:
                            yield (fam_name + '_uf', [Dr['V'][0] >= V00] + u1_l + u2_l + u3_l)
            if is_4p and do_direct:
                for perm in itertools.permutations([1, 2, 3]):
                    conds = [Dr['V'][0] >= V00]
                    for idx in range(3):
                        ag = perm[idx]
                        conds.extend(cgr(others[idx]['V'][ag], Dr, ag))
                        for jdx in range(3):
                            if jdx != idx:
                                conds.extend(cgr(others[idx]['V'][ag], others[jdx], ag))
                    yield (fam_name, conds)
            if is_4p and do_pr2:
                for big_idx, sm_idx, fix_idx in itertools.permutations([0, 1, 2]):
                    Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                    if not Cbig['card_ge2']:
                        continue
                    for u, v, w in itertools.permutations([1, 2, 3]):
                        ubw_l = [Cfix['V'][w] >= ubw for ubw in psub(Cbig, Csm, w)]
                        vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                        mid = [Dr['V'][0] >= V00] + cgr(Cfix['V'][w], Dr, w) + ubw_l + cgr(vf, Dr, v) + cgr(vf, Cfix, v)
                        tailA = cgr(Csm['V'][u], Dr, u) + cgr(Csm['V'][u], Cfix, u)
                        VM_u = Cbig['V'][u] + Csm['V'][u]
                        mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                        tailB = cgr(THIRD * VM_u, Dr, u) + cgr(THIRD * VM_u, Cfix, u)
                        for mx in mxs:
                            tailB.extend(cgr(VM_u - mx, Dr, u))
                            tailB.extend(cgr(VM_u - mx, Cfix, u))
                        for lb_expr in get_lbs(Cbig, u):
                            b_all = mid + [lb_expr >= Csm['V'][u]]
                            if not Csm['empty']:
                                yield (fam_name + '_pr2', b_all + tailA)
                            yield (fam_name + '_pr2', b_all + tailB)


def iter_pure_partitions(zenv, ccs, items_in, item_guards, same_pairs_k, batch=1):
    B = zenv['B']
    sb = zenv['sing_b']
    bp1, bmg = zenv['b_plus_1'], zenv['b_merge']
    _bm1, _bm2 = zenv['b_minus_1'], zenv['b_minus_2']
    bm1_c, bm2_c, bsw_c = {}, {}, {}
    def bm1(k, i):
        key = (k, i)
        if key not in bm1_c: bm1_c[key] = _bm1(k, i)
        return bm1_c[key]
    def bm2(k, p, q):
        key = (k, p, q)
        if key not in bm2_c: bm2_c[key] = _bm2(k, p, q)
        return bm2_c[key]
    def bsw(k, i_out, e_in):
        key = (k, i_out, id(e_in))
        if key not in bsw_c: bsw_c[key] = bp1(bm1(k, i_out), e_in)
        return bsw_c[key]

    if batch == 1:
        # 1. All candD (unmerged D_uf)
        for k in (1, 2, 3):
            if ccs[k] > 0:
                yield ('candD', [B[k]] + [B[x] for x in range(4) if x != k], False, False, True)
        for a in range(4):
            for idx_e, e in enumerate(items_in[a]):
                if not item_guards[a][idx_e]: continue
                if a != 0 and ccs[a] >= 2:
                    yield ('candD', [bm1(a, idx_e), sb(e)] + [B[x] for x in range(4) if x != a], False, False, True)
                for b in range(4):
                    if b != a and ccs[b] > 0:
                        yield ('candD', [bp1(B[b], e), bm1(a, idx_e)] + [B[x] for x in range(4) if x not in (a, b)], False, False, True)
                for b in range(4):
                    if b == a: continue
                    for idx_f, f in enumerate(items_in[b]):
                        if not item_guards[b][idx_f]: continue
                        if a < b:
                            yield ('candD', [bp1(sb(e), f), bm1(a, idx_e), bm1(b, idx_f)] + [B[x] for x in range(4) if x not in (a, b)], False, False, True)
                            for dst in range(4):
                                if dst not in (a, b) and ccs[dst] > 0:
                                    stay = [x for x in range(4) if x not in (a, b, dst)][0]
                                    yield ('candD', [bp1(bp1(B[dst], e), f), bm1(a, idx_e), bm1(b, idx_f), B[stay]], False, False, True)
                        yield ('candD', [bsw(a, idx_e, f), sb(e), bm1(b, idx_f)] + [B[x] for x in range(4) if x not in (a, b)], False, False, True)
        for h in range(4):
            if ccs[h] < 2: continue
            n_it = len(items_in[h])
            for p in range(n_it):
                if not item_guards[h][p]: continue
                for q_idx in range(p + 1, n_it):
                    if not item_guards[h][q_idx] or same_pairs_k[h][(p, q_idx)]: continue
                    ep, eq = items_in[h][p], items_in[h][q_idx]
                    Bhm2 = bm2(h, p, q_idx)
                    if h != 0 or ccs[0] >= 3:
                        yield ('candD', [bp1(sb(ep), eq), Bhm2] + [B[x] for x in range(4) if x != h], False, False, True)
                    if h != 0 and ccs[h] >= 3:
                        yield ('candD', [Bhm2, sb(ep), sb(eq)] + [B[x] for x in range(4) if x != h], False, False, True)
                    for dst in range(4):
                        if dst != h and ccs[dst] > 0:
                            yield ('candD', [bp1(bp1(B[dst], ep), eq), Bhm2] + [B[x] for x in range(4) if x not in (h, dst)], False, False, True)
        for a in range(4):
            if ccs[a] == 0: continue
            for b in range(a + 1, 4):
                if ccs[b] == 0: continue
                yield ('candD', [bmg(B[a], B[b])] + [B[x] for x in range(4) if x not in (a, b)], False, False, True)
        for k in range(4):
            for sp_name, S1, S2 in zenv['split_pairs'][k]:
                for P1, P2 in [(S1, S2), (S2, S1)]:
                    if k != 0:
                        yield ('candD', [P1, P2] + [B[x] for x in range(4) if x != k], False, False, True)
                    for dst in range(4):
                        if dst != k and ccs[dst] > 0:
                            yield ('candD', [bmg(B[dst], P1), P2] + [B[x] for x in range(4) if x not in (k, dst)], False, False, True)

        # 2. TIER0 (direct + orig PR-2)
        yield ('orig', [B[0], B[1], B[2], B[3]], True, True, False)
        for a in range(4):
            if ccs[a] == 0: continue
            for b in range(a + 1, 4):
                if ccs[b] == 0: continue
                rem = [B[x] for x in range(4) if x not in (a, b)]
                yield ('merge', [bmg(B[a], B[b]), zenv['empty_B'], rem[0], rem[1]], True, False, False)
        for a in range(4):
            for idx_e, e in enumerate(items_in[a]):
                if not item_guards[a][idx_e]: continue
                for b in range(4):
                    if b == a: continue
                    rem = [B[x] for x in range(4) if x not in (a, b)]
                    yield ('1item', [bm1(a, idx_e), bp1(B[b], e), rem[0], rem[1]], True, False, False)
        for k in range(4):
            others_k = [x for x in range(4) if x != k]
            for sp_name, S1, S2 in zenv['split_pairs'][k]:
                for P1, P2 in [(S1, S2), (S2, S1)]:
                    for a in others_k:
                        rem = [B[x] for x in others_k if x != a]
                        yield ('btr', [P1, bmg(B[a], P2), rem[0], rem[1]], True, False, False)

        # 3. TIER1 (direct)
        for a in range(4):
            for idx_e, e in enumerate(items_in[a]):
                if not item_guards[a][idx_e]: continue
                for b in range(4):
                    if b == a: continue
                    for idx_f, f in enumerate(items_in[b]):
                        if not item_guards[b][idx_f]: continue
                        if a < b:
                            rem = [B[x] for x in range(4) if x not in (a, b)]
                            yield ('sw2', [bsw(a, idx_e, f), bsw(b, idx_f, e), rem[0], rem[1]], True, False, False)
                            c_idx, d_idx = [x for x in range(4) if x not in (a, b)]
                            S_pair = bp1(sb(e), f)
                            Bam, Bbm = bm1(a, idx_e), bm1(b, idx_f)
                            Bc, Bd = B[c_idx], B[d_idx]
                            for ds in (
                                [S_pair, bmg(Bam, Bbm), Bc, Bd],
                                [S_pair, bmg(Bc, Bd), Bam, Bbm],
                                [S_pair, bmg(Bam, Bc), Bbm, Bd],
                                [S_pair, bmg(Bam, Bd), Bbm, Bc],
                                [S_pair, bmg(Bbm, Bc), Bam, Bd],
                                [S_pair, bmg(Bbm, Bd), Bam, Bc],
                            ):
                                yield ('epm6', ds, True, False, False)
                        for c in range(4):
                            if c in (a, b): continue
                            d = [x for x in range(4) if x not in (a, b, c)][0]
                            yield ('ch2', [bm1(a, idx_e), bsw(b, idx_f, e), bp1(B[c], f), B[d]], True, False, False)
        for a in range(4):
            for c in range(a + 1, 4):
                b1, b2 = [x for x in range(4) if x not in (a, c)]
                for idx_e, e in enumerate(items_in[a]):
                    if not item_guards[a][idx_e]: continue
                    for idx_f, f in enumerate(items_in[c]):
                        if not item_guards[c][idx_f]: continue
                        Bam, Bcm = bm1(a, idx_e), bm1(c, idx_f)
                        for ds in (
                            [Bam, Bcm, bp1(B[b1], e), bp1(B[b2], f)],
                            [Bam, Bcm, bp1(B[b2], e), bp1(B[b1], f)],
                            [Bam, Bcm, bp1(bp1(B[b1], e), f), B[b2]],
                            [Bam, Bcm, bp1(bp1(B[b2], e), f), B[b1]],
                        ):
                            yield ('fork', ds, True, False, False)
        for h in range(4):
            if ccs[h] < 2: continue
            n_it = len(items_in[h])
            others = [x for x in range(4) if x != h]
            for p in range(n_it):
                if not item_guards[h][p]: continue
                for q_idx in range(p + 1, n_it):
                    if not item_guards[h][q_idx] or same_pairs_k[h][(p, q_idx)]: continue
                    ep, eq = items_in[h][p], items_in[h][q_idx]
                    Bhm2 = bm2(h, p, q_idx)
                    for b in others:
                        rem = [B[x] for x in others if x != b]
                        yield ('p2m', [Bhm2, bp1(bp1(B[b], ep), eq), rem[0], rem[1]], True, False, False)
                    for b1, b2 in itertools.permutations(others, 2):
                        rem = [B[x] for x in others if x not in (b1, b2)][0]
                        yield ('p2s', [Bhm2, bp1(B[b1], ep), bp1(B[b2], eq), rem], True, False, False)
        for k in range(4):
            others_k = [x for x in range(4) if x != k]
            for sp_name, S1, S2 in zenv['split_pairs'][k]:
                for P1, P2 in [(S1, S2), (S2, S1)]:
                    for a in others_k:
                        b1, b2 = [x for x in others_k if x != a]
                        bmg_b12 = bmg(B[b1], B[b2])
                        for idx_f, f in enumerate(items_in[a]):
                            if not item_guards[a][idx_f]: continue
                            Bam = bm1(a, idx_f)
                            P1_f = bp1(P1, f)
                            yield ('bf1', [P1_f, bmg(Bam, P2), B[b1], B[b2]], True, False, False)
                            yield ('bf1', [P1_f, P2, Bam, bmg_b12], True, False, False)
                            yield ('bf1', [P1, P2, bmg(Bam, B[b1]), bp1(B[b2], f)], True, False, False)
                            yield ('bf1', [P1, P2, bmg(Bam, B[b2]), bp1(B[b1], f)], True, False, False)
    else:
        # Batch 2: PR-2 on merge/1item/btr + TIER2 (cyc3, p3, bf2) + PR-2 on TIER1!
        for a in range(4):
            if ccs[a] == 0: continue
            for b in range(a + 1, 4):
                if ccs[b] == 0: continue
                rem = [B[x] for x in range(4) if x not in (a, b)]
                yield ('merge', [bmg(B[a], B[b]), zenv['empty_B'], rem[0], rem[1]], False, True, False)
        for a in range(4):
            for idx_e, e in enumerate(items_in[a]):
                if not item_guards[a][idx_e]: continue
                for b in range(4):
                    if b == a: continue
                    rem = [B[x] for x in range(4) if x not in (a, b)]
                    yield ('1item', [bm1(a, idx_e), bp1(B[b], e), rem[0], rem[1]], False, True, False)
        for k in range(4):
            others_k = [x for x in range(4) if x != k]
            for sp_name, S1, S2 in zenv['split_pairs'][k]:
                for P1, P2 in [(S1, S2), (S2, S1)]:
                    for a in others_k:
                        rem = [B[x] for x in others_k if x != a]
                        yield ('btr', [P1, bmg(B[a], P2), rem[0], rem[1]], False, True, False)
        for a in range(4):
            for idx_e, e in enumerate(items_in[a]):
                if not item_guards[a][idx_e]: continue
                for b in range(4):
                    if b == a: continue
                    for idx_f, f in enumerate(items_in[b]):
                        if not item_guards[b][idx_f]: continue
                        if a < b:
                            rem = [B[x] for x in range(4) if x not in (a, b)]
                            yield ('sw2', [bsw(a, idx_e, f), bsw(b, idx_f, e), rem[0], rem[1]], False, True, False)
                        if a < b:
                            for c in range(b + 1, 4):
                                d = [x for x in range(4) if x not in (a, b, c)][0]
                                for idx_h, h_it in enumerate(items_in[c]):
                                    if not item_guards[c][idx_h]: continue
                                    yield ('cyc3', [bsw(a, idx_e, h_it), bsw(b, idx_f, e), bsw(c, idx_h, f), B[d]], True, False, True)
                                    yield ('cyc3', [bsw(a, idx_e, f), bsw(b, idx_f, h_it), bsw(c, idx_h, e), B[d]], True, False, True)
        for a in range(4):
            for c in range(a + 1, 4):
                b1, b2 = [x for x in range(4) if x not in (a, c)]
                for idx_e, e in enumerate(items_in[a]):
                    if not item_guards[a][idx_e]: continue
                    for idx_f, f in enumerate(items_in[c]):
                        if not item_guards[c][idx_f]: continue
                        Bam, Bcm = bm1(a, idx_e), bm1(c, idx_f)
                        for ds in (
                            [Bam, Bcm, bp1(B[b1], e), bp1(B[b2], f)],
                            [Bam, Bcm, bp1(B[b2], e), bp1(B[b1], f)],
                            [Bam, Bcm, bp1(bp1(B[b1], e), f), B[b2]],
                            [Bam, Bcm, bp1(bp1(B[b2], e), f), B[b1]],
                        ):
                            yield ('fork', ds, False, True, False)
        for h in range(4):
            if ccs[h] < 2: continue
            n_it = len(items_in[h])
            others = [x for x in range(4) if x != h]
            for p in range(n_it):
                if not item_guards[h][p]: continue
                for q_idx in range(p + 1, n_it):
                    if not item_guards[h][q_idx] or same_pairs_k[h][(p, q_idx)]: continue
                    ep, eq = items_in[h][p], items_in[h][q_idx]
                    Bhm2 = bm2(h, p, q_idx)
                    for b in others:
                        rem = [B[x] for x in others if x != b]
                        yield ('p2m', [Bhm2, bp1(bp1(B[b], ep), eq), rem[0], rem[1]], False, True, False)
                    for b1, b2 in itertools.permutations(others, 2):
                        rem = [B[x] for x in others if x not in (b1, b2)][0]
                        yield ('p2s', [Bhm2, bp1(B[b1], ep), bp1(B[b2], eq), rem], False, True, False)
                    for a in others:
                        c1, c2 = [x for x in others if x != a]
                        bp_c1_ep, bp_c1_eq = bp1(B[c1], ep), bp1(B[c1], eq)
                        bp_c2_ep, bp_c2_eq = bp1(B[c2], ep), bp1(B[c2], eq)
                        for idx_qin, q_in in enumerate(items_in[a]):
                            if not item_guards[a][idx_qin]: continue
                            Bam = bm1(a, idx_qin)
                            Ch = bp1(Bhm2, q_in)
                            for ds in (
                                [Ch, bp1(Bam, ep), bp_c1_eq, B[c2]],
                                [Ch, bp1(Bam, ep), B[c1], bp_c2_eq],
                                [Ch, bp1(Bam, eq), bp_c1_ep, B[c2]],
                                [Ch, bp1(Bam, eq), B[c1], bp_c2_ep],
                                [Ch, Bam, bp_c1_ep, bp_c2_eq],
                                [Ch, Bam, bp_c1_eq, bp_c2_ep],
                            ):
                                yield ('p3', ds, True, False, True)
        for k in range(4):
            others_k = [x for x in range(4) if x != k]
            for sp_name, S1, S2 in zenv['split_pairs'][k]:
                for P1, P2 in [(S1, S2), (S2, S1)]:
                    for a in others_k:
                        b1, b2 = [x for x in others_k if x != a]
                        bmg_b12 = bmg(B[b1], B[b2])
                        for idx_f, f in enumerate(items_in[a]):
                            if not item_guards[a][idx_f]: continue
                            Bam = bm1(a, idx_f)
                            P1_f = bp1(P1, f)
                            for ds in (
                                [P1_f, bmg(Bam, P2), B[b1], B[b2]],
                                [P1_f, P2, Bam, bmg_b12],
                                [P1, P2, bmg(Bam, B[b1]), bp1(B[b2], f)],
                                [P1, P2, bmg(Bam, B[b2]), bp1(B[b1], f)],
                            ):
                                yield ('bf1', ds, False, True, False)
                        if ccs[a] >= 2:
                            n_it_a = len(items_in[a])
                            for p in range(n_it_a):
                                if not item_guards[a][p]: continue
                                for q_idx in range(p + 1, n_it_a):
                                    if not item_guards[a][q_idx] or same_pairs_k[a][(p, q_idx)]: continue
                                    ep, eq = items_in[a][p], items_in[a][q_idx]
                                    P2_bm2 = bmg(P2, bm2(a, p, q_idx))
                                    for dst_b, stay_c, first_e, sec_e in (
                                        (b1, b2, ep, eq), (b1, b2, eq, ep), (b2, b1, ep, eq), (b2, b1, eq, ep)
                                    ):
                                        yield ('bf2', [bp1(P1, first_e), P2_bm2, bp1(B[dst_b], sec_e), B[stay_c]], True, False, True)


def discharge_tight_leaf_fallback(ccs, rc_map, ep_map, extra_z3_assertions):
    """
    Exact Stage-B leaf discharge when a tight leaf needs atomic / DomTrim / AAC2_Trim / W_splits / full R2.
    Calls vflat.solve_ccs_sub on the exact leaf subpolytope!
    """
    # Map (rc_map, ep_map) to hr_map + extra leaf assertions!
    # Build a self-contained vflat solver with extra_z3_assertions injected by monkey-patching z3.Solver once:
    hr_map = {}
    for k, ck in enumerate(ccs):
        if ck == 3 and k in rc_map and rc_map[k] is not None:
            hr_map[k] = (rc_map[k] > 0)
            hr_map[('ep', k)] = ep_map[k]
    orig_solver_cls = vflat.z3.Solver

    class LeafInjectedSolver:
        def __init__(self):
            self._s = orig_solver_cls()
            self._injected = False
        def _maybe_inject(self):
            if not self._injected:
                self._injected = True
                # Re-bind extra assertions by variable name into current solver context
                decls = {}
                for asrt in self._s.assertions():
                    stack = [asrt]
                    while stack:
                        cur = stack.pop()
                        if cur.num_args() == 0 and not z3.is_rational_value(cur) and not z3.is_int_value(cur) and not z3.is_true(cur) and not z3.is_false(cur):
                            decls[cur.decl().name()] = cur
                        else:
                            for i in range(cur.num_args()):
                                stack.append(cur.arg(i))
                for int_d, int_rhs, is_strict, var_names in extra_z3_assertions:
                    if all(vn in decls for vn in int_d.keys()):
                        lhs = sum((z3.RealVal(coeff) * decls[vn] for vn, coeff in int_d.items()), z3.RealVal(0))
                        rhs_v = z3.RealVal(int_rhs)
                        self._s.add((lhs > rhs_v) if is_strict else (lhs >= rhs_v))
        def add(self, *args):
            return self._s.add(*args)
        def check(self, *args):
            self._maybe_inject()
            return self._s.check(*args)
        def model(self):
            return self._s.model()
        def push(self):
            return self._s.push()
        def pop(self):
            return self._s.pop()
        def assertions(self):
            return self._s.assertions()

    vflat.z3.Solver = LeafInjectedSolver
    try:
        msg = vflat.solve_ccs_sub(ccs, hr_map)
    finally:
        vflat.z3.Solver = orig_solver_cls
    return msg


def solve_pure_lp_subcase(ccs, rc_map, ep_map):
    t0 = time.time()
    (s, V, rv, rv_ub_orig, rv_lbs_orig, mmin, mmax_ub_orig,
     items_in, item_guards, cand_min_items, same_pairs_k, Ek_vars, Rk_vars) = build_pure_lp_subcase(ccs, rc_map, ep_map)

    if s.check() == z3.unsat:
        return f"unsat [nodes=0, leaves=1, units=0, max_d=0, fb=0, fams=[]] ({time.time()-t0:.2f}s)"

    zenv = make_pure_zenv(ccs, rc_map, V, rv, rv_ub_orig, rv_lbs_orig, mmin, mmax_ub_orig,
                          items_in, item_guards, cand_min_items, same_pairs_k, Ek_vars, Rk_vars)

    var_idx_map = {}  # name -> (col, z3_var)
    # Seed all variables from base assertions first so D is fixed before building A_np!
    base_raw_asrts = list(s.assertions())
    base_parsed_eqs = []
    base_parsed_ineqs = []
    for asrt in base_raw_asrts:
        knd = asrt.decl().kind()
        if knd == z3.Z3_OP_EQ:
            d0, c0 = parse_z3_lin_expr(asrt.arg(0), var_idx_map)
            d1, c1 = parse_z3_lin_expr(asrt.arg(1), var_idx_map)
            diff = {col: d0.get(col, Fraction(0)) - d1.get(col, Fraction(0)) for col in set(d0) | set(d1)}
            diff = {c: v for c, v in diff.items() if v != 0}
            base_parsed_eqs.append((diff, c1 - c0))
        else:
            p = parse_z3_ineq(asrt, var_idx_map)
            if p[0] == 'INEQ':
                base_parsed_ineqs.append((p[2], p[3], p[4]))

    atom_key_to_id = {}
    atom_z3 = []
    neg_atom_z3 = []
    atom_int_d = []
    atom_int_rhs = []
    atom_strict = []
    moves_list = []   # list of [fam_str, tuple_of_aids]

    expr_memo = {}
    lit_memo = {}
    col_to_z3 = {}

    def register_move(fam, z3_lits):
        aids = []
        seen = set()
        for lit in z3_lits:
            p = parse_z3_ineq(lit, var_idx_map, expr_memo, lit_memo)
            if p[0] == 'CONST':
                if not p[1]:
                    return  # move is identically false!
                continue
            _, ckey, idict, irhs, istr = p
            aid = atom_key_to_id.get(ckey)
            if aid is None:
                aid = len(atom_z3)
                atom_key_to_id[ckey] = aid
                if len(col_to_z3) < len(var_idx_map):
                    for _, (col, zv) in var_idx_map.items():
                        col_to_z3[col] = zv
                lhs_z3 = sum((z3.RealVal(cf) * col_to_z3[col] for col, cf in idict.items()), z3.RealVal(0))
                rhs_z3 = z3.RealVal(irhs)
                clit = (lhs_z3 > rhs_z3) if istr else (lhs_z3 >= rhs_z3)
                atom_z3.append(clit)
                neg_atom_z3.append((lhs_z3 <= rhs_z3) if istr else (lhs_z3 < rhs_z3))
                atom_int_d.append(idict)
                atom_int_rhs.append(irhs)
                atom_strict.append(istr)
            if aid not in seen:
                seen.add(aid)
                aids.append(aid)
        moves_list.append([fam, tuple(aids)])

    # Agent0_PR2 (12 moves)
    B = zenv['B']
    for u, w1, w2 in itertools.permutations([1, 2, 3]):
        for Cw1, Cw2 in [(B[2], B[3]), (B[3], B[2])]:
            conds = [Cw1['V'][w1] >= ub for ub in Cw2['rv_ub'][w1]] + [Cw2['V'][w2] >= ub for ub in Cw1['rv_ub'][w2]]
            cands10 = B[1]['cands'] + B[0]['cands']
            VM10 = [B[1]['V'][i] + B[0]['V'][i] for i in range(4)]
            for w_ag, Cw in [(w1, Cw1), (w2, Cw2)]:
                if len(cands10) >= 3:
                    for p1, p2 in itertools.combinations(cands10, 2):
                        conds.append(Cw['V'][w_ag] >= VM10[w_ag] - p1[w_ag] - p2[w_ag])
                else:
                    for ub_b in B[1]['rv_ub'][w_ag]: conds.append(Cw['V'][w_ag] >= ub_b + B[0]['V'][w_ag])
                    for ub_s in B[0]['rv_ub'][w_ag]: conds.append(Cw['V'][w_ag] >= B[1]['V'][w_ag] + ub_s)
            u_fl = zenv['HALF'] * (B[0]['V'][u] + B[1]['V'][u])
            conds += [u_fl >= ub for ub in Cw1['rv_ub'][u]] + [u_fl >= ub for ub in Cw2['rv_ub'][u]]
            register_move('ag0_pr2', conds)

    for fam, ds, do_d, do_p, do_u in iter_pure_partitions(zenv, ccs, items_in, item_guards, same_pairs_k, batch=1):
        for f_out, lits in emit_move_lits_for_part(fam, ds, zenv, ccs, rv, do_direct=do_d, do_pr2=do_p, do_uf=do_u):
            register_move(f_out, lits)

    D = len(var_idx_map)
    col_vars = [None] * D
    col_names = [None] * D
    for nm, (col, zv) in var_idx_map.items():
        col_vars[col] = zv
        col_names[col] = nm

    def rebuild_np_matrices():
        na = len(atom_z3)
        A = np.zeros((na, D), dtype=np.float64)
        b = np.array(atom_int_rhs, dtype=np.float64)
        st = np.array(atom_strict, dtype=bool)
        for aid, idict in enumerate(atom_int_d):
            for col, cf in idict.items():
                A[aid, col] = float(cf)
        return A, b, st

    # Root unit-propagation & move filtering!
    root_true = set()
    root_false = set()
    root_units = 0
    checked_true = set()
    checked_false = set()

    def run_root_prop():
        nonlocal moves_list, root_units
        while True:
            # Check all atoms appearing in current moves_list
            active_aids = {a for _, mv in moves_list for a in mv} - root_true - root_false
            for aid in active_aids:
                if aid not in checked_true:
                    s.push(); s.add(neg_atom_z3[aid]); imp_t = (s.check() == z3.unsat); s.pop()
                    checked_true.add(aid)
                    if imp_t:
                        root_true.add(aid)
                        continue
                if aid not in checked_false:
                    s.push(); s.add(atom_z3[aid]); imp_f = (s.check() == z3.unsat); s.pop()
                    checked_false.add(aid)
                    if imp_f:
                        root_false.add(aid)

            new_moves = []
            unit_added = False
            for fam, mv in moves_list:
                if any(a in root_false for a in mv):
                    continue
                rem = tuple(a for a in mv if a not in root_true)
                if len(rem) == 0:
                    return 'UNSAT_ROOT', fam
                if len(rem) == 1:
                    a0 = rem[0]
                    if a0 not in root_false:
                        s.add(neg_atom_z3[a0])
                        root_false.add(a0)
                        # Add negated atom (-int_d, -int_rhs) to base_parsed_ineqs for Chebyshev LP!
                        base_parsed_ineqs.append(({c: -v for c, v in atom_int_d[a0].items()}, -atom_int_rhs[a0], not atom_strict[a0]))
                        root_units += 1
                        unit_added = True
                    continue
                new_moves.append([fam, rem])
            moves_list = new_moves
            if s.check() == z3.unsat:
                return 'UNSAT_ROOT', 'unit_prop'
            if not unit_added:
                return 'OK', None
            # Since s grew stronger, re-allow rechecking non-true/non-false atoms!
            checked_true.clear()
            checked_false.clear()

    rstat, rfam = run_root_prop()
    if rstat == 'UNSAT_ROOT':
        return f"unsat [nodes=0, leaves=1, units={root_units}, max_d=0, fb=0, fams=['{rfam}']] ({time.time()-t0:.2f}s)"

    A_np, b_np, st_np = rebuild_np_matrices()
    batch2_loaded = [False]

    # Build Chebyshev-center base matrices: A_ub_cheb @ [x, margin] <= b_ub_cheb
    n_eq = len(base_parsed_eqs)
    A_eq_cheb = np.zeros((n_eq, D + 1), dtype=np.float64)
    b_eq_cheb = np.zeros(n_eq, dtype=np.float64)
    for idx_r, (dd, rhs_f) in enumerate(base_parsed_eqs):
        for col, v in dd.items():
            A_eq_cheb[idx_r, col] = float(v)
        b_eq_cheb[idx_r] = float(rhs_f)

    base_ub_rows = []
    for dd, irhs, _ in base_parsed_ineqs:
        row = np.zeros(D + 1, dtype=np.float64)
        nrm = math.sqrt(sum(float(v)*float(v) for v in dd.values()))
        for col, v in dd.items():
            row[col] = -float(v)
        row[D] = nrm
        base_ub_rows.append((row, -float(irhs)))
    c_cheb = np.zeros(D + 1, dtype=np.float64)
    c_cheb[D] = -1.0
    bounds_cheb = [(0.0, 1.0)] * D + [(0.0, 0.25)]
    atom_norms = np.linalg.norm(A_np, axis=1)

    def make_cheb_row(aid, is_pos):
        # if is_pos: A[aid] @ x >= b[aid] <=> -A[aid] @ x + nrm * r <= -b[aid]
        # if not is_pos: A[aid] @ x <= b[aid] <=> A[aid] @ x + nrm * r <= b[aid]
        row = np.zeros(D + 1, dtype=np.float64)
        if is_pos:
            row[:D] = -A_np[aid]
            b_v = -b_np[aid]
        else:
            row[:D] = A_np[aid]
            b_v = b_np[aid]
        row[D] = atom_norms[aid]
        return (row, b_v)

    stats = {'nodes': 0, 'leaves': 0, 'units': root_units, 'max_d': 0, 'fb': 0}
    used_fams = set()

    def eval_exact_atom(aid, x_frac):
        tot = Fraction(0)
        for col, cf in atom_int_d[aid].items():
            tot += cf * x_frac[col]
        ir = atom_int_rhs[aid]
        return (tot > ir) if atom_strict[aid] else (tot >= ir)

    def find_best_move(x_pt, x_frac, true_set, false_set):
        slacks = (A_np @ x_pt - b_np) / np.maximum(atom_norms, 1.0)
        ok_fl = slacks > (-1e-11)
        cands = []
        for fam, mv in moves_list:
            if any(a in false_set for a in mv):
                continue
            rem = [a for a in mv if a not in true_set]
            if not rem:
                return fam, [], slacks
            if all(ok_fl[a] for a in rem):
                min_sl = min(float(slacks[a]) for a in rem)
                cands.append((len(rem), -min_sl, fam, rem))
        if not cands:
            return None, None, slacks
        cands.sort(key=lambda t: (t[0], t[1]))
        if x_frac is not None:
            for _, _, fam, rem in cands[:16]:
                if all(eval_exact_atom(a, x_frac) for a in rem):
                    return fam, rem, slacks
            return None, None, slacks
        return cands[0][2], cands[0][3], slacks

    def lp_dfs(depth, true_set, false_set, extra_cheb, path_records):
        if depth > stats['max_d']:
            stats['max_d'] = depth
        local_true = set(true_set)
        local_false = set(false_set)
        local_cheb = list(extra_cheb)
        local_recs = list(path_records)

        while True:
            if s.check() == z3.unsat:
                stats['leaves'] += 1
                return None
            stats['nodes'] += 1
            m = s.model()
            x_frac = []
            x_z3_fl = np.zeros(D, dtype=np.float64)
            for col in range(D):
                rv_m = m[col_vars[col]]
                if rv_m is None:
                    rv_m = m.eval(col_vars[col], model_completion=True)
                fr = Fraction(rv_m.as_fraction()) if hasattr(rv_m, 'as_fraction') else Fraction(str(rv_m))
                x_frac.append(fr)
                x_z3_fl[col] = float(fr)

            fam, rem, slacks = None, None, None
            # At shallow depth <= 6, try Chebyshev interior center first for dramatically smaller trees!
            if depth <= 6:
                all_rows = base_ub_rows + local_cheb
                A_ub_cur = np.array([r[0] for r in all_rows], dtype=np.float64)
                b_ub_cur = np.array([r[1] for r in all_rows], dtype=np.float64)
                res_lp = linprog(c_cheb, A_ub=A_ub_cur, b_ub=b_ub_cur,
                                 A_eq=(A_eq_cheb if n_eq > 0 else None),
                                 b_eq=(b_eq_cheb if n_eq > 0 else None),
                                 bounds=bounds_cheb, method='highs')
                if res_lp.success and res_lp.x[D] > 1e-9:
                    fam, rem, slacks = find_best_move(res_lp.x[:D], None, local_true, local_false)

            if fam is None:
                fam, rem, slacks = find_best_move(x_z3_fl, x_frac, local_true, local_false)

            if fam is None and not batch2_loaded[0]:
                batch2_loaded[0] = True
                for fam2, ds2, do_d2, do_p2, do_u2 in iter_pure_partitions(zenv, ccs, items_in, item_guards, same_pairs_k, batch=2):
                    for f_out2, lits2 in emit_move_lits_for_part(fam2, ds2, zenv, ccs, rv, do_direct=do_d2, do_pr2=do_p2, do_uf=do_u2):
                        register_move(f_out2, lits2)
                nonlocal A_np, b_np, st_np, atom_norms
                A_np, b_np, st_np = rebuild_np_matrices()
                atom_norms = np.linalg.norm(A_np, axis=1)
                fam, rem, slacks = find_best_move(x_z3_fl, x_frac, local_true, local_false)

            if fam is None:
                # Stage-B exact leaf fallback (atomic / trims / W_splits / full R2)!
                stats['fb'] += 1
                fb_msg = discharge_tight_leaf_fallback(ccs, rc_map, ep_map, local_recs)
                if ": sat " in fb_msg:
                    return f"LEAF_SAT ({fb_msg})"
                stats['leaves'] += 1
                used_fams.add('leaf_fb')
                return None

            # Exact filter of rem against current Z3 Simplex frame (only len(rem) <= ~6 microsecond checks!)
            exact_rem = []
            for a in rem:
                s.push(); s.add(neg_atom_z3[a]); imp = (s.check() == z3.unsat); s.pop()
                if imp:
                    local_true.add(a)
                else:
                    exact_rem.append(a)

            used_fams.add(fam)
            if len(exact_rem) == 0:
                stats['leaves'] += 1
                return None
            if len(exact_rem) == 1:
                a0 = exact_rem[0]
                s.add(neg_atom_z3[a0])
                local_false.add(a0)
                local_cheb.append(make_cheb_row(a0, False))
                local_recs.append((
                    {col_names[c]: -v for c, v in atom_int_d[a0].items()},
                    -atom_int_rhs[a0],
                    not atom_strict[a0],
                    col_names
                ))
                stats['units'] += 1
                continue

            # Order exact_rem by largest slack first so early branches (Not(L_j)) die immediately!
            exact_rem.sort(key=lambda a: float(slacks[a]), reverse=True)
            for j, aj in enumerate(exact_rem):
                s.push()
                ch_true = set(local_true)
                ch_false = set(local_false)
                ch_cheb = list(local_cheb)
                ch_recs = list(local_recs)
                for prev in exact_rem[:j]:
                    s.add(atom_z3[prev])
                    ch_true.add(prev)
                    ch_cheb.append(make_cheb_row(prev, True))
                    ch_recs.append((
                        {col_names[c]: v for c, v in atom_int_d[prev].items()},
                        atom_int_rhs[prev],
                        atom_strict[prev],
                        col_names
                    ))
                s.add(neg_atom_z3[aj])
                ch_false.add(aj)
                ch_cheb.append(make_cheb_row(aj, False))
                ch_recs.append((
                    {col_names[c]: -v for c, v in atom_int_d[aj].items()},
                    -atom_int_rhs[aj],
                    not atom_strict[aj],
                    col_names
                ))
                res_ch = lp_dfs(depth + 1, ch_true, ch_false, ch_cheb, ch_recs)
                s.pop()
                if res_ch is not None:
                    return res_ch
            return None

    err = lp_dfs(0, root_true, root_false, [], [])
    if err is not None:
        return f"sat: {err} ({time.time()-t0:.2f}s)"
    return f"unsat [nodes={stats['nodes']}, leaves={stats['leaves']}, units={stats['units']}, max_d={stats['max_d']}, fb={stats['fb']}, fams={sorted(used_fams)}] ({time.time()-t0:.2f}s)"


def solve_ccs(ccs):
    t_all = time.time()
    ck3_ks = [k for k, ck in enumerate(ccs) if ck == 3]
    tot_nodes = 0
    tot_leaves = 0
    tot_fb = 0
    all_fams = set()
    n_subs = 0

    for rcs in itertools.product((0, 1, 2), repeat=len(ck3_ks)):
        rc_map = {k: rc for k, rc in zip(ck3_ks, rcs)}
        ep_lists = [vflat.BELL4_GE3 if rc_map[k] == 0 else vflat.BELL4 for k in ck3_ks]
        for eps in itertools.product(*ep_lists):
            ep_map = {k: ep for k, ep in zip(ck3_ks, eps)}
            n_subs += 1
            msg = solve_pure_lp_subcase(ccs, rc_map, ep_map)
            if msg.startswith("sat:"):
                print(f"  SAT on {ccs} rc={rc_map} ep={ep_map}: {msg}", flush=True)
                return f"ccs={ccs}: {msg}"
            tot_nodes += int(msg.split("nodes=")[1].split(",")[0])
            tot_leaves += int(msg.split("leaves=")[1].split(",")[0])
            tot_fb += int(msg.split("fb=")[1].split(",")[0])
            f_str = msg.split("fams=")[1].split("]")[0]
            if f_str != "[]":
                for x in f_str.strip("[]").split(","):
                    x = x.strip().strip("'\"")
                    if x: all_fams.add(x)
            if os.environ.get("VERBOSE_SUB"):
                print(f"  {ccs} #{n_subs} rc={rc_map} ep={ep_map} -> {msg}", flush=True)
    return f"ccs={ccs}: unsat [subs={n_subs}, nodes={tot_nodes}, leaves={tot_leaves}, fb={tot_fb}, fams={sorted(all_fams)}] ({time.time()-t_all:.2f}s)"


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] != '--all':
        cases = [[int(x) for x in arg.split(',')] for arg in sys.argv[1:]]
        if len(cases) == 1:
            print(solve_ccs(cases[0]), flush=True)
        else:
            with mp.Pool(min(len(cases), 2)) as pool:
                for msg in pool.imap_unordered(solve_ccs, cases):
                    print(msg, flush=True)
    else:
        all_ccs = [[c0, 3, c2, c3] for c0 in [1, 2, 3] for c2 in [0, 1, 2, 3] for c3 in range(c2 + 1)]
        with mp.Pool(2) as pool:
            for msg in pool.imap_unordered(solve_ccs, all_ccs):
                print(msg, flush=True)
