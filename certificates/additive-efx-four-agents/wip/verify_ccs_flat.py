import os, sys, time, itertools, multiprocessing as mp
from fractions import Fraction
import numpy as np
import z3

def solve_ccs_sub(ccs, hr_map=None):
    t0 = time.time()
    s = z3.Solver()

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
    has_Rk_arr = [None]*4
    W_splits_vars = [[] for _ in range(4)]
    atomic_specs = [[] for _ in range(4)]
    ck3_data = {}
    full_R2_activated = [False]
    max_V0_B1 = None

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
            items_in[k].append(e); item_guards[k].append(None)
            cand_min_items[k] = [e]
            atomic_specs[k] = [('s0', e, False, None)]
        elif ck == 2:
            x = [z3.Real(f"x_{k}_{i}") for i in range(4)]
            y = [z3.Real(f"y_{k}_{i}") for i in range(4)]
            items_in[k].extend([x, y]); item_guards[k].extend([None, None])
            cand_min_items[k] = [x, y]
            atomic_specs[k] = [('x', x, False, None), ('y', y, False, None)]
            s.add(x[0] <= y[0])
            for i in range(4):
                s.add(x[i] > 0, y[i] > 0)
                V[k][i] = x[i] + y[i]
            # Zero-z3.Or exact representation for ck == 2:
            rv[k][0] = y[0]; mmin[k][0] = x[0]
            rv_ub_orig[k][0] = [y[0]]; rv_lbs_orig[k][0] = [y[0]]; mmax_ub_orig[k][0] = [y[0]]
            for i in [1, 2, 3]:
                rv[k][i] = None; mmin[k][i] = None
                rv_ub_orig[k][i] = [x[i], y[i]]
                rv_lbs_orig[k][i] = [x[i], y[i]]
                mmax_ub_orig[k][i] = [x[i], y[i]]
            same_pairs_k[k][(0, 1)] = z3.BoolVal(False)
        else:  # ck == 3: |B_k| >= 3
            hr_fixed = None if (hr_map is None or k not in hr_map) else hr_map[k]
            ep_fixed = None if (hr_map is None or ('ep', k) not in hr_map) else hr_map[('ep', k)]
            for i in range(4):
                V[k][i] = z3.Real(f"V_{k}_{i}"); rv[k][i] = z3.Real(f"rv_{k}_{i}")
                s.add(V[k][i] > 0, rv[k][i] > 0)
                rv_ub_orig[k][i] = [rv[k][i]]; rv_lbs_orig[k][i] = [rv[k][i]]
            if ep_fixed is not None:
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
                    item_guards[k].append(None if ld == a else z3.BoolVal(False))
                    mmin[k][a] = emins[a][a]
                    mmax_ub_orig[k][a] = [V[k][a] - 2 * emins[a][a]]
                    s.add(rv[k][a] == V[k][a] - emins[a][a], V[k][a] >= 3 * emins[a][a])
                cand_min_items[k] = [mmin[k], mmin[k]]
                leaders = [a for a in range(4) if ep_fixed[a] == a]
                for a in range(4):
                    for b in leaders:
                        if ep_fixed[a] != b:
                            s.add(emins[a][a] < emins[b][a])
                for ld in leaders:
                    for i in range(4): s.add(V[k][i] - emins[ld][i] >= 2 * mmin[k][i])
                for p in range(4):
                    for q in range(p + 1, 4):
                        same_pq = (ep_fixed[p] == ep_fixed[q])
                        same_pairs_k[k][(p, q)] = z3.BoolVal(same_pq)
                        if not same_pq and ep_fixed[p] == p and ep_fixed[q] == q:
                            for i in range(4):
                                s.add(V[k][i] - emins[p][i] - emins[q][i] >= mmin[k][i])
                VRk = [z3.Real(f"VR_{k}_{i}") for i in range(4)]
                VEk = [V[k][i] - VRk[i] for i in range(4)]
                has_Rk = z3.BoolVal(hr_fixed) if hr_fixed is not None else z3.Bool(f"has_R_{k}")
                has_Rk_arr[k] = has_Rk
                rep1 = z3.BoolVal(ep_fixed[1] == 1)
                rep2 = z3.BoolVal(ep_fixed[2] == 2)
                rep3 = z3.BoolVal(ep_fixed[3] == 3)
                for i in range(4):
                    sum_E = sum((emins[ld][i] for ld in leaders), z3.RealVal(0))
                    if hr_fixed is False:
                        s.add(VRk[i] == 0, V[k][i] == sum_E)
                    else:
                        s.add(VRk[i] == V[k][i] - sum_E, VRk[i] >= 0)
                        if hr_fixed is True:
                            s.add(VRk[i] >= mmin[k][i])
                        else:
                            s.add(z3.Implies(z3.Not(has_Rk), VRk[i] == 0))
                if hr_fixed is False:
                    mmax_ub_orig[k][0] = [emins[ld][0] for ld in leaders]
                    ck3_data[k] = [emins, VRk, has_Rk, [], rep1, rep2, rep3, None, None, hr_fixed, ep_fixed]
                else:
                    rk0 = [z3.Real(f"rk_{k}_0_{i}") for i in range(4)]
                    if hr_fixed is True:
                        for i in range(4):
                            s.add(rk0[i] >= mmin[k][i], V[k][i] - rk0[i] >= 2 * mmin[k][i])
                        s.add(z3.Or(z3.And(*[rk0[i] == VRk[i] for i in range(4)]),
                                    z3.And(*[VRk[i] - rk0[i] >= mmin[k][i] for i in range(4)])))
                        if k in [1, 2, 3]:
                            s.add(rk0[0] < V[0][0])
                    else:
                        s.add(z3.Implies(z3.Not(has_Rk), z3.And(*[rk0[i] == emins[0][i] for i in range(4)])))
                        s.add(z3.Implies(has_Rk, z3.And(
                            *[rk0[i] >= mmin[k][i] for i in range(4)],
                            *[V[k][i] - rk0[i] >= 2 * mmin[k][i] for i in range(4)],
                            z3.Or(z3.And(*[rk0[i] == VRk[i] for i in range(4)]),
                                  z3.And(*[VRk[i] - rk0[i] >= mmin[k][i] for i in range(4)]))
                        )))
                        if k in [1, 2, 3]:
                            s.add(z3.Implies(has_Rk, rk0[0] < V[0][0]))
                    items_in[k].append(rk0)
                    item_guards[k].append(None if hr_fixed is True else has_Rk)
                    for p in range(4):
                        same_pairs_k[k][(p, 4)] = z3.BoolVal(False)
                    mmax_ub_orig[k][0] = [emins[ld][0] for ld in leaders] + [rk0[0]]
                    ck3_data[k] = [emins, VRk, has_Rk, [rk0], rep1, rep2, rep3, None, None, hr_fixed, ep_fixed]
                Ek_vars[k] = VEk
                Rk_vars[k] = VRk
            else:
                emins = [[z3.Real(f"emin_{k}_{a}_{i}") for i in range(4)] for a in range(4)]
                for a in range(4):
                    items_in[k].append(emins[a]); item_guards[k].append(None)
                    for i in range(4): s.add(emins[a][i] > 0)
                    mmin[k][a] = emins[a][a]
                    mmax_ub_orig[k][a] = [V[k][a] - 2 * emins[a][a]]
                    s.add(rv[k][a] == V[k][a] - emins[a][a], V[k][a] >= 3 * emins[a][a])
                cand_min_items[k] = [mmin[k], mmin[k]]
                for a in range(4):
                    for b in range(4):
                        s.add(emins[a][a] <= emins[b][a])
                for e in items_in[k]:
                    for i in range(4): s.add(V[k][i] - e[i] >= 2 * mmin[k][i])
                for p in range(4):
                    for q in range(p + 1, 4):
                        ep, eq = items_in[k][p], items_in[k][q]
                        sp = z3.Bool(f"sp_{k}_{p}_{q}")
                        s.add(sp == z3.And(*[ep[i] == eq[i] for i in range(4)]))
                        s.add(z3.Implies(z3.Not(sp), z3.And(ep[p] < eq[p], eq[q] < ep[q])))
                        same_pairs_k[k][(p, q)] = sp
                        s.add(z3.Or(sp, z3.And(*[V[k][i] - ep[i] - eq[i] >= mmin[k][i] for i in range(4)])))
                for p, q, r_t in itertools.combinations(range(4), 3):
                    s.add(z3.Implies(z3.And(same_pairs_k[k][(p, q)], same_pairs_k[k][(q, r_t)]), same_pairs_k[k][(p, r_t)]))
                    s.add(z3.Implies(z3.And(same_pairs_k[k][(p, q)], same_pairs_k[k][(p, r_t)]), same_pairs_k[k][(q, r_t)]))
                    s.add(z3.Implies(z3.And(same_pairs_k[k][(p, r_t)], same_pairs_k[k][(q, r_t)]), same_pairs_k[k][(p, q)]))

                VRk = [z3.Real(f"VR_{k}_{i}") for i in range(4)]
                VEk = [V[k][i] - VRk[i] for i in range(4)]
                has_Rk = z3.Bool(f"has_R_{k}")
                has_Rk_arr[k] = has_Rk
                if hr_fixed is not None:
                    s.add(has_Rk if hr_fixed else z3.Not(has_Rk))
                rk0 = [z3.Real(f"rk_{k}_0_{i}") for i in range(4)]
                rep1 = z3.Bool(f"rep1_{k}")
                rep2 = z3.Bool(f"rep2_{k}")
                rep3 = z3.Bool(f"rep3_{k}")
                s.add(rep1 == z3.Not(same_pairs_k[k][(0, 1)]))
                s.add(rep2 == z3.And(z3.Not(same_pairs_k[k][(0, 2)]), z3.Not(same_pairs_k[k][(1, 2)])))
                s.add(rep3 == z3.And(z3.Not(same_pairs_k[k][(0, 3)]), z3.Not(same_pairs_k[k][(1, 3)]), z3.Not(same_pairs_k[k][(2, 3)])))
                if k == 1 and hr_map is not None and 'e1_4' in hr_map:
                    s.add(z3.And(rep1, rep2, rep3) if hr_map['e1_4'] else z3.Not(z3.And(rep1, rep2, rep3)))
                reps = [None, rep1, rep2, rep3]
                contribs = [[None]*4 for _ in range(4)]
                for u_idx in [1, 2, 3]:
                    for i in range(4):
                        c_var = z3.Real(f"c_{k}_{u_idx}_{i}")
                        contribs[u_idx][i] = c_var
                        s.add(z3.Implies(reps[u_idx], c_var == emins[u_idx][i]))
                        s.add(z3.Implies(z3.Not(reps[u_idx]), c_var == 0))
                for i in range(4):
                    s.add(VRk[i] == V[k][i] - emins[0][i] - contribs[1][i] - contribs[2][i] - contribs[3][i])
                    s.add(VRk[i] >= 0)
                s.add(z3.Implies(z3.Not(z3.Or(rep2, rep3)), has_Rk))
                s.add(z3.Implies(z3.Not(has_Rk), z3.And(*[VRk[i] == 0 for i in range(4)])))

                s.add(z3.Implies(z3.Not(has_Rk), z3.And(*[rk0[i] == emins[0][i] for i in range(4)])))
                s.add(z3.Implies(has_Rk, z3.And(
                    *[rk0[i] >= mmin[k][i] for i in range(4)],
                    *[V[k][i] - rk0[i] >= 2 * mmin[k][i] for i in range(4)],
                    z3.Or(z3.And(*[rk0[i] == VRk[i] for i in range(4)]),
                          z3.And(*[VRk[i] - rk0[i] >= mmin[k][i] for i in range(4)]))
                )))
                if k in [1, 2, 3]:
                    s.add(z3.Implies(has_Rk, rk0[0] < V[0][0]))
                items_in[k].append(rk0)
                item_guards[k].append(has_Rk)
                for p in range(4):
                    same_pairs_k[k][(p, 4)] = z3.BoolVal(False)
                mmax_ub_orig[k][0] = [emins[b][0] for b in range(4)] + ([] if hr_fixed is False else [rk0[0]])
                ck3_data[k] = [emins, VRk, has_Rk, [rk0], rep1, rep2, rep3, None, None, hr_fixed, None]

                Ek_vars[k] = VEk
                Rk_vars[k] = VRk

    def activate_full_R2():
        if full_R2_activated[0]:
            return False
        full_R2_activated[0] = True
        for k, entry in ck3_data.items():
            emins, VRk, has_Rk, rks_list, rep1, rep2, rep3, _, _, hr_fixed, ep_fixed = entry
            if hr_fixed is False:
                for a in range(4):
                    mmax_ub_orig[k][a] = [emins[b][a] for b in range(4)]
                atomic_specs[k] = [
                    ('e0', emins[0], False, None),
                    ('e1', emins[1], False, rep1),
                    ('e2', emins[2], False, rep2),
                    ('e3', emins[3], False, rep3),
                ]
                continue
            rk0 = rks_list[0]
            rks = [rk0] + [[z3.Real(f"rk_{k}_{a}_{i}") for i in range(4)] for a in [1, 2, 3]]
            entry[3] = rks
            for a in [1, 2, 3]:
                rka = rks[a]
                s.add(z3.Implies(z3.Not(has_Rk), z3.And(*[rka[i] == emins[a][i] for i in range(4)])))
                s.add(z3.Implies(has_Rk, z3.And(
                    *[rka[i] >= mmin[k][i] for i in range(4)],
                    *[V[k][i] - rka[i] >= 2 * mmin[k][i] for i in range(4)],
                )))
                if k in [1, 2, 3]:
                    s.add(z3.Implies(has_Rk, rka[0] < V[0][0]))
                items_in[k].append(rka)
                item_guards[k].append(has_Rk)
                for p in range(4):
                    same_pairs_k[k][(p, 4 + a)] = z3.BoolVal(False)
            for a in range(4):
                s.add(z3.Implies(has_Rk, z3.And(*[rks[a][a] >= rks[b][a] for b in range(4) if b != a])))
            for p in range(4):
                for q in range(p + 1, 4):
                    rp, rq = rks[p], rks[q]
                    spr = z3.Bool(f"spr_{k}_{p}_{q}")
                    s.add(spr == z3.And(*[rp[i] == rq[i] for i in range(4)]))
                    s.add(z3.Implies(z3.And(has_Rk, z3.Not(spr)), z3.And(rp[p] > rq[p], rq[q] > rp[q])))
                    same_pairs_k[k][(4 + p, 4 + q)] = spr
                    s.add(z3.Implies(has_Rk, z3.Or(spr, z3.And(*[V[k][i] - rp[i] - rq[i] >= mmin[k][i] for i in range(4)]))))
            VR2k = [z3.Real(f"VR2_{k}_{i}") for i in range(4)]
            act_r1 = z3.Bool(f"act_r1_{k}")
            act_r2 = z3.Bool(f"act_r2_{k}")
            act_r3 = z3.Bool(f"act_r3_{k}")
            s.add(act_r1 == z3.And(has_Rk, z3.Not(same_pairs_k[k][(4, 5)])))
            s.add(act_r2 == z3.And(has_Rk, z3.Not(same_pairs_k[k][(4, 6)]), z3.Not(same_pairs_k[k][(5, 6)])))
            s.add(act_r3 == z3.And(has_Rk, z3.Not(same_pairs_k[k][(4, 7)]), z3.Not(same_pairs_k[k][(5, 7)]), z3.Not(same_pairs_k[k][(6, 7)])))
            rcontribs = [[None]*4 for _ in range(4)]
            for u_idx, act_ru in [(1, act_r1), (2, act_r2), (3, act_r3)]:
                for i in range(4):
                    rc_var = z3.Real(f"rc_{k}_{u_idx}_{i}")
                    rcontribs[u_idx][i] = rc_var
                    s.add(z3.Implies(act_ru, rc_var == rks[u_idx][i]))
                    s.add(z3.Implies(z3.Not(act_ru), rc_var == 0))
            has_R2k = z3.Bool(f"has_R2_{k}")
            entry[7] = VR2k
            entry[8] = has_R2k
            for i in range(4):
                s.add(z3.Implies(has_Rk, VR2k[i] == VRk[i] - rks[0][i] - rcontribs[1][i] - rcontribs[2][i] - rcontribs[3][i]))
                s.add(z3.Implies(z3.Not(has_Rk), VR2k[i] == 0))
                s.add(VR2k[i] >= 0)
            s.add(z3.Implies(z3.Not(has_Rk), z3.Not(has_R2k)))
            s.add(z3.Implies(z3.Not(has_R2k), z3.And(*[VR2k[i] == 0 for i in range(4)])))
            s.add(z3.Implies(has_R2k, z3.And(*[VR2k[i] >= mmin[k][i] for i in range(4)])))
            for p, q, r_t in itertools.combinations(range(4), 3):
                s.add(z3.Implies(z3.And(same_pairs_k[k][(4+p, 4+q)], same_pairs_k[k][(4+q, 4+r_t)]), same_pairs_k[k][(4+p, 4+r_t)]))
                s.add(z3.Implies(z3.And(same_pairs_k[k][(4+p, 4+q)], same_pairs_k[k][(4+p, 4+r_t)]), same_pairs_k[k][(4+q, 4+r_t)]))
                s.add(z3.Implies(z3.And(same_pairs_k[k][(4+p, 4+r_t)], same_pairs_k[k][(4+q, 4+r_t)]), same_pairs_k[k][(4+p, 4+q)]))
            for a in range(4):
                mmax_ub_orig[k][a] = [emins[b][a] for b in range(4)] + [rks[a][a]]
            atomic_specs[k] = [
                ('e0', emins[0], False, None),
                ('e1', emins[1], False, rep1),
                ('e2', emins[2], False, rep2),
                ('e3', emins[3], False, rep3),
                ('r0', rks[0], False, has_Rk),
                ('r1', rks[1], False, act_r1),
                ('r2', rks[2], False, act_r2),
                ('r3', rks[3], False, act_r3),
                ('R2', VR2k, True, has_R2k),
            ]
        return True

    def try_pigeonhole_cuts(fenv_cur):
        added = 0
        fv = fenv_cur['fv']
        bv = fenv_cur['bv']
        for k, entry in ck3_data.items():
            emins, VRk, has_Rk, rks_list, _, _, _, VR2k, has_R2k = entry[:9]
            if not bv(has_Rk):
                continue
            for a, rka in enumerate(rks_list):
                f_vr = fv(VRk[a])
                f_rk = fv(rka[a])
                if f_rk > 0 and f_vr > f_rk:
                    q, rem = divmod(f_vr.numerator * f_rk.denominator, f_vr.denominator * f_rk.numerator)
                    t_int = q if rem > 0 else q - 1
                    if t_int >= 1:
                        for i in range(4):
                            if fv(VRk[i]) - fv(rka[i]) < t_int * fv(mmin[k][i]):
                                s.add(z3.Not(z3.And(has_Rk, VRk[a] > t_int * rka[a], VRk[i] - rka[i] < t_int * mmin[k][i])))
                                added += 1
            if has_R2k is not None and bv(has_R2k):
                for a, rka in enumerate(rks_list):
                    f_vr2 = fv(VR2k[a])
                    f_rk = fv(rka[a])
                    if f_rk > 0 and f_vr2 > f_rk:
                        q, rem = divmod(f_vr2.numerator * f_rk.denominator, f_vr2.denominator * f_rk.numerator)
                        t_int = q if rem > 0 else q - 1
                        if t_int >= 1:
                            for i in range(4):
                                if fv(VR2k[i]) < (t_int + 1) * fv(mmin[k][i]):
                                    s.add(z3.Not(z3.And(has_R2k, VR2k[a] > t_int * rka[a], VR2k[i] < (t_int + 1) * mmin[k][i])))
                                    added += 1
        return added

    for i in range(4): s.add(V[0][i] + V[1][i] + V[2][i] + V[3][i] == 1)
    for k in [1, 2, 3]:
        for idx_e, e in enumerate(items_in[k]):
            if item_guards[k][idx_e] is None:
                s.add(e[0] < V[0][0])
    for k in [1, 2, 3]:
        for ub in rv_ub_orig[0][k]: s.add(V[k][k] >= ub)
        for l in [1, 2, 3]:
            if l != k:
                for ub in rv_ub_orig[l][k]: s.add(V[k][k] >= ub)
    s.add(rv[1][0] > V[0][0], rv[1][0] > rv[2][0], rv[1][0] > rv[3][0])
    if ccs[2] == ccs[3] and ccs[2] >= 2:
        s.add(rv[2][0] > rv[3][0])
    elif ccs[2] == ccs[3] == 1:
        s.add(V[2][0] > V[3][0])

    # DomTrim & AAC2_Trim variables (activated on-demand so 56 slack variables never slow main search!)
    trim_activated = [False]
    VZ0_box, rvZ0_box = [None], [None]
    VZu_map, rvZu_map, trig_map = {}, {}, {}

    def activate_trims():
        if trim_activated[0] or (hr_map is not None and hr_map.get(1) is False):
            return False
        trim_activated[0] = True
        VZ0 = [z3.Real(f"VZ0_{i}") for i in range(4)]
        rvZ0 = [z3.Real(f"rvZ0_{i}") for i in range(4)]
        VZ0_box[0], rvZ0_box[0] = VZ0, rvZ0
        e10 = items_in[1][0]
        s.add(VZ0[0] > V[0][0], rvZ0[0] <= V[0][0], z3.Or(*[VZ0[0] - rvZ0[0] <= mx for mx in mmax_ub_orig[1][0]]))
        for i in range(4):
            s.add(VZ0[i] >= 2 * mmin[1][i], V[1][i] - VZ0[i] >= e10[i])
            s.add(rvZ0[i] >= z3.RealVal("1/2") * VZ0[i], rvZ0[i] <= VZ0[i] - mmin[1][i], rvZ0[i] <= rv[1][i] - e10[i])
        for u in [1, 2, 3]:
            e1u = items_in[1][u]
            for dst, oth in [(2, 3), (3, 2)]:
                VZu = [z3.Real(f"VZu_{u}_{dst}_{i}") for i in range(4)]
                rvZu = [z3.Real(f"rvZu_{u}_{dst}_{i}") for i in range(4)]
                trig = rv[1][u] >= V[dst][u]
                s.add(z3.Implies(trig, z3.And(
                    VZu[u] >= V[dst][u], rvZu[u] <= V[dst][u],
                    *[z3.And(VZu[i] >= mmin[1][i], V[1][i] - VZu[i] >= e1u[i],
                             rvZu[i] >= 0, rvZu[i] <= VZu[i] - mmin[1][i], rvZu[i] <= rv[1][i] - e1u[i]) for i in range(4)]
                )))
                VZu_map[(u, dst)] = VZu
                rvZu_map[(u, dst)] = rvZu
                trig_map[(u, dst)] = trig
        return True
    # Build parametric bundle-construction & atomic-move generator (mode='z3' or mode='frac')
    def make_env(m_model=None, use_float=False, base_cache=None):
        is_f = (m_model is not None)
        EPS = 1e-11 if use_float else 0
        cache = {}
        def fv(expr):
            if not is_f: return expr
            k = expr.get_id()
            if k in cache: return cache[k]
            if use_float and base_cache is not None and k in base_cache:
                val = float(base_cache[k])
                cache[k] = val
                return val
            r = m_model.eval(expr, model_completion=True)
            val = Fraction(r.as_fraction()) if hasattr(r, 'as_fraction') else Fraction(str(r))
            if use_float:
                val = float(val)
            cache[k] = val
            return val
        def bv(bexpr):
            if bexpr is None: return True if is_f else None
            if not is_f: return bexpr
            k = bexpr.get_id()
            if k in cache: return cache[k]
            if base_cache is not None and k in base_cache:
                val = base_cache[k]
                cache[k] = val
                return val
            val = bool(m_model.eval(bexpr, model_completion=True))
            cache[k] = val
            return val

        ONE = 1.0 if use_float else (Fraction(1) if is_f else z3.RealVal(1))
        HALF = 0.5 if use_float else (Fraction(1, 2) if is_f else z3.RealVal("1/2"))
        THIRD = (1.0 / 3.0) if use_float else (Fraction(1, 3) if is_f else z3.RealVal("1/3"))
        FIFTH = 0.2 if use_float else (Fraction(1, 5) if is_f else z3.RealVal("1/5"))
        ZERO = 0.0 if use_float else (Fraction(0) if is_f else z3.RealVal(0))

        eV = [[fv(V[k][i]) for i in range(4)] for k in range(4)]
        erv = [[fv(rv[k][i]) if rv[k][i] is not None else None for i in range(4)] for k in range(4)]
        erv_ub_orig = [[[fv(x) for x in rv_ub_orig[k][i]] for i in range(4)] for k in range(4)]
        erv_lbs_orig = [[[fv(x) for x in rv_lbs_orig[k][i]] for i in range(4)] for k in range(4)]
        emmin = [[fv(mmin[k][i]) if mmin[k][i] is not None else None for i in range(4)] for k in range(4)]
        emmax_orig = [[[fv(x) for x in mmax_ub_orig[k][i]] for i in range(4)] for k in range(4)]
        eitems = [[[fv(e[i]) for i in range(4)] for e in items_in[k]] for k in range(4)]
        eguards = [[bv(g) for g in item_guards[k]] for k in range(4)]
        ecands = [[[fv(c[i]) for i in range(4)] for c in cand_min_items[k]] for k in range(4)]
        esame = [{pq: bv(sp) for pq, sp in same_pairs_k[k].items()} for k in range(4)]
        ehas_Rk = [bv(has_Rk_arr[k]) if has_Rk_arr[k] is not None else (False if is_f else None) for k in range(4)]
        eVZ0 = [fv(VZ0_box[0][i]) for i in range(4)] if VZ0_box[0] is not None else None
        ervZ0 = [fv(rvZ0_box[0][i]) for i in range(4)] if rvZ0_box[0] is not None else None

        def combine_g(*gs):
            if is_f:
                return all(g for g in gs)
            active = [g for g in gs if g is not None]
            if not active: return None
            return active[0] if len(active) == 1 else z3.And(*active)

        def not_same(k, p, q):
            sp = esame[k][(p, q)]
            return (not sp) if is_f else z3.Not(sp)

        def get_rep(C):
            if 'rep_mmax' in C:
                return C['rep_mmax']
            if C.get('exact_card') in (0, 1, 2) or C.get('empty', False):
                return [[] for _ in range(4)]
            return C['mmax_list']

        def orig_b(k):
            ck = ccs[k]
            return {'V': eV[k], 'rv_ub': erv_ub_orig[k],
                    'rv_lb': [erv_lbs_orig[k][i][0] for i in range(4)],
                    'rv_lbs': erv_lbs_orig[k],
                    'card_ge2': (ck >= 2), 'exact_card': (ck if ck < 3 else None),
                    'mmax_list': emmax_orig[k],
                    'rep_mmax': ([[emmax_orig[k][i][-1]] if len(emmax_orig[k][i]) != 4 else [] for i in range(4)] if ck == 3 else [[] for _ in range(4)]),
                    'mmin_lb': (emmin[k] if ck in (1, 3) else None),
                    'cands': ecands[k], 'nonempty': (ck >= 1), 'empty': (ck == 0),
                    'is_B0': (k == 0), 'is_B1_unshrunk': (k == 1), 'can_beat_B0': (k in (1, 2, 3)),
                    'b1_cnt': (99 if k == 1 else 0)}
        B = [orig_b(k) for k in range(4)]
        empty_B = {'V': [ZERO]*4, 'rv_ub': [[ZERO] for _ in range(4)], 'rv_lb': [ZERO]*4,
                   'card_ge2': False, 'exact_card': 0, 'mmax_list': [[ZERO] for _ in range(4)],
                   'rep_mmax': [[] for _ in range(4)],
                   'mmin_lb': None, 'cands': [], 'nonempty': False, 'empty': True,
                   'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': False, 'b1_cnt': 0}

        b1_ids = {id(e) for e in eitems[1]}
        def eb1(e): return 1 if id(e) in b1_ids else 0

        def sing_b(e):
            return {'V': e, 'rv_ub': [[ZERO] for _ in range(4)], 'rv_lb': [ZERO]*4,
                    'card_ge2': False, 'exact_card': 1, 'mmax_list': [[e[i]] for i in range(4)],
                    'rep_mmax': [[] for _ in range(4)],
                    'mmin_lb': e, 'cands': [e], 'nonempty': True, 'empty': False,
                    'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': False, 'b1_cnt': eb1(e)}

        def b_minus_1(k, idx_e):
            ck = ccs[k]; e = eitems[k][idx_e]
            if ck == 1: return empty_B
            if ck == 2: return sing_b(eitems[k][1 - idx_e])
            mxl = emmax_orig[k] if full_R2_activated[0] else [[eV[k][i] - e[i] - emmin[k][i]] for i in range(4)]
            rep = ([[emmax_orig[k][i][-1]] if len(emmax_orig[k][i]) != 4 else [] for i in range(4)]) if full_R2_activated[0] else mxl
            return {'V': [eV[k][i] - e[i] for i in range(4)],
                    'rv_ub': [[erv[k][i] - e[i]] for i in range(4)],
                    'rv_lb': [HALF * (eV[k][i] - e[i]) for i in range(4)],
                    'card_ge2': True, 'mmax_list': mxl, 'rep_mmax': rep,
                    'mmin_lb': emmin[k], 'cands': [emmin[k], emmin[k]],
                    'nonempty': True, 'empty': False, 'is_B0': False, 'is_B1_unshrunk': False,
                    'can_beat_B0': (k != 0), 'b1_cnt': (99 if k == 1 else 0)}

        def b_minus_2(k, idx_p, idx_q):
            if ccs[k] == 2: return empty_B
            ep, eq = eitems[k][idx_p], eitems[k][idx_q]
            mxl = emmax_orig[k] if full_R2_activated[0] else [[eV[k][i] - ep[i] - eq[i]] for i in range(4)]
            rep = ([[emmax_orig[k][i][-1]] if len(emmax_orig[k][i]) != 4 else [] for i in range(4)]) if full_R2_activated[0] else mxl
            return {'V': [eV[k][i] - ep[i] - eq[i] for i in range(4)],
                    'rv_ub': [[erv[k][i] - ep[i] - eq[i]] for i in range(4)],
                    'rv_lb': [ZERO]*4,
                    'card_ge2': False, 'mmax_list': mxl, 'rep_mmax': rep,
                    'mmin_lb': emmin[k], 'cands': [emmin[k]],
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
                    'rep_mmax': get_rep(C),
                    'mmin_lb': None, 'cands': (C['cands'] + [e]),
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
                    'rep_mmax': [r1[i] + r2[i] for i in range(4)],
                    'mmin_lb': None, 'cands': (C1['cands'] + C2['cands']),
                    'nonempty': True, 'empty': False, 'is_B0': False,
                    'is_B1_unshrunk': (C1.get('is_B1_unshrunk', False) or C2.get('is_B1_unshrunk', False)),
                    'can_beat_B0': True, 'b1_cnt': C1.get('b1_cnt', 99) + C2.get('b1_cnt', 99)}

        def b_swap(k, idx_out, e_in):
            return b_plus_1(b_minus_1(k, idx_out), e_in)

        Ek_b, Rk_b = [None]*4, [None]*4
        split_pairs = [[] for _ in range(4)]
        for k in range(4):
            if Ek_vars[k] is not None:
                vE = [fv(Ek_vars[k][i]) for i in range(4)]
                vR = [fv(Rk_vars[k][i]) for i in range(4)]
                Ek_b[k] = {'V': vE, 'rv_ub': [[vE[i] - emmin[k][i]] for i in range(4)],
                           'rv_lb': [vE[i] - emmin[k][i] for i in range(4)], 'card_ge2': False,
                           'mmax_list': [[vE[i]] for i in range(4)], 'mmin_lb': emmin[k],
                           'cands': [emmin[k]], 'nonempty': True, 'empty': False,
                           'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': (k != 0),
                           'b1_cnt': (99 if k == 1 else 0)}
                Rk_b[k] = {'V': vR, 'rv_ub': [[vR[i] - emmin[k][i]] for i in range(4)],
                           'rv_lb': [ZERO]*4, 'card_ge2': False,
                           'mmax_list': [[vR[i]] for i in range(4)], 'mmin_lb': emmin[k],
                           'cands': [emmin[k]], 'nonempty': True, 'empty': False,
                           'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': (k != 0),
                           'b1_cnt': (99 if k == 1 else 0)}
                split_pairs[k].append(('ER', Ek_b[k], Rk_b[k], ehas_Rk[k]))
                for a_sp, VW1, VW2 in W_splits_vars[k]:
                    vW1 = [fv(VW1[i]) for i in range(4)]
                    vW2 = [fv(VW2[i]) for i in range(4)]
                    rv_ub1 = [[vW1[i] - emmin[k][i], erv[k][i] - emmin[k][i]] + ([vW2[a_sp]] if i == a_sp else []) for i in range(4)]
                    rv_ub2 = [[vW2[i] - emmin[k][i], erv[k][i] - emmin[k][i]] + ([vW1[a_sp]] if i == a_sp else []) for i in range(4)]
                    W1_b = {'V': vW1, 'rv_ub': rv_ub1, 'rv_lb': [ZERO]*4, 'card_ge2': False,
                            'mmax_list': [[vW1[i]] for i in range(4)], 'mmin_lb': emmin[k],
                            'cands': [emmin[k]], 'nonempty': True, 'empty': False,
                            'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': (k != 0),
                            'b1_cnt': (99 if k == 1 else 0)}
                    W2_b = {'V': vW2, 'rv_ub': rv_ub2, 'rv_lb': [ZERO]*4, 'card_ge2': False,
                            'mmax_list': [[vW2[i]] for i in range(4)], 'mmin_lb': emmin[k],
                            'cands': [emmin[k]], 'nonempty': True, 'empty': False,
                            'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': (k != 0),
                            'b1_cnt': (99 if k == 1 else 0)}
                    split_pairs[k].append((f'W{a_sp}', W1_b, W2_b, True if is_f else None))

        if eVZ0 is not None:
            Z0_b = {'V': eVZ0, 'rv_ub': [[ervZ0[i]] for i in range(4)], 'rv_lb': ervZ0, 'card_ge2': True,
                    'mmax_list': [[eVZ0[i] - emmin[1][i]] for i in range(4)], 'mmin_lb': emmin[1],
                    'cands': [emmin[1], emmin[1]], 'nonempty': True, 'empty': False,
                    'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': True, 'b1_cnt': 99}
            eVR0 = [eV[1][i] - eVZ0[i] for i in range(4)]
        else:
            Z0_b, eVR0 = None, None
        def make_rem_only(VR):
            return {'V': VR, 'rv_ub': [[VR[i] - emmin[1][i]] for i in range(4)], 'rv_lb': [ZERO]*4,
                    'card_ge2': False, 'mmax_list': [[VR[i]] for i in range(4)], 'mmin_lb': emmin[1],
                    'cands': [emmin[1]], 'nonempty': True, 'empty': False,
                    'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': True, 'b1_cnt': 99}
        def b_plus_rem(k, VR):
            if ccs[k] == 0: return make_rem_only(VR)
            rk_rep = get_rep(B[k])
            return {'V': [eV[k][i] + VR[i] for i in range(4)],
                    'rv_ub': [[ub + VR[i] for ub in erv_ub_orig[k][i]] + [eV[k][i] + VR[i] - emmin[1][i]] for i in range(4)],
                    'rv_lb': eV[k], 'card_ge2': True,
                    'mmax_list': [emmax_orig[k][i] + [VR[i]] for i in range(4)],
                    'rep_mmax': [rk_rep[i] + [VR[i]] for i in range(4)], 'mmin_lb': None,
                    'cands': (ecands[k] + [emmin[1]]), 'nonempty': True, 'empty': False,
                    'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': True, 'b1_cnt': 99}

        def pr2_split_ubs(Cbig, Csm, i):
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

        def check_ge_rv(expr, C, i):
            if is_f: return all(expr + EPS >= ub for ub in C['rv_ub'][i])
            return [expr >= ub for ub in C['rv_ub'][i]]

        def check_lt_rv1(C):
            le1 = (C.get('b1_cnt', 99) <= 1)
            if is_f:
                return all((ub <= erv[1][0] + EPS if le1 else ub < erv[1][0] + EPS) for ub in C['rv_ub'][0])
            return [(ub <= erv[1][0] if le1 else ub < erv[1][0]) for ub in C['rv_ub'][0]]

        def get_rv_lbs_u(C, u):
            if 'rv_lbs' in C:
                return C['rv_lbs'][u]
            if 'rv_lb_extra' in C:
                return [C['rv_lb'][u], C['rv_lb_extra'][u]]
            return [C['rv_lb'][u]]

        def check_rv_gt(C, expr, u):
            lbs = get_rv_lbs_u(C, u)
            if is_f:
                return any(lb + EPS >= expr for lb in lbs)
            return [z3.Or(*[lb >= expr for lb in lbs]) if len(lbs) > 1 else (lbs[0] >= expr)]

        def first_rv_gt_idx(C, expr, u):
            for idx_lb, lb in enumerate(get_rv_lbs_u(C, u)):
                if lb + EPS >= expr:
                    return idx_lb
            return -1

        # Yield atomic move conjunctions (tag, z3_or_bool_result)
        def eval_or_emit_4part(tag, Ds, guard=None, skip_orig_D=False, do_direct=True, do_pr2=True, do_uf=False, want_sub=None):
            if is_f and not guard:
                return
            is_4p = (len(Ds) == 4 and tag[0] != 'candD')
            if not is_4p:
                r_iter = (0,)
            else:
                r_iter = (want_sub[1],) if (not is_f and want_sub is not None) else range(4)
            for r in r_iter:
                Dr = Ds[r]
                others = [Ds[idx] for idx in range(len(Ds)) if idx != r]
                if is_4p and Dr.get('is_B0', False):
                    if do_direct and not any(C.get('is_B1_unshrunk', False) for C in others):
                        if is_f:
                            if all(check_lt_rv1(C) for C in others):
                                for perm in itertools.permutations([1, 2, 3]):
                                    if all(check_ge_rv(others[idx]['V'][perm[idx]], B[0], perm[idx]) and
                                           all(check_ge_rv(others[idx]['V'][perm[idx]], others[jdx], perm[idx]) for jdx in range(3) if jdx != idx)
                                           for idx in range(3)):
                                        yield (tag, ('Q_dir', r, perm))
                        elif want_sub is None or want_sub[0] == 'Q_dir':
                            p_iter = (want_sub[2],) if want_sub is not None else itertools.permutations([1, 2, 3])
                            for perm in p_iter:
                                conds = []
                                if guard is not None: conds.append(guard)
                                for C in others: conds.extend(check_lt_rv1(C))
                                for idx in range(3):
                                    ag = perm[idx]
                                    conds.extend(check_ge_rv(others[idx]['V'][ag], B[0], ag))
                                    for jdx in range(3):
                                        if jdx != idx: conds.extend(check_ge_rv(others[idx]['V'][ag], others[jdx], ag))
                                yield ((tag, ('Q_dir', r, perm)), z3.And(*conds))
                    if do_pr2:
                        if not is_f and want_sub is not None and want_sub[0] in ('Q_pr2_A', 'Q_pr2_B'):
                            _, _, big_idx, sm_idx, fix_idx, u, v, w, lb_idx = want_sub
                            Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                            ub0_list = pr2_split_ubs(Cbig, Csm, 0)
                            sp_le1 = (Cbig.get('b1_cnt', 99) + Csm.get('b1_cnt', 99) <= 1)
                            lb_expr = get_rv_lbs_u(Cbig, u)[lb_idx]
                            base = []
                            if guard is not None: base.append(guard)
                            base.extend(check_lt_rv1(Cfix))
                            for u0 in ub0_list: base.append(u0 <= erv[1][0] if sp_le1 else u0 < erv[1][0])
                            base.append(lb_expr >= Csm['V'][u])
                            base.extend(check_ge_rv(Cfix['V'][w], B[0], w))
                            for ubw in pr2_split_ubs(Cbig, Csm, w): base.append(Cfix['V'][w] >= ubw)
                            vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                            base.extend(check_ge_rv(vf, B[0], v)); base.extend(check_ge_rv(vf, Cfix, v))
                            if want_sub[0] == 'Q_pr2_A':
                                cA = base + check_ge_rv(Csm['V'][u], B[0], u) + check_ge_rv(Csm['V'][u], Cfix, u)
                                yield ((tag, want_sub), z3.And(*cA))
                            else:
                                VM_u = Cbig['V'][u] + Csm['V'][u]
                                mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                                cB = base + check_ge_rv(THIRD * VM_u, B[0], u) + check_ge_rv(THIRD * VM_u, Cfix, u)
                                for mx in mxs:
                                    cB.extend(check_ge_rv(VM_u - mx, B[0], u)); cB.extend(check_ge_rv(VM_u - mx, Cfix, u))
                                yield ((tag, want_sub), z3.And(*cB))
                        elif is_f or want_sub is None:
                            for big_idx, sm_idx, fix_idx in itertools.permutations([0, 1, 2]):
                                Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                                if not Cbig['card_ge2'] or Cfix.get('is_B1_unshrunk', False): continue
                                ub0_list = pr2_split_ubs(Cbig, Csm, 0)
                                sp_le1 = (Cbig.get('b1_cnt', 99) + Csm.get('b1_cnt', 99) <= 1)
                                if is_f:
                                    if not check_lt_rv1(Cfix): continue
                                    if not all((u0 <= erv[1][0] + EPS if sp_le1 else u0 < erv[1][0] + EPS) for u0 in ub0_list): continue
                                for u, v, w in itertools.permutations([1, 2, 3]):
                                    if is_f:
                                        lb_idx = first_rv_gt_idx(Cbig, Csm['V'][u], u)
                                        if lb_idx < 0: continue
                                        if not check_ge_rv(Cfix['V'][w], B[0], w): continue
                                        if not all(Cfix['V'][w] + EPS >= ubw for ubw in pr2_split_ubs(Cbig, Csm, w)): continue
                                        vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                                        if not (check_ge_rv(vf, B[0], v) and check_ge_rv(vf, Cfix, v)): continue
                                        if check_ge_rv(Csm['V'][u], B[0], u) and check_ge_rv(Csm['V'][u], Cfix, u):
                                            yield (tag, ('Q_pr2_A', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx))
                                        else:
                                            VM_u = Cbig['V'][u] + Csm['V'][u]
                                            mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                                            if (check_ge_rv(THIRD * VM_u, B[0], u) and check_ge_rv(THIRD * VM_u, Cfix, u) and
                                                all(check_ge_rv(VM_u - mx, B[0], u) and check_ge_rv(VM_u - mx, Cfix, u) for mx in mxs)):
                                                yield (tag, ('Q_pr2_B', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx))
                                    else:
                                        for lb_idx, lb_expr in enumerate(get_rv_lbs_u(Cbig, u)):
                                            base = []
                                            if guard is not None: base.append(guard)
                                            base.extend(check_lt_rv1(Cfix))
                                            for u0 in ub0_list: base.append(u0 <= erv[1][0] if sp_le1 else u0 < erv[1][0])
                                            base.append(lb_expr >= Csm['V'][u])
                                            base.extend(check_ge_rv(Cfix['V'][w], B[0], w))
                                            for ubw in pr2_split_ubs(Cbig, Csm, w): base.append(Cfix['V'][w] >= ubw)
                                            vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                                            base.extend(check_ge_rv(vf, B[0], v)); base.extend(check_ge_rv(vf, Cfix, v))
                                            cA = list(base) + check_ge_rv(Csm['V'][u], B[0], u) + check_ge_rv(Csm['V'][u], Cfix, u)
                                            yield ((tag, ('Q_pr2_A', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx)), z3.And(*cA))
                                            VM_u = Cbig['V'][u] + Csm['V'][u]
                                            mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                                            cB = list(base) + check_ge_rv(THIRD * VM_u, B[0], u) + check_ge_rv(THIRD * VM_u, Cfix, u)
                                            for mx in mxs:
                                                cB.extend(check_ge_rv(VM_u - mx, B[0], u)); cB.extend(check_ge_rv(VM_u - mx, Cfix, u))
                                            yield ((tag, ('Q_pr2_B', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx)), z3.And(*cB))
                elif Dr.get('can_beat_B0', True) and not Dr['empty']:
                    if skip_orig_D and (Dr is B[1] or Dr is B[2] or Dr is B[3]):
                        continue
                    if is_f and not (Dr['V'][0] + EPS >= eV[0][0]):
                        continue
                    if is_4p and do_direct:
                        if is_f:
                            for perm in itertools.permutations([1, 2, 3]):
                                if all(check_ge_rv(others[idx]['V'][perm[idx]], Dr, perm[idx]) and
                                       all(check_ge_rv(others[idx]['V'][perm[idx]], others[jdx], perm[idx]) for jdx in range(3) if jdx != idx)
                                       for idx in range(3)):
                                    yield (tag, ('D_dir', r, perm))
                        elif want_sub is None or want_sub[0] == 'D_dir':
                            p_iter = (want_sub[2],) if want_sub is not None else itertools.permutations([1, 2, 3])
                            for perm in p_iter:
                                conds = []
                                if guard is not None: conds.append(guard)
                                conds.append(Dr['V'][0] >= eV[0][0])
                                for idx in range(3):
                                    ag = perm[idx]
                                    conds.extend(check_ge_rv(others[idx]['V'][ag], Dr, ag))
                                    for jdx in range(3):
                                        if jdx != idx: conds.extend(check_ge_rv(others[idx]['V'][ag], others[jdx], ag))
                                yield ((tag, ('D_dir', r, perm)), z3.And(*conds))
                    if is_4p and do_pr2:
                        if not is_f and want_sub is not None and want_sub[0] in ('D_pr2_A', 'D_pr2_B'):
                            _, _, big_idx, sm_idx, fix_idx, u, v, w, lb_idx = want_sub
                            Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                            lb_expr = get_rv_lbs_u(Cbig, u)[lb_idx]
                            base = []
                            if guard is not None: base.append(guard)
                            base.append(Dr['V'][0] >= eV[0][0])
                            base.append(lb_expr >= Csm['V'][u])
                            base.extend(check_ge_rv(Cfix['V'][w], Dr, w))
                            for ubw in pr2_split_ubs(Cbig, Csm, w): base.append(Cfix['V'][w] >= ubw)
                            vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                            base.extend(check_ge_rv(vf, Dr, v)); base.extend(check_ge_rv(vf, Cfix, v))
                            if want_sub[0] == 'D_pr2_A':
                                cA = base + check_ge_rv(Csm['V'][u], Dr, u) + check_ge_rv(Csm['V'][u], Cfix, u)
                                yield ((tag, want_sub), z3.And(*cA))
                            else:
                                VM_u = Cbig['V'][u] + Csm['V'][u]
                                mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                                cB = base + check_ge_rv(THIRD * VM_u, Dr, u) + check_ge_rv(THIRD * VM_u, Cfix, u)
                                for mx in mxs:
                                    cB.extend(check_ge_rv(VM_u - mx, Dr, u)); cB.extend(check_ge_rv(VM_u - mx, Cfix, u))
                                yield ((tag, want_sub), z3.And(*cB))
                        elif is_f or want_sub is None:
                            for big_idx, sm_idx, fix_idx in itertools.permutations([0, 1, 2]):
                                Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                                if not Cbig['card_ge2']: continue
                                for u, v, w in itertools.permutations([1, 2, 3]):
                                    if is_f:
                                        lb_idx = first_rv_gt_idx(Cbig, Csm['V'][u], u)
                                        if lb_idx < 0: continue
                                        if not check_ge_rv(Cfix['V'][w], Dr, w): continue
                                        if not all(Cfix['V'][w] + EPS >= ubw for ubw in pr2_split_ubs(Cbig, Csm, w)): continue
                                        vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                                        if not (check_ge_rv(vf, Dr, v) and check_ge_rv(vf, Cfix, v)): continue
                                        if check_ge_rv(Csm['V'][u], Dr, u) and check_ge_rv(Csm['V'][u], Cfix, u):
                                            yield (tag, ('D_pr2_A', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx))
                                        else:
                                            VM_u = Cbig['V'][u] + Csm['V'][u]
                                            mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                                            if (check_ge_rv(THIRD * VM_u, Dr, u) and check_ge_rv(THIRD * VM_u, Cfix, u) and
                                                all(check_ge_rv(VM_u - mx, Dr, u) and check_ge_rv(VM_u - mx, Cfix, u) for mx in mxs)):
                                                yield (tag, ('D_pr2_B', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx))
                                    else:
                                        for lb_idx, lb_expr in enumerate(get_rv_lbs_u(Cbig, u)):
                                            base = []
                                            if guard is not None: base.append(guard)
                                            base.append(Dr['V'][0] >= eV[0][0])
                                            base.append(lb_expr >= Csm['V'][u])
                                            base.extend(check_ge_rv(Cfix['V'][w], Dr, w))
                                            for ubw in pr2_split_ubs(Cbig, Csm, w): base.append(Cfix['V'][w] >= ubw)
                                            vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                                            base.extend(check_ge_rv(vf, Dr, v)); base.extend(check_ge_rv(vf, Cfix, v))
                                            cA = list(base) + check_ge_rv(Csm['V'][u], Dr, u) + check_ge_rv(Csm['V'][u], Cfix, u)
                                            yield ((tag, ('D_pr2_A', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx)), z3.And(*cA))
                                            VM_u = Cbig['V'][u] + Csm['V'][u]
                                            mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                                            cB = list(base) + check_ge_rv(THIRD * VM_u, Dr, u) + check_ge_rv(THIRD * VM_u, Cfix, u)
                                            for mx in mxs:
                                                cB.extend(check_ge_rv(VM_u - mx, Dr, u)); cB.extend(check_ge_rv(VM_u - mx, Cfix, u))
                                            yield ((tag, ('D_pr2_B', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx)), z3.And(*cB))
                    if do_uf and (sum(1 for C in others if C['nonempty']) >= 2 or any(C['card_ge2'] for C in others)):
                        n_oth = len(others)
                        if is_f:
                            ok_uf = True
                            wmodes = []
                            for u in (1, 2, 3):
                                VH_u = ONE - Dr['V'][u]
                                if not check_ge_rv(FIFTH * VH_u, Dr, u):
                                    ok_uf = False; break
                                mx_per_c = [max(C['mmax_list'][u]) if not C['empty'] else None for C in others]
                                if any(mx is not None and not check_ge_rv(THIRD * (VH_u - mx), Dr, u) for mx in mx_per_c):
                                    ok_uf = False; break
                                cross_ok = True
                                for a_i in range(n_oth):
                                    if mx_per_c[a_i] is None: continue
                                    for b_i in range(a_i + 1, n_oth):
                                        if mx_per_c[b_i] is None: continue
                                        if not check_ge_rv(VH_u - mx_per_c[a_i] - mx_per_c[b_i], Dr, u):
                                            cross_ok = False; break
                                    if not cross_ok: break
                                if not cross_ok:
                                    ok_uf = False; break
                                for a_i in range(n_oth):
                                    Ca = others[a_i]
                                    ec = Ca.get('exact_card')
                                    if Ca['empty'] or ec in (0, 1):
                                        wmodes.append(0)
                                    elif ec == 2 or check_ge_rv(VH_u - Ca['V'][u], Dr, u):
                                        if not check_ge_rv(VH_u - Ca['V'][u], Dr, u):
                                            ok_uf = False; break
                                        wmodes.append(1)
                                    else:
                                        p_ubs = [m1 + m2 for m1, m2 in itertools.combinations(Ca['mmax_list'][u], 2)] + [2 * mr for mr in get_rep(Ca)[u]]
                                        if all(check_ge_rv(VH_u - pub, Dr, u) for pub in p_ubs):
                                            wmodes.append(2)
                                        else:
                                            ok_uf = False; break
                                if not ok_uf: break
                            if ok_uf:
                                yield (tag, ('D_uf', r, tuple(wmodes)))
                        elif want_sub is not None and want_sub[0] == 'D_uf' and want_sub[1] == r:
                            wmodes = want_sub[2]
                            conds = []
                            if guard is not None: conds.append(guard)
                            conds.append(Dr['V'][0] >= eV[0][0])
                            w_idx = 0
                            for u in (1, 2, 3):
                                VH_u = ONE - Dr['V'][u]
                                conds.extend(check_ge_rv(FIFTH * VH_u, Dr, u))
                                for C in others:
                                    if not C['empty']:
                                        for mx in C['mmax_list'][u]:
                                            conds.extend(check_ge_rv(THIRD * (VH_u - mx), Dr, u))
                                for a_i in range(n_oth):
                                    if others[a_i]['empty']: continue
                                    for b_i in range(a_i + 1, n_oth):
                                        if others[b_i]['empty']: continue
                                        for mx1 in others[a_i]['mmax_list'][u]:
                                            for mx2 in others[b_i]['mmax_list'][u]:
                                                conds.extend(check_ge_rv(VH_u - mx1 - mx2, Dr, u))
                                for a_i in range(n_oth):
                                    Ca = others[a_i]
                                    wm = wmodes[w_idx]; w_idx += 1
                                    if wm == 1:
                                        conds.extend(check_ge_rv(VH_u - Ca['V'][u], Dr, u))
                                    elif wm == 2:
                                        for m1, m2 in itertools.combinations(Ca['mmax_list'][u], 2):
                                            conds.extend(check_ge_rv(VH_u - m1 - m2, Dr, u))
                                        for mr in get_rep(Ca)[u]:
                                            conds.extend(check_ge_rv(VH_u - 2 * mr, Dr, u))
                            yield ((tag, want_sub), z3.And(*conds))

        return locals()
    def activate_W_splits():
        added = False
        for k, ck in enumerate(ccs):
            if ck == 3 and not W_splits_vars[k]:
                added = True
                for a in range(4):
                    VW1 = [z3.Real(f"VW1_{k}_{a}_{i}") for i in range(4)]
                    VW2 = [V[k][i] - VW1[i] for i in range(4)]
                    for i in range(4):
                        s.add(VW1[i] >= mmin[k][i], VW2[i] >= mmin[k][i])
                    s.add(VW1[0] >= VW2[0])
                    # Note: VW1[a] >= VW2[a] - max_VBk[a] <=> Or(*[VW1[a] >= VW2[a] - mx for mx in mmax_ub_orig[k][a]])
                    mxs = mmax_ub_orig[k][a]
                    s.add(z3.Or(*[VW1[a] >= VW2[a] - mx for mx in mxs]))
                    s.add(z3.Or(*[VW2[a] >= VW1[a] - mx for mx in mxs]))
                    s.add(z3.Or(
                        z3.And(VW1[a] >= z3.RealVal("1/3") * V[k][a], VW2[a] >= z3.RealVal("1/3") * V[k][a]),
                        *[z3.And(VW1[a] >= V[k][a] - mx, VW2[a] >= V[k][a] - mx) for mx in mxs]
                    ))
                    W_splits_vars[k].append((a, VW1, VW2))
        return added

    def add_factored_4part(zenv, Ds, guard=None, do_pr2=False):
        B = zenv['B']
        eV = zenv['eV']
        erv = zenv['erv']
        HALF, THIRD = zenv['HALF'], zenv['THIRD']
        cgr = zenv['check_ge_rv']
        clt1 = zenv['check_lt_rv1']
        crgt = zenv['check_rv_gt']
        psub = zenv['pr2_split_ubs']
        for r in range(4):
            Dr = Ds[r]
            if Dr['empty']:
                continue
            if (Dr is B[2] and ccs[2] <= 1) or (Dr is B[3] and ccs[3] <= 1):
                continue
            others = [Ds[idx] for idx in range(4) if idx != r]
            if Dr.get('is_B0', False):
                disj = []
                if not any(C.get('is_B1_unshrunk', False) for C in others):
                    lt_all = clt1(others[0]) + clt1(others[1]) + clt1(others[2])
                    p6 = []
                    for perm in itertools.permutations([1, 2, 3]):
                        cs = []
                        for idx in range(3):
                            ag = perm[idx]
                            cs.extend(cgr(others[idx]['V'][ag], B[0], ag))
                            for jdx in range(3):
                                if jdx != idx: cs.extend(cgr(others[idx]['V'][ag], others[jdx], ag))
                        p6.append(z3.And(*cs))
                    disj.append(z3.And(*(lt_all + [z3.Or(*p6)])))
                if do_pr2:
                    for big_idx, sm_idx, fix_idx in itertools.permutations([0, 1, 2]):
                        Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                        if not Cbig['card_ge2'] or Cfix.get('is_B1_unshrunk', False): continue
                        ub0_list = psub(Cbig, Csm, 0)
                        sp_le1 = (Cbig.get('b1_cnt', 99) + Csm.get('b1_cnt', 99) <= 1)
                        head = clt1(Cfix) + [(u0 <= erv[1][0] if sp_le1 else u0 < erv[1][0]) for u0 in ub0_list]
                        uvw_list = []
                        for u, v, w in itertools.permutations([1, 2, 3]):
                            b_uvw = crgt(Cbig, Csm['V'][u], u) + cgr(Cfix['V'][w], B[0], w) + [Cfix['V'][w] >= ubw for ubw in psub(Cbig, Csm, w)]
                            vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                            b_uvw += cgr(vf, B[0], v) + cgr(vf, Cfix, v)
                            uA = z3.And(*(cgr(Csm['V'][u], B[0], u) + cgr(Csm['V'][u], Cfix, u)))
                            VM_u = Cbig['V'][u] + Csm['V'][u]
                            mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                            uB_l = cgr(THIRD * VM_u, B[0], u) + cgr(THIRD * VM_u, Cfix, u)
                            for mx in mxs:
                                uB_l += cgr(VM_u - mx, B[0], u) + cgr(VM_u - mx, Cfix, u)
                            b_uvw.append(z3.Or(uA, z3.And(*uB_l)))
                            uvw_list.append(z3.And(*b_uvw))
                        disj.append(z3.And(*(head + [z3.Or(*uvw_list)])))
                if disj:
                    body = disj[0] if len(disj) == 1 else z3.Or(*disj)
                    s.add(z3.Not(z3.And(guard, body)) if guard is not None else z3.Not(body))
            elif Dr.get('can_beat_B0', True):
                disj = []
                p6 = []
                for perm in itertools.permutations([1, 2, 3]):
                    cs = []
                    for idx in range(3):
                        ag = perm[idx]
                        cs.extend(cgr(others[idx]['V'][ag], Dr, ag))
                        for jdx in range(3):
                            if jdx != idx: cs.extend(cgr(others[idx]['V'][ag], others[jdx], ag))
                    p6.append(z3.And(*cs))
                disj.append(z3.Or(*p6))
                if do_pr2:
                    for big_idx, sm_idx, fix_idx in itertools.permutations([0, 1, 2]):
                        Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                        if not Cbig['card_ge2']: continue
                        uvw_list = []
                        for u, v, w in itertools.permutations([1, 2, 3]):
                            b_uvw = crgt(Cbig, Csm['V'][u], u) + cgr(Cfix['V'][w], Dr, w) + [Cfix['V'][w] >= ubw for ubw in psub(Cbig, Csm, w)]
                            vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                            b_uvw += cgr(vf, Dr, v) + cgr(vf, Cfix, v)
                            uA = z3.And(*(cgr(Csm['V'][u], Dr, u) + cgr(Csm['V'][u], Cfix, u)))
                            VM_u = Cbig['V'][u] + Csm['V'][u]
                            mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                            uB_l = cgr(THIRD * VM_u, Dr, u) + cgr(THIRD * VM_u, Cfix, u)
                            for mx in mxs:
                                uB_l += cgr(VM_u - mx, Dr, u) + cgr(VM_u - mx, Cfix, u)
                            b_uvw.append(z3.Or(uA, z3.And(*uB_l)))
                            uvw_list.append(z3.And(*b_uvw))
                        disj.append(z3.Or(*uvw_list))
                head = ([guard] if guard is not None else []) + [Dr['V'][0] >= eV[0][0], z3.Or(*disj)]
                s.add(z3.Not(z3.And(*head)))

    def add_factored_uf_4part(zenv, Ds, guard=None):
        B = zenv['B']
        eV = zenv['eV']
        THIRD, FIFTH = zenv['THIRD'], zenv['FIFTH']
        cgr = zenv['check_ge_rv']
        get_rep = zenv['get_rep']
        cnt = 0
        for r in range(4):
            Dr = Ds[r]
            if Dr['empty'] or Dr.get('is_B0', False) or not Dr.get('can_beat_B0', True):
                continue
            if (Dr is B[2] and ccs[2] <= 1) or (Dr is B[3] and ccs[3] <= 1):
                continue
            others = [Ds[idx] for idx in range(4) if idx != r]
            if not (sum(1 for C in others if C['nonempty']) >= 2 or any(C['card_ge2'] for C in others)):
                continue
            conds = ([guard] if guard is not None else []) + [Dr['V'][0] >= eV[0][0]]
            for u in (1, 2, 3):
                VH_u = others[0]['V'][u] + others[1]['V'][u] + others[2]['V'][u]
                conds.extend(cgr(FIFTH * VH_u, Dr, u))
                for C in others:
                    if not C['empty']:
                        for mx in C['mmax_list'][u]:
                            conds.extend(cgr(THIRD * (VH_u - mx), Dr, u))
                for a_i in range(3):
                    if others[a_i]['empty']: continue
                    for b_i in range(a_i + 1, 3):
                        if others[b_i]['empty']: continue
                        for mx1 in others[a_i]['mmax_list'][u]:
                            for mx2 in others[b_i]['mmax_list'][u]:
                                conds.extend(cgr(VH_u - mx1 - mx2, Dr, u))
                for a_i in range(3):
                    Ca = others[a_i]
                    ec = Ca.get('exact_card')
                    if Ca['empty'] or ec in (0, 1):
                        continue
                    wm1_l = cgr(VH_u - Ca['V'][u], Dr, u)
                    if ec == 2:
                        conds.extend(wm1_l)
                    else:
                        wm2_l = []
                        for m1, m2 in itertools.combinations(Ca['mmax_list'][u], 2):
                            wm2_l.extend(cgr(VH_u - m1 - m2, Dr, u))
                        for mr in get_rep(Ca)[u]:
                            wm2_l.extend(cgr(VH_u - 2 * mr, Dr, u))
                        if wm2_l:
                            conds.append(z3.Or(z3.And(*wm1_l), z3.And(*wm2_l)))
                        else:
                            conds.extend(wm1_l)
            s.add(z3.Not(z3.And(*conds)))
            cnt += 1
        return cnt

    def add_stage1(zenv, emit_cut):
        B = zenv['B']
        for _, conj in zenv['eval_or_emit_4part'](('orig',), [B[0], B[1], B[2], B[3]], skip_orig_D=False, do_direct=True, do_pr2=False):
            emit_cut(conj)
        # Agent0_PR2 (only 12 flat clauses; 1item and merge are handled lazily in TIER0 in <0.2ms!)
        for u, w1, w2 in itertools.permutations([1, 2, 3]):
            for Cw1, Cw2 in [(B[2], B[3]), (B[3], B[2])]:
                conds = zenv['check_ge_rv'](Cw1['V'][w1], Cw2, w1) + zenv['check_ge_rv'](Cw2['V'][w2], Cw1, w2)
                for ub1 in zenv['pr2_split_ubs'](B[1], B[0], w1): conds.append(Cw1['V'][w1] >= ub1)
                for ub2 in zenv['pr2_split_ubs'](B[1], B[0], w2): conds.append(Cw2['V'][w2] >= ub2)
                u_fl = zenv['HALF'] * (B[0]['V'][u] + B[1]['V'][u])
                conds += zenv['check_ge_rv'](u_fl, Cw1, u) + zenv['check_ge_rv'](u_fl, Cw2, u)
                emit_cut(z3.And(*conds))

    def iter_lazy_partitions(env, want_tag=None, allow_slack=False, tier_set=None):
        is_f = env['is_f']
        B = env['B']
        eitems, eguards = env['eitems'], env['eguards']
        cg = env['combine_g']
        _bm1, _bm2, bp1, bmg = env['b_minus_1'], env['b_minus_2'], env['b_plus_1'], env['b_merge']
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

        w0 = want_tag[0] if want_tag is not None else None
        def wf(fam):
            if w0 is not None: return w0 == fam
            return tier_set is None or fam in tier_set

        # -1. Unmerged Agent-0 candidate bundle D + unmerged complement pieces for 1-clause D_uf!
        if wf('candD'):
            sb = env['sing_b']
            for k in (1, 2, 3):
                if ccs[k] == 0: continue
                tc = ('candD', 'orig', k)
                if want_tag is None or want_tag == tc:
                    yield (tc, [B[k]] + [B[x] for x in range(4) if x != k], cg())
            for a in range(4):
                for idx_e, e in enumerate(eitems[a]):
                    ge = eguards[a][idx_e]
                    if is_f and not ge: continue
                    if a != 0 and ccs[a] >= 2:
                        tcm1 = ('candD', 'm1', a, idx_e)
                        if want_tag is None or want_tag == tcm1:
                            yield (tcm1, [bm1(a, idx_e), sb(e)] + [B[x] for x in range(4) if x != a], cg(ge))
                    for b in range(4):
                        if b == a or ccs[b] == 0: continue
                        tcp1 = ('candD', 'p1', b, a, idx_e)
                        if want_tag is None or want_tag == tcp1:
                            yield (tcp1, [bp1(B[b], e), bm1(a, idx_e)] + [B[x] for x in range(4) if x not in (a, b)], cg(ge))
                    for b in range(4):
                        if b == a: continue
                        for idx_f, f in enumerate(eitems[b]):
                            gf_b = eguards[b][idx_f]
                            if is_f and not gf_b: continue
                            if a < b:
                                tcpair = ('candD', 'pair', a, idx_e, b, idx_f)
                                if want_tag is None or want_tag == tcpair:
                                    yield (tcpair, [bp1(sb(e), f), bm1(a, idx_e), bm1(b, idx_f)] + [B[x] for x in range(4) if x not in (a, b)], cg(ge, gf_b))
                                for dst in range(4):
                                    if dst in (a, b) or ccs[dst] == 0: continue
                                    tcp2d = ('candD', 'p2d', dst, a, idx_e, b, idx_f)
                                    if want_tag is None or want_tag == tcp2d:
                                        stay = [x for x in range(4) if x not in (a, b, dst)][0]
                                        yield (tcp2d, [bp1(bp1(B[dst], e), f), bm1(a, idx_e), bm1(b, idx_f), B[stay]], cg(ge, gf_b))
                            tcsw = ('candD', 'sw11', a, idx_e, b, idx_f)
                            if want_tag is None or want_tag == tcsw:
                                yield (tcsw, [bsw(a, idx_e, f), sb(e), bm1(b, idx_f)] + [B[x] for x in range(4) if x not in (a, b)], cg(ge, gf_b))
            for h in range(4):
                if ccs[h] < 2: continue
                n_it = len(eitems[h])
                for p in range(n_it):
                    gp = eguards[h][p]
                    if is_f and not gp: continue
                    for q_idx in range(p + 1, n_it):
                        gq = eguards[h][q_idx]
                        if is_f and not gq: continue
                        nsp = env['not_same'](h, p, q_idx)
                        if is_f and not nsp: continue
                        g_pq = cg(gp, gq, nsp)
                        ep, eq = eitems[h][p], eitems[h][q_idx]
                        Bhm2 = bm2(h, p, q_idx)
                        if h != 0 or ccs[0] >= 3:
                            tcps = ('candD', 'pair_s', h, p, q_idx)
                            if want_tag is None or want_tag == tcps:
                                yield (tcps, [bp1(sb(ep), eq), Bhm2] + [B[x] for x in range(4) if x != h], g_pq)
                        if h != 0 and ccs[h] >= 3:
                            tcm2 = ('candD', 'm2', h, p, q_idx)
                            if want_tag is None or want_tag == tcm2:
                                yield (tcm2, [Bhm2, sb(ep), sb(eq)] + [B[x] for x in range(4) if x != h], g_pq)
                        for dst in range(4):
                            if dst == h or ccs[dst] == 0: continue
                            tcp2s = ('candD', 'p2s', dst, h, p, q_idx)
                            if want_tag is None or want_tag == tcp2s:
                                yield (tcp2s, [bp1(bp1(B[dst], ep), eq), Bhm2] + [B[x] for x in range(4) if x not in (h, dst)], g_pq)
            for a in range(4):
                if ccs[a] == 0: continue
                for b in range(a + 1, 4):
                    if ccs[b] == 0: continue
                    tcmrg = ('candD', 'mrg', a, b)
                    if want_tag is None or want_tag == tcmrg:
                        yield (tcmrg, [bmg(B[a], B[b])] + [B[x] for x in range(4) if x not in (a, b)], cg())
            for k in range(4):
                if not env['split_pairs'][k]: continue
                for sp_name, S1, S2, hk in env['split_pairs'][k]:
                    if is_f and not hk: continue
                    if sp_name.startswith('W') and not (allow_slack or want_tag is not None):
                        continue
                    for er_idx, (P1, P2) in enumerate([(S1, S2), (S2, S1)]):
                        if k != 0:
                            tcb0 = ('candD', 'blk0', k, sp_name, er_idx)
                            if want_tag is None or want_tag == tcb0:
                                yield (tcb0, [P1, P2] + [B[x] for x in range(4) if x != k], cg(hk))
                        for dst in range(4):
                            if dst == k or ccs[dst] == 0: continue
                            tcb1 = ('candD', 'blk1', k, sp_name, er_idx, dst)
                            if want_tag is None or want_tag == tcb1:
                                yield (tcb1, [bmg(B[dst], P1), P2] + [B[x] for x in range(4) if x not in (k, dst)], cg(hk))

        # 0. PR-2 branches of orig, merge, 1-item, DomTrim, AAC2_Trim:
        if wf('orig'):
            torig = ('orig',)
            if want_tag is None or want_tag == torig:
                yield (torig, [B[0], B[1], B[2], B[3]], cg())
        if wf('merge'):
            for a in range(4):
                if ccs[a] == 0: continue
                for b in range(a + 1, 4):
                    if ccs[b] == 0: continue
                    tmrg = ('merge', a, b)
                    if want_tag is None or want_tag == tmrg:
                        rem = [B[x] for x in range(4) if x not in (a, b)]
                        yield (tmrg, [bmg(B[a], B[b]), env['empty_B'], rem[0], rem[1]], cg())
        if wf('1item'):
            for a in range(4):
                for idx_e, e in enumerate(eitems[a]):
                    ge = eguards[a][idx_e]
                    if is_f and not ge: continue
                    for b in range(4):
                        if b == a: continue
                        t1i = ('1item', a, idx_e, b)
                        if want_tag is None or want_tag == t1i:
                            rem = [B[x] for x in range(4) if x not in (a, b)]
                            yield (t1i, [bm1(a, idx_e), bp1(B[b], e), rem[0], rem[1]], cg(ge))
        if trim_activated[0] and (allow_slack or want_tag is not None):
            if wf('dom0'):
                for r_dst, oth1, oth2 in [(0, 2, 3), (2, 0, 3), (3, 0, 2)]:
                    td0 = ('dom0', r_dst)
                    if want_tag is None or want_tag == td0:
                        yield (td0, [env['Z0_b'], env['b_plus_rem'](r_dst, env['eVR0']), B[oth1], B[oth2]], cg())
            if wf('aac2'):
                for (u, dst), VZu in VZu_map.items():
                    ta2 = ('aac2', u, dst)
                    if want_tag is None or want_tag == ta2:
                        gt = env['bv'](trig_map[(u, dst)])
                        if is_f and not gt: continue
                        oth = 5 - dst
                        fv = env['fv']
                        eVZu = [fv(VZu[i]) for i in range(4)]
                        ervZu = [fv(rvZu_map[(u, dst)][i]) for i in range(4)]
                        Zu_b = {'V': eVZu, 'rv_ub': [[ervZu[i]] for i in range(4)], 'rv_lb': ervZu, 'card_ge2': False,
                                'mmax_list': [[eVZu[i]] for i in range(4)], 'mmin_lb': env['emmin'][1],
                                'cands': [env['emmin'][1]], 'nonempty': True, 'empty': False,
                                'is_B0': False, 'is_B1_unshrunk': False, 'can_beat_B0': True, 'b1_cnt': 99}
                        eVRu = [env['eV'][1][i] - eVZu[i] for i in range(4)]
                        yield (ta2, [B[0], Zu_b, B[dst], env['b_plus_rem'](oth, eVRu)], cg(gt))

            # 1. DomTrim + 1-item or swap on (oth1, oth2) (WITH PR-2 too!)
            if wf('dom_1a') or wf('dom_sw') or wf('dom_1b'):
                for r_dst, oth1, oth2 in [(0, 2, 3), (2, 0, 3), (3, 0, 2)]:
                    Br = None
                    if wf('dom_1a') or wf('dom_sw'):
                        for idx_p, ep in enumerate(eitems[oth1]):
                            gp = eguards[oth1][idx_p]
                            if is_f and not gp: continue
                            if wf('dom_1a'):
                                t1 = ('dom_1a', r_dst, idx_p)
                                if want_tag is None or want_tag == t1:
                                    if Br is None: Br = env['b_plus_rem'](r_dst, env['eVR0'])
                                    yield (t1, [env['Z0_b'], Br, bm1(oth1, idx_p), bp1(B[oth2], ep)], cg(gp))
                            if wf('dom_sw'):
                                for idx_q, eq in enumerate(eitems[oth2]):
                                    gq = eguards[oth2][idx_q]
                                    if is_f and not gq: continue
                                    t2 = ('dom_sw', r_dst, idx_p, idx_q)
                                    if want_tag is None or want_tag == t2:
                                        if Br is None: Br = env['b_plus_rem'](r_dst, env['eVR0'])
                                        yield (t2, [env['Z0_b'], Br, bsw(oth1, idx_p, eq), bsw(oth2, idx_q, ep)], cg(gp, gq))
                    if wf('dom_1b'):
                        for idx_q, eq in enumerate(eitems[oth2]):
                            gq = eguards[oth2][idx_q]
                            if is_f and not gq: continue
                            t3 = ('dom_1b', r_dst, idx_q)
                            if want_tag is None or want_tag == t3:
                                if Br is None: Br = env['b_plus_rem'](r_dst, env['eVR0'])
                                yield (t3, [env['Z0_b'], Br, bp1(B[oth1], eq), bm1(oth2, idx_q)], cg(gq))

        # 2. 2-item swaps, ExtractPairMerge, 2-item chains (WITH PR-2!)
        do_sw2, do_epm6, do_ch2, do_cyc3 = wf('sw2'), wf('epm6'), wf('ch2'), wf('cyc3')
        if do_sw2 or do_epm6 or do_ch2 or do_cyc3:
            for a in range(4):
                for idx_e, e in enumerate(eitems[a]):
                    ge = eguards[a][idx_e]
                    if is_f and not ge: continue
                    for b in range(4):
                        if b == a: continue
                        if not (do_ch2 or do_cyc3) and a >= b: continue
                        for idx_f, f in enumerate(eitems[b]):
                            gf_b = eguards[b][idx_f]
                            if is_f and not gf_b: continue
                            if a < b:
                                if do_sw2:
                                    tsw = ('sw2', a, idx_e, b, idx_f)
                                    if want_tag is None or want_tag == tsw:
                                        rem = [B[x] for x in range(4) if x not in (a, b)]
                                        yield (tsw, [bsw(a, idx_e, f), bsw(b, idx_f, e), rem[0], rem[1]], cg(ge, gf_b))
                                if do_epm6:
                                    S_pair = None
                                    for m_sub in range(6):
                                        tepm = ('epm6', a, idx_e, b, idx_f, m_sub)
                                        if want_tag is None or want_tag == tepm:
                                            c_idx, d_idx = [x for x in range(4) if x not in (a, b)]
                                            if S_pair is None: S_pair = bp1(env['sing_b'](e), f)
                                            Bam = bm1(a, idx_e); Bbm = bm1(b, idx_f)
                                            Bc, Bd = B[c_idx], B[d_idx]
                                            if m_sub == 0: ds = [S_pair, bmg(Bam, Bbm), Bc, Bd]
                                            elif m_sub == 1: ds = [S_pair, bmg(Bc, Bd), Bam, Bbm]
                                            elif m_sub == 2: ds = [S_pair, bmg(Bam, Bc), Bbm, Bd]
                                            elif m_sub == 3: ds = [S_pair, bmg(Bam, Bd), Bbm, Bc]
                                            elif m_sub == 4: ds = [S_pair, bmg(Bbm, Bc), Bam, Bd]
                                            else: ds = [S_pair, bmg(Bbm, Bd), Bam, Bc]
                                            yield (tepm, ds, cg(ge, gf_b))
                            if do_ch2 or do_cyc3:
                                for c in range(4):
                                    if c in (a, b): continue
                                    if do_ch2:
                                        tch = ('ch2', a, idx_e, b, idx_f, c)
                                        if want_tag is None or want_tag == tch:
                                            d = [x for x in range(4) if x not in (a, b, c)][0]
                                            yield (tch, [bm1(a, idx_e), bsw(b, idx_f, e), bp1(B[c], f), B[d]], cg(ge, gf_b))
                                    if do_cyc3 and a < b and a < c:
                                        d = [x for x in range(4) if x not in (a, b, c)][0]
                                        for idx_h, h_it in enumerate(eitems[c]):
                                            gh_c = eguards[c][idx_h]
                                            if is_f and not gh_c: continue
                                            tcyc = ('cyc3', a, idx_e, b, idx_f, c, idx_h)
                                            if want_tag is None or want_tag == tcyc:
                                                yield (tcyc, [bsw(a, idx_e, h_it), bsw(b, idx_f, e), bsw(c, idx_h, f), B[d]],
                                                       cg(ge, gf_b, gh_c))

        # 3. ForkSwap (1 from a, 1 from c) (WITH PR-2!)
        if wf('fork'):
            for a in range(4):
                for c in range(a + 1, 4):
                    b1, b2 = [x for x in range(4) if x not in (a, c)]
                    for idx_e, e in enumerate(eitems[a]):
                        ge = eguards[a][idx_e]
                        if is_f and not ge: continue
                        for idx_f, f in enumerate(eitems[c]):
                            gf_c = eguards[c][idx_f]
                            if is_f and not gf_c: continue
                            g_fk = cg(ge, gf_c)
                            Bam = bm1(a, idx_e); Bcm = bm1(c, idx_f)
                            for sub in range(4):
                                tfk = ('fork', a, idx_e, c, idx_f, sub)
                                if want_tag is None or want_tag == tfk:
                                    if sub == 0: ds = [Bam, Bcm, bp1(B[b1], e), bp1(B[b2], f)]
                                    elif sub == 1: ds = [Bam, Bcm, bp1(B[b2], e), bp1(B[b1], f)]
                                    elif sub == 2: ds = [Bam, Bcm, bp1(bp1(B[b1], e), f), B[b2]]
                                    else: ds = [Bam, Bcm, bp1(bp1(B[b2], e), f), B[b1]]
                                    yield (tfk, ds, g_fk)

        # 4. Peel-2-from-h + optional 1-in (WITH PR-2!)
        do_p2m, do_p2s, do_p3 = wf('p2m'), wf('p2s'), wf('p3')
        if do_p2m or do_p2s or do_p3:
            for h in range(4):
                if ccs[h] < 2: continue
                n_it = len(eitems[h])
                others = [x for x in range(4) if x != h]
                for p in range(n_it):
                    gp = eguards[h][p]
                    if is_f and not gp: continue
                    for q_idx in range(p + 1, n_it):
                        gq = eguards[h][q_idx]
                        if is_f and not gq: continue
                        nsp = env['not_same'](h, p, q_idx)
                        if is_f and not nsp: continue
                        g_d = cg(gp, gq, nsp)
                        ep, eq = eitems[h][p], eitems[h][q_idx]
                        Bhm2 = bm2(h, p, q_idx)
                        if do_p2m:
                            for b in others:
                                tp2m = ('p2m', h, p, q_idx, b)
                                if want_tag is None or want_tag == tp2m:
                                    rem = [B[x] for x in others if x != b]
                                    yield (tp2m, [Bhm2, bp1(bp1(B[b], ep), eq), rem[0], rem[1]], g_d)
                        if do_p2s:
                            for b1, b2 in itertools.permutations(others, 2):
                                tp2s = ('p2s', h, p, q_idx, b1, b2)
                                if want_tag is None or want_tag == tp2s:
                                    rem = [B[x] for x in others if x not in (b1, b2)][0]
                                    yield (tp2s, [Bhm2, bp1(B[b1], ep), bp1(B[b2], eq), rem], g_d)
                        if do_p3:
                            for a in others:
                                c1, c2 = [x for x in others if x != a]
                                bp_c1_ep, bp_c1_eq = bp1(B[c1], ep), bp1(B[c1], eq)
                                bp_c2_ep, bp_c2_eq = bp1(B[c2], ep), bp1(B[c2], eq)
                                for idx_qin, q_in in enumerate(eitems[a]):
                                    gqin = eguards[a][idx_qin]
                                    if is_f and not gqin: continue
                                    g3 = cg(gp, gq, nsp, gqin)
                                    Bam = bm1(a, idx_qin)
                                    Ch = bp1(Bhm2, q_in)
                                    for sub in range(6):
                                        tp3 = ('p3', h, p, q_idx, a, idx_qin, sub)
                                        if want_tag is None or want_tag == tp3:
                                            if sub == 0: ds = [Ch, bp1(Bam, ep), bp_c1_eq, B[c2]]
                                            elif sub == 1: ds = [Ch, bp1(Bam, ep), B[c1], bp_c2_eq]
                                            elif sub == 2: ds = [Ch, bp1(Bam, eq), bp_c1_ep, B[c2]]
                                            elif sub == 3: ds = [Ch, bp1(Bam, eq), B[c1], bp_c2_ep]
                                            elif sub == 4: ds = [Ch, Bam, bp_c1_ep, bp_c2_eq]
                                            else: ds = [Ch, Bam, bp_c1_eq, bp_c2_ep]
                                            yield (tp3, ds, g3)

        # 5. BlockTransfer & BlockFork on ALL split_pairs[k] (both (Ek, Rk) and SelfPR2Split (W1, W2))!
        do_btr, do_bf1, do_bf2 = wf('btr'), wf('bf1'), wf('bf2')
        if do_btr or do_bf1 or do_bf2:
            for k in range(4):
                if not env['split_pairs'][k]: continue
                others_k = [x for x in range(4) if x != k]
                for sp_name, S1, S2, hk in env['split_pairs'][k]:
                    if is_f and not hk: continue
                    if sp_name.startswith('W') and not (allow_slack or want_tag is not None):
                        continue
                    for er_idx, (P1, P2) in enumerate([(S1, S2), (S2, S1)]):
                        for a in others_k:
                            if do_btr:
                                tbtr = ('btr', k, sp_name, er_idx, a)
                                if want_tag is None or want_tag == tbtr:
                                    rem = [B[x] for x in others_k if x != a]
                                    yield (tbtr, [P1, bmg(B[a], P2), rem[0], rem[1]], cg(hk))
                            b1, b2 = [x for x in others_k if x != a]
                            if do_bf1:
                                bmg_b12 = None
                                for idx_f, f in enumerate(eitems[a]):
                                    gf_a = eguards[a][idx_f]
                                    if is_f and not gf_a: continue
                                    gf = cg(hk, gf_a)
                                    Bam = bm1(a, idx_f)
                                    P1_f = None
                                    for sub in range(4):
                                        tbf1 = ('bf1', k, sp_name, er_idx, a, idx_f, sub)
                                        if want_tag is None or want_tag == tbf1:
                                            if sub in (0, 1) and P1_f is None: P1_f = bp1(P1, f)
                                            if sub == 0: ds = [P1_f, bmg(Bam, P2), B[b1], B[b2]]
                                            elif sub == 1:
                                                if bmg_b12 is None: bmg_b12 = bmg(B[b1], B[b2])
                                                ds = [P1_f, P2, Bam, bmg_b12]
                                            elif sub == 2: ds = [P1, P2, bmg(Bam, B[b1]), bp1(B[b2], f)]
                                            else: ds = [P1, P2, bmg(Bam, B[b2]), bp1(B[b1], f)]
                                            yield (tbf1, ds, gf)
                            if do_bf2 and ccs[a] >= 2:
                                n_it_a = len(eitems[a])
                                for p in range(n_it_a):
                                    gp_a = eguards[a][p]
                                    if is_f and not gp_a: continue
                                    for q_idx in range(p + 1, n_it_a):
                                        gq_a = eguards[a][q_idx]
                                        if is_f and not gq_a: continue
                                        nsp_a = env['not_same'](a, p, q_idx)
                                        if is_f and not nsp_a: continue
                                        ep, eq = eitems[a][p], eitems[a][q_idx]
                                        g2 = cg(hk, gp_a, gq_a, nsp_a)
                                        P2_bm2 = bmg(P2, bm2(a, p, q_idx))
                                        for sub, (dst_b, stay_c, first_e, sec_e) in enumerate([
                                            (b1, b2, ep, eq), (b1, b2, eq, ep), (b2, b1, ep, eq), (b2, b1, eq, ep)
                                        ]):
                                            tbf2 = ('bf2', k, sp_name, er_idx, a, p, q_idx, sub)
                                            if want_tag is None or want_tag == tbf2:
                                                yield (tbf2, [bp1(P1, first_e), P2_bm2, bp1(B[dst_b], sec_e), B[stay_c]], g2)

    def try_atomic_piece_cuts(m_mod, fenv_cur, zenv_cur):
        sigma_lits_k = [[] for _ in range(4)]
        active_list = []
        r2_card_ge2 = {}
        r2_use_rk = {}
        has_rk_true = {}
        for k in range(4):
            for idx_s, (pname, zvec, is_blk, pguard) in enumerate(atomic_specs[k]):
                if idx_s >= 5 and not has_rk_true.get(k, True):
                    continue
                is_act = True if pguard is None else bool(m_mod.eval(pguard, model_completion=True))
                if idx_s == 4:
                    has_rk_true[k] = is_act
                if pguard is not None:
                    sigma_lits_k[k].append(pguard if is_act else z3.Not(pguard))
                if is_act:
                    if is_blk:
                        f_vr2 = [fenv_cur['fv'](zvec[i]) for i in range(4)]
                        f_rks = [fenv_cur['eitems'][k][4 + i][i] for i in range(4)]
                        r2_use_rk[k] = [f_rks[i] < f_vr2[i] for i in range(4)]
                        ge2_a = next((a for a in range(4) if f_vr2[a] > f_rks[a]), None)
                        if ge2_a is not None:
                            r2_card_ge2[k] = True
                            sigma_lits_k[k].append(zvec[ge2_a] > items_in[k][4 + ge2_a][ge2_a])
                        else:
                            r2_card_ge2[k] = False
                    active_list.append((k, idx_s, pname, is_blk))

        P = len(active_list)
        k_sets = [frozenset(i for i, x in enumerate(active_list) if x[0] == k) for k in range(4)]
        k0_set, k1_set = k_sets[0], k_sets[1]

        def build_group_pb(p_idxs, env, col_part=None):
            if not p_idxs:
                return env['empty_B']
            pset = frozenset(p_idxs)
            if not col_part:
                for k in range(4):
                    if len(k_sets[k]) > 0 and pset == k_sets[k]:
                        return env['B'][k]
            ZERO, HALF = env['ZERO'], env['HALF']
            pbs = []
            covered = set()
            if col_part:
                for k, peeled in col_part.items():
                    rem_k = k_sets[k] & pset
                    covered.update(rem_k)
                    if len(peeled) == 1:
                        cb = dict(env['b_minus_1'](k, peeled[0]))
                    else:
                        cb = dict(env['b_minus_2'](k, peeled[0], peeled[1]))
                    cb['is_blk'] = True
                    pbs.append(cb)
            for k in range(4):
                if (not col_part or k not in col_part) and len(k_sets[k]) > 0 and k_sets[k].issubset(pset):
                    bk = dict(env['B'][k])
                    bk['is_blk'] = (ccs[k] == 3)
                    pbs.append(bk)
                    covered.update(k_sets[k])
            for pi in p_idxs:
                if pi in covered:
                    continue
                k, idx_s, pname, is_blk = active_list[pi]
                zvec = atomic_specs[k][idx_s][1]
                vec = [env['fv'](zvec[i]) for i in range(4)]
                if not is_blk:
                    pbs.append({
                        'V': vec, 'rv_ub': [[ZERO] for _ in range(4)], 'rv_lb': [ZERO]*4,
                        'card_ge2': False, 'exact_card': 1, 'mmax_list': [[vec[i]] for i in range(4)],
                        'rep_mmax': [[] for _ in range(4)],
                        'mmin_lb': vec, 'cands': [vec], 'b1_cnt': (1 if k == 1 else 0), 'is_blk': False,
                    })
                else:
                    emk = env['emmin'][k]
                    cge2 = r2_card_ge2[k]
                    mxl = [[env['eitems'][k][4 + i][i] if r2_use_rk[k][i] else vec[i]] for i in range(4)]
                    rlb = [HALF * vec[i] for i in range(4)] if cge2 else [ZERO]*4
                    pbs.append({
                        'V': vec, 'rv_ub': [[vec[i] - emk[i]] for i in range(4)], 'rv_lb': rlb,
                        'card_ge2': cge2, 'exact_card': None, 'mmax_list': mxl, 'rep_mmax': mxl, 'mmin_lb': emk,
                        'cands': ([emk, emk] if cge2 else [emk]), 'b1_cnt': (99 if k == 1 else 0), 'is_blk': True,
                    })
            is_b0 = (pset == k0_set)
            is_b1u = (len(k1_set) > 0 and k1_set.issubset(pset))
            if len(pbs) == 1:
                p0 = dict(pbs[0])
                p0.update({'nonempty': True, 'empty': False, 'is_B0': is_b0,
                           'is_B1_unshrunk': is_b1u, 'can_beat_B0': (not is_b0)})
                if p0['card_ge2'] and 'rv_lbs' not in p0:
                    p0['rv_lbs'] = [[p0['rv_lb'][i]] for i in range(4)]
                return p0
            V_tot = [sum((p['V'][i] for p in pbs), ZERO) for i in range(4)]
            rv_ub = [[] for _ in range(4)]
            rv_lbs = [[] for _ in range(4)]
            mmax_l = [[] for _ in range(4)]
            rep_l = [[] for _ in range(4)]
            cands = []
            has_any_blk = any(pt.get('is_blk', pt.get('exact_card') is None) for pt in pbs)
            tot_exact = 0
            for t, pt in enumerate(pbs):
                if not has_any_blk:
                    tot_exact += pt['exact_card']
                cands.extend(pt['cands'])
                pt_lbs = pt.get('rv_lbs', [[pt['rv_lb'][i]] for i in range(4)])
                pt_rep = env['get_rep'](pt)
                for i in range(4):
                    other_V = V_tot[i] - pt['V'][i]
                    for ub in pt['rv_ub'][i]:
                        rv_ub[i].append(other_V + ub)
                    for lb in pt_lbs[i]:
                        rv_lbs[i].append(other_V + lb)
                    mmax_l[i].extend(pt['mmax_list'][i])
                    rep_l[i].extend(pt_rep[i])
            for i in range(4):
                rv_lbs[i].append(HALF * V_tot[i])
            return {
                'V': V_tot, 'rv_ub': rv_ub, 'rv_lb': rv_lbs[0], 'rv_lbs': rv_lbs,
                'card_ge2': True, 'exact_card': (None if has_any_blk else tot_exact),
                'mmax_list': mmax_l, 'rep_mmax': rep_l, 'mmin_lb': None,
                'cands': cands, 'nonempty': True, 'empty': False,
                'is_B0': is_b0, 'is_B1_unshrunk': is_b1u, 'can_beat_B0': (not is_b0),
                'b1_cnt': sum(p['b1_cnt'] for p in pbs),
            }

        # Generate unordered 4-partitions of macro-groups (each macro-group is a tuple of piece indices)
        def gen_unordered_4parts(groups):
            ng = len(groups)
            parts = [[], [], [], []]
            def rec(idx, max_used):
                if idx == ng:
                    yield [tuple(x for g in p for x in g) for p in parts]
                    return
                lim = min(4, max_used + 1)
                for s_idx in range(lim):
                    parts[s_idx].append(groups[idx])
                    yield from rec(idx + 1, max(max_used, s_idx + 1))
                    parts[s_idx].pop()
            yield from rec(0, 0)

        fl_env = make_env(m_mod, use_float=True)
        fl_cache, fr_cache = {}, {}
        def get_fl_pb(ptup):
            if ptup not in fl_cache:
                fl_cache[ptup] = build_group_pb(ptup, fl_env)
            return fl_cache[ptup]
        def get_fr_pb(ptup):
            if ptup not in fr_cache:
                fr_cache[ptup] = build_group_pb(ptup, fenv_cur)
            return fr_cache[ptup]

        def scan_p4_iter(p4_iter, do_dir, do_p2, do_u):
            for p4 in p4_iter:
                flds = [get_fl_pb(ptup) for ptup in p4]
                may_hit = False
                for _ in fl_env['eval_or_emit_4part'](('at', p4), flds, guard=True, do_direct=do_dir, do_pr2=do_p2, do_uf=do_u):
                    may_hit = True
                    break
                if not may_hit:
                    continue
                fds = [get_fr_pb(ptup) for ptup in p4]
                for _, want_sub in fenv_cur['eval_or_emit_4part'](('at', p4), fds, guard=True, do_direct=do_dir, do_pr2=do_p2, do_uf=do_u):
                    if (p4, want_sub) not in hits:
                        hits.append((p4, want_sub))
                    break
                if len(hits) >= 6:
                    return True
            return bool(hits)

        home = [x[0] for x in active_list]
        def gen_hamming(ds_list):
            seen_p4 = set()
            for d in ds_list:
                if d > P: continue
                for idxs in itertools.combinations(range(P), d):
                    opts = [[c for c in range(4) if c != home[i]] for i in idxs]
                    for dsts in itertools.product(*opts):
                        asgn = list(home)
                        for i, dst in zip(idxs, dsts):
                            asgn[i] = dst
                        p4 = tuple(sorted(tuple(i for i in range(P) if asgn[i] == b) for b in range(4)))
                        if p4 not in seen_p4:
                            seen_p4.add(p4)
                            yield p4

        hits = []
        # 0. Ultra-fast Hamming 1..2 direct+uf (~1ms, maximizes col_map collapse!)
        scan_p4_iter(gen_hamming([1, 2]), True, False, True)

        # 1. Exact 2^P branch-and-bound for D_uf over ALL subsets of active pieces (<2ms!)
        EPS_BB = 1e-11
        fl_vecs = [[fl_env['fv'](atomic_specs[active_list[pi][0]][active_list[pi][1]][1][i]) for i in range(4)] for pi in range(P)]
        fl_mins = [
            fl_vecs[pi] if not active_list[pi][3] else list(fl_env['emmin'][active_list[pi][0]])
            for pi in range(P)
        ]
        V0_target = fl_env['eV'][0][0]
        order = sorted(range(P), key=lambda pi: max(fl_vecs[pi]), reverse=True)
        rem_sum = [[0.0]*4 for _ in range(P + 1)]
        for idx in range(P - 1, -1, -1):
            vp = fl_vecs[order[idx]]
            for i in range(4):
                rem_sum[idx][i] = rem_sum[idx + 1][i] + vp[i]

        uf_cands = []
        d_sel = []
        h_sel = []
        uf_nodes = [0]
        fl_mmax = [
            fl_vecs[pi] if not active_list[pi][3] else [
                fl_env['eitems'][active_list[pi][0]][4 + i][i] if r2_use_rk[active_list[pi][0]][i] else fl_vecs[pi][i]
                for i in range(4)
            ]
            for pi in range(P)
        ]
        def bb_uf(idx, vd0, vd1, vd2, vd3, md1, md2, md3):
            if len(uf_cands) >= 6 or uf_nodes[0] > 20000:
                return
            uf_nodes[0] += 1
            if vd0 + rem_sum[idx][0] + EPS_BB < V0_target:
                return
            rv1 = (vd1 - md1) if md1 < 1e8 else 0.0
            rv2 = (vd2 - md2) if md2 < 1e8 else 0.0
            rv3 = (vd3 - md3) if md3 < 1e8 else 0.0
            if 0.2 * (1.0 - vd1) + EPS_BB < rv1 or 0.2 * (1.0 - vd2) + EPS_BB < rv2 or 0.2 * (1.0 - vd3) + EPS_BB < rv3:
                return
            if idx == P:
                if not d_sel or not h_sel:
                    return
                if len(h_sel) < 2 and not any(active_list[pi][3] and r2_card_ge2[active_list[pi][0]] for pi in h_sel):
                    return
                # Fast pure-float pre-filter for Branch 2 and Branch 3 BEFORE touching get_fl_pb!
                rvs = (0.0, rv1, rv2, rv3)
                vds = (vd0, vd1, vd2, vd3)
                for u in (1, 2, 3):
                    vhu = 1.0 - vds[u]
                    rvu = rvs[u]
                    t1 = 0.0; t2 = 0.0
                    for pi in h_sel:
                        mx = fl_mmax[pi][u]
                        if mx > t1:
                            t2 = t1; t1 = mx
                        elif mx > t2:
                            t2 = mx
                        if active_list[pi][3] and mx > t2:
                            # If blk value itself is smaller than 2*mx, min(vec, 2*mx) applies
                            b2 = min(fl_vecs[pi][u] - mx, mx)
                            if b2 > t2:
                                t2 = b2
                    if (vhu - t1) / 3.0 + 1e-9 < rvu or (vhu - t1 - t2) + 1e-9 < rvu:
                        return
                d_set = frozenset(d_sel)
                if d_set == k0_set:
                    return
                dtup = tuple(sorted(d_sel))
                htup = tuple(sorted(h_sel))
                h_by_k = [tuple(pi for pi in htup if active_list[pi][0] == kk) for kk in range(4)]
                h_parts = []
                for kk, hk in enumerate(h_by_k):
                    if not hk:
                        continue
                    if hk == tuple(sorted(k_sets[kk])) or (ccs[kk] == 3 and len(k_sets[kk]) - len(hk) in (1, 2)):
                        h_parts.append(hk)
                    else:
                        h_parts.extend((pi,) for pi in hk)
                p4 = [dtup] + h_parts
                flds = [get_fl_pb(ptup) for ptup in p4]
                may_hit = False
                for _ in fl_env['eval_or_emit_4part'](('candD', tuple(p4)), flds, guard=True, do_direct=False, do_pr2=False, do_uf=True):
                    may_hit = True
                    break
                if may_hit:
                    fds = [get_fr_pb(ptup) for ptup in p4]
                    for _, want_sub in fenv_cur['eval_or_emit_4part'](('candD', tuple(p4)), fds, guard=True, do_direct=False, do_pr2=False, do_uf=True):
                        uf_cands.append((tuple(p4), want_sub))
                        break
                return
            pi = order[idx]
            vp = fl_vecs[pi]
            mp_v = fl_mins[pi]
            d_sel.append(pi)
            bb_uf(idx + 1, vd0 + vp[0], vd1 + vp[1], vd2 + vp[2], vd3 + vp[3],
                  min(md1, mp_v[1]), min(md2, mp_v[2]), min(md3, mp_v[3]))
            d_sel.pop()
            h_sel.append(pi)
            bb_uf(idx + 1, vd0, vd1, vd2, vd3, md1, md2, md3)
            h_sel.pop()

        if not hits:
            bb_uf(0, 0.0, 0.0, 0.0, 0.0, 1e9, 1e9, 1e9)
            hits.extend(uf_cands)

        if not hits:
            scan_p4_iter(gen_hamming([3]), True, False, True)

        # 2. Exact 4^P branch-and-bound for Q_dir and D_dir over ALL uncoarsened piece assignments!
        if not hits:
            parts_bb = [[], [], [], []]
            cur_V = [[0.0]*4 for _ in range(4)]
            cur_min = [[1e9]*4 for _ in range(4)]
            cur_rv = [[0.0]*4 for _ in range(4)]
            rv10_target = fl_env['erv'][1][0]
            bb_nodes = [0]
            b_orders = [
                tuple(sorted((0, 1, 2, 3), key=lambda b: (0 if b == home[pi] else 1, -fl_vecs[pi][b])))
                for pi in range(P)
            ]

            def bb_dir(idx):
                if len(hits) >= 4 or bb_nodes[0] > 60000:
                    return
                bb_nodes[0] += 1
                rem = rem_sum[idx]
                if cur_V[0][0] + rem[0] + EPS_BB < V0_target:
                    return
                for u in (1, 2, 3):
                    max_vu = cur_V[u][u] + rem[u] + EPS_BB
                    if max_vu < cur_rv[0][u] or max_vu < cur_rv[1][u] or max_vu < cur_rv[2][u] or max_vu < cur_rv[3][u]:
                        if any(b != u and max_vu < cur_rv[b][u] for b in range(4)):
                            return
                if idx == P:
                    if not parts_bb[0]:
                        return
                    for u in (1, 2, 3):
                        vuu = cur_V[u][u] + 1e-9
                        if any(b != u and vuu < cur_rv[b][u] for b in range(4)):
                            return
                    p0_set = frozenset(parts_bb[0])
                    if p0_set == k0_set:
                        if any(cur_rv[u][0] > rv10_target + 1e-9 for u in (1, 2, 3)):
                            return
                    p4 = tuple(tuple(sorted(p)) for p in parts_bb)
                    flds = [get_fl_pb(ptup) for ptup in p4]
                    may_hit = False
                    for _ in fl_env['eval_or_emit_4part'](('at', p4), flds, guard=True, do_direct=True, do_pr2=False, do_uf=False):
                        may_hit = True
                        break
                    if may_hit:
                        fds = [get_fr_pb(ptup) for ptup in p4]
                        for _, want_sub in fenv_cur['eval_or_emit_4part'](('at', p4), fds, guard=True, do_direct=True, do_pr2=False, do_uf=False):
                            if (p4, want_sub) not in hits:
                                hits.append((p4, want_sub))
                            break
                    return
                pi = order[idx]
                vp = fl_vecs[pi]
                mp_v = fl_mins[pi]
                for b in b_orders[pi]:
                    old_v = cur_V[b][:]
                    old_m = cur_min[b][:]
                    old_r = cur_rv[b][:]
                    for i in range(4):
                        nv = old_v[i] + vp[i]
                        nm = mp_v[i] if mp_v[i] < old_m[i] else old_m[i]
                        cur_V[b][i] = nv
                        cur_min[b][i] = nm
                        cur_rv[b][i] = nv - nm
                    parts_bb[b].append(pi)
                    bb_dir(idx + 1)
                    parts_bb[b].pop()
                    cur_V[b] = old_v
                    cur_min[b] = old_m
                    cur_rv[b] = old_r
                    if len(hits) >= 4:
                        return

            bb_dir(0)

        # 3. Fast Fallback (<30ms): Hamming 1..2 + len<=8 macro-group 4-partitions for PR-2 splits!
        if not hits:
            scan_p4_iter(gen_hamming([1, 2]), False, True, False)

        if not hits:
            candidate_groupings = []
            if P <= 8:
                candidate_groupings.append([(i,) for i in range(P)])
            else:
                for keep_mode in range(4):
                    grp = []
                    for k in range(4):
                        kp = [i for i, x in enumerate(active_list) if x[0] == k]
                        if len(kp) <= 2:
                            grp.extend((i,) for i in kp)
                        else:
                            def key_fn(pi, km=keep_mode):
                                zv = atomic_specs[active_list[pi][0]][active_list[pi][1]][1]
                                return -fenv_cur['fv'](zv[km])
                            kps = sorted(kp, key=key_fn)
                            grp.append((kps[0],))
                            grp.append(tuple(kps[1:]))
                    if len(grp) <= 8 and grp not in candidate_groupings:
                        candidate_groupings.append(grp)
            for grp in candidate_groupings:
                if scan_p4_iter(gen_unordered_4parts(grp), False, True, False):
                    break

        added_cnt = 0
        for p4, want_sub in hits[:2]:
            p4_sets = [frozenset(ptup) for ptup in p4]
            # Greedily collapse any split ck==3 bundle where 1 or 2 singletons were peeled into b_minus_1 / b_minus_2!
            col_map = {}  # k -> (rem_r, peeled_idx_s_tuple)
            for k in range(4):
                if ccs[k] != 3 or len(k_sets[k]) == 0 or any(k_sets[k].issubset(ps) for ps in p4_sets):
                    continue
                cand_rems = []
                for r_idx, ps in enumerate(p4_sets):
                    rem_k = k_sets[k] & ps
                    diff_k = k_sets[k] - ps
                    if len(rem_k) >= 1 and len(diff_k) in (1, 2) and all(not active_list[pi][3] for pi in diff_k):
                        has_blk_in_rem = any(active_list[pi][3] for pi in rem_k)
                        peeled = tuple(sorted(active_list[pi][1] for pi in diff_k))
                        cand_rems.append((len(diff_k), 0 if has_blk_in_rem else 1, r_idx, peeled))
                cand_rems.sort()
                for _, _, r_idx, peeled in cand_rems:
                    trial_map = dict(col_map)
                    trial_map[k] = (r_idx, peeled)
                    fds_col = [
                        build_group_pb(ptup, fenv_cur, {kk: pl for kk, (rr, pl) in trial_map.items() if rr == ri})
                        for ri, ptup in enumerate(p4)
                    ]
                    is_uf_cur = (want_sub[0] == 'D_uf')
                    new_sub = None
                    for _, s_cand in fenv_cur['eval_or_emit_4part'](
                        ('candD', p4) if len(p4) != 4 else ('at', p4), fds_col, guard=True,
                        do_direct=('_dir' in want_sub[0]), do_pr2=('_pr2' in want_sub[0]), do_uf=is_uf_cur
                    ):
                        new_sub = s_cand
                        break
                    if new_sub is not None:
                        col_map = trial_map
                        want_sub = new_sub
                        break

            sig_p4 = []
            for k in range(4):
                if len(k_sets[k]) == 0 or any(k_sets[k].issubset(ps) for ps in p4_sets):
                    continue
                if k in col_map:
                    _, peeled = col_map[k]
                    for s_i in peeled:
                        if item_guards[k][s_i] is not None and item_guards[k][s_i] not in sig_p4:
                            sig_p4.append(item_guards[k][s_i])
                    if len(peeled) == 2:
                        sp_pair = same_pairs_k[k][(peeled[0], peeled[1])]
                        if not z3.is_false(sp_pair):
                            sig_p4.append(z3.Not(sp_pair))
                else:
                    sig_p4.extend(sigma_lits_k[k])
            sigma_p4_z3 = z3.And(*sig_p4) if sig_p4 else None
            zds = [
                build_group_pb(ptup, zenv_cur, {kk: pl for kk, (rr, pl) in col_map.items() if rr == ri})
                for ri, ptup in enumerate(p4)
            ]
            is_uf = (want_sub[0] == 'D_uf')
            at_tag = ('candD', p4) if len(p4) != 4 else ('at', p4)
            for (_, sub_out), zconj in zenv_cur['eval_or_emit_4part'](
                at_tag, zds, guard=sigma_p4_z3,
                do_direct=('_dir' in want_sub[0]), do_pr2=('_pr2' in want_sub[0]),
                do_uf=is_uf, want_sub=want_sub
            ):
                assert bool(m_mod.eval(zconj, model_completion=True)), f"Atomic eval mismatch on {p4} {want_sub}"
                add_minimized_cut(zconj)
                added_cnt += 1
                break
        return added_cnt

    activate_full_R2()
    s_base = z3.Solver()
    s_base.add(*s.assertions())
    base_imp_cache = {}
    unit_cuts = [0]

    def flatten_and(e, out):
        if z3.is_true(e):
            return
        if z3.is_and(e):
            for ch in e.children():
                flatten_and(ch, out)
        else:
            out.append(e)

    def add_minimized_cut(zconj):
        raw = []
        flatten_and(zconj, raw)
        seen_ids = set()
        rem = []
        for lit in raw:
            lid = lit.get_id()
            if lid in seen_ids:
                continue
            seen_ids.add(lid)
            imp = base_imp_cache.get(lid)
            if imp is None:
                s_base.push()
                s_base.add(z3.Not(lit))
                imp = (s_base.check() == z3.unsat)
                s_base.pop()
                base_imp_cache[lid] = imp
            if not imp:
                rem.append(lit)
        if len(rem) == 0:
            s.add(z3.BoolVal(False))
            s_base.add(z3.BoolVal(False))
            unit_cuts[0] += 1
        elif len(rem) == 1:
            u_neg = z3.Not(rem[0])
            s.add(u_neg)
            s_base.add(u_neg)
            unit_cuts[0] += 1
            # Invalidate negative cache entries since s_base grew stronger!
            for k_id in [k_id for k_id, v_imp in base_imp_cache.items() if not v_imp]:
                del base_imp_cache[k_id]
        else:
            s.add(z3.Not(z3.And(*rem)))

    add_stage1(make_env(None), add_minimized_cut)
    zenv_box = [make_env(None)]
    slack_ready = [False]

    def reset_slack_state():
        slack_ready[0] = False
        trim_activated[0] = False
        VZ0_box[0], rvZ0_box[0] = None, None
        VZu_map.clear(); rvZu_map.clear(); trig_map.clear()
        for k in range(4):
            W_splits_vars[k].clear()
        zenv_box[0] = make_env(None)

    def ensure_slack_ready():
        if not slack_ready[0]:
            slack_ready[0] = True
            if hr_map is None or any(v is True for k, v in hr_map.items() if isinstance(k, int)):
                activate_trims()
                activate_W_splits()
                zenv_box[0] = make_env(None)

    def pop_with_slack_guard(was_ready):
        s.pop()
        if slack_ready[0] and not was_ready:
            reset_slack_state()

    branch_bools = []
    for k in range(4):
        if ccs[k] == 3:
            for pq in sorted(same_pairs_k[k].keys()):
                sp_v = same_pairs_k[k][pq]
                if not z3.is_false(sp_v) and not z3.is_true(sp_v):
                    branch_bools.append(sp_v)
            entry = ck3_data[k]
            if entry[8] is not None:
                branch_bools.append(entry[8])
    for k in range(4):
        if ccs[k] == 2:
            for i in (1, 2, 3):
                branch_bools.append(items_in[k][0][i] <= items_in[k][1][i])

    TIER_UF0 = {'candD'}
    TIER0 = {'orig', 'merge', '1item', 'btr'}
    TIER1 = {'sw2', 'fork', 'epm6', 'ch2', 'p2m', 'p2s', 'bf1'}
    TIER2 = {'cyc3', 'p3', 'bf2'}
    TIER_SLACK = {'candD', 'dom0', 'aac2', 'dom_1a', 'dom_1b', 'dom_sw', 'btr', 'bf1', 'bf2'}

    main_schedule = [
        (TIER_UF0, False, False, True),
        (TIER0, True, False, True),
        (TIER0, False, True, False),
        (TIER1, False, False, True),
        (TIER1, True, False, False),
        (TIER2, False, False, True),
        (TIER2, True, False, False),
        (TIER1, False, True, False),
        (TIER2, False, True, False),
    ]
    slack_schedule = [
        (TIER_SLACK, True, False, True),
        (TIER_SLACK, False, True, False),
    ]

    stats = {'rounds': 0, 'cuts': 0, 'leaves': 0}
    used_families = set()
    perm_blocked = set()

    def cnc_dfs(depth, b_idx):
        local_cuts = 0
        local_rounds = 0

        while True:
            tc0 = time.time()
            res = s.check()
            dt_z3 = time.time() - tc0
            if res == z3.unsat:
                stats['leaves'] += 1
                return None
            stats['rounds'] += 1
            local_rounds += 1
            if os.environ.get('TRACE_EFX') and stats['rounds'] % 25 == 0:
                print(f"    [trace {ccs} {hr_map}] rnd={stats['rounds']} cuts={stats['cuts']} loc_cuts={local_cuts} leaves={stats['leaves']} depth={depth} b_idx={b_idx}/{len(branch_bools)} dt_z3={dt_z3:.3f}s fams={sorted(used_families)}", flush=True)
            m = s.model()
            fenv = make_env(m)
            ph_cnt = try_pigeonhole_cuts(fenv)
            if ph_cnt > 0:
                stats['cuts'] += ph_cnt
                local_cuts += ph_cnt
                used_families.add('pigeonhole')
                continue

            # Pure Zero-Tseitin monolithic solver (never discard cuts via s.pop())!
            found_keys = []
            seen_tags = set()
            fl_main = make_env(m, use_float=True, base_cache=fenv['cache'])
            tier_cache = {}
            def get_tier_parts(tset, allow_sl):
                key = (id(tset), allow_sl)
                if key not in tier_cache:
                    tier_cache[key] = list(iter_lazy_partitions(fl_main, allow_slack=allow_sl, tier_set=tset))
                return tier_cache[key]

            for tier_set, do_dir, do_p2, do_uf_fl in main_schedule:
                for tag, flds, flg in get_tier_parts(tier_set, False):
                    if not flg or tag in seen_tags:
                        continue
                    may_hit = False
                    for _ in fl_main['eval_or_emit_4part'](tag, flds, guard=flg, do_direct=do_dir, do_pr2=do_p2, do_uf=do_uf_fl):
                        may_hit = True
                        break
                    if not may_hit:
                        continue
                    for _, ds, g in iter_lazy_partitions(fenv, want_tag=tag, allow_slack=False):
                        if not g: continue
                        for hit in fenv['eval_or_emit_4part'](tag, ds, guard=g, do_direct=do_dir, do_pr2=do_p2, do_uf=do_uf_fl):
                            if hit[0] not in seen_tags:
                                seen_tags.add(hit[0])
                                found_keys.append(hit)
                                break
                        break
                    if len(found_keys) >= 3:
                        break
                if found_keys:
                    break

            if not found_keys:
                at_cnt = try_atomic_piece_cuts(m, fenv, zenv_box[0])
                if at_cnt > 0:
                    stats['cuts'] += at_cnt
                    local_cuts += at_cnt
                    used_families.add('atomic')
                    continue
                # Fallback to DomTrim / AAC2_Trim / SelfPR2 W-splits (activate on demand!)
                if not slack_ready[0]:
                    ensure_slack_ready()
                    continue
                for tier_set, do_dir, do_p2, do_uf_fl in slack_schedule:
                    for tag, flds, flg in get_tier_parts(tier_set, True):
                        if not flg or tag in seen_tags:
                            continue
                        may_hit = False
                        for _ in fl_main['eval_or_emit_4part'](tag, flds, guard=flg, do_direct=do_dir, do_pr2=do_p2, do_uf=do_uf_fl):
                            may_hit = True
                            break
                        if not may_hit:
                            continue
                        for _, ds, g in iter_lazy_partitions(fenv, want_tag=tag, allow_slack=True):
                            if not g: continue
                            for hit in fenv['eval_or_emit_4part'](tag, ds, guard=g, do_direct=do_dir, do_pr2=do_p2, do_uf=do_uf_fl):
                                if hit[0] not in seen_tags:
                                    seen_tags.add(hit[0])
                                    found_keys.append(hit)
                                    break
                            break
                        if len(found_keys) >= 3:
                            break
                    if found_keys:
                        break

            if not found_keys:
                dt = time.time() - t0
                out = [f"ccs={ccs}: sat [rounds={stats['rounds']}, cuts={stats['cuts']}, leaves={stats['leaves']}] ({dt:.2f}s)"]
                for k in range(4):
                    out.append(f"  B_{k} V  = {[round(float(fenv['eV'][k][i]), 4) for i in range(4)]}, rv_ub0 = {[round(float(x), 4) for x in fenv['erv_ub_orig'][k][0]]}")
                    for idx, e in enumerate(fenv['eitems'][k]):
                        gv = fenv['eguards'][k][idx]
                        out.append(f"    item {idx} (active={gv}): {[round(float(e[i]), 4) for i in range(4)]}")
                return "\n".join(out)

            for want_tag, want_sub in found_keys:
                use_dir = ('_dir' in want_sub[0])
                use_pr2 = ('_pr2' in want_sub[0])
                use_uf = (want_sub[0] == 'D_uf')
                matched = False
                for tag, ds, g in iter_lazy_partitions(zenv_box[0], want_tag=want_tag, allow_slack=True):
                    for (_, sub_out), zconj in zenv_box[0]['eval_or_emit_4part'](
                        tag, ds, guard=g, do_direct=use_dir, do_pr2=use_pr2,
                        do_uf=use_uf, want_sub=want_sub
                    ):
                        assert bool(m.eval(zconj, model_completion=True)), f"Eval mismatch on {want_tag} {want_sub}"
                        add_minimized_cut(zconj)
                        stats['cuts'] += 1
                        local_cuts += 1
                        used_families.add(want_tag[0] + ('_uf' if use_uf else ''))
                        matched = True
                        break
                    if matched: break
                assert matched, f"Failed to rebuild {want_tag} {want_sub}"

    sat_res = cnc_dfs(0, 0)
    if sat_res is not None:
        return sat_res
    return f"ccs={ccs}: unsat [rounds={stats['rounds']}, cuts={stats['cuts']}, leaves={stats['leaves']}, fams={sorted(used_families)}] ({time.time()-t0:.2f}s)"

def gen_bell4():
    out = []
    def rec(idx, cur):
        if idx == 4:
            out.append(tuple(cur))
            return
        seen = sorted(set(cur)) + [idx]
        for ld in seen:
            cur.append(ld)
            rec(idx + 1, cur)
            cur.pop()
    rec(0, [])
    assert len(out) == 15
    return out

BELL4 = gen_bell4()
BELL4_GE3 = [ep for ep in BELL4 if len(set(ep)) >= 3]
assert len(BELL4_GE3) == 7

def solve_ccs(ccs):
    t_all = time.time()
    ck3_ks = [k for k, ck in enumerate(ccs) if ck == 3]
    tot_rounds = 0
    tot_cuts = 0
    all_fams = set()
    n_subs = 0
    for bits in itertools.product([False, True], repeat=len(ck3_ks)):
        base_map = {k: b for k, b in zip(ck3_ks, bits)}
        ep1_opts = BELL4 if base_map.get(1, False) else BELL4_GE3
        for ep1 in ep1_opts:
            hmap = dict(base_map)
            hmap[('ep', 1)] = ep1
            n_subs += 1
            msg = solve_ccs_sub(ccs, hmap)
            if ": sat " in msg:
                print(f"  {ccs} sub={hmap} -> {msg}", flush=True)
                return f"[sub {hmap}] " + msg
            tot_rounds += int(msg.split("rounds=")[1].split(",")[0])
            tot_cuts += int(msg.split("cuts=")[1].split(",")[0])
            f_str = msg.split("fams=")[1].split("]")[0]
            if f_str != "[]":
                for x in f_str.strip("[]").split(","):
                    x = x.strip().strip("'\"")
                    if x: all_fams.add(x)
    return f"ccs={ccs}: unsat [subs={n_subs}, rounds={tot_rounds}, cuts={tot_cuts}, fams={sorted(all_fams)}] ({time.time()-t_all:.2f}s)"

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] != '--all':
        cases = [[int(x) for x in arg.split(',')] for arg in sys.argv[1:]]
        with mp.Pool(min(len(cases), 2)) as pool:
            for msg in pool.imap_unordered(solve_ccs, cases):
                print(msg, flush=True)
    else:
        all_ccs = [[c0, 3, c2, c3] for c0 in [1, 2, 3] for c2 in [0, 1, 2, 3] for c3 in range(c2 + 1)]
        with mp.Pool(2) as pool:
            for msg in pool.imap_unordered(solve_ccs, all_ccs):
                print(msg, flush=True)
