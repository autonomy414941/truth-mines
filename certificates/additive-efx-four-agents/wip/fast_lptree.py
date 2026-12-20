import pickle
import os, sys, time, math, itertools, multiprocessing as mp
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
import z3

sys.path.append(os.path.dirname(os.path.abspath(__file__)))
import verify_ccs_flat as vflat
import verify_lptree as vl


class Lin:
    __slots__ = ('d', 'c')
    def __init__(self, d, c=Fraction(0)):
        self.d = d
        self.c = c
    def __add__(self, other):
        if isinstance(other, (int, Fraction)):
            return Lin(self.d, self.c + other)
        d = dict(self.d)
        for k, v in other.d.items():
            nv = d.get(k, Fraction(0)) + v
            if nv == 0: d.pop(k, None)
            else: d[k] = nv
        return Lin(d, self.c + other.c)
    def __radd__(self, other):
        return self.__add__(other)
    def __sub__(self, other):
        if isinstance(other, (int, Fraction)):
            return Lin(self.d, self.c - other)
        d = dict(self.d)
        for k, v in other.d.items():
            nv = d.get(k, Fraction(0)) - v
            if nv == 0: d.pop(k, None)
            else: d[k] = nv
        return Lin(d, self.c - other.c)
    def __mul__(self, scale):
        if isinstance(scale, Lin):
            assert not self.d
            scale, target = self.c, scale
        else:
            scale, target = Fraction(scale), self
        if scale == 0:
            return Lin({}, Fraction(0))
        return Lin({k: v * scale for k, v in target.d.items()}, target.c * scale)
    def __rmul__(self, scale):
        return self.__mul__(scale)
    def _cmp(self, other, sign, is_strict):
        # sign*(self - other) >= 0 (or > 0)  <=>  sum sign*(d0-d1) x >= sign*(c1-c0)
        d1 = other.d if isinstance(other, Lin) else {}
        c1 = other.c if isinstance(other, Lin) else Fraction(other)
        diff = {}
        for col in set(self.d.keys()) | set(d1.keys()):
            v = sign * (self.d.get(col, Fraction(0)) - d1.get(col, Fraction(0)))
            if v != 0: diff[col] = v
        rhs = sign * (c1 - self.c)
        if not diff:
            return ('CONST', (0 > rhs) if is_strict else (0 >= rhs))
        lcm_den = rhs.denominator
        for v in diff.values():
            lcm_den = math.lcm(lcm_den, v.denominator)
        int_d = {col: int(v * lcm_den) for col, v in diff.items()}
        int_rhs = int(rhs * lcm_den)
        g = abs(int_rhs)
        for iv in int_d.values():
            g = math.gcd(g, abs(iv))
        if g > 1:
            int_d = {col: iv // g for col, iv in int_d.items()}
            int_rhs //= g
        return ('INEQ', (tuple(sorted(int_d.items())), int_rhs, is_strict), int_d, int_rhs, is_strict)
    def __ge__(self, other): return self._cmp(other, 1, False)
    def __gt__(self, other): return self._cmp(other, 1, True)
    def __le__(self, other): return self._cmp(other, -1, False)
    def __lt__(self, other): return self._cmp(other, -1, True)


def z3_tree_to_lin_tree(z3_tree, var_idx_map, expr_memo):
    if isinstance(z3_tree, list):
        return [z3_tree_to_lin_tree(x, var_idx_map, expr_memo) for x in z3_tree]
    if isinstance(z3_tree, (bool, int, type(None))):
        return z3_tree
    d, c = vl.parse_z3_lin_expr(z3_tree, var_idx_map, expr_memo)
    return Lin(d, c)


def compile_expr_evaluator(z3_tree, var_idx_map, expr_memo):
    """Compile nested lists/dicts of z3 linear exprs into fast float/Fraction evaluators over x_vec!"""
    if isinstance(z3_tree, list):
        subs = [compile_expr_evaluator(x, var_idx_map, expr_memo) for x in z3_tree]
        return ('LIST', subs)
    if isinstance(z3_tree, (bool, int, type(None))):
        return ('CONST_PY', z3_tree)
    # Z3 linear expression -> tuple of ((col, float_c, frac_c), ...) + (const_fl, const_fr)
    d, c = vl.parse_z3_lin_expr(z3_tree, var_idx_map, expr_memo)
    terms = tuple((col, float(val), val) for col, val in d.items())
    return ('LIN', terms, float(c), c)


def eval_compiled(node, x_vec, use_frac=False):
    tag = node[0]
    if tag == 'LIST':
        return [eval_compiled(sub, x_vec, use_frac) for sub in node[1]]
    if tag == 'CONST_PY':
        return node[1]
    _, terms, c_fl, c_fr = node
    if use_frac:
        s = c_fr
        for col, _, v_fr in terms:
            s += v_fr * x_vec[col]
        return s
    else:
        s = c_fl
        for col, v_fl, _ in terms:
            s += v_fl * x_vec[col]
        return s


def make_fast_env(ccs, rc_map, V, rv, rv_ub_orig, rv_lbs_orig, mmin, mmax_ub_orig,
                  items_in, item_guards, cand_min_items, same_pairs_k, Ek_vars, Rk_vars, use_float=True):
    """Pure Python float/Fraction environment with ZERO Z3 calls — identical bundle semantics to make_pure_zenv!"""
    EPS = 1e-11 if use_float else Fraction(0)
    ONE = 1.0 if use_float else Fraction(1)
    HALF = 0.5 if use_float else Fraction(1, 2)
    THIRD = (1.0 / 3.0) if use_float else Fraction(1, 3)
    FIFTH = 0.2 if use_float else Fraction(1, 5)
    ZERO = 0.0 if use_float else Fraction(0)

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
                # Unconditional 2-item pair {u0, u1} + remainder R*_k = B_k \ {u0, u1}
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

    V00 = B[0]['V'][0]
    rv10 = rv[1][0]

    def cgr(expr, C, i):
        return all(expr + EPS >= ub for ub in C['rv_ub'][i])

    def clt1(C):
        le1 = (C.get('b1_cnt', 99) <= 1)
        return all((ub <= rv10 + EPS if le1 else ub < rv10 + EPS) for ub in C['rv_ub'][0])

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

    def first_lb_idx(C, expr, u):
        lbs = C['rv_lbs'][u] if 'rv_lbs' in C else [C['rv_lb'][u]]
        for idx_l, lb in enumerate(lbs):
            if lb + EPS >= expr:
                return idx_l
        return -1

    def check_part_fast(fam_name, Ds, do_direct=True, do_pr2=False, do_uf=True):
        is_4p = (len(Ds) == 4 and fam_name != 'candD')
        r_iter = range(4) if is_4p else (0,)
        for r in r_iter:
            Dr = Ds[r]
            if Dr['empty']:
                continue
            others = [Ds[idx] for idx in range(len(Ds)) if idx != r]
            if is_4p and Dr.get('is_B0', False):
                if do_direct and not any(C.get('is_B1_unshrunk', False) for C in others):
                    if all(clt1(C) for C in others):
                        for perm in itertools.permutations([1, 2, 3]):
                            if all(cgr(others[idx]['V'][perm[idx]], B[0], perm[idx]) and
                                   all(cgr(others[idx]['V'][perm[idx]], others[jdx], perm[idx]) for jdx in range(3) if jdx != idx)
                                   for idx in range(3)):
                                yield ('Q_dir', r, perm)
                if do_pr2:
                    for big_idx, sm_idx, fix_idx in itertools.permutations([0, 1, 2]):
                        Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                        if not Cbig['card_ge2'] or Cfix.get('is_B1_unshrunk', False): continue
                        if not clt1(Cfix): continue
                        ub0_l = psub(Cbig, Csm, 0)
                        sp_le1 = (Cbig.get('b1_cnt', 99) + Csm.get('b1_cnt', 99) <= 1)
                        if not all((u0 <= rv10 + EPS if sp_le1 else u0 < rv10 + EPS) for u0 in ub0_l): continue
                        for u, v, w in itertools.permutations([1, 2, 3]):
                            lb_idx = first_lb_idx(Cbig, Csm['V'][u], u)
                            if lb_idx < 0: continue
                            if not cgr(Cfix['V'][w], B[0], w): continue
                            if not all(Cfix['V'][w] + EPS >= ubw for ubw in psub(Cbig, Csm, w)): continue
                            vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                            if not (cgr(vf, B[0], v) and cgr(vf, Cfix, v)): continue
                            if not Csm['empty'] and cgr(Csm['V'][u], B[0], u) and cgr(Csm['V'][u], Cfix, u):
                                yield ('Q_pr2_A', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx)
                            else:
                                VM_u = Cbig['V'][u] + Csm['V'][u]
                                mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                                if (cgr(THIRD * VM_u, B[0], u) and cgr(THIRD * VM_u, Cfix, u) and
                                    all(cgr(VM_u - mx, B[0], u) and cgr(VM_u - mx, Cfix, u) for mx in mxs)):
                                    yield ('Q_pr2_B', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx)
            elif Dr.get('can_beat_B0', True):
                if (Dr is B[2] and ccs[2] <= 1) or (Dr is B[3] and ccs[3] <= 1):
                    continue
                if not (Dr['V'][0] + EPS >= V00):
                    continue
                if do_uf and (sum(1 for C in others if C['nonempty']) >= 2 or any(C['card_ge2'] for C in others)):
                    n_oth = len(others)
                    ok_uf = True
                    wmodes = []
                    for u in (1, 2, 3):
                        VH_u = ONE - Dr['V'][u]
                        if not cgr(FIFTH * VH_u, Dr, u):
                            ok_uf = False; break
                        mx_per_c = [max(C['mmax_list'][u]) if not C['empty'] else None for C in others]
                        if any(mx is not None and not cgr(THIRD * (VH_u - mx), Dr, u) for mx in mx_per_c):
                            ok_uf = False; break
                        cross_ok = True
                        for a_i in range(n_oth):
                            if mx_per_c[a_i] is None: continue
                            for b_i in range(a_i + 1, n_oth):
                                if mx_per_c[b_i] is None: continue
                                if not cgr(VH_u - mx_per_c[a_i] - mx_per_c[b_i], Dr, u):
                                    cross_ok = False; break
                            if not cross_ok: break
                        if not cross_ok:
                            ok_uf = False; break
                        for a_i in range(n_oth):
                            Ca = others[a_i]
                            ec = Ca.get('exact_card')
                            if Ca['empty'] or ec in (0, 1):
                                wmodes.append(0)
                            elif ec == 2 or cgr(VH_u - Ca['V'][u], Dr, u):
                                if not cgr(VH_u - Ca['V'][u], Dr, u):
                                    ok_uf = False; break
                                wmodes.append(1)
                            else:
                                p_ubs = [m1 + m2 for m1, m2 in itertools.combinations(Ca['mmax_list'][u], 2)] + [2 * mr for mr in get_rep(Ca)[u]]
                                if all(cgr(VH_u - pub, Dr, u) for pub in p_ubs):
                                    wmodes.append(2)
                                else:
                                    ok_uf = False; break
                        if not ok_uf: break
                    if ok_uf:
                        yield ('D_uf', r, tuple(wmodes))
                if is_4p and do_direct:
                    for perm in itertools.permutations([1, 2, 3]):
                        if all(cgr(others[idx]['V'][perm[idx]], Dr, perm[idx]) and
                               all(cgr(others[idx]['V'][perm[idx]], others[jdx], perm[idx]) for jdx in range(3) if jdx != idx)
                               for idx in range(3)):
                            yield ('D_dir', r, perm)
                if is_4p and do_pr2:
                    for big_idx, sm_idx, fix_idx in itertools.permutations([0, 1, 2]):
                        Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
                        if not Cbig['card_ge2']: continue
                        for u, v, w in itertools.permutations([1, 2, 3]):
                            lb_idx = first_lb_idx(Cbig, Csm['V'][u], u)
                            if lb_idx < 0: continue
                            if not cgr(Cfix['V'][w], Dr, w): continue
                            if not all(Cfix['V'][w] + EPS >= ubw for ubw in psub(Cbig, Csm, w)): continue
                            vf = HALF * (Cbig['V'][v] + Csm['V'][v])
                            if not (cgr(vf, Dr, v) and cgr(vf, Cfix, v)): continue
                            if not Csm['empty'] and cgr(Csm['V'][u], Dr, u) and cgr(Csm['V'][u], Cfix, u):
                                yield ('D_pr2_A', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx)
                            else:
                                VM_u = Cbig['V'][u] + Csm['V'][u]
                                mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
                                if (cgr(THIRD * VM_u, Dr, u) and cgr(THIRD * VM_u, Cfix, u) and
                                    all(cgr(VM_u - mx, Dr, u) and cgr(VM_u - mx, Cfix, u) for mx in mxs)):
                                    yield ('D_pr2_B', r, big_idx, sm_idx, fix_idx, u, v, w, lb_idx)

    return locals()


def emit_single_z3_move(fam_name, Ds, want_sub, zenv, rv):
    """Build ONLY the 1 exact Z3 literal list for (Ds, want_sub) — zero wasted Z3 ASTs!"""
    B = zenv['B']
    ONE, HALF, THIRD, FIFTH, ZERO = zenv['ONE'], zenv['HALF'], zenv['THIRD'], zenv['FIFTH'], zenv['ZERO']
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
            if Cbig.get('exact_card') == 2: return [ZERO]
            if Cbig['mmin_lb'] is not None: return [ub - Cbig['mmin_lb'][i] for ub in Cbig['rv_ub'][i]]
            return Cbig['rv_ub'][i]
        cands = Cbig.get('cands', []) + Csm.get('cands', [])
        VM_i = Cbig['V'][i] + Csm['V'][i]
        if len(cands) >= 3:
            return [VM_i - p1[i] - p2[i] for p1, p2 in itertools.combinations(cands, 2)]
        return [ub_b + Csm['V'][i] for ub_b in Cbig['rv_ub'][i]] + [Cbig['V'][i] + ub_s for ub_s in Csm['rv_ub'][i]]

    def get_lbs(C, u):
        return C['rv_lbs'][u] if 'rv_lbs' in C else [C['rv_lb'][u]]

    kind = want_sub[0]
    r = want_sub[1]
    Dr = Ds[r]
    others = [Ds[idx] for idx in range(len(Ds)) if idx != r]

    if kind == 'Q_dir':
        perm = want_sub[2]
        conds = clt1(others[0]) + clt1(others[1]) + clt1(others[2])
        for idx in range(3):
            ag = perm[idx]
            conds.extend(cgr(others[idx]['V'][ag], B[0], ag))
            for jdx in range(3):
                if jdx != idx: conds.extend(cgr(others[idx]['V'][ag], others[jdx], ag))
        return conds
    if kind in ('Q_pr2_A', 'Q_pr2_B'):
        _, _, big_idx, sm_idx, fix_idx, u, v, w, lb_idx = want_sub
        Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
        ub0_l = psub(Cbig, Csm, 0)
        sp_le1 = (Cbig.get('b1_cnt', 99) + Csm.get('b1_cnt', 99) <= 1)
        conds = clt1(Cfix) + [(u0 <= rv10 if sp_le1 else u0 < rv10) for u0 in ub0_l]
        conds.append(get_lbs(Cbig, u)[lb_idx] >= Csm['V'][u])
        conds.extend(cgr(Cfix['V'][w], B[0], w))
        for ubw in psub(Cbig, Csm, w): conds.append(Cfix['V'][w] >= ubw)
        vf = HALF * (Cbig['V'][v] + Csm['V'][v])
        conds += cgr(vf, B[0], v) + cgr(vf, Cfix, v)
        if kind == 'Q_pr2_A':
            conds += cgr(Csm['V'][u], B[0], u) + cgr(Csm['V'][u], Cfix, u)
        else:
            VM_u = Cbig['V'][u] + Csm['V'][u]
            mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
            conds += cgr(THIRD * VM_u, B[0], u) + cgr(THIRD * VM_u, Cfix, u)
            for mx in mxs: conds += cgr(VM_u - mx, B[0], u) + cgr(VM_u - mx, Cfix, u)
        return conds
    if kind == 'D_dir':
        perm = want_sub[2]
        conds = [Dr['V'][0] >= V00]
        for idx in range(3):
            ag = perm[idx]
            conds.extend(cgr(others[idx]['V'][ag], Dr, ag))
            for jdx in range(3):
                if jdx != idx: conds.extend(cgr(others[idx]['V'][ag], others[jdx], ag))
        return conds
    if kind in ('D_pr2_A', 'D_pr2_B'):
        _, _, big_idx, sm_idx, fix_idx, u, v, w, lb_idx = want_sub
        Cbig, Csm, Cfix = others[big_idx], others[sm_idx], others[fix_idx]
        conds = [Dr['V'][0] >= V00, get_lbs(Cbig, u)[lb_idx] >= Csm['V'][u]]
        conds.extend(cgr(Cfix['V'][w], Dr, w))
        for ubw in psub(Cbig, Csm, w): conds.append(Cfix['V'][w] >= ubw)
        vf = HALF * (Cbig['V'][v] + Csm['V'][v])
        conds += cgr(vf, Dr, v) + cgr(vf, Cfix, v)
        if kind == 'D_pr2_A':
            conds += cgr(Csm['V'][u], Dr, u) + cgr(Csm['V'][u], Cfix, u)
        else:
            VM_u = Cbig['V'][u] + Csm['V'][u]
            mxs = Cbig['mmax_list'][u] + ([] if Csm['empty'] else Csm['mmax_list'][u])
            conds += cgr(THIRD * VM_u, Dr, u) + cgr(THIRD * VM_u, Cfix, u)
            for mx in mxs: conds += cgr(VM_u - mx, Dr, u) + cgr(VM_u - mx, Cfix, u)
        return conds
    if kind == 'D_uf':
        wmodes = want_sub[2]
        n_oth = len(others)
        conds = [Dr['V'][0] >= V00]
        w_idx = 0
        for u in (1, 2, 3):
            VH_u = ONE - Dr['V'][u]
            conds.extend(cgr(FIFTH * VH_u, Dr, u))
            for C in others:
                if not C['empty']:
                    for mx in C['mmax_list'][u]: conds.extend(cgr(THIRD * (VH_u - mx), Dr, u))
            for a_i in range(n_oth):
                if others[a_i]['empty']: continue
                for b_i in range(a_i + 1, n_oth):
                    if others[b_i]['empty']: continue
                    for mx1 in others[a_i]['mmax_list'][u]:
                        for mx2 in others[b_i]['mmax_list'][u]:
                            conds.extend(cgr(VH_u - mx1 - mx2, Dr, u))
            for a_i in range(n_oth):
                Ca = others[a_i]
                wm = wmodes[w_idx]; w_idx += 1
                if wm == 1:
                    conds.extend(cgr(VH_u - Ca['V'][u], Dr, u))
                elif wm == 2:
                    for m1, m2 in itertools.combinations(Ca['mmax_list'][u], 2):
                        conds.extend(cgr(VH_u - m1 - m2, Dr, u))
                    for mr in get_rep(Ca)[u]:
                        conds.extend(cgr(VH_u - 2 * mr, Dr, u))
        return conds
    raise ValueError(f"Unknown want_sub {want_sub}")


def make_fast_subcase_runner(ccs, rc_map, ep_map, runner_cache):
    (s, V, rv, rv_ub_orig, rv_lbs_orig, mmin, mmax_ub_orig,
     items_in, item_guards, cand_min_items, same_pairs_k, Ek_vars, Rk_vars) = vl.build_pure_lp_subcase(ccs, rc_map, ep_map)

    name_to_z3 = {}
    for asrt in s.assertions():
        st = [asrt]
        while st:
            cur = st.pop()
            if cur.num_args() == 0 and not z3.is_rational_value(cur) and not z3.is_int_value(cur) and not z3.is_true(cur) and not z3.is_false(cur):
                name_to_z3[cur.decl().name()] = cur
            else:
                for idx_c in range(cur.num_args()):
                    st.append(cur.arg(idx_c))
    for k, ck in enumerate(ccs):
        if ck == 3 and rc_map.get(k) is not None:
            for a in range(4):
                for i in range(4):
                    name_to_z3[f"emin_{k}_{a}_{i}"] = items_in[k][a][i]

    root_unsat = [s.check() == z3.unsat]
    root_pure_unsat = [root_unsat[0]]
    compiled = [False]
    in_root_setup = [False]
    run_fn = [None]
    export_meta = [None]

    extra_ast_cache = {}
    def add_extra_to_s(extra_ineqs):
        for ndict, irhs, istr, _ in extra_ineqs:
            ek = (tuple(sorted(ndict.items())), irhs, istr)
            ast_e = extra_ast_cache.get(ek)
            if ast_e is None:
                if all(vn in name_to_z3 for vn in ndict.keys()):
                    lhs_e = sum((z3.RealVal(cf) * name_to_z3[vn] for vn, cf in ndict.items()), z3.RealVal(0))
                    rhs_e = z3.RealVal(irhs)
                    ast_e = (lhs_e > rhs_e) if istr else (lhs_e >= rhs_e)
                else:
                    ast_e = False
                extra_ast_cache[ek] = ast_e
            if ast_e is not False:
                s.add(ast_e)

    def compile_stage_b():
        in_root_setup[0] = True
        t0 = time.time()

        var_idx_map = {}
        expr_memo = {}
        lit_memo = {}
        base_parsed_eqs = []
        base_parsed_ineqs = []
        for asrt in s.assertions():
            knd = asrt.decl().kind()
            if knd == z3.Z3_OP_EQ:
                d0, c0 = vl.parse_z3_lin_expr(asrt.arg(0), var_idx_map, expr_memo)
                d1, c1 = vl.parse_z3_lin_expr(asrt.arg(1), var_idx_map, expr_memo)
                diff = {col: d0.get(col, Fraction(0)) - d1.get(col, Fraction(0)) for col in set(d0) | set(d1)}
                diff = {c: v for c, v in diff.items() if v != 0}
                base_parsed_eqs.append((diff, c1 - c0))
            else:
                p = vl.parse_z3_ineq(asrt, var_idx_map, expr_memo, lit_memo)
                if p[0] == 'INEQ':
                    base_parsed_ineqs.append((p[2], p[3], p[4]))

        pure_base_eqs = [dict(dd) for dd, _ in base_parsed_eqs]
        pure_base_eq_rhs = [rhs_f for _, rhs_f in base_parsed_eqs]
        pure_base_ineqs = [(dict(dd), irhs, istr) for dd, irhs, istr in base_parsed_ineqs]
        D = len(var_idx_map)
        s_root = z3.SolverFor("QF_LRA")
        for asrt_r in s.assertions():
            s_root.add(asrt_r)
        col_vars = [None] * D
        col_names = [None] * D
        for nm, (col, zv) in var_idx_map.items():
            col_vars[col] = zv
            col_names[col] = nm

        # Compile base linear trees ONCE (<1ms!) so float/Fraction envs evaluate in ~15 microseconds with ZERO Z3 calls!
        comp_trees = [
            compile_expr_evaluator(tree, var_idx_map, expr_memo)
            for tree in (V, rv, rv_ub_orig, rv_lbs_orig, mmin, mmax_ub_orig, items_in, cand_min_items, Ek_vars, Rk_vars)
        ]

        # Build exact atomic piece decomposition once per subcase!
        atomic_pieces_z = []  # list of (k, is_blk, z_vec, z_mmax_1list)
        for k, ck in enumerate(ccs):
            if ck == 1:
                atomic_pieces_z.append((k, False, items_in[k][0], None))
            elif ck == 2:
                atomic_pieces_z.append((k, False, items_in[k][0], None))
                atomic_pieces_z.append((k, False, items_in[k][1], None))
            elif ck == 3:
                rc = rc_map.get(k, None)
                if rc is None:
                    # 3 unconditional pieces: u0 (items_in[k][k]), u1 (items_in[k][4]), and R*_k = V_k - u0 - u1!
                    atomic_pieces_z.append((k, False, items_in[k][k], None))
                    atomic_pieces_z.append((k, False, items_in[k][4], None))
                    atomic_pieces_z.append((k, True, Rk_vars[k], [[Rk_vars[k][i]] for i in range(4)]))
                else:
                    for a in range(4):
                        if item_guards[k][a]:
                            atomic_pieces_z.append((k, False, items_in[k][a], None))
                    if rc == 1:
                        atomic_pieces_z.append((k, False, items_in[k][4], None))
                    elif rc == 20:
                        atomic_pieces_z.append((k, False, items_in[k][4], None))
                        atomic_pieces_z.append((k, False, items_in[k][5], None))
                    elif rc == 21:
                        atomic_pieces_z.append((k, False, items_in[k][4], None))
                        atomic_pieces_z.append((k, False, items_in[k][5], None))
                        atomic_pieces_z.append((k, False, items_in[k][6], None))
                    elif rc == 22:
                        rk0_z, rk2_z, rk1_z = items_in[k][4], items_in[k][5], items_in[k][6]
                        atomic_pieces_z.append((k, False, rk0_z, None))
                        atomic_pieces_z.append((k, False, rk2_z, None))
                        atomic_pieces_z.append((k, False, rk1_z, None))
                        rem_r22_z = [Rk_vars[k][i] - rk0_z[i] - rk2_z[i] - rk1_z[i] for i in range(4)]
                        r22_mx_z = [[mmax_ub_orig[k][i][-1]] for i in range(4)]
                        atomic_pieces_z.append((k, True, rem_r22_z, r22_mx_z))
                    elif rc == 2:
                        rk0_z = items_in[k][4]
                        atomic_pieces_z.append((k, False, rk0_z, None))
                        rem_r2_z = [Rk_vars[k][i] - rk0_z[i] for i in range(4)]
                        r2_mx_z = [[mmax_ub_orig[k][i][-1]] for i in range(4)]
                        atomic_pieces_z.append((k, True, rem_r2_z, r2_mx_z))

        P_at = len(atomic_pieces_z)
        at_home = [x[0] for x in atomic_pieces_z]
        at_is_blk = [x[1] for x in atomic_pieces_z]
        at_k_sets = [frozenset(i for i, x in enumerate(atomic_pieces_z) if x[0] == k) for k in range(4)]
        at_comp_vecs = [compile_expr_evaluator(x[2], var_idx_map, expr_memo) for x in atomic_pieces_z]
        at_comp_mxs = [compile_expr_evaluator(x[3], var_idx_map, expr_memo) if x[1] else None for x in atomic_pieces_z]

        def build_at_group_pb(ptup, env_cur, p_vecs, p_mxs, mmins_cur):
            if not ptup:
                return env_cur['empty_B']
            pset = frozenset(ptup)
            for k in range(4):
                if len(at_k_sets[k]) > 0 and pset == at_k_sets[k]:
                    return env_cur['B'][k]
            ZERO_c, HALF_c = env_cur['ZERO'], env_cur['HALF']
            pbs = []
            covered = set()
            for k in range(4):
                if len(at_k_sets[k]) > 0 and at_k_sets[k].issubset(pset):
                    bk = dict(env_cur['B'][k])
                    bk['is_blk'] = (bk.get('exact_card') is None)
                    pbs.append(bk)
                    covered.update(at_k_sets[k])
            for pi in ptup:
                if pi in covered:
                    continue
                k, is_blk = at_home[pi], at_is_blk[pi]
                vec = p_vecs[pi]
                if not is_blk:
                    pbs.append({
                        'V': vec, 'rv_ub': [[ZERO_c] for _ in range(4)], 'rv_lb': [ZERO_c]*4,
                        'card_ge2': False, 'exact_card': 1, 'mmax_list': [[vec[i]] for i in range(4)],
                        'rep_mmax': [[] for _ in range(4)], 'mmin_lb': vec, 'cands': [vec],
                        'b1_cnt': (1 if k == 1 else 0), 'is_blk': False,
                    })
                else:
                    emk = mmins_cur[k]
                    mxl = p_mxs[pi]
                    repm = ([[HALF_c * vec[i]] for i in range(4)] if rc_map.get(k) is None else mxl)
                    pbs.append({
                        'V': vec, 'rv_ub': [[vec[i] - emk[i]] for i in range(4)], 'rv_lb': [ZERO_c]*4,
                        'card_ge2': False, 'exact_card': None, 'mmax_list': mxl, 'rep_mmax': repm,
                        'mmin_lb': emk, 'cands': [emk], 'b1_cnt': (99 if k == 1 else 0), 'is_blk': True,
                    })
            is_b0 = (pset == at_k_sets[0])
            is_b1u = (len(at_k_sets[1]) > 0 and at_k_sets[1].issubset(pset))
            if len(pbs) == 1:
                p0 = dict(pbs[0])
                p0.update({'nonempty': True, 'empty': False, 'is_B0': is_b0,
                           'is_B1_unshrunk': is_b1u, 'can_beat_B0': (not is_b0)})
                if p0['card_ge2'] and 'rv_lbs' not in p0:
                    p0['rv_lbs'] = [[p0['rv_lb'][i]] for i in range(4)]
                return p0
            V_tot = [sum((p['V'][i] for p in pbs), ZERO_c) for i in range(4)]
            rv_ub, rv_lbs, mmax_l, rep_l, cands = [[] for _ in range(4)], [[] for _ in range(4)], [[] for _ in range(4)], [[] for _ in range(4)], []
            has_any_blk = any(pt.get('is_blk', pt.get('exact_card') is None) for pt in pbs)
            tot_exact = 0
            for pt in pbs:
                if not has_any_blk:
                    tot_exact += pt['exact_card']
                cands.extend(pt['cands'])
                pt_lbs = pt.get('rv_lbs', [[pt['rv_lb'][i]] for i in range(4)])
                pt_rep = env_cur['get_rep'](pt)
                for i in range(4):
                    other_V = V_tot[i] - pt['V'][i]
                    for ub in pt['rv_ub'][i]: rv_ub[i].append(other_V + ub)
                    for lb in pt_lbs[i]: rv_lbs[i].append(other_V + lb)
                    mmax_l[i].extend(pt['mmax_list'][i])
                    rep_l[i].extend(pt_rep[i])
            for i in range(4):
                rv_lbs[i].append(HALF_c * V_tot[i])
            return {
                'V': V_tot, 'rv_ub': rv_ub, 'rv_lb': rv_lbs[0], 'rv_lbs': rv_lbs,
                'card_ge2': True, 'exact_card': (None if has_any_blk else tot_exact),
                'mmax_list': mmax_l, 'rep_mmax': rep_l, 'mmin_lb': None, 'cands': cands,
                'nonempty': True, 'empty': False, 'is_B0': is_b0,
                'is_B1_unshrunk': is_b1u, 'can_beat_B0': (not is_b0),
                'b1_cnt': sum(p['b1_cnt'] for p in pbs),
            }

        z_at_vecs = [x[2] for x in atomic_pieces_z]
        z_at_mxs = [x[3] for x in atomic_pieces_z]

        def scan_atomic_at_point(x_fl, x_fr, true_set, false_set):
            ev = [eval_compiled(ct, x_fl, use_frac=False) for ct in comp_trees]
            fenv = make_fast_env(ccs, rc_map, ev[0], ev[1], ev[2], ev[3], ev[4], ev[5],
                                 ev[6], item_guards, ev[7], same_pairs_k, ev[8], ev[9], use_float=True)
            fl_vecs = [eval_compiled(cv, x_fl, use_frac=False) for cv in at_comp_vecs]
            fl_mxs = [eval_compiled(cm, x_fl, use_frac=False) if cm is not None else None for cm in at_comp_mxs]
            fl_mins = [fl_vecs[pi] if not at_is_blk[pi] else list(ev[4][at_home[pi]]) for pi in range(P_at)]
            fl_mmax = [fl_vecs[pi] if not at_is_blk[pi] else [fl_mxs[pi][i][0] for i in range(4)] for pi in range(P_at)]

            fl_cache = {}
            def get_fl_pb(ptup):
                if ptup not in fl_cache:
                    fl_cache[ptup] = build_at_group_pb(ptup, fenv, fl_vecs, fl_mxs, ev[4])
                return fl_cache[ptup]

            hits = []
            def try_register_p4(fam_at, p4_tup, do_d, do_p, do_u):
                flds = [get_fl_pb(pt) for pt in p4_tup]
                for want_sub in fenv['check_part_fast'](fam_at, flds, do_direct=do_d, do_pr2=do_p, do_uf=do_u):
                    key_id = ('at', fam_at, p4_tup, want_sub)
                    if key_id not in move_cache:
                        z_ds = [build_at_group_pb(pt, zenv, z_at_vecs, z_at_mxs, lin_mmin) for pt in p4_tup]
                        mv = get_move_aids(key_id, fam_at, z_ds, want_sub)
                    else:
                        mv = move_cache[key_id]
                    if mv is None or any(a in false_set for a in mv):
                        continue
                    if x_fr is not None and not all((a in true_set) or eval_atom_frac(a, x_fr) for a in mv):
                        continue
                    rem = [a for a in mv if a not in true_set]
                    hits.append(('atomic', rem, key_id))
                    return True
                return False

            EPS_BB = 1e-11
            V0_target = ev[0][0][0]
            rv10_target = ev[1][1][0]
            order = sorted(range(P_at), key=lambda pi: max(fl_vecs[pi]), reverse=True)
            rem_sum = [[0.0]*4 for _ in range(P_at + 1)]
            for idx in range(P_at - 1, -1, -1):
                vp = fl_vecs[order[idx]]
                for i in range(4): rem_sum[idx][i] = rem_sum[idx + 1][i] + vp[i]

            # 1. Exact 2^P bb_uf
            d_sel, h_sel, uf_nodes = [], [], [0]
            def bb_uf(idx, vd0, vd1, vd2, vd3, md1, md2, md3):
                if len(hits) >= 3 or uf_nodes[0] > 20000: return
                uf_nodes[0] += 1
                if vd0 + rem_sum[idx][0] + EPS_BB < V0_target: return
                rv1 = (vd1 - md1) if md1 < 1e8 else 0.0
                rv2 = (vd2 - md2) if md2 < 1e8 else 0.0
                rv3 = (vd3 - md3) if md3 < 1e8 else 0.0
                if 0.2 * (1.0 - vd1) + EPS_BB < rv1 or 0.2 * (1.0 - vd2) + EPS_BB < rv2 or 0.2 * (1.0 - vd3) + EPS_BB < rv3:
                    return
                if idx == P_at:
                    if not d_sel or len(h_sel) < 2: return
                    if frozenset(d_sel) == at_k_sets[0]: return
                    rvs, vds = (0.0, rv1, rv2, rv3), (vd0, vd1, vd2, vd3)
                    for u in (1, 2, 3):
                        vhu, rvu = 1.0 - vds[u], rvs[u]
                        t1 = t2 = 0.0
                        for pi in h_sel:
                            mx = fl_mmax[pi][u]
                            if mx > t1: t2 = t1; t1 = mx
                            elif mx > t2: t2 = mx
                            if at_is_blk[pi] and mx > t2:
                                b2 = min(fl_vecs[pi][u] - mx, mx)
                                if b2 > t2: t2 = b2
                        if (vhu - t1) / 3.0 + 1e-9 < rvu or (vhu - t1 - t2) + 1e-9 < rvu: return
                    dtup = tuple(sorted(d_sel))
                    h_by_k = [tuple(pi for pi in sorted(h_sel) if at_home[pi] == kk) for kk in range(4)]
                    h_parts = []
                    for kk, hk in enumerate(h_by_k):
                        if not hk: continue
                        if hk == tuple(sorted(at_k_sets[kk])): h_parts.append(hk)
                        else: h_parts.extend((pi,) for pi in hk)
                    try_register_p4('candD', tuple([dtup] + h_parts), False, False, True)
                    return
                pi = order[idx]; vp = fl_vecs[pi]; mp_v = fl_mins[pi]
                d_sel.append(pi)
                bb_uf(idx + 1, vd0 + vp[0], vd1 + vp[1], vd2 + vp[2], vd3 + vp[3], min(md1, mp_v[1]), min(md2, mp_v[2]), min(md3, mp_v[3]))
                d_sel.pop()
                h_sel.append(pi)
                bb_uf(idx + 1, vd0, vd1, vd2, vd3, md1, md2, md3)
                h_sel.pop()

            bb_uf(0, 0.0, 0.0, 0.0, 0.0, 1e9, 1e9, 1e9)
            if hits:
                return hits

            # 2. Exact 4^P bb_dir
            parts_bb = [[], [], [], []]
            cur_V = [[0.0]*4 for _ in range(4)]
            cur_min = [[1e9]*4 for _ in range(4)]
            cur_rv = [[0.0]*4 for _ in range(4)]
            bb_nodes = [0]
            b_orders = [tuple(sorted((0, 1, 2, 3), key=lambda b: (0 if b == at_home[pi] else 1, -fl_vecs[pi][b]))) for pi in range(P_at)]

            def bb_dir(idx):
                if len(hits) >= 3 or bb_nodes[0] > 60000: return
                bb_nodes[0] += 1
                rem = rem_sum[idx]
                if cur_V[0][0] + rem[0] + EPS_BB < V0_target: return
                for u in (1, 2, 3):
                    max_vu = cur_V[u][u] + rem[u] + EPS_BB
                    if any(b != u and max_vu < cur_rv[b][u] for b in range(4)): return
                if idx == P_at:
                    if not parts_bb[0]: return
                    for u in (1, 2, 3):
                        vuu = cur_V[u][u] + 1e-9
                        if any(b != u and vuu < cur_rv[b][u] for b in range(4)): return
                    if frozenset(parts_bb[0]) == at_k_sets[0]:
                        if any(cur_rv[u][0] > rv10_target + 1e-9 for u in (1, 2, 3)): return
                    p4 = tuple(tuple(sorted(p)) for p in parts_bb)
                    try_register_p4('at4', p4, True, False, False)
                    return
                pi = order[idx]; vp = fl_vecs[pi]; mp_v = fl_mins[pi]
                for b in b_orders[pi]:
                    old_v, old_m, old_r = cur_V[b][:], cur_min[b][:], cur_rv[b][:]
                    for i in range(4):
                        nv = old_v[i] + vp[i]
                        nm = mp_v[i] if mp_v[i] < old_m[i] else old_m[i]
                        cur_V[b][i] = nv; cur_min[b][i] = nm; cur_rv[b][i] = nv - nm
                    parts_bb[b].append(pi)
                    bb_dir(idx + 1)
                    parts_bb[b].pop()
                    cur_V[b], cur_min[b], cur_rv[b] = old_v, old_m, old_r
                    if len(hits) >= 3: return

            bb_dir(0)
            if hits:
                return hits

            # 3. Fast Hamming-1..2 PR-2 splits first (~10ms), then 1 macro-group PR-2 fallback!
            def gen_hamming_at(ds_list):
                seen_p = set()
                for d_h in ds_list:
                    if d_h > P_at: continue
                    for idxs in itertools.combinations(range(P_at), d_h):
                        opts = [[c for c in range(4) if c != at_home[i]] for i in idxs]
                        for dsts in itertools.product(*opts):
                            asgn = list(at_home)
                            for i, dst in zip(idxs, dsts): asgn[i] = dst
                            p4 = tuple(sorted(tuple(i for i in range(P_at) if asgn[i] == b) for b in range(4)))
                            if p4 not in seen_p:
                                seen_p.add(p4)
                                yield p4

            for p4 in gen_hamming_at((1, 2)):
                if try_register_p4('at4', p4, False, True, False):
                    return hits

            # Fast 3^P branch-and-bound for SeededPR2 splits (D_0, C_fix, M = C_big ⊔ C_sm):
            pr2_pts = [[], [], []]
            pV = [[0.0]*4 for _ in range(3)]
            pM = [[1e9]*4 for _ in range(3)]
            pR = [[0.0]*4 for _ in range(3)]
            pr2_nodes = [0]
            def bb_pr2(idx):
                if hits or pr2_nodes[0] > 25000: return
                pr2_nodes[0] += 1
                rem = rem_sum[idx]
                if pV[0][0] + rem[0] + EPS_BB < V0_target: return
                # At least one w in {1, 2, 3} must be viable as fixed agent on pV[1] with {u,v} on pV[2]:
                ok_any_w = False
                for w in (1, 2, 3):
                    if pV[1][w] + rem[w] + EPS_BB < pR[0][w]: continue
                    u, v = (2, 3) if w == 1 else ((1, 3) if w == 2 else (1, 2))
                    if 0.5 * (pV[2][v] + rem[v]) + EPS_BB >= max(pR[0][v], pR[1][v]) or 0.5 * (pV[2][u] + rem[u]) + EPS_BB >= max(pR[0][u], pR[1][u]):
                        ok_any_w = True; break
                if not ok_any_w: return
                if idx == P_at:
                    if not pr2_pts[0] or not pr2_pts[1] or not pr2_pts[2]: return
                    if len(pr2_pts[2]) == 1 and not at_is_blk[pr2_pts[2][0]]: return
                    if frozenset(pr2_pts[0]) == at_k_sets[0]: return
                    dtup = tuple(sorted(pr2_pts[0]))
                    ftup = tuple(sorted(pr2_pts[1]))
                    mtup = tuple(sorted(pr2_pts[2]))
                    if try_register_p4('at4', (dtup, ftup, mtup, ()), False, True, False):
                        return
                    if len(mtup) >= 2:
                        for p_sm in mtup[:2]:
                            mbig = tuple(x for x in mtup if x != p_sm)
                            if try_register_p4('at4', (dtup, ftup, mbig, (p_sm,)), False, True, False):
                                return
                    return
                pi = order[idx]; vp = fl_vecs[pi]; mp_v = fl_mins[pi]
                b_ord3 = (0, 2, 1) if at_home[pi] in (0, 1) else (1, 2, 0)
                for b in b_ord3:
                    ov, om, orv = pV[b][:], pM[b][:], pR[b][:]
                    for i in range(4):
                        nv = ov[i] + vp[i]
                        nm = mp_v[i] if mp_v[i] < om[i] else om[i]
                        pV[b][i] = nv; pM[b][i] = nm; pR[b][i] = nv - nm
                    pr2_pts[b].append(pi)
                    bb_pr2(idx + 1)
                    pr2_pts[b].pop()
                    pV[b], pM[b], pR[b] = ov, om, orv
                    if hits: return
            bb_pr2(0)
            if hits:
                return hits

            def gen_u4(groups):
                ng = len(groups); pts = [[], [], [], []]
                def rec(idx, mu):
                    if idx == ng:
                        yield tuple(tuple(x for g in p for x in g) for p in pts)
                        return
                    for s_i in range(min(4, mu + 1)):
                        pts[s_i].append(groups[idx])
                        yield from rec(idx + 1, max(mu, s_i + 1))
                        pts[s_i].pop()
                yield from rec(0, 0)

            if P_at <= 8:
                grp0 = [(i,) for i in range(P_at)]
            else:
                grp0 = []
                for k in range(4):
                    kp = [i for i in range(P_at) if at_home[i] == k]
                    if len(kp) <= 2: grp0.extend((i,) for i in kp)
                    else:
                        kps = sorted(kp, key=lambda pi: -fl_vecs[pi][0])
                        grp0.append((kps[0],)); grp0.append(tuple(kps[1:]))
            if len(grp0) <= 8:
                for p4 in gen_u4(grp0):
                    if try_register_p4('at4', p4, False, True, False):
                        return hits
            return hits

        lin_trees = [
            z3_tree_to_lin_tree(tree, var_idx_map, expr_memo)
            for tree in (V, rv, rv_ub_orig, rv_lbs_orig, mmin, mmax_ub_orig, items_in, cand_min_items, Ek_vars, Rk_vars)
        ]
        zenv = make_fast_env(ccs, rc_map, lin_trees[0], lin_trees[1], lin_trees[2], lin_trees[3], lin_trees[4], lin_trees[5],
                             lin_trees[6], item_guards, lin_trees[7], same_pairs_k, lin_trees[8], lin_trees[9], use_float=False)
        zenv['ONE'] = Lin({}, Fraction(1))
        zenv['ZERO'] = Lin({}, Fraction(0))
        lin_rv = lin_trees[1]
        lin_mmin = lin_trees[4]
        z_at_vecs = [z3_tree_to_lin_tree(x[2], var_idx_map, expr_memo) for x in atomic_pieces_z]
        z_at_mxs = [z3_tree_to_lin_tree(x[3], var_idx_map, expr_memo) if x[1] else None for x in atomic_pieces_z]
        z_parts_b1 = list(vl.iter_pure_partitions(zenv, ccs, lin_trees[6], item_guards, same_pairs_k, batch=1))
        z_parts_b2 = [None]

        atom_key_to_id = {}
        atom_z3 = []
        neg_atom_z3 = []
        atom_int_d = []
        atom_int_rhs = []
        atom_strict = []
        atom_row_fl = []
        atom_norm_fl = []
        root_true = set()
        root_false = set()

        # Remove duplicate earlier z_at_vecs/z_at_mxs (now Lin trees!) and handle Lin _cmp tuples in get_or_make_aid:
        def get_or_make_aid(lit):
            p = lit if isinstance(lit, tuple) else vl.parse_z3_ineq(lit, var_idx_map, expr_memo, lit_memo)
            if p[0] == 'CONST':
                return ('CONST', p[1])
            _, ckey, idict, irhs, istr = p
            aid = atom_key_to_id.get(ckey)
            if aid is None:
                aid = len(atom_z3)
                atom_key_to_id[ckey] = aid
                lhs_z3 = sum((z3.RealVal(cf) * col_vars[col] for col, cf in idict.items()), z3.RealVal(0))
                rhs_z3 = z3.RealVal(irhs)
                clit = (lhs_z3 > rhs_z3) if istr else (lhs_z3 >= rhs_z3)
                nlit = (lhs_z3 <= rhs_z3) if istr else (lhs_z3 < rhs_z3)
                atom_z3.append(clit)
                neg_atom_z3.append(nlit)
                atom_int_d.append(idict)
                atom_int_rhs.append(irhs)
                atom_strict.append(istr)
                rfl = np.zeros(D, dtype=np.float64)
                for col, cf in idict.items():
                    rfl[col] = float(cf)
                nrm = float(np.linalg.norm(rfl))
                atom_row_fl.append(rfl)
                atom_norm_fl.append(max(nrm, 1.0))
                # 100% sound root-truth check at ANY depth using clean root solver s_root!
                s_root.push(); s_root.add(nlit); imp_t = (s_root.check() == z3.unsat); s_root.pop()
                if imp_t:
                    root_true.add(aid)
                else:
                    s_root.push(); s_root.add(clit); imp_f = (s_root.check() == z3.unsat); s_root.pop()
                    if imp_f:
                        root_false.add(aid)
            return ('AID', aid)

        known_moves = []
        known_move_set = set()
        mv_to_key = {}
        move_full_aids = {}
        root_unit_chain = []
        root_kill_key = [None]
        def record_known_move(f_label, mv, key_id=None):
            if mv is not None:
                if key_id is not None and mv not in mv_to_key:
                    mv_to_key[mv] = key_id
                if mv not in known_move_set:
                    known_move_set.add(mv)
                    known_moves.append((f_label, mv))

        move_cache = {}
        def get_move_aids(key_id, fam_name, z_ds, want_sub):
            if key_id in move_cache:
                return move_cache[key_id]
            lits = emit_single_z3_move(fam_name, z_ds, want_sub, zenv, lin_rv)
            aids = []
            full_a = []
            seen = set()
            seen_f = set()
            for lit in lits:
                tp, val = get_or_make_aid(lit)
                if tp == 'CONST':
                    if not val:
                        move_cache[key_id] = None
                        return None
                    continue
                if val not in seen_f:
                    seen_f.add(val)
                    full_a.append(val)
                if val in root_false:
                    move_cache[key_id] = None
                    return None
                if val not in root_true and val not in seen:
                    seen.add(val)
                    aids.append(val)
            res = tuple(aids)
            move_full_aids[key_id] = tuple(full_a)
            move_cache[key_id] = res
            f_label = fam_name + ('_uf' if want_sub[0] == 'D_uf' else ('_pr2' if '_pr2' in want_sub[0] else ''))
            record_known_move(f_label, res, key_id)
            return res

        # Stage 1 root check (orig direct + Agent0_PR2 = 36 tiny moves, <4ms!):
        B0_z = zenv['B']
        root_units = 0
        s1_raw = []
        for _, lits in vl.emit_move_lits_for_part('orig', [B0_z[0], B0_z[1], B0_z[2], B0_z[3]], zenv, ccs, lin_rv, do_direct=True, do_pr2=False, do_uf=False):
            s1_raw.append(('orig', lits))
        for u, w1, w2 in itertools.permutations([1, 2, 3]):
            for Cw1, Cw2 in [(B0_z[2], B0_z[3]), (B0_z[3], B0_z[2])]:
                conds = [Cw1['V'][w1] >= ub for ub in Cw2['rv_ub'][w1]] + [Cw2['V'][w2] >= ub for ub in Cw1['rv_ub'][w2]]
                cands10 = B0_z[1]['cands'] + B0_z[0]['cands']
                VM10 = [B0_z[1]['V'][i] + B0_z[0]['V'][i] for i in range(4)]
                for w_ag, Cw in [(w1, Cw1), (w2, Cw2)]:
                    if len(cands10) >= 3:
                        for p1, p2 in itertools.combinations(cands10, 2):
                            conds.append(Cw['V'][w_ag] >= VM10[w_ag] - p1[w_ag] - p2[w_ag])
                    else:
                        for ub_b in B0_z[1]['rv_ub'][w_ag]: conds.append(Cw['V'][w_ag] >= ub_b + B0_z[0]['V'][w_ag])
                        for ub_s in B0_z[0]['rv_ub'][w_ag]: conds.append(Cw['V'][w_ag] >= B0_z[1]['V'][w_ag] + ub_s)
                u_fl = zenv['HALF'] * (B0_z[0]['V'][u] + B0_z[1]['V'][u])
                conds += [u_fl >= ub for ub in Cw1['rv_ub'][u]] + [u_fl >= ub for ub in Cw2['rv_ub'][u]]
                s1_raw.append(('ag0_pr2', conds))

        def make_export_meta():
            return {
                'ccs': list(ccs), 'rc_map': dict(rc_map), 'ep_map': dict(ep_map),
                'col_names': list(col_names),
                'pure_base_eqs': list(zip(pure_base_eqs, pure_base_eq_rhs)),
                'pure_base_ineqs': pure_base_ineqs,
                'atoms': list(zip(atom_int_d, atom_int_rhs, atom_strict)),
                'move_full_aids': move_full_aids,
                'root_unit_chain': list(root_unit_chain),
                'root_kill_key': root_kill_key[0],
            }
        export_meta[0] = make_export_meta

        s1_moves = []
        for idx_s1, (fam, lits) in enumerate(s1_raw):
            s1_key = ('s1', idx_s1, fam)
            aids = []
            full_a = []
            ok_m = True
            for lit in lits:
                tp, val = get_or_make_aid(lit)
                if tp == 'CONST':
                    if not val: ok_m = False; break
                    continue
                if val not in full_a:
                    full_a.append(val)
                if val in root_false: ok_m = False; break
                if val not in root_true and val not in aids: aids.append(val)
            if not ok_m: continue
            move_full_aids[s1_key] = tuple(full_a)
            if len(aids) == 0:
                root_kill_key[0] = s1_key
                root_unsat[0] = True
                in_root_setup[0] = False
                return
            if len(aids) == 1:
                a0 = aids[0]
                root_unit_chain.append((s1_key, a0))
                s.add(neg_atom_z3[a0])
                s_root.add(neg_atom_z3[a0])
                root_false.add(a0)
                base_parsed_ineqs.append(({c: -v for c, v in atom_int_d[a0].items()}, -atom_int_rhs[a0], not atom_strict[a0]))
                root_units += 1
            else:
                s1_moves.append((fam, tuple(aids)))
                record_known_move(fam, tuple(aids), s1_key)
        in_root_setup[0] = False
        if s.check() == z3.unsat:
            root_kill_key[0] = None
            root_unsat[0] = True
            return

        # Build Chebyshev base matrices
        n_eq = len(base_parsed_eqs)
        A_eq_cheb = np.zeros((n_eq, D + 1), dtype=np.float64)
        b_eq_cheb = np.zeros(n_eq, dtype=np.float64)
        for idx_r, (dd, rhs_f) in enumerate(base_parsed_eqs):
            for col, v in dd.items(): A_eq_cheb[idx_r, col] = float(v)
            b_eq_cheb[idx_r] = float(rhs_f)
        base_ub_rows = []
        for dd, irhs, _ in base_parsed_ineqs:
            row = np.zeros(D + 1, dtype=np.float64)
            nrm = math.sqrt(sum(float(v)*float(v) for v in dd.values()))
            for col, v in dd.items(): row[col] = -float(v)
            row[D] = nrm
            base_ub_rows.append((row, -float(irhs)))
        c_cheb = np.zeros(D + 1, dtype=np.float64); c_cheb[D] = -1.0
        bounds_cheb = [(0.0, 1.0)] * D + [(0.0, 0.25)]

        def make_cheb_row(aid, is_pos):
            row = np.zeros(D + 1, dtype=np.float64)
            if is_pos:
                row[:D] = -atom_row_fl[aid]; bv = -float(atom_int_rhs[aid])
            else:
                row[:D] = atom_row_fl[aid]; bv = float(atom_int_rhs[aid])
            row[D] = atom_norm_fl[aid]
            return (row, bv)

        def eval_atom_frac(aid, x_fr):
            tot = Fraction(0)
            for col, cf in atom_int_d[aid].items():
                tot += cf * x_fr[col]
            ir = atom_int_rhs[aid]
            return (tot > ir) if atom_strict[aid] else (tot >= ir)

        def atom_slack_fl(aid, x_fl):
            return float(np.dot(atom_row_fl[aid], x_fl) - atom_int_rhs[aid]) / atom_norm_fl[aid]

        np_atom_cache = [0, None, None, None]
        def scan_known_moves(x_fl, x_fr, true_set, false_set):
            na = len(atom_row_fl)
            if na == 0 or not known_moves:
                return []
            if np_atom_cache[0] != na:
                np_atom_cache[0] = na
                np_atom_cache[1] = np.array(atom_row_fl, dtype=np.float64)
                np_atom_cache[2] = np.array(atom_int_rhs, dtype=np.float64)
                np_atom_cache[3] = np.array(atom_norm_fl, dtype=np.float64)
            sl = (np_atom_cache[1] @ x_fl - np_atom_cache[2]) / np_atom_cache[3]
            ok_fl = sl > -1e-11
            out = []
            for f_lbl, mv in known_moves:
                if any(a in false_set for a in mv):
                    continue
                rem = [a for a in mv if a not in true_set]
                if not rem:
                    return [(f_lbl, [], mv_to_key.get(mv))]
                if all(ok_fl[a] for a in rem):
                    if x_fr is None or all(eval_atom_frac(a, x_fr) for a in rem):
                        min_sl = min(float(sl[a]) for a in rem)
                        out.append((len(rem), -min_sl, f_lbl, rem, mv_to_key.get(mv)))
            out.sort(key=lambda t: (t[0], t[1]))
            return [(f_lbl, rem, kid) for _, _, f_lbl, rem, kid in out[:6]]

        def scan_env_at_point(x_fl, x_fr, batch_idx, true_set, false_set):
            hits = []
            if batch_idx == 1:
                kh = scan_known_moves(x_fl, x_fr, true_set, false_set)
                max_rk0 = 12 if cur_extra[0] else 5
                for f_k, r_k, kid_k in kh[:3]:
                    if len(r_k) > max_rk0:
                        break
                    er_k = []
                    for a_k in r_k:
                        s.push(); s.add(neg_atom_z3[a_k]); imp_k = (s.check() == z3.unsat); s.pop()
                        if imp_k: true_set.add(a_k)
                        else: er_k.append(a_k)
                    hits.append((f_k, er_k, kid_k))
                    if len(er_k) <= 2:
                        return hits
                if hits and min(len(h[1]) for h in hits) <= 3:
                    return hits
            ev = [eval_compiled(ct, x_fl, use_frac=False) for ct in comp_trees]
            fenv = make_fast_env(ccs, rc_map, ev[0], ev[1], ev[2], ev[3], ev[4], ev[5],
                                 ev[6], item_guards, ev[7], same_pairs_k, ev[8], ev[9], use_float=True)

            z_parts = z_parts_b1 if batch_idx == 1 else z_parts_b2[0]
            candD_cnt = 0
            other_cnt = 0
            for p_idx, (fam, ds, do_d, do_p, do_u) in enumerate(vl.iter_pure_partitions(fenv, ccs, ev[6], item_guards, same_pairs_k, batch=batch_idx)):
                if fam == 'candD' and candD_cnt >= 3:
                    continue
                for want_sub in fenv['check_part_fast'](fam, ds, do_direct=do_d, do_pr2=do_p, do_uf=do_u):
                    _, z_ds, _, _, _ = z_parts[p_idx]
                    mv = get_move_aids((batch_idx, p_idx, want_sub), fam, z_ds, want_sub)
                    if mv is None or any(a in false_set for a in mv):
                        continue
                    if x_fr is not None and not all((a in true_set) or eval_atom_frac(a, x_fr) for a in mv):
                        continue
                    rem = [a for a in mv if a not in true_set]
                    f_label = fam + ('_uf' if want_sub[0] == 'D_uf' else ('_pr2' if '_pr2' in want_sub[0] else ''))
                    hits.append((f_label, rem, (batch_idx, p_idx, want_sub)))
                    if fam == 'candD':
                        candD_cnt += 1
                    else:
                        other_cnt += 1
                    if len(rem) <= 2:
                        return hits
                    break
                if other_cnt >= 4:
                    break
            return hits

        stats = {'nodes': 0, 'leaves': 0, 'units': root_units, 'max_d': 0, 'fb': 0}
        used_fams = set()

        def wrap_units(unit_chain, tn):
            for uk, ua in reversed(unit_chain):
                tn = ('UNIT', uk, ua, tn)
            return tn

        def lp_dfs(depth, true_set, false_set, extra_cheb, path_records):
            if depth > stats['max_d']:
                stats['max_d'] = depth
            local_true = set(true_set)
            local_false = set(false_set)
            local_cheb = list(extra_cheb)
            local_recs = list(path_records)
            unit_chain = []

            while True:
                if s.check() == z3.unsat:
                    stats['leaves'] += 1
                    return None, wrap_units(unit_chain, ('UNSAT',))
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

                x_ref_fl = x_z3_fl
                best_fam, best_rem, best_key = None, None, None
                hits = []

                if depth <= 7:
                    all_rows = base_ub_rows + local_cheb
                    A_ub_cur = np.array([r[0] for r in all_rows], dtype=np.float64)
                    b_ub_cur = np.array([r[1] for r in all_rows], dtype=np.float64)
                    res_lp = linprog(c_cheb, A_ub=A_ub_cur, b_ub=b_ub_cur,
                                     A_eq=(A_eq_cheb if n_eq > 0 else None),
                                     b_eq=(b_eq_cheb if n_eq > 0 else None),
                                     bounds=bounds_cheb, method='highs')
                    if res_lp.success and res_lp.x[D] > 1e-9:
                        x_c = res_lp.x[:D]
                        hits = scan_env_at_point(x_c, None, 1, local_true, local_false)
                        if hits:
                            x_ref_fl = x_c
                else:
                    # Ultra-fast 15-microsecond known_moves check before building full float env!
                    khits = scan_known_moves(x_z3_fl, x_frac, local_true, local_false)
                    max_rk = 10 if cur_extra[0] else 5
                    for fam_k, rem_k, kid_k in khits[:6]:
                        if len(rem_k) > max_rk:
                            break
                        er = []
                        for a in rem_k:
                            s.push(); s.add(neg_atom_z3[a]); imp = (s.check() == z3.unsat); s.pop()
                            if imp: local_true.add(a)
                            else: er.append(a)
                        if best_rem is None or len(er) < len(best_rem):
                            best_fam, best_rem, best_key = fam_k, er, kid_k
                            if len(best_rem) <= 2:
                                break
                    if best_rem is not None and len(best_rem) <= 3:
                        hits = [(best_fam, best_rem, best_key)]

                if not hits:
                    hits = scan_env_at_point(x_z3_fl, x_frac, 1, local_true, local_false)

                if not hits:
                    if z_parts_b2[0] is None:
                        z_parts_b2[0] = list(vl.iter_pure_partitions(zenv, ccs, lin_trees[6], item_guards, same_pairs_k, batch=2))
                    hits = scan_env_at_point(x_z3_fl, x_frac, 2, local_true, local_false)

                if not hits:
                    hits = scan_atomic_at_point(x_z3_fl, x_frac, local_true, local_false)

                if not hits:
                    # First: if any ck==3 bundle k_next (prefer k=0 first, then 2, 3) is still unrefined, refine it in pure LP on THIS leaf!
                    unref_ks = [kk for kk in (0, 2, 3) if ccs[kk] == 3 and rc_map.get(kk) is None]
                    if unref_ks:
                        kn = unref_ks[0]
                        all_recs = list(cur_extra[0]) + local_recs
                        ref_exports = []
                        for rc_n in (0, 1, 2):
                            ep_opts_n = vflat.BELL4_GE3 if rc_n == 0 else vflat.BELL4
                            for ep_n in ep_opts_n:
                                nr_map = dict(rc_map); nr_map[kn] = rc_n
                                ne_map = dict(ep_map); ne_map[kn] = ep_n
                                sub_exp = []
                                sub_msg = solve_fast_subcase(ccs, nr_map, ne_map, extra_ineqs=all_recs, runner_cache=runner_cache, export_out=sub_exp)
                                if sub_msg.startswith("sat:"):
                                    return f"REFINE_SAT kn={kn} rc={rc_n} ep={ep_n}: {sub_msg}", None
                                stats['leaves'] += int(sub_msg.split("leaves=")[1].split(",")[0])
                                stats['fb'] += int(sub_msg.split("fb=")[1].split(",")[0])
                                ref_exports.append(((rc_n, ep_n), sub_exp[0] if sub_exp else None))
                        used_fams.add(f'ref_{kn}')
                        return None, wrap_units(unit_chain, ('REFINE', kn, ref_exports))

                    # Check 2-way SplitCard(k, q) on any k with rc in (2, 22):
                    # Either |R_k| <= q (VR_k[a] - rks[c][a] <= (q-1)*rks[a][a] and VR_k[a] <= q*rks[a][a])
                    # OR |R_k| >= q+1 (VR_k[b] > (q+1)*mmin_k[b] and VR_k[b] - rks[c][b] > q*mmin_k[b])!
                    ev_cur = [eval_compiled(ct, x_z3_fl, use_frac=False) for ct in comp_trees]
                    for kk in (0, 1, 2, 3):
                        if ccs[kk] == 3 and rc_map.get(kk) in (2, 22):
                            vR_fl = ev_cur[9][kk]
                            mm_fl = ev_cur[4][kk]
                            rks_fl = [ev_cur[5][kk][a][-1] for a in range(4)]
                            # Upper bound on |R_k| from VR_k[b] > |R_k| * mmin_k[b] (and VR_k[b] - rks_b >= (|R_k|-1)*mmin_k[b]):
                            q_ub = min(int((vR_fl[b] - rks_fl[b]) / max(mm_fl[b], 1e-12)) + 1 for b in range(4))
                            q_lb = max(int(math.ceil(vR_fl[a] / max(rks_fl[a], 1e-12) - 1e-9)) for a in range(4))
                            min_q = 2 if rc_map.get(kk) == 2 else 4
                            q_split = max(min_q, min(q_ub, 200))
                            if q_ub < q_lb and q_split >= min_q:
                                # Build exact Lin atoms for |R_k| <= q_split vs |R_k| >= q_split + 1:
                                z_vR = lin_trees[9][kk]
                                z_mm = lin_trees[4][kk]
                                z_rks_diag = [lin_trees[5][kk][a][-1] for a in range(4)]
                                le_aids = []
                                ge_aids = []
                                for a_i in range(4):
                                    tp1, aid1 = get_or_make_aid(q_split * z_rks_diag[a_i] >= z_vR[a_i])
                                    if tp1 == 'AID': le_aids.append(aid1)
                                    tp2, aid2 = get_or_make_aid(z_vR[a_i] - z_rks_diag[a_i] > q_split * z_mm[a_i])
                                    if tp2 == 'AID': ge_aids.append(aid2)
                                # Verify both branches on s:
                                s.push()
                                for a_l in le_aids: s.add(atom_z3[a_l])
                                res_le, tn_le = lp_dfs(depth + 1, local_true | set(le_aids), local_false, local_cheb,
                                                       local_recs + [({col_names[c]: v for c, v in atom_int_d[a_l].items()}, atom_int_rhs[a_l], atom_strict[a_l], col_names) for a_l in le_aids])
                                s.pop()
                                if res_le is not None:
                                    return res_le, None
                                s.push()
                                for a_g in ge_aids: s.add(atom_z3[a_g])
                                res_ge, tn_ge = lp_dfs(depth + 1, local_true | set(ge_aids), local_false, local_cheb,
                                                       local_recs + [({col_names[c]: v for c, v in atom_int_d[a_g].items()}, atom_int_rhs[a_g], atom_strict[a_g], col_names) for a_g in ge_aids])
                                s.pop()
                                if res_ge is not None:
                                    return res_ge, None
                                used_fams.add(f'card_{kk}')
                                return None, wrap_units(unit_chain, ('SPLIT_CARD', kk, q_split, tuple(le_aids), tuple(ge_aids), tn_le, tn_ge))

                    rc2_ks = [kk for kk in (0, 1, 2, 3) if ccs[kk] == 3 and rc_map.get(kk) == 2]
                    if rc2_ks:
                        kn2 = rc2_ks[0]
                        all_recs = list(cur_extra[0]) + local_recs
                        ref2_exports = []
                        for rc_sub in (20, 21, 22):
                            nr_map = dict(rc_map); nr_map[kn2] = rc_sub
                            sub_exp = []
                            sub_msg = solve_fast_subcase(ccs, nr_map, ep_map, extra_ineqs=all_recs, runner_cache=runner_cache, export_out=sub_exp)
                            if sub_msg.startswith("sat:"):
                                return f"RC2_SAT kn={kn2} rc={rc_sub}: {sub_msg}", None
                            stats['leaves'] += int(sub_msg.split("leaves=")[1].split(",")[0])
                            stats['fb'] += int(sub_msg.split("fb=")[1].split(",")[0])
                            ref2_exports.append((rc_sub, sub_exp[0] if sub_exp else None))
                        used_fams.add(f'rc2_{kn2}')
                        return None, wrap_units(unit_chain, ('REFINE_RC2', kn2, ref2_exports))

                    stats['fb'] += 1
                    all_recs = list(cur_extra[0]) + local_recs
                    fb_msg = vl.discharge_tight_leaf_fallback(ccs, rc_map, ep_map, all_recs)
                    if ": sat " in fb_msg:
                        return f"LEAF_SAT ({fb_msg})", None
                    stats['leaves'] += 1
                    used_fams.add('leaf_fb')
                    return None, wrap_units(unit_chain, ('FALLBACK_LEAF',))

                if best_rem is None or len(best_rem) > 3:
                    hits.sort(key=lambda t: len(t[1]))
                    for fam, rem, kid_h in hits[:4]:
                        er = []
                        for a in rem:
                            s.push(); s.add(neg_atom_z3[a]); imp = (s.check() == z3.unsat); s.pop()
                            if imp: local_true.add(a)
                            else: er.append(a)
                        if best_rem is None or len(er) < len(best_rem):
                            best_fam, best_rem, best_key = fam, er, kid_h
                            if len(best_rem) <= 2:
                                break

                used_fams.add(best_fam)
                if len(best_rem) == 0:
                    stats['leaves'] += 1
                    return None, wrap_units(unit_chain, ('MOVE0', best_key))
                if len(best_rem) == 1:
                    a0 = best_rem[0]
                    unit_chain.append((best_key, a0))
                    s.add(neg_atom_z3[a0])
                    local_false.add(a0)
                    local_cheb.append(make_cheb_row(a0, False))
                    local_recs.append(({col_names[c]: -v for c, v in atom_int_d[a0].items()}, -atom_int_rhs[a0], not atom_strict[a0], col_names))
                    stats['units'] += 1
                    continue

                best_rem.sort(key=lambda a: atom_slack_fl(a, x_ref_fl), reverse=True)
                ch_trees = []
                for j, aj in enumerate(best_rem):
                    s.push()
                    ch_true = set(local_true)
                    ch_false = set(local_false)
                    ch_cheb = list(local_cheb)
                    ch_recs = list(local_recs)
                    for prev in best_rem[:j]:
                        s.add(atom_z3[prev])
                        ch_true.add(prev)
                        ch_cheb.append(make_cheb_row(prev, True))
                        ch_recs.append(({col_names[c]: v for c, v in atom_int_d[prev].items()}, atom_int_rhs[prev], atom_strict[prev], col_names))
                    s.add(neg_atom_z3[aj])
                    ch_false.add(aj)
                    ch_cheb.append(make_cheb_row(aj, False))
                    ch_recs.append(({col_names[c]: -v for c, v in atom_int_d[aj].items()}, -atom_int_rhs[aj], not atom_strict[aj], col_names))
                    res_ch, ch_tn = lp_dfs(depth + 1, ch_true, ch_false, ch_cheb, ch_recs)
                    s.pop()
                    if res_ch is not None:
                        return res_ch, None
                    ch_trees.append(ch_tn)
                return None, wrap_units(unit_chain, ('BRANCH', best_key, tuple(best_rem), tuple(ch_trees)))

        def execute_run(extra_ineqs):
            t_run = time.time()
            stats['nodes'] = 0; stats['leaves'] = 0; stats['units'] = root_units; stats['max_d'] = 0; stats['fb'] = 0
            used_fams.clear()
            cur_extra[0] = list(extra_ineqs) if extra_ineqs else []
            init_cheb = []
            if extra_ineqs:
                name_to_col = {nm: col for col, nm in enumerate(col_names)}
                for ndict, irhs, _, _ in extra_ineqs:
                    if all(vn in name_to_col for vn in ndict.keys()):
                        row = np.zeros(D + 1, dtype=np.float64)
                        nrm = math.sqrt(sum(float(v)*float(v) for v in ndict.values()))
                        for vn, v in ndict.items():
                            row[name_to_col[vn]] = -float(v)
                        row[D] = nrm
                        init_cheb.append((row, -float(irhs)))
            err, root_tn = lp_dfs(0, root_true, root_false, init_cheb, [])
            if err is not None:
                return f"sat: {err} ({time.time()-t_run:.2f}s)", None
            exp_d = export_meta[0]()
            exp_d['tree'] = root_tn
            return f"unsat [nodes={stats['nodes']}, leaves={stats['leaves']}, units={stats['units']}, max_d={stats['max_d']}, fb={stats['fb']}, fams={sorted(used_fams)}] ({time.time()-t_run:.2f}s)", exp_d

        run_fn[0] = execute_run

    cur_extra = [[]]

    def make_trivial_export(tag_tree):
        if export_meta[0] is not None:
            d = export_meta[0]()
            d['tree'] = tag_tree
            return d
        return {'ccs': list(ccs), 'rc_map': dict(rc_map), 'ep_map': dict(ep_map), 'pure_unsat': root_pure_unsat[0], 'tree': tag_tree}

    def run_with_extra(extra_ineqs=None, export_out=None):
        t0_call = time.time()
        if root_unsat[0]:
            if export_out is not None:
                export_out.append(make_trivial_export(('ROOT_UNSAT',)))
            return f"unsat [nodes=0, leaves=1, units=0, max_d=0, fb=0, fams=[]] ({time.time()-t0_call:.4f}s)"
        if extra_ineqs:
            s.push()
            add_extra_to_s(extra_ineqs)
            if s.check() == z3.unsat:
                s.pop()
                if export_out is not None:
                    export_out.append(make_trivial_export(('EXTRA_UNSAT',)))
                return f"unsat [nodes=0, leaves=1, units=0, max_d=0, fb=0, fams=[]] ({time.time()-t0_call:.4f}s)"
            if not compiled[0]:
                s.pop()
                pass
                compile_stage_b()
                compiled[0] = True
                if root_unsat[0]:
                    if export_out is not None:
                        export_out.append(make_trivial_export(('S1_ROOT_UNSAT',)))
                    return f"unsat [nodes=0, leaves=1, units=0, max_d=0, fb=0, fams=['orig']] ({time.time()-t0_call:.4f}s)"
                s.push()
                add_extra_to_s(extra_ineqs)
                if s.check() == z3.unsat:
                    s.pop()
                    if export_out is not None:
                        export_out.append(make_trivial_export(('S1_EXTRA_UNSAT',)))
                    return f"unsat [nodes=0, leaves=1, units=0, max_d=0, fb=0, fams=['orig']] ({time.time()-t0_call:.4f}s)"
            pass
            try:
                msg, exp_d = run_fn[0](extra_ineqs)
                if export_out is not None and exp_d is not None:
                    export_out.append(exp_d)
                return msg
            finally:
                pass
                s.pop()
        else:
            if not compiled[0]:
                pass
                compile_stage_b()
                compiled[0] = True
                if root_unsat[0]:
                    if export_out is not None:
                        export_out.append(make_trivial_export(('S1_ROOT_UNSAT',)))
                    return f"unsat [nodes=0, leaves=1, units=0, max_d=0, fb=0, fams=['orig']] ({time.time()-t0_call:.2f}s)"
            pass
            msg, exp_d = run_fn[0](None)
            if export_out is not None and exp_d is not None:
                export_out.append(exp_d)
            return msg

    return run_with_extra


def solve_fast_subcase(ccs, rc_map, ep_map, extra_ineqs=None, runner_cache=None, export_out=None):
    if runner_cache is None:
        runner_cache = {}
    ckey = (tuple(ccs), tuple(sorted(rc_map.items())), tuple(sorted(ep_map.items())))
    runner = runner_cache.get(ckey)
    if runner is None:
        runner = make_fast_subcase_runner(ccs, rc_map, ep_map, runner_cache)
        runner_cache[ckey] = runner
    return runner(extra_ineqs, export_out=export_out)


def _run_sub_task(args):
    ccs, idx_s, rc_map, ep_map = args
    exp_l = [] if os.environ.get("EXPORT_TREES") else None
    msg = solve_fast_subcase(ccs, rc_map, ep_map, export_out=exp_l)
    return idx_s, rc_map, ep_map, msg, (exp_l[0] if exp_l else None)


def solve_ccs(ccs, use_inner_pool=False):
    t_all = time.time()
    tasks = []
    idx_s = 0
    for rc1 in (0, 1, 2):
        ep1_opts = vflat.BELL4_GE3 if rc1 == 0 else vflat.BELL4
        for ep1 in ep1_opts:
            idx_s += 1
            tasks.append((ccs, idx_s, {1: rc1}, {1: ep1}))

    tot_nodes = 0; tot_leaves = 0; tot_fb = 0
    all_fams = set()

    exp_dir = os.environ.get("EXPORT_TREES")
    if exp_dir:
        os.makedirs(exp_dir, exist_ok=True)
        pkl_path = os.path.join(exp_dir, f"ccs_{ccs[0]}_{ccs[1]}_{ccs[2]}_{ccs[3]}.pkl")
        if os.environ.get("SKIP_DONE") and os.path.exists(pkl_path):
            return f"ccs={ccs}: unsat [cached {pkl_path}]"
    sub_exports = {}

    def consume(res_iter):
        nonlocal tot_nodes, tot_leaves, tot_fb
        for idx_cur, rc_map, ep_map, msg, exp_d in res_iter:
            if exp_d is not None:
                sub_exports[(rc_map[1], ep_map[1])] = exp_d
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
                print(f"  {ccs} #{idx_cur}/37 rc={rc_map} ep={ep_map} -> {msg}", flush=True)
        return None

    if use_inner_pool:
        with mp.Pool(2) as pool:
            err = consume(pool.imap_unordered(_run_sub_task, tasks, chunksize=1))
            if err is not None:
                return err
    else:
        err = consume(map(_run_sub_task, tasks))
        if err is not None:
            return err

    if exp_dir and len(sub_exports) == len(tasks):
        tmp_p = pkl_path + ".tmp"
        with open(tmp_p, "wb") as fp:
            pickle.dump({'ccs': list(ccs), 'subs': sub_exports}, fp, protocol=pickle.HIGHEST_PROTOCOL)
        os.replace(tmp_p, pkl_path)
    return f"ccs={ccs}: unsat [subs={len(tasks)}, nodes={tot_nodes}, leaves={tot_leaves}, fb={tot_fb}, fams={sorted(all_fams)}] ({time.time()-t_all:.2f}s)" 


if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] != '--all':
        cases = [[int(x) for x in arg.split(',')] for arg in sys.argv[1:]]
        if len(cases) == 1:
            print(solve_ccs(cases[0], use_inner_pool=True), flush=True)
        else:
            with mp.Pool(min(len(cases), 2)) as pool:
                for msg in pool.imap_unordered(solve_ccs, cases, chunksize=1):
                    print(msg, flush=True)
    else:
        all_ccs = [[c0, 3, c2, c3] for c0 in [1, 2, 3] for c2 in [0, 1, 2, 3] for c3 in range(c2 + 1)]
        with mp.Pool(2) as pool:
            for msg in pool.imap_unordered(solve_ccs, all_ccs, chunksize=1):
                print(msg, flush=True)
