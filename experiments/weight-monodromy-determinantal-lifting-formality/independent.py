#!/usr/bin/env python3
"""Independent exact rational verifier and negative-control suite for Theorems 1-4B.

Uses distinct algorithms and data structures from verify.py:
- Sparse dictionary linear maps and fraction-free integer Bareiss determinant
- Explicit tensor image filtration F^K(V^{tensor d}) = sum im(N^{r_1}) x ... x im(N^{r_d})
  with dynamically extracted E_alpha = V_{(alpha)} cap ker(N) and non-semisimple Frobenius, plus
  eigenvalue-vs-weight DSL separation check across 200 partitions
- Full Kulikov Type III K3 tetrahedron even-row sign-discrepancy negative control
  using pure integer signs (zero floating-point intermediates)
- Direct skew-symmetric matrix rank-parity verification and Theorem 3A matrix checks
  with dynamic weight-space extraction for both parities of w, plus dynamically computed
  Theorem 3B splitting with non-identity Bareiss Gram matrix, exact subspace intersection
  (including a sheared-basis test), and full-axiom weak-vs-strong negative controls
- Explicit untruncated E[t]-free Koszul dg-coalgebra P = (E[t] e_{-1} -> E[t] e_0) with
  direct E[t]-linearity and dg-coalgebra checks for k <= 4, convolution checked on both A_8
  and an odd-degree-N cdga, generic compute_theta_n across A_8, the alternative degree-[0,4]
  8-dim realization alt8, the quasi-isomorphic 14-dim Q^1 != 0 extension A_14, the 16-dim
  acyclic-WD_K-ideal extension A_16 (nontrivial Z^3 perturbations with tracked cancellation),
  A_8|_{Nr=0}, and H^*(A_8), plus a full-axiom 5-dim unital algebra E + I negative control

Runs cleanly with stdlib only under `python3 -E -B -O -W error` (zero bare asserts).
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math
from typing import Callable, Dict, List, Optional, Sequence, Tuple


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"Independent check failed: {msg}")


# ============================================================================
# Independent Sparse Linear Algebra & Fraction-Free Bareiss Determinant
# ============================================================================

SparseVec = Dict[int, Fraction]


def sv_clean(v: SparseVec) -> SparseVec:
    return {k: val for k, val in v.items() if val != 0}


def sv_add(a: SparseVec, b: SparseVec, scale_b: Fraction = Fraction(1)) -> SparseVec:
    out = dict(a)
    for k, val in b.items():
        nv = out.get(k, Fraction(0)) + scale_b * val
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def sv_scale(c: Fraction, v: SparseVec) -> SparseVec:
    if c == 0:
        return {}
    return {k: c * val for k, val in v.items() if val != 0}


def bareiss_det_int(mat: Sequence[Sequence[int]]) -> int:
    n = len(mat)
    if n == 0:
        return 1
    m = [list(row) for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        if m[k][k] == 0:
            swap_row = None
            for i in range(k + 1, n):
                if m[i][k] != 0:
                    swap_row = i
                    break
            if swap_row is None:
                return 0
            m[k], m[swap_row] = m[swap_row], m[k]
            sign = -sign
        piv = m[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * piv - m[i][k] * m[k][j]) // prev_piv
        prev_piv = piv
    return sign * m[n - 1][n - 1]


def bareiss_det_frac(mat: Sequence[Sequence[Fraction]]) -> Fraction:
    n = len(mat)
    if n == 0:
        return Fraction(1)
    int_rows: List[List[int]] = []
    denom_prod = 1
    for row in mat:
        lcm_val = 1
        for x in row:
            lcm_val = math.lcm(lcm_val, x.denominator)
        denom_prod *= lcm_val
        int_rows.append([int(x * lcm_val) for x in row])
    return Fraction(bareiss_det_int(int_rows), denom_prod)


class SparseBasis:
    """Incremental echelon basis of sparse rational vectors (pivoted by lowest index)."""

    def __init__(self) -> None:
        self.pivots: Dict[int, SparseVec] = {}

    def reduce(self, v: SparseVec) -> SparseVec:
        cur = sv_clean(v)
        while cur:
            p = min(cur.keys())
            if p not in self.pivots:
                break
            cur = sv_add(cur, self.pivots[p], -cur[p])
        return cur

    def add(self, v: SparseVec) -> bool:
        rem = self.reduce(v)
        if not rem:
            return False
        p = min(rem.keys())
        inv = Fraction(1) / rem[p]
        self.pivots[p] = sv_scale(inv, rem)
        return True

    def contains(self, v: SparseVec) -> bool:
        return len(self.reduce(v)) == 0

    @property
    def dim(self) -> int:
        return len(self.pivots)


def apply_dense(mat: Sequence[Sequence[Fraction]], v: SparseVec) -> SparseVec:
    out: SparseVec = {}
    for col, val in v.items():
        for row_idx, row in enumerate(mat):
            entry = row[col]
            if entry != 0:
                nv = out.get(row_idx, Fraction(0)) + entry * val
                if nv == 0:
                    out.pop(row_idx, None)
                else:
                    out[row_idx] = nv
    return out


def mat_mul_dense(a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    r, k, c = len(a), len(b), len(b[0]) if b else 0
    out = [[Fraction(0)] * c for _ in range(r)]
    for i in range(r):
        for t in range(k):
            v = a[i][t]
            if v:
                for j in range(c):
                    if b[t][j]:
                        out[i][j] += v * b[t][j]
    return out


def mat_pow_dense(a: Sequence[Sequence[Fraction]], p: int) -> List[List[Fraction]]:
    n = len(a)
    res = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    base = [list(row) for row in a]
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul_dense(res, base)
        base = mat_mul_dense(base, base)
        e >>= 1
    return res


def mat_transpose(a: Sequence[Sequence[Fraction]]) -> List[List[Fraction]]:
    if not a:
        return []
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def sparse_rank_of_dense(mat: Sequence[Sequence[Fraction]]) -> int:
    sb = SparseBasis()
    if not mat:
        return 0
    cols = len(mat[0])
    for c in range(cols):
        sb.add({r: mat[r][c] for r in range(len(mat)) if mat[r][c] != 0})
    return sb.dim


def sparse_kernel_dense(mat: Sequence[Sequence[Fraction]]) -> List[SparseVec]:
    """Compute exact kernel basis of dense matrix via RREF on row-reduced copy."""
    if not mat:
        return []
    rows, cols = len(mat), len(mat[0])
    m = [list(row) for row in mat]
    pivots: List[int] = []
    r = 0
    for c in range(cols):
        if r >= rows:
            break
        piv = None
        for i in range(r, rows):
            if m[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        inv = Fraction(1) / m[r][c]
        m[r] = [x * inv for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                fac = m[i][c]
                m[i] = [m[i][j] - fac * m[r][j] for j in range(cols)]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    ker: List[SparseVec] = []
    for free in range(cols):
        if free in piv_set:
            continue
        vec: SparseVec = {free: Fraction(1)}
        for row_idx, pcol in enumerate(pivots):
            if m[row_idx][free] != 0:
                vec[pcol] = -m[row_idx][free]
        ker.append(sv_clean(vec))
    return ker


def sparse_image_dense(mat: Sequence[Sequence[Fraction]]) -> List[SparseVec]:
    sb = SparseBasis()
    vecs: List[SparseVec] = []
    if not mat:
        return vecs
    for c in range(len(mat[0])):
        col_v = {r: mat[r][c] for r in range(len(mat)) if mat[r][c] != 0}
        if sb.add(col_v):
            vecs.append(col_v)
    return vecs


def int_sign(exp: int) -> Fraction:
    """Exact integer power (-1)^exp as Fraction with zero float intermediate."""
    return Fraction(1 if (exp % 2 == 0) else -1)


def sparse_subspace_intersection(
    b1: Sequence[SparseVec], b2: Sequence[SparseVec], dim: int
) -> List[SparseVec]:
    """Exact intersection span(b1) cap span(b2) via kernel of [B1 | -B2]."""
    if not b1 or not b2:
        return []
    k1, k2 = len(b1), len(b2)
    mat = [[Fraction(0)] * (k1 + k2) for _ in range(dim)]
    for col, v in enumerate(b1):
        for r, val in v.items():
            mat[r][col] = val
    for col, v in enumerate(b2):
        for r, val in v.items():
            mat[r][k1 + col] = -val
    ker = sparse_kernel_dense(mat)
    sb = SparseBasis()
    out: List[SparseVec] = []
    for kv in ker:
        vec: SparseVec = {}
        for col in range(k1):
            c = kv.get(col, Fraction(0))
            if c != 0:
                vec = sv_add(vec, b1[col], c)
        vec = sv_clean(vec)
        if sb.add(vec):
            out.append(vec)
    return out


def gen_eig_sparse(phi: Sequence[Sequence[Fraction]], lam: Fraction) -> List[SparseVec]:
    n = len(phi)
    sh = [[phi[i][j] - (lam if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    return sparse_kernel_dense(mat_pow_dense(sh, n))


def exact_eig_sparse(phi: Sequence[Sequence[Fraction]], lam: Fraction) -> List[SparseVec]:
    n = len(phi)
    sh = [[phi[i][j] - (lam if i == j else Fraction(0)) for j in range(n)] for i in range(n)]
    return sparse_kernel_dense(sh)


def bareiss_charpoly_primitive_int(phi: Sequence[Sequence[Fraction]]) -> List[int]:
    """Compute the primitive integer characteristic polynomial det(xI - phi) = sum c_k x^k
    via Bareiss determinant evaluation at x = 0..d and exact Lagrange interpolation
    (algorithmically independent from Faddeev-LeVerrier in verify.py).
    """
    d = len(phi)
    vals: List[Fraction] = []
    for xv in range(d + 1):
        xf = Fraction(xv)
        shifted = [[(xf if i == j else Fraction(0)) - phi[i][j] for j in range(d)] for i in range(d)]
        vals.append(bareiss_det_frac(shifted))
    poly = [Fraction(0)] * (d + 1)
    for i in range(d + 1):
        yi = vals[i]
        if yi == 0:
            continue
        basis = [Fraction(1)]
        denom = Fraction(1)
        for j in range(d + 1):
            if j == i:
                continue
            denom *= Fraction(i - j)
            nxt = [Fraction(0)] * (len(basis) + 1)
            for k, ck in enumerate(basis):
                nxt[k] -= Fraction(j) * ck
                nxt[k + 1] += ck
            basis = nxt
        scale = yi / denom
        for k in range(d + 1):
            poly[k] += scale * basis[k]
    lcm_den = 1
    for c in poly:
        lcm_den = math.lcm(lcm_den, c.denominator)
    ipoly = [int(c * lcm_den) for c in poly]
    g = 0
    for c in ipoly:
        g = math.gcd(g, abs(c))
    if g > 1:
        ipoly = [c // g for c in ipoly]
    if ipoly[-1] < 0:
        ipoly = [-c for c in ipoly]
    return ipoly


def discover_eigs_weights(phi: Sequence[Sequence[Fraction]], q_sqrt_val: Fraction) -> List[Tuple[Fraction, int]]:
    """Dynamically discover ALL rational +/- q_sqrt^w eigenvalues of phi with ZERO fixed
    weight cutoff, deriving exact weight bounds directly from the rational-root theorem
    on the Bareiss-interpolated primitive integer characteristic polynomial.
    """
    dim = len(phi)
    if dim == 0:
        return []
    check(q_sqrt_val > 1, f"Expected q_sqrt > 1, got {q_sqrt_val}")
    ipoly = bareiss_charpoly_primitive_int(phi)
    check(ipoly[0] != 0, "Frobenius matrix is singular (eigenvalue 0)")
    p_num, p_den = q_sqrt_val.numerator, q_sqrt_val.denominator

    def val_int(n_val: int, base: int) -> int:
        n_abs = abs(n_val)
        v = 0
        while n_abs % base == 0:
            n_abs //= base
            v += 1
        return v

    w_max = val_int(ipoly[0], p_num)
    if p_den > 1:
        w_max = min(w_max, val_int(ipoly[-1], p_den))
    w_min = -val_int(ipoly[-1], p_num)
    if p_den > 1:
        w_min = max(w_min, -val_int(ipoly[0], p_den))

    def is_root_int(num: int, den: int) -> bool:
        acc = 0
        den_pow = 1
        for k in range(dim, -1, -1):
            acc = acc * num + ipoly[k] * den_pow
            den_pow *= den
        return acc == 0

    found: List[Tuple[Fraction, int]] = []
    total_mult = 0
    for w in range(w_min, w_max + 1):
        if w >= 0:
            num_abs, den_abs = p_num ** w, p_den ** w
        else:
            num_abs, den_abs = p_den ** (-w), p_num ** (-w)
        for sgn in (1, -1):
            if is_root_int(sgn * num_abs, den_abs):
                lam = Fraction(sgn * num_abs, den_abs)
                g = gen_eig_sparse(phi, lam)
                if g:
                    found.append((lam, w))
                    total_mult += len(g)
    check(total_mult == dim, f"Spectrum multiplicity mismatch: discovered {total_mult} != {dim}")
    return found


def solve_dense_linear(cols: Sequence[SparseVec], target: SparseVec, dim: int) -> List[Fraction]:
    """Solve sum_j c_j * cols[j] = target over Q via exact RREF on [cols | target]."""
    k = len(cols)
    aug = [[Fraction(0)] * (k + 1) for _ in range(dim)]
    for col, v in enumerate(cols):
        for r, val in v.items():
            aug[r][col] = val
    for r, val in target.items():
        aug[r][k] = val
    pivots: List[int] = []
    r = 0
    for c in range(k):
        if r >= dim:
            break
        piv = None
        for i in range(r, dim):
            if aug[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        aug[r], aug[piv] = aug[piv], aug[r]
        inv = Fraction(1) / aug[r][c]
        aug[r] = [x * inv for x in aug[r]]
        for i in range(dim):
            if i != r and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [aug[i][j] - fac * aug[r][j] for j in range(k + 1)]
        pivots.append(c)
        r += 1
    for i in range(r, dim):
        check(aug[i][k] == 0, "Linear system inconsistent")
    sol = [Fraction(0)] * k
    for row_idx, pcol in enumerate(pivots):
        sol[pcol] = aug[row_idx][k]
    return sol


# ============================================================================
# Suite T1: Explicit Tensor Image Filtration F^K(V^{tensor d}), Non-Semisimple phi,
#           Eigenvalue-vs-Weight Separation, and Full-Axiom Negative Control
# ============================================================================

def check_theorem1_independent() -> int:
    checks = 0

    # 1. Brute-force quadratic weight-excess identity (1.1) and eigenvalue-level vs weight-grouped
    #    DSL(m) across 200 chain partitions (tracking all 3 non-empty regimes so constant predicates fail)
    both_true = 0
    wt_only = 0
    both_false = 0
    for seed in range(200):
        x = seed * 37 + 11
        m = (x % 9) - 2
        num_chains = (x % 6) + 1
        chains: List[Tuple[int, int, int]] = []
        for _ in range(num_chains):
            x = (x * 73 + 19) % 1009
            w_j = (x % 9) - 2
            x = (x * 73 + 19) % 1009
            a_j = x % 6
            alpha_id = w_j * 2 + (x % 2)
            chains.append((alpha_id, w_j, a_j))
        lhs = sum(w_j + 2 * t - m for _, w_j, a_j in chains for t in range(a_j + 1))
        by_eig: Dict[int, List[Tuple[int, int]]] = {}
        by_wt: Dict[int, List[int]] = {}
        high_sum = 0
        for aid, w_j, a_j in chains:
            if w_j <= m:
                by_eig.setdefault(aid, []).append((w_j, a_j))
                by_wt.setdefault(w_j, []).append(a_j)
            else:
                high_sum += (a_j + 1) * (w_j + a_j - m)
        rhs = high_sum
        for items in by_eig.values():
            w_a = items[0][0]
            xs = [a_j - (m - w_a) for _, a_j in items]
            rhs += sum(xi * xi for xi in xs) + (m - w_a + 1) * sum(xs)
        check(lhs == rhs, f"Chain partition seed={seed}: {lhs} != {rhs}")
        dsl_eig = all(sum(a_j - (m - items[0][0]) for _, a_j in items) >= 0 for items in by_eig.values())
        dsl_wt = all(sum(a_j - (m - w_a) for a_j in a_list) >= 0 for w_a, a_list in by_wt.items())
        if dsl_eig:
            check(dsl_wt, f"Chain partition seed={seed}: eigenvalue DSL must imply weight DSL")
            check(lhs >= 0, f"Chain partition seed={seed}: DSL held but Delta_m < 0")
            # Independently compute gr^M_r weight distribution from chain lengths:
            # a chain of length a_j with bottom weight w_j contributes weights w_j + 2t in gr^M_{2t - a_j}
            gr_pure = all(
                (w_j + 2 * t) == m + (2 * t - a_j)
                for _, w_j, a_j in chains
                for t in range(a_j + 1)
            )
            check((lhs == 0) == gr_pure, f"Chain partition seed={seed}: equality purity mismatch")
            both_true += 1
        elif dsl_wt:
            wt_only += 1
        else:
            both_false += 1
    check(
        both_true > 0 and wt_only > 0 and both_false > 0 and (both_true + wt_only + both_false == 200),
        f"Degenerate DSL regime counts in 200-partition sweep: {(both_true, wt_only, both_false)}",
    )

    # Explicit eigenvalue-grouping vs weight-grouping comparison on canonical pair & same-eigenvalue control:
    def eval_dsl_grouped(m_val: int, ch_list: Sequence[Tuple[int, int, int]]) -> Tuple[bool, bool]:
        g_eig: Dict[Tuple[int, int], List[int]] = {}
        g_wt: Dict[int, List[int]] = {}
        for sgn, w_j, a_j in ch_list:
            if w_j <= m_val:
                g_eig.setdefault((sgn, w_j), []).append(a_j)
                g_wt.setdefault(w_j, []).append(a_j)
        ok_eig = all(sum(a - (m_val - w_j) for a in a_list) >= 0 for (_, w_j), a_list in g_eig.items())
        ok_wt = all(sum(a - (m_val - w_j) for a in a_list) >= 0 for w_j, a_list in g_wt.items())
        return ok_eig, ok_wt

    # Distinct eigenvalues (+1 and -1 in weight 0): weight-grouped holds, eigenvalue-grouped fails
    ok_eig_sep, ok_wt_sep = eval_dsl_grouped(2, [(+1, 0, 3), (-1, 0, 1)])
    check(ok_wt_sep and not ok_eig_sep, "Distinct-eigenvalue separation failed")
    # Same eigenvalue (+1 and +1 in weight 0): BOTH eigenvalue-grouped and weight-grouped hold
    ok_eig_same, ok_wt_same = eval_dsl_grouped(2, [(+1, 0, 3), (+1, 0, 1)])
    check(ok_wt_same and ok_eig_same, "Same-eigenvalue control failed")
    checks += 1

    # 2. Explicit tensor-space V^{tensor d} check with non-semisimple Frobenius phi and nontrivial
    #    bottom eigenvalue alpha = -2 (so alpha^d in {4, -8} != 1, distinguishing phi^{tensor d} from id),
    #    dynamically extracted E_alpha = V_{(alpha)} cap ker(N) and homogeneous top lifts,
    #    direct phi^{tensor d}(A_d(omega)) == alpha^d * A_d(omega) check, and explicit construction of
    #    F^K(V^{tensor d}) = sum_{r_1+...+r_d=K} im(N^{r_1}) x ... x im(N^{r_d})
    q = Fraction(4)
    alpha_t = Fraction(-2)
    for chain_lens in [(2, 1), (2, 1, 0), (1, 1, 1)]:
        d = len(chain_lens)
        dim = sum(a + 1 for a in chain_lens)
        n_mat = [[Fraction(0)] * dim for _ in range(dim)]
        phi_mat = [[Fraction(0)] * dim for _ in range(dim)]
        pos = 0
        chain_starts: List[int] = []
        for a in chain_lens:
            chain_starts.append(pos)
            for t in range(a + 1):
                phi_mat[pos + t][pos + t] = alpha_t * (q ** t)
                if t >= 1:
                    n_mat[pos + t - 1][pos + t] = Fraction(1)
            pos += a + 1
        # Couple chain 1 -> chain 0 to make phi genuinely non-semisimple (chain_lens[1] <= chain_lens[0])
        for t in range(chain_lens[1] + 1):
            phi_mat[chain_starts[0] + t][chain_starts[1] + t] = alpha_t * (q ** t)
        # Verify phi N = q^{-1} N phi AND phi genuinely non-semisimple
        lhs_wd = mat_mul_dense(phi_mat, n_mat)
        rhs_wd = [[(Fraction(1) / q) * x for x in row] for row in mat_mul_dense(n_mat, phi_mat)]
        check(lhs_wd == rhs_wd, f"Tensor test phi N != q^{{-1}} N phi for {chain_lens}")
        phi_ma = [[phi_mat[i][j] - (alpha_t if i == j else Fraction(0)) for j in range(dim)] for i in range(dim)]
        check(sparse_rank_of_dense(phi_ma) > sparse_rank_of_dense(mat_pow_dense(phi_ma, 2)), "phi unexpectedly semisimple")

        # Dynamically discover bottom eigenvalue on ker(N) and extract E_alpha = V_{(alpha)} cap ker(N)
        ker_n_t = sparse_kernel_dense(n_mat)
        eigs_t = discover_eigs_weights(phi_mat, Fraction(2))
        bot_eigs = [lam for lam, _ in eigs_t if sparse_subspace_intersection(gen_eig_sparse(phi_mat, lam), ker_n_t, dim)]
        check(bot_eigs == [alpha_t], f"Dynamic bottom eigenvalue mismatch: {bot_eigs} != {[alpha_t]}")
        alpha_disc = bot_eigs[0]
        e1_all = sparse_subspace_intersection(gen_eig_sparse(phi_mat, alpha_disc), ker_n_t, dim)
        check(len(e1_all) == d, f"Dynamic dim(E_alpha) = {len(e1_all)} != {d} for {chain_lens}")
        im_n_pow: Dict[int, List[SparseVec]] = {}
        for r in range(max(dim, sum(chain_lens) + 2)):
            im_n_pow[r] = sparse_image_dense(mat_pow_dense(n_mat, r))

        chosen_bottoms: List[SparseVec] = []
        extracted_depths: List[int] = []
        sb_e1 = SparseBasis()
        for r in range(dim - 1, -1, -1):
            filt_r = sparse_subspace_intersection(e1_all, im_n_pow[r], dim)
            for v in filt_r:
                if sb_e1.add(v):
                    chosen_bottoms.append(v)
                    extracted_depths.append(r)
        check(len(chosen_bottoms) == d, f"Incomplete dynamic depth filtration of E_alpha for {chain_lens}")
        check(sorted(extracted_depths) == sorted(chain_lens), f"Extracted depths {extracted_depths} != {chain_lens}")
        a_sum = sum(extracted_depths)

        # Dynamically solve for homogeneous top lifts u_j in V_{(alpha_disc * q^{a_j})} with N^{a_j}(u_j) = chosen_bottoms[j]
        chosen_tops: List[SparseVec] = []
        for b_vec, a_j in zip(chosen_bottoms, extracted_depths):
            gen_top = gen_eig_sparse(phi_mat, alpha_disc * (q ** a_j))
            n_aj = mat_pow_dense(n_mat, a_j)
            img_cols = [apply_dense(n_aj, g) for g in gen_top]
            coeffs = solve_dense_linear(img_cols, b_vec, dim)
            top_v: SparseVec = {}
            for c_val, g in zip(coeffs, gen_top):
                if c_val != 0:
                    top_v = sv_add(top_v, g, c_val)
            top_v = sv_clean(top_v)
            check(apply_dense(n_aj, top_v) == b_vec, f"Dynamic top lift failed for depth {a_j}")
            chosen_tops.append(top_v)

        def tensor_product_sparse(vecs: Sequence[SparseVec]) -> SparseVec:
            cur_v: SparseVec = {0: Fraction(1)}
            for fv in vecs:
                nxt_v: SparseVec = {}
                for code_a, va in cur_v.items():
                    for idx_b, vb in fv.items():
                        ncode = code_a * dim + idx_b
                        nv = nxt_v.get(ncode, Fraction(0)) + va * vb
                        if nv == 0:
                            nxt_v.pop(ncode, None)
                        else:
                            nxt_v[ncode] = nv
                cur_v = nxt_v
            return cur_v

        def antisymmetrize_sparse(vecs: Sequence[SparseVec]) -> SparseVec:
            out: SparseVec = {}
            for perm in itertools.permutations(range(d)):
                inv = sum(1 for i in range(d) for j in range(i + 1, d) if perm[i] > perm[j])
                sgn = int_sign(inv)
                tp = tensor_product_sparse([vecs[p] for p in perm])
                out = sv_add(out, tp, sgn)
            return sv_clean(out)

        def apply_n_tensor(vec: SparseVec) -> SparseVec:
            out: SparseVec = {}
            for code, coeff in vec.items():
                tup_list = []
                tmp = code
                for _ in range(d):
                    tup_list.append(tmp % dim)
                    tmp //= dim
                tup_list.reverse()
                for slot in range(d):
                    u = tup_list[slot]
                    for tgt in range(dim):
                        nc = n_mat[tgt][u]
                        if nc != 0:
                            nxt = tup_list[:]
                            nxt[slot] = tgt
                            ncode = 0
                            for val in nxt:
                                ncode = ncode * dim + val
                            nv = out.get(ncode, Fraction(0)) + coeff * nc
                            if nv == 0:
                                out.pop(ncode, None)
                            else:
                                out[ncode] = nv
            return out

        def apply_phi_tensor(vec: SparseVec) -> SparseVec:
            out: SparseVec = {}
            for code, coeff in vec.items():
                tup_list = []
                tmp = code
                for _ in range(d):
                    tup_list.append(tmp % dim)
                    tmp //= dim
                tup_list.reverse()
                factor_imgs = [apply_dense(phi_mat, {u: Fraction(1)}) for u in tup_list]
                out = sv_add(out, tensor_product_sparse(factor_imgs), coeff)
            return sv_clean(out)

        # Build A_d(omega) and A_d(top) directly from dynamically extracted vectors
        alt_bottom = antisymmetrize_sparse(chosen_bottoms)
        alt_top = antisymmetrize_sparse(chosen_tops)
        check(len(alt_bottom) > 0, f"Dynamic A_d(omega) vanished for {chain_lens}")
        # Exercise non-semisimple phi directly in V^{tensor d}: det(phi|_{E_alpha}) = alpha^d != 1
        phi_alt_bot = apply_phi_tensor(alt_bottom)
        check(phi_alt_bot != alt_bottom, f"phi^{{tensor d}}(A_d(omega)) unexpectedly fixed by identity")
        check(
            phi_alt_bot == sv_scale(alpha_disc ** d, alt_bottom),
            f"phi^{{tensor d}}(A_d(omega)) != alpha^d * A_d(omega) for {chain_lens}",
        )

        cur = dict(alt_top)
        for _ in range(a_sum):
            cur = apply_n_tensor(cur)
        multinom = Fraction(math.factorial(a_sum))
        for a in extracted_depths:
            multinom /= Fraction(math.factorial(a))
        check(cur == sv_scale(multinom, alt_bottom), f"Tensor multinomial failed for {chain_lens}")

        def build_tensor_filtration(k_filt: int) -> SparseBasis:
            sb = SparseBasis()
            def gen_tuples(rem: int, slots: int) -> List[Tuple[int, ...]]:
                if slots == 1:
                    return [(rem,)]
                res: List[Tuple[int, ...]] = []
                for first in range(rem + 1):
                    for tail in gen_tuples(rem - first, slots - 1):
                        res.append((first,) + tail)
                return res

            for r_tup in gen_tuples(k_filt, d):
                factor_bases = [im_n_pow[r] for r in r_tup]
                if any(len(fb) == 0 for fb in factor_bases):
                    continue
                for vec_tup in itertools.product(*factor_bases):
                    sb.add(tensor_product_sparse(vec_tup))
            return sb

        f_at = build_tensor_filtration(a_sum)
        f_above = build_tensor_filtration(a_sum + 1)
        check(f_at.contains(alt_bottom), f"A_d(omega) not in F^{{A_alpha}}(V^{{tensor d}}) for {chain_lens}")
        check(not f_above.contains(alt_bottom), f"A_d(omega) unexpectedly in F^{{A_alpha+1}} for {chain_lens}")
        checks += 1

    # 3. Full-axiom negative control for Theorem 1(3): spectral duality alone does not force W pure from V pure
    phi_v = [[Fraction(1), Fraction(0)], [Fraction(0), q]]
    n_v = [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
    phi_w = [[Fraction(1), Fraction(0)], [Fraction(0), q]]
    n_w = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    # Check WD relations phi N = q^{-1} N phi on BOTH V and W
    check(mat_mul_dense(phi_v, n_v) == [[(Fraction(1) / q) * x for x in row] for row in mat_mul_dense(n_v, phi_v)], "NegCtrl V failed WD relation")
    check(mat_mul_dense(phi_w, n_w) == [[(Fraction(1) / q) * x for x in row] for row in mat_mul_dense(n_w, phi_w)], "NegCtrl W failed WD relation")
    # Check V is monodromy-pure of weight 1 and W fails DSL(1) using dynamically discovered spectra
    eigs_nv = discover_eigs_weights(phi_v, Fraction(2))
    eigs_nw = discover_eigs_weights(phi_w, Fraction(2))
    ker_nv = sparse_kernel_dense(n_v)
    im_nv = sparse_image_dense(n_v)
    check(len(ker_nv) == 1 and len(im_nv) == 1, "NegCtrl V ker/im dimension mismatch")
    v_w0 = [lam for lam, w_l in eigs_nv if w_l == 0]
    check(
        len(v_w0) == 1 and apply_dense(phi_v, ker_nv[0]) == sv_scale(v_w0[0], ker_nv[0]),
        "NegCtrl V not pure of weight 1",
    )
    sb_im_nv = SparseBasis()
    sb_im_nv.add(im_nv[0])
    check(sb_im_nv.contains(ker_nv[0]), "NegCtrl V bottom not in im(N_V)")
    # Check spectral duality up to (-1) from dynamically discovered spectra (with multiplicities)
    spec_v = sorted(lam for lam, _ in eigs_nv for _ in gen_eig_sparse(phi_v, lam))
    spec_w = sorted(lam for lam, _ in eigs_nw for _ in gen_eig_sparse(phi_w, lam))
    check(spec_w == sorted([q / lam for lam in spec_v]), "Spectra not dual")
    # Check W fails DSL(1) at discovered weight 0: ker(N_W) cap W_{(lam_0)} != 0 while im(N_W) = 0
    ker_nw = sparse_kernel_dense(n_w)
    w_w0 = [lam for lam, w_l in eigs_nw if w_l == 0]
    check(len(w_w0) == 1, "NegCtrl W missing weight-0 eigenvalue")
    w_bot = sparse_subspace_intersection(gen_eig_sparse(phi_w, w_w0[0]), ker_nw, 2)
    check(len(w_bot) == 1 and sparse_rank_of_dense(n_w) == 0, "NegCtrl W did not fail DSL(1)")
    checks += 1
    return checks


# ============================================================================
# Suite T2: Tate-Twist Arithmetic (t' = n - i - p) & Full Kulikov K3
#           Even-Row Sign-Discrepancy Negative Control (Pure Integer Signs)
# ============================================================================

def check_theorem2_independent() -> int:
    checks = 0

    # 1. Verify eq. (2.1) degree & Tate-twist relations (twist -i, row weight w = b, t' = n - i - p)
    idx_cases = 0
    for n in range(0, 6):
        for p in range(-n, n + 1):
            for i in range(max(0, -p), n + 1):
                delta = n - 2 * i - p
                if delta < 0:
                    continue
                for b in range(2 * i, 2 * i + 2 * delta + 1):
                    idx_cases += 1
                    w = b
                    t_prime = n - i - p
                    check(t_prime == delta + i and t_prime >= 0, "t' = delta + i = n - i - p failed")
                    dual_deg = 2 * t_prime - w
                    check(dual_deg == 2 * delta - (b - 2 * i), "Dual cohomological degree mismatch")
                    check(0 <= dual_deg <= 2 * delta, "Dual degree out of bounds")
                    dual_wt = dual_deg - 2 * t_prime
                    check(dual_wt == -w, "Dual weight != -w")
                    m = p + b
                    if w <= m:
                        for d in (1, 2, 3):
                            m_big = d * (m + 2 * t_prime - w)
                            r_big = d * t_prime
                            check(m_big - 2 * r_big == d * (m - w) and m_big >= 2 * r_big, "M - 2R identity failed")
    check(idx_cases >= 196, f"Too few index cases checked in T2 #1: {idx_cases}")
    checks += 1

    # 2. Full Kulikov Type III K3 tetrahedron (4 copies of Bl_6(P^2), 6 edges, 4 faces) check on
    #    even rows b in {0, 2, 4} comparing:
    #      (a) Nakkajima (5.5.1): (-1)^{i+p} G + (-1)^i rho  -> self-adjoint (2.2) holds on every (p, b)
    #      (b) Inverted relative sign between G and rho on row b = 2 -> untwisted self-adjointness fails
    #      (c) Inverted relative sign + (-1)^p twisted pairing on row b = 2 -> duality restored
    #      (plus untwisted sign-inversion checks on rows b = 0, 4).
    #    Pure integer sign arithmetic via int_sign(exp).
    edges = list(itertools.combinations(range(4), 2))
    faces = list(itertools.combinations(range(4), 3))
    # Build incidence + H^2 restriction/Gysin blocks of Kulikov K3 tetrahedron
    # For row b = 2 (the richest row: E_1^{-1,2} dim 6 -> E_1^{0,2} dim 28+4=32 -> E_1^{1,2} dim 6):
    #   E_1^{-1, 2}: (i=1, 6 edges, H^0, dim 6)
    #   E_1^{0, 2}:  (i=0, 4 verts, H^2=Q^7 each, dim 28) + (i=1, 4 faces, H^0, dim 4) -> dim 32
    #   E_1^{1, 2}:  (i=0, 6 edges, H^2, dim 6)
    # Pairing on E_1^{0, 2}: diag(1, -1, -1, -1, -1, -1, -1) on each vertex (28x28) + I_4 on faces (4x4) -> 32x32
    p_02 = [[Fraction(0)] * 32 for _ in range(32)]
    for v in range(4):
        p_02[7 * v][7 * v] = Fraction(1)
        for a in range(1, 7):
            p_02[7 * v + a][7 * v + a] = Fraction(-1)
    for f in range(4):
        p_02[28 + f][28 + f] = Fraction(1)
    check(bareiss_det_frac(p_02) != 0, "Kulikov K3 P_{0,2} degenerate")

    # Build vertex-edge Gysin (28 x 6) and restriction (6 x 28), plus edge-face restriction (4 x 6) and Gysin (6 x 4)
    g_ev = [[Fraction(0)] * 6 for _ in range(28)]  # G: H^0(edge) -> H^2(vert), sends 1 -> inc * L_{e,v}
    r_ve = [[Fraction(0)] * 28 for _ in range(6)]  # rho: H^2(vert) -> H^2(edge), sends alpha -> inc * <alpha, L_{e,v}>
    for v in range(4):
        others = [u for u in range(4) if u != v]
        for slot, u in enumerate(others):
            e = (min(v, u), max(v, u))
            ej = edges.index(e)
            # Omitting position in e to get (v,): if e[0]==v omit pos 1 (sign -1), else omit pos 0 (sign +1)
            inc = int_sign(1 if e[0] == v else 0)
            # L_{e,v} = H - E_{2*slot+1} - E_{2*slot+2}
            g_ev[7 * v][ej] = inc * Fraction(1)
            g_ev[7 * v + 2 * slot + 1][ej] = inc * Fraction(-1)
            g_ev[7 * v + 2 * slot + 2][ej] = inc * Fraction(-1)
            # <H, L> = +1, <E_a, L> = +1 (since E_a^2 = -1 and coeff is -1)
            r_ve[ej][7 * v] = inc * Fraction(1)
            r_ve[ej][7 * v + 2 * slot + 1] = inc * Fraction(1)
            r_ve[ej][7 * v + 2 * slot + 2] = inc * Fraction(1)
    r_ef = [[Fraction(0)] * 6 for _ in range(4)]
    g_fe = [[Fraction(0)] * 4 for _ in range(6)]
    for fi, f in enumerate(faces):
        for pos in range(3):
            e = f[:pos] + f[pos + 1:]
            ej = edges.index(e)
            inc = int_sign(pos)
            r_ef[fi][ej] = inc
            g_fe[ej][fi] = inc

    for mode in ("nakkajima", "inverted_rel", "inverted_twisted"):
        rel = Fraction(1) if mode == "nakkajima" else Fraction(-1)
        # d_left: E_1^{-1,2} -> E_1^{0,2} (32 x 6)
        #   i=1, p=-1: G has sign (-1)^{1+(-1)} = +1; rho has sign (-1)^1 * rel = -rel
        d_left = [[g_ev[r][c] for c in range(6)] for r in range(28)] + [
            [-rel * r_ef[r][c] for c in range(6)] for r in range(4)
        ]
        # d_right: E_1^{0,2} -> E_1^{1,2} (6 x 32)
        #   verts (i=0, p=0): rho has sign (-1)^0 * rel = +rel
        #   faces (i=1, p=0): G has sign (-1)^{1+0} = -1
        d_right = [
            [rel * r_ve[ej][c] for c in range(28)] + [-g_fe[ej][fi] for fi in range(4)]
            for ej in range(6)
        ]
        # Verify d_right @ d_left == 0 in Nakkajima mode (true K3 d_1^2 = 0)
        if mode == "nakkajima":
            comp = mat_mul_dense(d_right, d_left)
            check(all(x == 0 for row in comp for x in row), "Kulikov K3 d_1^2 != 0 in independent.py")

        # Self-adjointness check (2.2): d_left^T @ P_{0,2} == p_scale * I_6 @ d_right
        # For inverted_twisted, twisting pairing by (-1)^p scales P_{-1,2} by int_sign(-1) = -1,
        # turning self-adjointness into d_left^T @ P_{0,2} == (-1) * d_right (exact match)
        p_scale = int_sign(-1) if mode == "inverted_twisted" else Fraction(1)
        lhs = mat_mul_dense(mat_transpose(d_left), p_02)
        rhs = [[p_scale * x for x in row] for row in d_right]
        eq_holds = (lhs == rhs)
        if mode == "inverted_rel":
            check(not eq_holds, "Negative control failed: inverted relative sign unexpectedly passed (2.2)")
        else:
            check(eq_holds, f"Mode {mode} failed Kulikov K3 row b=2 duality check")

    # Also build BOTH differentials independently from tetrahedron simplicial incidences on rows b = 0 and b = 4:
    # Row b=0: E_1^{0,0} (4 verts, H^0) --d_00 (rho, sgn +1)--> E_1^{1,0} (6 edges, H^0) --d_10 (rho, sgn +1)--> E_1^{2,0} (4 faces, H^0)
    # Row b=4: E_1^{-2,4} (4 faces, i=2, H^0) --d_m24 (G, sgn (-1)^0=+1)--> E_1^{-1,4} (6 edges, i=1, H^2) --d_m14 (G, sgn (-1)^0=+1)--> E_1^{0,4} (4 verts, i=0, H^4)
    # Build each matrix independently from oriented simplex boundary/coboundary incidences (NO transpose definition):
    d_00_nak = [[Fraction(0)] * 4 for _ in range(6)]
    for ej, e in enumerate(edges):
        # Restriction from vertex v to edge e = (v0, v1): omitting pos 0 gives v1 (+1), omitting pos 1 gives v0 (-1)
        d_00_nak[ej][e[1]] = Fraction(1)
        d_00_nak[ej][e[0]] = Fraction(-1)
    d_10_nak = [[Fraction(0)] * 6 for _ in range(4)]
    for fi, f in enumerate(faces):
        for pos in range(3):
            e_sub = f[:pos] + f[pos + 1:]
            d_10_nak[fi][edges.index(e_sub)] = int_sign(pos)
    # Verify d_1^2 = 0 on row b = 0 (simplicial coboundary delta^1 o delta^0 = 0)
    comp_b0 = mat_mul_dense(d_10_nak, d_00_nak)
    check(all(x == 0 for row in comp_b0 for x in row), "Kulikov K3 row b=0 d_1^2 != 0")

    # Build row b = 4 Gysin maps directly from codimension-1 inclusion signs in Nakkajima (5.5.1):
    # On E_1^{-2,4} (i=2, p=-2): G sign is (-1)^{2+(-2)} = +1; face f -> edge e_sub with incidence (-1)^{pos}
    d_m24_nak = [[Fraction(0)] * 4 for _ in range(6)]
    for fi, f in enumerate(faces):
        for pos in range(3):
            e_sub = f[:pos] + f[pos + 1:]
            d_m24_nak[edges.index(e_sub)][fi] = int_sign(pos)
    # On E_1^{-1,4} (i=1, p=-1): G sign is (-1)^{1+(-1)} = +1; edge e = (v0, v1) -> vertex v with incidence (-1)^{pos}
    d_m14_nak = [[Fraction(0)] * 6 for _ in range(4)]
    for ej, e in enumerate(edges):
        d_m14_nak[e[1]][ej] = Fraction(1)
        d_m14_nak[e[0]][ej] = Fraction(-1)
    # Verify d_1^2 = 0 on row b = 4 (simplicial boundary partial_1 o partial_2 = 0)
    comp_b4 = mat_mul_dense(d_m14_nak, d_m24_nak)
    check(all(x == 0 for row in comp_b4 for x in row), "Kulikov K3 row b=4 d_1^2 != 0")

    # Single-edge orientation negative control: setting both endpoints of edge 0 to +1 breaks d_1^2 = 0
    d_00_bad_orient = [row[:] for row in d_00_nak]
    d_00_bad_orient[0][edges[0][0]] = Fraction(1)
    comp_b0_bad = mat_mul_dense(d_10_nak, d_00_bad_orient)
    check(any(x != 0 for row in comp_b0_bad for x in row), "Orientation negative control failed to break d_1^2 = 0")

    # Verify Nakkajima self-adjointness (2.2) across BOTH outer-row dual pairs (d_00 vs d_m14, d_10 vs d_m24)
    check(mat_transpose(d_00_nak) == d_m14_nak, "Kulikov K3 rows b=0/4 (p=0 vs -1) self-adjointness failed")
    check(mat_transpose(d_10_nak) == d_m24_nak, "Kulikov K3 rows b=0/4 (p=1 vs -2) self-adjointness failed")
    # Negative control: inverting relative sign between rho (b=0) and G (b=4) breaks (2.2) on both pairs
    d_00_inv = [[-x for x in row] for row in d_00_nak]
    d_10_inv = [[-x for x in row] for row in d_10_nak]
    check(mat_transpose(d_00_inv) != d_m14_nak, "Kulikov K3 rows b=0/4 inverted-sign neg control (p=0) failed")
    check(mat_transpose(d_10_inv) != d_m24_nak, "Kulikov K3 rows b=0/4 inverted-sign neg control (p=1) failed")
    checks += 1
    return checks


# ============================================================================
# Suite T3A: Skew-Symmetric Matrix Rank Parity & Dynamic Minimal Matrices
# ============================================================================

def check_theorem3a_independent() -> int:
    """Independently verify:
    1. 105 structured/pseudo-random skew-symmetric matrices over Q across dims 1..7 have even rank,
       certified by exact kernel dimension + annihilator check (rank <= rk) and nonzero rk x rk
       Bareiss principal minor (rank >= rk), with nonzero (>= 80) and rank >= 4 (>= 40) guards.
    2. Direct matrix verification of beta(u,v) = B(N^k u, v) on V_{2m-w} extracted dynamically
       from the generalized eigenspace of phi for both parities:
       (m=2, w=0, dim=5, rank(beta)=1) and (m=2, w=1, dim=6, rank(beta)=2).
    """
    checks = 0

    # 1. Skew-symmetric matrix rank parity check across dims 1..7 (15 seeds each = 105 matrices)
    nonzero_skew_hits = 0
    high_rank_skew_hits = 0
    for n in range(1, 8):
        for seed in range(15):
            a = [[Fraction(0)] * n for _ in range(n)]
            x = seed * 53 + n * 17 + 3
            for i in range(n):
                for j in range(i + 1, n):
                    val = Fraction((x % 7) - 3)
                    a[i][j] = val
                    a[j][i] = -val
                    x = (x * 41 + 11) % 991
            rk = sparse_rank_of_dense(a)
            # Certify rank(a) <= rk via linearly independent kernel vectors and rank(a) >= rk via principal minor
            ker_a = sparse_kernel_dense(a)
            check(len(ker_a) + rk == n, f"Rank-nullity mismatch on skew dim {n}: rk={rk}, nullity={len(ker_a)}")
            sb_ker = SparseBasis()
            for kv in ker_a:
                check(sb_ker.add(kv), f"Dependent or zero kernel vector on skew dim {n}")
                check(len(apply_dense(a, kv)) == 0, f"Kernel vector not annihilated on skew dim {n}")
            if rk > 0:
                sb_rows = SparseBasis()
                piv_rows: List[int] = []
                for r_i in range(n):
                    row_sv = {c_j: a[r_i][c_j] for c_j in range(n) if a[r_i][c_j] != 0}
                    if sb_rows.add(row_sv):
                        piv_rows.append(r_i)
                check(len(piv_rows) == rk, f"Pivot row count {len(piv_rows)} != rk {rk}")
                sub_a = [[a[r_i][c_j] for c_j in piv_rows] for r_i in piv_rows]
                check(bareiss_det_frac(sub_a) != 0, f"Principal {rk}x{rk} minor vanished on skew dim {n}")
                nonzero_skew_hits += 1
            if rk >= 4:
                high_rank_skew_hits += 1
            check(rk % 2 == 0, f"Skew-symmetric matrix of dim {n} had odd rank {rk}")
    check(nonzero_skew_hits >= 80, f"Too few nonzero skew-symmetric test matrices: {nonzero_skew_hits}")
    check(high_rank_skew_hits >= 40, f"Too few rank >= 4 skew-symmetric test matrices: {high_rank_skew_hits}")
    checks += 1

    # 2. Independent matrix check of beta(u, v) = B(N^k u, v) on V_{2m-w} extracted DYNAMICALLY
    #    across ALL eigenvalues of weight 2m - w (no hardcoded eigenvalue/sign)
    q = Fraction(4)

    def extract_weight_space(phi: List[List[Fraction]], target_w: int) -> List[SparseVec]:
        eigs = discover_eigs_weights(phi, Fraction(2))
        sb = SparseBasis()
        vecs: List[SparseVec] = []
        for lam, w_l in eigs:
            if w_l == target_w:
                for v in gen_eig_sparse(phi, lam):
                    if sb.add(v):
                        vecs.append(v)
        return vecs

    def eval_beta_on_basis(
        n_pow: List[List[Fraction]], b_m: List[List[Fraction]], basis: List[SparseVec]
    ) -> List[List[Fraction]]:
        n_b = len(basis)
        d = len(b_m)
        mat = [[Fraction(0)] * n_b for _ in range(n_b)]
        for i, ui in enumerate(basis):
            nku = apply_dense(n_pow, ui)
            for j, vj in enumerate(basis):
                bvj = apply_dense(b_m, vj)
                mat[i][j] = sum((nku.get(r, Fraction(0)) * bvj.get(r, Fraction(0)) for r in range(d)), Fraction(0))
        return mat

    # Even w: (m=2, w=0, k=2, dim=5, q=4), top weight 2m-w = 4
    phi_e = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(4), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(16), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-16), Fraction(0), Fraction(16)],
    ]
    n_e = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]
    b_e = [
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
    ]
    check(mat_mul_dense(n_e, phi_e) == [[q * x for x in row] for row in mat_mul_dense(phi_e, n_e)], "Even-w WD failed")
    check(b_e == mat_transpose(b_e) and bareiss_det_frac(b_e) != 0, "Even-w B failed")
    check(mat_mul_dense(mat_transpose(phi_e), mat_mul_dense(b_e, phi_e)) == [[(q * q) * x for x in row] for row in b_e], "Even-w phi similitude failed")
    nb_e = mat_mul_dense(mat_transpose(n_e), b_e)
    bn_e = mat_mul_dense(b_e, n_e)
    check(all(nb_e[i][j] + bn_e[i][j] == 0 for i in range(5) for j in range(5)), "Even-w N anti-self-adjointness failed")
    v_top_e = extract_weight_space(phi_e, target_w=4)
    beta_e = eval_beta_on_basis(mat_pow_dense(n_e, 2), b_e, v_top_e)
    check(beta_e == mat_transpose(beta_e), "Even-w beta not symmetric ((-1)^0 = +1)")
    r_e = sparse_rank_of_dense(beta_e)
    check(r_e == 1 and len(v_top_e) == r_e + 1, "Even-w rank(beta) != 1 or dim V_{2m-w} != r+1")

    # Odd w: (m=2, w=1, k=1, dim=6, q=4), top weight 2m-w = 3
    phi_o = [
        [Fraction(2), Fraction(0), Fraction(2), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(8), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(2), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(8), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-8), Fraction(0), Fraction(8)],
    ]
    n_o = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]
    b_o = [[Fraction(0)] * 6 for _ in range(6)]
    for i in range(3):
        b_o[i][3 + i] = Fraction(1)
        b_o[3 + i][i] = Fraction(1)
    check(mat_mul_dense(n_o, phi_o) == [[q * x for x in row] for row in mat_mul_dense(phi_o, n_o)], "Odd-w WD failed")
    check(b_o == mat_transpose(b_o) and bareiss_det_frac(b_o) != 0, "Odd-w B failed")
    check(mat_mul_dense(mat_transpose(phi_o), mat_mul_dense(b_o, phi_o)) == [[(q * q) * x for x in row] for row in b_o], "Odd-w phi similitude failed")
    nb_o = mat_mul_dense(mat_transpose(n_o), b_o)
    bn_o = mat_mul_dense(b_o, n_o)
    check(all(nb_o[i][j] + bn_o[i][j] == 0 for i in range(6) for j in range(6)), "Odd-w N anti-self-adjointness failed")
    v_top_o = extract_weight_space(phi_o, target_w=3)
    beta_o = eval_beta_on_basis(n_o, b_o, v_top_o)
    check(beta_o == [[-x for x in row] for row in mat_transpose(beta_o)], "Odd-w beta not skew-symmetric ((-1)^1 = -1)")
    r_o = sparse_rank_of_dense(beta_o)
    check(r_o == 2 and len(v_top_o) == r_o + 1, "Odd-w rank(beta) != 2 or dim V_{2m-w} != r+1")
    checks += 1
    return checks


# ============================================================================
# Suite T3B: Dynamic Non-Identity Splitting + Full-Axiom Weak-vs-Strong Neg Controls
# ============================================================================

def check_theorem3b_independent() -> int:
    """Dynamically compute S_2, S_2^*, non-identity Gram matrix B|_{S_2 x S_2^*},
    orthogonal complement (S_2^*)^perp, and projection pi_V directly from matrices
    (verifying im(pi_V) = (S_2^*)^perp, ker(pi_V) = S_2, and SL_1^str(2) on V, W, (S_2^*)^perp),
    plus full-axiom negative controls on both even-w and odd-w Theorem 3A examples.
    """
    checks = 0
    q = Fraction(4)

    # 1. Build coupled 8-dim dual pair (V', W, B) with genuinely non-identity Gram matrix on S_2 x S_2^*
    phi_v = [[Fraction(0)] * 8 for _ in range(8)]
    n_v = [[Fraction(0)] * 8 for _ in range(8)]
    for base in (0, 3):
        phi_v[base][base] = Fraction(1)
        phi_v[base + 1][base + 1] = q
        phi_v[base + 2][base + 2] = q * q
        n_v[base][base + 1] = Fraction(1)
        n_v[base + 1][base + 2] = Fraction(1)
    phi_v[0][3] = Fraction(1)
    phi_v[1][4] = q
    phi_v[2][5] = q * q
    phi_v[6][6] = q
    phi_v[7][7] = q
    phi_v[6][7] = q

    phi_v_inv = [[Fraction(0)] * 8 for _ in range(8)]
    for base in (0, 3):
        phi_v_inv[base][base] = Fraction(1)
        phi_v_inv[base + 1][base + 1] = Fraction(1) / q
        phi_v_inv[base + 2][base + 2] = Fraction(1) / (q * q)
    phi_v_inv[0][3] = Fraction(-1)
    phi_v_inv[1][4] = Fraction(-1) / q
    phi_v_inv[2][5] = Fraction(-1) / (q * q)
    phi_v_inv[6][6] = Fraction(1) / q
    phi_v_inv[7][7] = Fraction(1) / q
    phi_v_inv[6][7] = Fraction(-1) / q
    id8 = [[Fraction(1 if i == j else 0) for j in range(8)] for i in range(8)]
    check(mat_mul_dense(phi_v, phi_v_inv) == id8, "phi_v_inv error")

    # Apply nontrivial basis change C on V AND a non-identity scaling/shearing D on W so Gram != I
    c_mat = [row[:] for row in id8]
    c_mat[0][6] = Fraction(2)
    c_mat[1][7] = Fraction(-3)
    c_mat[6][2] = Fraction(1)
    c_inv = [row[:] for row in id8]
    c_inv[0][6] = Fraction(-2)
    c_inv[1][7] = Fraction(3)
    c_inv[6][2] = Fraction(-1)
    c_inv[0][2] = Fraction(2)
    check(mat_mul_dense(c_mat, c_inv) == id8, "c_inv error")

    # Non-identity invertible matrix D on W (scales diagonal and adds shear)
    d_mat = [row[:] for row in id8]
    d_mat[0][0] = Fraction(2)
    d_mat[1][1] = Fraction(3)
    d_mat[0][3] = Fraction(5)
    d_inv = [row[:] for row in id8]
    d_inv[0][0] = Fraction(1, 2)
    d_inv[1][1] = Fraction(1, 3)
    d_inv[0][3] = Fraction(-5, 2)
    check(mat_mul_dense(d_mat, d_inv) == id8, "d_inv error")

    phi_vp = mat_mul_dense(c_mat, mat_mul_dense(phi_v, c_inv))
    n_vp = mat_mul_dense(c_mat, mat_mul_dense(n_v, c_inv))
    phi_w0 = [[q * q * phi_v_inv[j][i] for j in range(8)] for i in range(8)]
    n_w0 = [[-n_v[j][i] for j in range(8)] for i in range(8)]
    phi_wp = mat_mul_dense(d_mat, mat_mul_dense(phi_w0, d_inv))
    n_wp = mat_mul_dense(d_mat, mat_mul_dense(n_w0, d_inv))
    # Pairing B = (C^{-1})^T @ D^{-1}
    b_mat = mat_mul_dense(mat_transpose(c_inv), d_inv)

    check(
        mat_mul_dense(n_vp, phi_vp) == [[q * x for x in row] for row in mat_mul_dense(phi_vp, n_vp)],
        "Dual-pair V' failed WD relation N phi = q phi N",
    )
    check(
        mat_mul_dense(n_wp, phi_wp) == [[q * x for x in row] for row in mat_mul_dense(phi_wp, n_wp)],
        "Dual-pair W' failed WD relation N phi = q phi N",
    )
    check(mat_mul_dense(mat_transpose(phi_vp), mat_mul_dense(b_mat, phi_wp)) == [[q * q * x for x in row] for row in b_mat], "Dual-pair phi similitude failed")
    n_compat = [
        [mat_mul_dense(mat_transpose(n_vp), b_mat)[i][j] + mat_mul_dense(b_mat, n_wp)[i][j] for j in range(8)]
        for i in range(8)
    ]
    check(all(x == 0 for row in n_compat for x in row), "Dual-pair N anti-self-adjointness failed")
    check(bareiss_det_frac(b_mat) != 0, "B degenerate")

    # DYNAMICALLY compute S_2 from V'_4 and N_vp^r (r=0,1,2) using exact subspace intersection
    def check_sl1_strong_all(phi: List[List[Fraction]], n_op: List[List[Fraction]], m_val: int) -> bool:
        d_op = len(phi)
        eigs = discover_eigs_weights(phi, Fraction(2))
        ker_n = sparse_kernel_dense(n_op)
        for lam, w_l in eigs:
            if w_l > m_val:
                continue
            k = m_val - w_l
            soc_bot = sparse_subspace_intersection(exact_eig_sparse(phi, lam), ker_n, d_op)
            if not soc_bot:
                continue
            top_lam = lam * (q ** k)
            soc_top = exact_eig_sparse(phi, top_lam)
            nk_op = mat_pow_dense(n_op, k)
            im_sb = SparseBasis()
            for u in soc_top:
                im_sb.add(apply_dense(nk_op, u))
            for v in soc_bot:
                if not im_sb.contains(v):
                    return False
        return True

    def check_sl1_weak_all(phi: List[List[Fraction]], n_op: List[List[Fraction]], m_val: int) -> bool:
        d_op = len(phi)
        eigs = discover_eigs_weights(phi, Fraction(2))
        ker_n = sparse_kernel_dense(n_op)
        for lam, w_l in eigs:
            if w_l > m_val:
                continue
            k = m_val - w_l
            soc_bot = sparse_subspace_intersection(exact_eig_sparse(phi, lam), ker_n, d_op)
            if not soc_bot:
                continue
            nk_op = mat_pow_dense(n_op, k)
            im_sb = SparseBasis()
            for col in range(d_op):
                im_sb.add(apply_dense(nk_op, {col: Fraction(1)}))
            for v in soc_bot:
                if not im_sb.contains(v):
                    return False
        return True

    eigs_vp = discover_eigs_weights(phi_vp, Fraction(2))
    eigs_wp = discover_eigs_weights(phi_wp, Fraction(2))
    max_w_v = max(w for _, w in eigs_vp)
    max_w_w = max(w for _, w in eigs_wp)
    v_top = [v for lam, w in eigs_vp if w == max_w_v for v in gen_eig_sparse(phi_vp, lam)]
    w_top = [v for lam, w in eigs_wp if w == max_w_w for v in gen_eig_sparse(phi_wp, lam)]
    check(len(v_top) == 2 and len(w_top) == 2, "Dynamic top weight spaces wrong dim")

    s2_sb = SparseBasis()
    s2_vecs: List[SparseVec] = []
    for r in range(3):
        nr = mat_pow_dense(n_vp, r)
        for v in v_top:
            iv = apply_dense(nr, v)
            if s2_sb.add(iv):
                s2_vecs.append(iv)
    s2s_sb = SparseBasis()
    s2s_vecs: List[SparseVec] = []
    for r in range(3):
        nr = mat_pow_dense(n_wp, r)
        for w in w_top:
            iw = apply_dense(nr, w)
            if s2s_sb.add(iw):
                s2s_vecs.append(iw)
    check(len(s2_vecs) == 6 and len(s2s_vecs) == 6, "Dynamic S_2 or S_2^* dim != 6")

    # Compute Gram matrix B|_{S_2 x S_2^*} dynamically and verify it is NON-IDENTITY and NON-DEGENERATE
    gram_s2 = [
        [
            sum((s2_vecs[i].get(r, Fraction(0)) * b_mat[r][c] * s2s_vecs[j].get(c, Fraction(0)) for r in range(8) for c in range(8)), Fraction(0))
            for j in range(6)
        ]
        for i in range(6)
    ]
    id6 = [[Fraction(1 if i == j else 0) for j in range(6)] for i in range(6)]
    check(gram_s2 != id6, "Gram matrix unexpectedly trivial identity")
    check(bareiss_det_frac(gram_s2) != 0, "Dynamic S_2 x S_2^* Gram matrix degenerate")

    # Dynamically compute (S_2^*)^perp = {v : v^T B s* = 0 for all s* in S_2^*}
    eq_perp = [
        [sum((b_mat[r][c] * s_star.get(c, Fraction(0)) for c in range(8)), Fraction(0)) for r in range(8)]
        for s_star in s2s_vecs
    ]
    v_perp = sparse_kernel_dense(eq_perp)
    check(len(v_perp) == 2, "Dynamic (S_2^*)^perp dim != 2")

    # Build actual projection pi_V onto (S_2^*)^perp along S_2 by inverting basis matrix [s2_vecs | v_perp]
    basis_cols = s2_vecs + v_perp
    basis_mat = [[basis_cols[c].get(r, Fraction(0)) for c in range(8)] for r in range(8)]
    check(bareiss_det_frac(basis_mat) != 0, "V != S_2 + (S_2^*)^perp")
    aug = [basis_mat[r][:] + [Fraction(1 if r == c else 0) for c in range(8)] for r in range(8)]
    for col in range(8):
        piv = next(i for i in range(col, 8) if aug[i][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        aug[col] = [x * inv_p for x in aug[col]]
        for i in range(8):
            if i != col and aug[i][col] != 0:
                fac = aug[i][col]
                aug[i] = [aug[i][j] - fac * aug[col][j] for j in range(16)]
    basis_inv = [row[8:] for row in aug]
    proj_diag = [[Fraction(1 if (i == j and i >= 6) else 0) for j in range(8)] for i in range(8)]
    pi_vp = mat_mul_dense(basis_mat, mat_mul_dense(proj_diag, basis_inv))

    # Verify non-zero projection properties: pi_V^2 = pi_V, ker(pi_V) = S_2, im(pi_V) = (S_2^*)^perp, WD-equivariant
    check(mat_mul_dense(pi_vp, pi_vp) == pi_vp, "pi_V not idempotent")
    check(sparse_rank_of_dense(pi_vp) == 2, "pi_V wrong rank (zero map rejected)")
    for s in s2_vecs:
        check(len(apply_dense(pi_vp, s)) == 0, "S_2 not in ker(pi_V)")
    for vp in v_perp:
        check(apply_dense(pi_vp, vp) == vp, "(S_2^*)^perp not fixed by pi_V")
    check(mat_mul_dense(pi_vp, phi_vp) == mat_mul_dense(phi_vp, pi_vp), "pi_V does not commute with phi_V")
    check(mat_mul_dense(pi_vp, n_vp) == mat_mul_dense(n_vp, pi_vp), "pi_V does not commute with N_V")

    # Dynamically extract restricted operators (phi_perp, N_perp) on the 2-dim complement (S_2^*)^perp
    phi_in_basis = mat_mul_dense(basis_inv, mat_mul_dense(phi_vp, basis_mat))
    n_in_basis = mat_mul_dense(basis_inv, mat_mul_dense(n_vp, basis_mat))
    # Verify block-diagonal invariance of (S_2^*)^perp (indices 6, 7)
    for r in range(6):
        for c in (6, 7):
            check(phi_in_basis[r][c] == 0 and n_in_basis[r][c] == 0, "(S_2^*)^perp not WD-invariant")
    phi_perp = [[phi_in_basis[r][c] for c in (6, 7)] for r in (6, 7)]
    n_perp = [[n_in_basis[r][c] for c in (6, 7)] for r in (6, 7)]

    # Explicitly check SL_1^str(2) dynamically across ALL weights on V', W', AND (S_2^*)^perp
    check(check_sl1_strong_all(phi_vp, n_vp, 2), "V' failed SL_1^str(2)")
    check(check_sl1_strong_all(phi_wp, n_wp, 2), "W' failed SL_1^str(2)")
    check(check_sl1_strong_all(phi_perp, n_perp, 2), "(S_2^*)^perp failed inherited SL_1^str(2)")
    checks += 1

    # 2. Full-axiom negative controls: Theorem 3A even-w (m=2,w=0) and odd-w (m=2,w=1) examples
    #    Verify EVERY WD & polarization axiom and FULL-WEIGHT SL_1^weak(2) vs SL_1^str(2) failure
    def check_polarized_axioms(phi: List[List[Fraction]], n_m: List[List[Fraction]], b_m: List[List[Fraction]], m: int) -> None:
        d = len(phi)
        check(mat_mul_dense(n_m, phi) == [[q * x for x in row] for row in mat_mul_dense(phi, n_m)], "NegCtrl WD relation failed")
        sgn = int_sign(m)
        check(mat_transpose(b_m) == [[sgn * x for x in row] for row in b_m], "NegCtrl B symmetry failed")
        check(bareiss_det_frac(b_m) != 0, "NegCtrl B degenerate")
        qm = q ** m
        check(mat_mul_dense(mat_transpose(phi), mat_mul_dense(b_m, phi)) == [[qm * x for x in row] for row in b_m], "NegCtrl phi similitude failed")
        nb = mat_mul_dense(mat_transpose(n_m), b_m)
        bn = mat_mul_dense(b_m, n_m)
        check(all(nb[i][j] + bn[i][j] == 0 for i in range(d) for j in range(d)), "NegCtrl N anti-self-adjointness failed")

    # Even-w: m=2, w=0, dim=5
    phi_e = [
        [Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(4), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(16), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(-16), Fraction(0), Fraction(16)],
    ]
    n_e = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]
    b_e = [
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
    ]
    check_polarized_axioms(phi_e, n_e, b_e, m=2)
    check(check_sl1_weak_all(phi_e, n_e, 2), "Even-w failed full-weight SL_1^weak(2)")
    check(not check_sl1_strong_all(phi_e, n_e, 2), "Even-w negative control unexpectedly passed SL_1^str(2)")

    # Odd-w: m=2, w=1, dim=6
    phi_o = [
        [Fraction(2), Fraction(0), Fraction(2), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(8), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(2), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(8), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(2), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-8), Fraction(0), Fraction(8)],
    ]
    n_o = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]
    b_o = [[Fraction(0)] * 6 for _ in range(6)]
    for i in range(3):
        b_o[i][3 + i] = Fraction(1)
        b_o[3 + i][i] = Fraction(1)
    check_polarized_axioms(phi_o, n_o, b_o, m=2)
    check(check_sl1_weak_all(phi_o, n_o, 2), "Odd-w failed full-weight SL_1^weak(2)")
    check(not check_sl1_strong_all(phi_o, n_o, 2), "Odd-w negative control unexpectedly passed SL_1^str(2)")

    # Sheared-basis regression test for exact ker(phi - lam) cap ker(N) intersection:
    # Unsheared: phi = diag(1, 1/4, 1, 4, 16, 64), N: e_2 -> e_1, e_3 -> e_2, e_4 -> e_3, e_5 -> e_4.
    # Shear mixes e_0 (in ker N) and e_2 (not in ker N) into f_0 = e_0 + e_2, f_2 = -e_0 + e_2 so
    # neither basis vector of ker(phi_sh - 1) lies in ker(N), yet their sum/diff detects c_0 not in im(N^2).
    phi_sh0 = [[Fraction(0)] * 6 for _ in range(6)]
    for idx_s, val_s in enumerate([Fraction(1), Fraction(1, 4), Fraction(1), Fraction(4), Fraction(16), Fraction(64)]):
        phi_sh0[idx_s][idx_s] = val_s
    n_sh0 = [[Fraction(0)] * 6 for _ in range(6)]
    for idx_s in (1, 2, 3, 4):
        n_sh0[idx_s][idx_s + 1] = Fraction(1)
    sh_mat = [[Fraction(1 if i == j else 0) for j in range(6)] for i in range(6)]
    sh_mat[0][0], sh_mat[2][0] = Fraction(1), Fraction(1)
    sh_mat[0][2], sh_mat[2][2] = Fraction(-1), Fraction(1)
    sh_inv = [[Fraction(1 if i == j else 0) for j in range(6)] for i in range(6)]
    sh_inv[0][0], sh_inv[0][2] = Fraction(1, 2), Fraction(1, 2)
    sh_inv[2][0], sh_inv[2][2] = Fraction(-1, 2), Fraction(1, 2)
    phi_sh = mat_mul_dense(sh_inv, mat_mul_dense(phi_sh0, sh_mat))
    n_sh = mat_mul_dense(sh_inv, mat_mul_dense(n_sh0, sh_mat))
    check(mat_mul_dense(n_sh, phi_sh) == [[q * x for x in row] for row in mat_mul_dense(phi_sh, n_sh)], "Sheared WD relation failed")
    naive_filter = [v for v in exact_eig_sparse(phi_sh, Fraction(1)) if len(apply_dense(n_sh, v)) == 0]
    check(len(naive_filter) == 0, "Sheared basis failed to defeat naive basis-vector filter")
    true_inter = sparse_subspace_intersection(exact_eig_sparse(phi_sh, Fraction(1)), sparse_kernel_dense(n_sh), 6)
    check(len(true_inter) == 1, "Exact intersection missed ker(phi-1) cap ker(N) on sheared basis")
    check(not check_sl1_weak_all(phi_sh, n_sh, 2), "Sheared rep unexpectedly passed SL_1^weak(2)")
    check(not check_sl1_strong_all(phi_sh, n_sh, 2), "Sheared rep unexpectedly passed SL_1^str(2)")
    checks += 1
    return checks


# ============================================================================
# Suite T4: Untruncated Free E[t] dg-Coalgebra P = (E[t] e_{-1} -> E[t] e_0),
#           Odd-Degree-N Sign Check, Full General (4.2)-(4.3) with Q^1 != 0,
#           Full-Axiom Alternative 8-Dim Deg-[0,4] Realization, and Neg Controls
# ============================================================================

def a8_ops(nr_coeff: Fraction = Fraction(1)):
    degs = [0, 2, 2, 3, 4, 4, 4, 5]

    def mul(u: SparseVec, v: SparseVec) -> SparseVec:
        out: SparseVec = {}
        for i, ui in u.items():
            for j, vj in v.items():
                p = ui * vj
                if i == 0:
                    out = sv_add(out, {j: p})
                elif j == 0:
                    out = sv_add(out, {i: p})
                elif (i, j) in ((1, 2), (2, 1)):
                    out = sv_add(out, {4: p})
                elif (i, j) in ((1, 3), (3, 1)):
                    out = sv_add(out, {7: p})
        return sv_clean(out)

    def d_op(u: SparseVec) -> SparseVec:
        out: SparseVec = {}
        if 3 in u:
            out = sv_add(out, {4: u[3]})
        if 5 in u:
            out = sv_add(out, {7: u[5]})
        return sv_clean(out)

    def n_op(u: SparseVec) -> SparseVec:
        if 5 in u and nr_coeff != 0:
            return sv_clean({6: nr_coeff * u[5]})
        return {}

    return degs, mul, d_op, n_op


def verify_sparse_wd_cdga_axioms(
    degs: Sequence[int],
    mul: Callable[[SparseVec, SparseVec], SparseVec],
    d_op: Callable[[SparseVec], SparseVec],
    n_op: Callable[[SparseVec], SparseVec],
    phi_vals: Sequence[Fraction],
    q: Fraction,
    label: str,
) -> None:
    """Verify full unital WD_K-cdga axioms (unit, phi invertibility, d^2=0, N nilpotent,
    dN=Nd, phi d = d phi, phi N = q^{-1} N phi, graded commutativity, associativity,
    d-Leibniz, N-derivation, phi-multiplicativity) on a sparse algebra with diagonal phi.
    """
    n = len(degs)
    check(n >= 1 and degs[0] == 0 and phi_vals[0] == Fraction(1), f"{label}: invalid unit")
    check(all(v != 0 for v in phi_vals), f"{label}: phi not invertible")

    def phi_op(u: SparseVec) -> SparseVec:
        return sv_clean({i: phi_vals[i] * val for i, val in u.items()})

    basis = [{i: Fraction(1)} for i in range(n)]
    check(len(d_op(basis[0])) == 0 and len(n_op(basis[0])) == 0, f"{label}: d(1) or N(1) != 0")
    for i in range(n):
        ei = basis[i]
        check(mul(basis[0], ei) == ei and mul(ei, basis[0]) == ei, f"{label}: unit failed on {i}")
        di = d_op(ei)
        ni = n_op(ei)
        check(len(d_op(di)) == 0, f"{label}: d^2 != 0 on {i}")
        # Nilpotency of N
        cur = ei
        for _ in range(n):
            cur = n_op(cur)
        check(len(cur) == 0, f"{label}: N not nilpotent on {i}")
        check(d_op(ni) == n_op(di), f"{label}: dN != Nd on {i}")
        check(phi_op(di) == d_op(phi_op(ei)), f"{label}: phi d != d phi on {i}")
        check(phi_op(ni) == sv_scale(Fraction(1) / q, n_op(phi_op(ei))), f"{label}: phi N != q^{-1} N phi on {i}")
        for k in di:
            check(degs[k] == degs[i] + 1, f"{label}: d degree error on {i}->{k}")
        for k in ni:
            check(degs[k] == degs[i], f"{label}: N degree error on {i}->{k}")
        for j in range(n):
            ej = basis[j]
            ij = mul(ei, ej)
            ji = mul(ej, ei)
            check(ij == sv_scale(int_sign(degs[i] * degs[j]), ji), f"{label}: graded comm failed on ({i},{j})")
            for k in ij:
                check(degs[k] == degs[i] + degs[j], f"{label}: mult degree error on ({i},{j})->{k}")
            check(
                d_op(ij) == sv_add(mul(di, ej), mul(ei, d_op(ej)), int_sign(degs[i])),
                f"{label}: d-Leibniz failed on ({i},{j})",
            )
            check(
                n_op(ij) == sv_add(mul(ni, ej), mul(ei, n_op(ej))),
                f"{label}: N-derivation failed on ({i},{j})",
            )
            check(phi_op(ij) == mul(phi_op(ei), phi_op(ej)), f"{label}: phi-mult failed on ({i},{j})")
            for k in range(n):
                check(mul(ij, basis[k]) == mul(ei, mul(ej, basis[k])), f"{label}: assoc failed on ({i},{j},{k})")


def verify_explicit_dg_coalgebra_convolution() -> int:
    """Symbolically construct the untruncated free E[t] dg-coalgebra
    P = (E[t] e_{-1} --t--> E[t] e_0) with basis (gen, k) = t^k e_{gen} for all k >= 0.
    Directly verify d_P^2 = 0, counit, coassociativity, graded cocommutativity, and
    d_{P x P} o Delta = Delta o d_P on every basis element t^k e_g for k = 0..4,
    and compute convolution Hom_{E[t]}(P, A) directly from Delta
    on both A_8 and an auxiliary cdga A_odd with nonzero N in odd degree 1.
    """
    def d_p(elem: Tuple[int, int]) -> Dict[Tuple[int, int], Fraction]:
        gen, k = elem
        if gen == -1:
            return {(0, k + 1): Fraction(1)}
        return {}

    def eps_p(elem: Tuple[int, int]) -> Fraction:
        return Fraction(1) if elem == (0, 0) else Fraction(0)

    def delta_p(elem: Tuple[int, int]) -> Dict[Tuple[Tuple[int, int], Tuple[int, int]], Fraction]:
        """Exact untruncated comultiplication: Delta(t^k e_g) = (t x 1 + 1 x t)^k * Delta(e_g)."""
        gen, k = elem
        base = [((0, 0), (0, 0))] if gen == 0 else [((-1, 0), (0, 0)), ((0, 0), (-1, 0))]
        out: Dict[Tuple[Tuple[int, int], Tuple[int, int]], Fraction] = {}
        for j in range(k + 1):
            binom = Fraction(math.comb(k, j))
            for (g1, _), (g2, _) in base:
                pair = ((g1, j), (g2, k - j))
                out[pair] = out.get(pair, Fraction(0)) + binom
        return {pair: c for pair, c in out.items() if c != 0}

    # 1. Verify ALL dg-coalgebra axioms AND explicit E[t]-linearity on EVERY generator t^k e_g for g in {0, -1}, k in 0..4
    for gen in (0, -1):
        for k in range(5):
            elem = (gen, k)
            # Explicit E[t]-linearity of d_P: d_P(t * elem) == t * d_P(elem)
            dp_t = d_p((gen, k + 1))
            t_dp = {(g, j + 1): c for (g, j), c in d_p(elem).items()}
            check(dp_t == t_dp, f"d_P not E[t]-linear on {elem}")

            # Explicit E[t]-linearity of Delta_P: Delta_P(t * elem) == (t x 1 + 1 x t) * Delta_P(elem)
            del_t = delta_p((gen, k + 1))
            t_del: Dict[Tuple[Tuple[int, int], Tuple[int, int]], Fraction] = {}
            for ((g1, j1), (g2, j2)), c in delta_p(elem).items():
                k1 = ((g1, j1 + 1), (g2, j2))
                k2 = ((g1, j1), (g2, j2 + 1))
                t_del[k1] = t_del.get(k1, Fraction(0)) + c
                t_del[k2] = t_del.get(k2, Fraction(0)) + c
            t_del = {kk: vv for kk, vv in t_del.items() if vv != 0}
            check(del_t == t_del, f"Delta_P not E[t]-linear on {elem}")

            # d_P^2 = 0
            d2: Dict[Tuple[int, int], Fraction] = {}
            for dp, c in d_p(elem).items():
                for ddp, c2 in d_p(dp).items():
                    d2[ddp] = d2.get(ddp, Fraction(0)) + c * c2
            check(all(v == 0 for v in d2.values()), f"d_P^2 != 0 on {elem}")

            # Counit: (eps x id) o Delta = id = (id x eps) o Delta
            counit_l: Dict[Tuple[int, int], Fraction] = {}
            counit_r: Dict[Tuple[int, int], Fraction] = {}
            for (p1, p2), c in delta_p(elem).items():
                el = eps_p(p1) * c
                if el != 0:
                    counit_l[p2] = counit_l.get(p2, Fraction(0)) + el
                er = eps_p(p2) * c
                if er != 0:
                    counit_r[p1] = counit_r.get(p1, Fraction(0)) + er
            check(counit_l == {elem: Fraction(1)} and counit_r == {elem: Fraction(1)}, f"Counit failed on {elem}")

            # d_{P x P}(Delta(elem)) == Delta(d_P(elem)) with zero truncation
            lhs: Dict[Tuple[Tuple[int, int], Tuple[int, int]], Fraction] = {}
            for (p1, p2), c in delta_p(elem).items():
                for dp1, c1 in d_p(p1).items():
                    key = (dp1, p2)
                    lhs[key] = lhs.get(key, Fraction(0)) + c * c1
                sgn1 = int_sign(p1[0])
                for dp2, c2 in d_p(p2).items():
                    key = (p1, dp2)
                    lhs[key] = lhs.get(key, Fraction(0)) + sgn1 * c * c2
            lhs = {kk: vv for kk, vv in lhs.items() if vv != 0}
            rhs: Dict[Tuple[Tuple[int, int], Tuple[int, int]], Fraction] = {}
            for dp, c in d_p(elem).items():
                for pair, c2 in delta_p(dp).items():
                    rhs[pair] = rhs.get(pair, Fraction(0)) + c * c2
            rhs = {kk: vv for kk, vv in rhs.items() if vv != 0}
            check(lhs == rhs, f"dg-coalgebra compatibility failed on {elem}")

            # Graded cocommutativity: tau o Delta == Delta
            swapped = {
                (p2, p1): int_sign(p1[0] * p2[0]) * c for (p1, p2), c in delta_p(elem).items()
            }
            check(swapped == delta_p(elem), f"Cocommutativity failed on {elem}")

            # Coassociativity: (Delta x id) o Delta == (id x Delta) o Delta
            left_co: Dict[Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]], Fraction] = {}
            for (p1, p2), c in delta_p(elem).items():
                for (q1, q2), c1 in delta_p(p1).items():
                    key = (q1, q2, p2)
                    left_co[key] = left_co.get(key, Fraction(0)) + c * c1
            right_co: Dict[Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]], Fraction] = {}
            for (p1, p2), c in delta_p(elem).items():
                for (q2, q3), c2 in delta_p(p2).items():
                    key = (p1, q2, q3)
                    right_co[key] = right_co.get(key, Fraction(0)) + c * c2
            check(left_co == right_co, f"Coassociativity failed on {elem}")

    # 2. Evaluate Hom_{E[t]}(P, A) differential and convolution DIRECTLY from d_P and delta_p
    #    on BOTH A_8 AND an auxiliary full-axiom cdga A_odd with nonzero N in odd degree 1
    q = Fraction(4)

    def odd_ops():
        degs_o = [0, 1, 1, 2]

        def mul_o(u: SparseVec, v: SparseVec) -> SparseVec:
            out: SparseVec = {}
            for i, ui in u.items():
                for j, vj in v.items():
                    p = ui * vj
                    if i == 0:
                        out = sv_add(out, {j: p})
                    elif j == 0:
                        out = sv_add(out, {i: p})
                    elif (i, j) == (1, 2):
                        out = sv_add(out, {3: p})
                    elif (i, j) == (2, 1):
                        out = sv_add(out, {3: -p})
            return sv_clean(out)

        def d_o(u: SparseVec) -> SparseVec:
            return {}

        def n_o(u: SparseVec) -> SparseVec:
            return sv_clean({2: u[1]}) if 1 in u else {}

        return degs_o, mul_o, d_o, n_o

    degs_o, mul_o, d_o, n_o = odd_ops()
    verify_sparse_wd_cdga_axioms(degs_o, mul_o, d_o, n_o, [Fraction(1), q, Fraction(1), q], q, "A_odd")

    for cdga_name, ops in [("A_8", a8_ops(Fraction(1))), ("A_odd", (degs_o, mul_o, d_o, n_o))]:
        degs, mul, d_op, n_op = ops
        dim = len(degs)

        def eval_hom(f0: SparseVec, fm1: SparseVec, p_elem: Tuple[int, int]) -> SparseVec:
            gen, k = p_elem
            cur = f0 if gen == 0 else fm1
            for _ in range(k):
                cur = n_op(cur)
            return cur

        def hom_diff(deg_f: int, f0: SparseVec, fm1: SparseVec) -> Tuple[SparseVec, SparseVec]:
            sgn_f = int_sign(deg_f)
            out0 = d_op(eval_hom(f0, fm1, (0, 0)))
            for dp, c in d_p((0, 0)).items():
                out0 = sv_add(out0, eval_hom(f0, fm1, dp), -sgn_f * c)
            outm1 = d_op(eval_hom(f0, fm1, (-1, 0)))
            for dp, c in d_p((-1, 0)).items():
                outm1 = sv_add(outm1, eval_hom(f0, fm1, dp), -sgn_f * c)
            return sv_clean(out0), sv_clean(outm1)

        def hom_conv(
            deg_f: int, f0: SparseVec, fm1: SparseVec,
            deg_g: int, g0: SparseVec, gm1: SparseVec,
        ) -> Tuple[SparseVec, SparseVec]:
            res: List[SparseVec] = []
            for gen_elem in ((0, 0), (-1, 0)):
                acc: SparseVec = {}
                for (p1, p2), c in delta_p(gen_elem).items():
                    ksgn = int_sign(deg_g * p1[0])
                    term = mul(eval_hom(f0, fm1, p1), eval_hom(g0, gm1, p2))
                    acc = sv_add(acc, term, ksgn * c)
                res.append(sv_clean(acc))
            return res[0], res[1]

        basis_tot: List[Tuple[int, SparseVec, SparseVec]] = []
        for i in range(dim):
            basis_tot.append((degs[i], {i: Fraction(1)}, {}))
        for i in range(dim):
            basis_tot.append((degs[i] + 1, {}, {i: Fraction(-1)}))

        saw_odd_n_term = False
        for idx, (df, f0, fm1) in enumerate(basis_tot):
            df0, dfm1 = hom_diff(df, f0, fm1)
            a_in, b_in = f0, sv_scale(Fraction(-1), fm1)
            a_out, b_out = df0, sv_scale(Fraction(-1), dfm1)
            exp_a = d_op(a_in)
            exp_b = sv_add(d_op(b_in), n_op(a_in), int_sign(df))
            check(a_out == exp_a and b_out == exp_b, f"{cdga_name}: Hom_P diff != (4.1) at {idx}")
            if (df % 2 == 1) and len(n_op(a_in)) > 0:
                saw_odd_n_term = True
            d2_0, d2_m1 = hom_diff(df + 1, df0, dfm1)
            check(len(d2_0) == 0 and len(d2_m1) == 0, f"{cdga_name}: D^2 != 0 at {idx}")

            for jdx, (dg, g0, gm1) in enumerate(basis_tot):
                p0, pm1 = hom_conv(df, f0, fm1, dg, g0, gm1)
                a1, b1 = f0, sv_scale(Fraction(-1), fm1)
                a2, b2 = g0, sv_scale(Fraction(-1), gm1)
                pa, pb = p0, sv_scale(Fraction(-1), pm1)
                exp_pa = mul(a1, a2)
                exp_pb = sv_add(mul(a1, b2), mul(b1, a2), int_sign(dg))
                check(pa == exp_pa and pb == exp_pb, f"{cdga_name}: Hom_P conv != (4.1) on ({idx},{jdx})")
        if cdga_name == "A_odd":
            check(saw_odd_n_term, "A_odd did not exercise odd-degree N sign in (4.1)")
    return 1


def compute_theta_n_generic(
    mul: Callable[[SparseVec, SparseVec], SparseVec],
    d_op: Callable[[SparseVec], SparseVec],
    n_op: Callable[[SparseVec], SparseVec],
    solve_d1: Callable[[SparseVec], SparseVec],
    solve_d2: Callable[[SparseVec], SparseVec],
    solve_d3: Callable[[SparseVec], SparseVec],
    solve_d4: Callable[[SparseVec], SparseVec],
    project_h4: Callable[[SparseVec], Fraction],
    x1: SparseVec,
    x2: SparseVec,
    x3: SparseVec,
    p_pert: SparseVec,
    q_pert: SparseVec,
    h_pert: SparseVec,
    u_pert: Optional[SparseVec] = None,
    v_pert: Optional[SparseVec] = None,
    shift_tracker: Optional[Dict[str, int]] = None,
) -> Fraction:
    """Full general eq. (4.2)-(4.3) Theta_N evaluator for any cdga satisfying (H1)-(H3),
    including nonzero Q^1 lifts a_1, a_2, a_3, 3-cocycle perturbations of u and v,
    and all five terms of c in Theorem 4B(2).
    """
    check(len(d_op(x1)) == 0 and len(d_op(x2)) == 0 and len(d_op(x3)) == 0, "x_i not closed")
    a1 = solve_d1(n_op(x1))
    a2 = solve_d1(n_op(x2))
    a3 = solve_d1(n_op(x3))
    check(d_op(a1) == n_op(x1) and d_op(a2) == n_op(x2) and d_op(a3) == n_op(x3), "da_i != N(x_i)")
    u0 = solve_d3(mul(x1, x2))
    v0 = solve_d3(mul(x2, x3))
    u = sv_add(u0, u_pert or {})
    check(d_op(u) == mul(x1, x2), "du != x1 x2")
    v = sv_add(v0, v_pert or {})
    check(d_op(v) == mul(x2, x3), "dv != x2 x3")
    rhs_p0 = sv_add(sv_add(n_op(u0), mul(x1, a2), Fraction(-1)), mul(a1, x2), Fraction(-1))
    rhs_q0 = sv_add(sv_add(n_op(v0), mul(x2, a3), Fraction(-1)), mul(a2, x3), Fraction(-1))
    rhs_p = sv_add(sv_add(n_op(u), mul(x1, a2), Fraction(-1)), mul(a1, x2), Fraction(-1))
    rhs_q = sv_add(sv_add(n_op(v), mul(x2, a3), Fraction(-1)), mul(a2, x3), Fraction(-1))
    p = sv_add(solve_d2(rhs_p), p_pert)
    qp = sv_add(solve_d2(rhs_q), q_pert)
    check(d_op(p) == rhs_p, "dp != N(u) - x1 a2 - a1 x2")
    check(d_op(qp) == rhs_q, "dq' != N(v) - x2 a3 - a2 x3")
    rhs_h0 = sv_add(mul(x1, v0), mul(u0, x3), Fraction(-1))
    rhs_h = sv_add(mul(x1, v), mul(u, x3), Fraction(-1))
    h = sv_add(solve_d4(rhs_h), h_pert)
    check(d_op(h) == rhs_h, "dh != x1 v - u x3")
    if shift_tracker is not None:
        if rhs_p != rhs_p0:
            shift_tracker["p_shift"] = shift_tracker.get("p_shift", 0) + 1
        if rhs_q != rhs_q0:
            shift_tracker["q_shift"] = shift_tracker.get("q_shift", 0) + 1
        if rhs_h != rhs_h0:
            shift_tracker["h_shift"] = shift_tracker.get("h_shift", 0) + 1
        if n_op(h) != n_op(sv_add(solve_d4(rhs_h0), h_pert)):
            shift_tracker["nh_shift"] = shift_tracker.get("nh_shift", 0) + 1
    # Complete Formula (4.3): c = N(h) - x1*q' + p*x3 - a1*v - u*a3
    c = n_op(h)
    c = sv_add(c, mul(x1, qp), Fraction(-1))
    c = sv_add(c, mul(p, x3), Fraction(1))
    c = sv_add(c, mul(a1, v), Fraction(-1))
    c = sv_add(c, mul(u, a3), Fraction(-1))
    check(len(d_op(c)) == 0, "dc != 0")
    return project_h4(c)


def verify_cohomology_and_h1_h3_sparse(
    degs: Sequence[int],
    mul: Callable[[SparseVec, SparseVec], SparseVec],
    d_op: Callable[[SparseVec], SparseVec],
    n_op: Callable[[SparseVec], SparseVec],
    phi_vals: Sequence[Fraction],
    q: Fraction,
    expected_dims: Sequence[int],
    label: str,
) -> None:
    """Independently compute H^k = Z^k / B^k across degrees 0..max_deg, verifying:
    - Exact cohomology Betti dims == expected_dims (including H^1 = H^3 = 0)
    - N = 0 on H^k and Frobenius purity phi = q^{k/2} on H^k (even k)
    - Vanishing cup product H^2 * H^2 = 0 in H^4
    """
    n = len(degs)
    check(min(degs) >= 0, f"{label}: negative degree in degs")
    max_d = max(max(degs), len(expected_dims) - 1)
    check(max(degs) <= len(expected_dims) - 1, f"{label}: basis degree {max(degs)} exceeds expected_dims range {len(expected_dims) - 1}")
    d_mat = [[d_op({c: Fraction(1)}).get(r, Fraction(0)) for c in range(n)] for r in range(n)]
    ker_d = sparse_kernel_dense(d_mat)
    reps_by_deg: Dict[int, List[SparseVec]] = {}
    b_sb_by_deg: Dict[int, SparseBasis] = {}
    for dk in range(max_d + 1):
        deg_basis = [{i: Fraction(1)} for i in range(n) if degs[i] == dk]
        z_k = sparse_subspace_intersection(ker_d, deg_basis, n)
        b_sb = SparseBasis()
        for i in range(n):
            if degs[i] == dk - 1:
                b_sb.add(d_op({i: Fraction(1)}))
        b_sb_by_deg[dk] = b_sb
        reps_k: List[SparseVec] = []
        span_sb = SparseBasis()
        for p_vec in b_sb.pivots.values():
            span_sb.add(p_vec)
        for z in z_k:
            if span_sb.add(z):
                reps_k.append(z)
        exp_dim = expected_dims[dk] if dk < len(expected_dims) else 0
        check(len(reps_k) == exp_dim, f"{label}: dim H^{dk} = {len(reps_k)} != {exp_dim}")
        reps_by_deg[dk] = reps_k
        for v in reps_k:
            check(b_sb.contains(n_op(v)), f"{label}: N != 0 on H^{dk}")
            check(dk % 2 == 0, f"{label}: unexpected nonzero odd cohomology H^{dk}")
            exp_phi = q ** (dk // 2)
            phi_v = sv_clean({i: phi_vals[i] * val for i, val in v.items()})
            diff_v = sv_add(phi_v, v, -exp_phi)
            check(b_sb.contains(diff_v), f"{label}: H^{dk} failed Frobenius purity q^{dk // 2}")
    if 2 in reps_by_deg and 4 in b_sb_by_deg:
        for u in reps_by_deg[2]:
            for v in reps_by_deg[2]:
                check(b_sb_by_deg[4].contains(mul(u, v)), f"{label}: H^2 * H^2 != 0 in H^4")


def check_theorem4_independent() -> int:
    checks = 0
    q = Fraction(4)
    checks += verify_explicit_dg_coalgebra_convolution()

    # 2. Full (4.2)-(4.3) perturbation invariance & L_3 symmetries on:
    #    (a) A_8, (b) full-axiom alternative 8-dim deg-[0,4] realization alt8 (exercising -x1*q' and +p*x3),
    #    and (c) full-axiom 14-dim Q^1 != 0 extension A_14 (exercising nonzero a_i, -a1*v, and -u*a3)
    degs_a8, mul, d_op, n_op = a8_ops(Fraction(1))
    phi_a8 = [Fraction(1), q, q, q * q, q * q, q ** 3, q * q, q ** 3]
    verify_sparse_wd_cdga_axioms(degs_a8, mul, d_op, n_op, phi_a8, q, "A_8")
    verify_cohomology_and_h1_h3_sparse(degs_a8, mul, d_op, n_op, phi_a8, q, [1, 0, 2, 0, 1, 0], "A_8")
    basis_h2 = [{1: Fraction(1)}, {2: Fraction(1)}]
    perts_z2 = [{}, {1: Fraction(3), 2: Fraction(-5)}, {1: Fraction(-2), 2: Fraction(7)}]
    perts_z4 = [{}, {4: Fraction(11)}, {6: Fraction(-13)}, {4: Fraction(5), 6: Fraction(7)}]

    def solve_zero(_: SparseVec) -> SparseVec:
        return {}

    def solve_d3_a8(y4: SparseVec) -> SparseVec:
        return sv_clean({3: y4.get(4, Fraction(0))})

    def solve_d4_a8(y5: SparseVec) -> SparseVec:
        return sv_clean({5: y5.get(7, Fraction(0))})

    def proj_h4_a8(c4: SparseVec) -> Fraction:
        check(set(c4.keys()).issubset({4, 6}), f"c4 outside Z^4: {c4}")
        return c4.get(6, Fraction(0))

    theta_table: Dict[Tuple[int, int, int], Fraction] = {}
    for i1, i2, i3 in itertools.product((0, 1), repeat=3):
        vals = set()
        for pp in perts_z2:
            for qp in perts_z2:
                for hp in perts_z4:
                    vals.add(
                        compute_theta_n_generic(
                            mul, d_op, n_op, solve_zero, solve_zero, solve_d3_a8, solve_d4_a8, proj_h4_a8,
                            basis_h2[i1], basis_h2[i2], basis_h2[i3], pp, qp, hp,
                        )
                    )
        check(len(vals) == 1, f"Theta_N depended on lifts for {(i1, i2, i3)}: {vals}")
        theta_table[(i1, i2, i3)] = next(iter(vals))

    for i1, i2, i3 in itertools.product((0, 1), repeat=3):
        check(theta_table[(i1, i2, i3)] == -theta_table[(i3, i2, i1)], "Outer antisymmetry failed")
        cyc = theta_table[(i1, i2, i3)] + theta_table[(i2, i3, i1)] + theta_table[(i3, i1, i2)]
        check(cyc == 0, "Cyclic identity failed")
    check(
        theta_table[(0, 0, 1)] == Fraction(1)
        and theta_table[(1, 0, 0)] == Fraction(-1)
        and theta_table[(0, 1, 1)] == Fraction(0),
        "Wrong Theta_N(A_8) values",
    )

    # (b) Alternative 8-dim degree-[0,4] realization alt8 (Q^5 = 0, d^2 & d^3 nonzero):
    #     Basis: 0:1(d0,1), 1:x(d2,q), 2:y(d2,q), 3:z(d2,q), 4:a(d3,q), 5:v(d3,q^2), 6:b(d4,q^2), 7:e(d4,q^2)
    #     Nonzero positive products: xy=yx=b, xz=zx=e; dz=a, dv=b; Nv=a.
    degs_alt = [0, 2, 2, 2, 3, 3, 4, 4]
    phi_alt = [Fraction(1), q, q, q, q, q * q, q * q, q * q]

    def alt8_mul(u: SparseVec, v: SparseVec) -> SparseVec:
        out: SparseVec = {}
        for i, ui in u.items():
            for j, vj in v.items():
                p = ui * vj
                if i == 0:
                    out = sv_add(out, {j: p})
                elif j == 0:
                    out = sv_add(out, {i: p})
                elif (i, j) in ((1, 2), (2, 1)):
                    out = sv_add(out, {6: p})
                elif (i, j) in ((1, 3), (3, 1)):
                    out = sv_add(out, {7: p})
        return sv_clean(out)

    def alt8_d(u: SparseVec) -> SparseVec:
        out: SparseVec = {}
        if 3 in u:
            out = sv_add(out, {4: u[3]})
        if 5 in u:
            out = sv_add(out, {6: u[5]})
        return sv_clean(out)

    def alt8_n(u: SparseVec) -> SparseVec:
        return sv_clean({4: u[5]}) if 5 in u else {}

    # Full WD_K-cdga axiom check + exact cohomology dims (1,0,2,0,1) + monodromy-purity + H^2*H^2=0 on alt8
    verify_sparse_wd_cdga_axioms(degs_alt, alt8_mul, alt8_d, alt8_n, phi_alt, q, "alt8")
    verify_cohomology_and_h1_h3_sparse(degs_alt, alt8_mul, alt8_d, alt8_n, phi_alt, q, [1, 0, 2, 0, 1], "alt8")
    # Evaluate Theta_N(alt8) on ALL 8 basis triples across Z^2, Z^3 (u,v), and Z^4 perturbations (exercises -x1*q', +p*x3)
    def proj_h4_alt8(c4: SparseVec) -> Fraction:
        check(set(c4.keys()).issubset({6, 7}), f"alt8 c4 outside Z^4: {c4}")
        return c4.get(7, Fraction(0))

    alt_table: Dict[Tuple[int, int, int], Fraction] = {}
    alt_perts_z2 = [{}, {1: Fraction(2), 2: Fraction(-3)}, {1: Fraction(-1), 2: Fraction(4)}]
    alt_perts_z3 = [{}, {4: Fraction(5)}]
    alt_perts_z4 = [{}, {6: Fraction(3), 7: Fraction(-2)}]
    for i1, i2, i3 in itertools.product((0, 1), repeat=3):
        vals_alt = set()
        for pp_a in alt_perts_z2:
            for qp_a in alt_perts_z2:
                for hp_a in alt_perts_z4:
                    for up_a in alt_perts_z3:
                        for vp_a in alt_perts_z3:
                            vals_alt.add(
                                compute_theta_n_generic(
                                    alt8_mul, alt8_d, alt8_n,
                                    solve_zero,
                                    lambda y3: sv_clean({3: y3.get(4, Fraction(0))}),
                                    lambda y4: sv_clean({5: y4.get(6, Fraction(0))}),
                                    solve_zero,
                                    proj_h4_alt8,
                                    basis_h2[i1], basis_h2[i2], basis_h2[i3],
                                    pp_a, qp_a, hp_a,
                                    u_pert=up_a, v_pert=vp_a,
                                )
                            )
        check(len(vals_alt) == 1, f"alt8 Theta_N depended on lifts for {(i1, i2, i3)}: {vals_alt}")
        alt_table[(i1, i2, i3)] = next(iter(vals_alt))
    for i1, i2, i3 in itertools.product((0, 1), repeat=3):
        check(alt_table[(i1, i2, i3)] == -alt_table[(i3, i2, i1)], "alt8 outer antisymmetry failed")
        check(alt_table[(i1, i2, i3)] + alt_table[(i2, i3, i1)] + alt_table[(i3, i1, i2)] == 0, "alt8 cyclic failed")
    check(alt_table[(0, 0, 1)] == Fraction(-1) and alt_table[(1, 0, 0)] == Fraction(1), "alt8 wrong Theta_N values")

    # (c) Full-axiom 14-dim Q^1 != 0 extension A_14 of A_8 exercising nonzero a_i, -a1*v, -u*a3, and odd-odd v*a = -a*v:
    #     Basis 0..7 = A_8 (1, x, y, v, b, r, e, s)
    #     Basis 8..13 = acyclic WD_K-ideal:
    #       8:a(d1,1), 9:w(d2,1), 10:ay(d3,q), 11:wy(d4,q), 12:av(d4,q^2), 13:wv(d5,q^2)
    #     Additional products: a*y=y*a=ay, w*y=y*w=wy, a*v=av, v*a=-av (odd*odd), w*v=v*w=wv
    #     d: dv=b, dr=s, da=w, d(ay)=wy, d(av)=wv
    #     N: Nx=w, Nv=ay, Nb=wy, Nr=e+av, Ns=wv
    degs_14 = [0, 2, 2, 3, 4, 4, 4, 5, 1, 2, 3, 4, 4, 5]
    phi_14 = [
        Fraction(1), q, q, q * q, q * q, q ** 3, q * q, q ** 3,
        Fraction(1), Fraction(1), q, q, q * q, q * q,
    ]

    def a14_mul(u: SparseVec, v: SparseVec) -> SparseVec:
        out: SparseVec = {}
        for i, ui in u.items():
            for j, vj in v.items():
                p = ui * vj
                if i == 0:
                    out = sv_add(out, {j: p})
                elif j == 0:
                    out = sv_add(out, {i: p})
                elif (i, j) in ((1, 2), (2, 1)):
                    out = sv_add(out, {4: p})
                elif (i, j) in ((1, 3), (3, 1)):
                    out = sv_add(out, {7: p})
                elif (i, j) in ((8, 2), (2, 8)):
                    out = sv_add(out, {10: p})
                elif (i, j) in ((9, 2), (2, 9)):
                    out = sv_add(out, {11: p})
                elif (i, j) == (8, 3):
                    out = sv_add(out, {12: p})
                elif (i, j) == (3, 8):
                    out = sv_add(out, {12: -p})
                elif (i, j) in ((9, 3), (3, 9)):
                    out = sv_add(out, {13: p})
        return sv_clean(out)

    def a14_d(u: SparseVec) -> SparseVec:
        out: SparseVec = {}
        for src, dst in ((3, 4), (5, 7), (8, 9), (10, 11), (12, 13)):
            if src in u:
                out = sv_add(out, {dst: u[src]})
        return sv_clean(out)

    def a14_n(u: SparseVec) -> SparseVec:
        out: SparseVec = {}
        if 1 in u:
            out = sv_add(out, {9: u[1]})
        if 3 in u:
            out = sv_add(out, {10: u[3]})
        if 4 in u:
            out = sv_add(out, {11: u[4]})
        if 5 in u:
            out = sv_add(out, {6: u[5], 12: u[5]})
        if 7 in u:
            out = sv_add(out, {13: u[7]})
        return sv_clean(out)

    verify_sparse_wd_cdga_axioms(degs_14, a14_mul, a14_d, a14_n, phi_14, q, "A_14")
    verify_cohomology_and_h1_h3_sparse(degs_14, a14_mul, a14_d, a14_n, phi_14, q, [1, 0, 2, 0, 1, 0], "A_14")
    # Verify J = span(8..13) is a strictly acyclic WD_K-dg-ideal and A_14 / J == A_8 identically
    j_set = set(range(8, 14))
    for i in range(8, 14):
        check(set(a14_d({i: Fraction(1)}).keys()).issubset(j_set), f"A_14: J not d-stable at {i}")
        check(set(a14_n({i: Fraction(1)}).keys()).issubset(j_set), f"A_14: J not N-stable at {i}")
        for j in range(14):
            check(set(a14_mul({i: Fraction(1)}, {j: Fraction(1)}).keys()).issubset(j_set), f"A_14: J not right ideal at ({i},{j})")
            check(set(a14_mul({j: Fraction(1)}, {i: Fraction(1)}).keys()).issubset(j_set), f"A_14: J not left ideal at ({j},{i})")
    d_j_mat = [[a14_d({8 + c: Fraction(1)}).get(8 + r, Fraction(0)) for c in range(6)] for r in range(6)]
    check(sparse_rank_of_dense(d_j_mat) == 3 and len(sparse_kernel_dense(d_j_mat)) == 3, "A_14: J is not acyclic")
    for i in range(8):
        check(phi_14[i] == phi_a8[i], f"A_14/J phi mismatch at {i}")
        check({k: v for k, v in a14_d({i: Fraction(1)}).items() if k < 8} == d_op({i: Fraction(1)}), f"A_14/J d mismatch at {i}")
        check({k: v for k, v in a14_n({i: Fraction(1)}).items() if k < 8} == n_op({i: Fraction(1)}), f"A_14/J N mismatch at {i}")
        for j in range(8):
            prod_q = {k: v for k, v in a14_mul({i: Fraction(1)}, {j: Fraction(1)}).items() if k < 8}
            check(prod_q == mul({i: Fraction(1)}, {j: Fraction(1)}), f"A_14/J mul mismatch at ({i},{j})")
    # Evaluate Theta_N(A_14) on all 8 triples across multiple perturbations (exercises a_i=a, -a1*v, -u*a3)
    def proj_h4_a14(c4: SparseVec) -> Fraction:
        check(set(c4.keys()).issubset({4, 6, 11}), f"A_14 c4 outside Z^4: {c4}")
        return c4.get(6, Fraction(0))

    a14_table: Dict[Tuple[int, int, int], Fraction] = {}
    a14_perts_z2 = [{}, {1: Fraction(2)}, {2: Fraction(-3)}]
    a14_perts_z4 = [{}, {4: Fraction(5), 6: Fraction(-7), 11: Fraction(2)}]
    for i1, i2, i3 in itertools.product((0, 1), repeat=3):
        vals_14 = set()
        for pp_14 in a14_perts_z2:
            for qp_14 in a14_perts_z2:
                for hp_14 in a14_perts_z4:
                    vals_14.add(
                        compute_theta_n_generic(
                            a14_mul, a14_d, a14_n,
                            lambda y2: sv_clean({8: y2.get(9, Fraction(0))}),
                            solve_zero,
                            lambda y4: sv_clean({3: y4.get(4, Fraction(0)), 10: y4.get(11, Fraction(0))}),
                            lambda y5: sv_clean({5: y5.get(7, Fraction(0)), 12: y5.get(13, Fraction(0))}),
                            proj_h4_a14,
                            basis_h2[i1], basis_h2[i2], basis_h2[i3],
                            pp_14, qp_14, hp_14,
                        )
                    )
        check(len(vals_14) == 1, f"A_14 Theta_N depended on lifts for {(i1, i2, i3)}: {vals_14}")
        a14_table[(i1, i2, i3)] = next(iter(vals_14))
    check(a14_table == theta_table, "A_14 (quasi-isomorphic Q^1!=0 extension) disagreed with Theta_N(A_8)")

    # (d) Full-axiom 16-dim extension A_16 = A_8 + K exercising NONTRIVIAL Z^3 lift perturbations
    #     u -> u + c*z3, v -> v + c*z3 that shift rhs_p, rhs_q, rhs_h, and N(h) with exact cancellation:
    #     Basis 0..7 = A_8 (1, x, y, v, b, r, e, s)
    #     Basis 8..15 = acyclic WD_K-dg-ideal K:
    #       8:w2(d2,q^2), 9:z3(d3,q^2), 10:p2(d2,q), 11:q3(d3,q),
    #       12:r'(d4,q^3), 13:s'(d5,q^3), 14:e'(d4,q^2), 15:f'(d5,q^2)
    #     Products with K: x*w2=r', x*z3=s', x*p2=e', x*q3=f' (symmetric, all triple products 0)
    #     d on K: w2->z3, p2->q3, r'->s', e'->f'; N on K: w2->p2, z3->q3, r'->e', s'->f'
    degs_16 = [0, 2, 2, 3, 4, 4, 4, 5, 2, 3, 2, 3, 4, 5, 4, 5]
    phi_16 = [
        Fraction(1), q, q, q * q, q * q, q ** 3, q * q, q ** 3,
        q * q, q * q, q, q, q ** 3, q ** 3, q * q, q * q,
    ]

    def a16_mul(u: SparseVec, v: SparseVec) -> SparseVec:
        out: SparseVec = {}
        for i, ui in u.items():
            for j, vj in v.items():
                p = ui * vj
                if i == 0:
                    out = sv_add(out, {j: p})
                elif j == 0:
                    out = sv_add(out, {i: p})
                elif (i, j) in ((1, 2), (2, 1)):
                    out = sv_add(out, {4: p})
                elif (i, j) in ((1, 3), (3, 1)):
                    out = sv_add(out, {7: p})
                elif (i, j) in ((1, 8), (8, 1)):
                    out = sv_add(out, {12: p})
                elif (i, j) in ((1, 9), (9, 1)):
                    out = sv_add(out, {13: p})
                elif (i, j) in ((1, 10), (10, 1)):
                    out = sv_add(out, {14: p})
                elif (i, j) in ((1, 11), (11, 1)):
                    out = sv_add(out, {15: p})
        return sv_clean(out)

    def a16_d(u: SparseVec) -> SparseVec:
        out: SparseVec = {}
        for src, dst in ((3, 4), (5, 7), (8, 9), (10, 11), (12, 13), (14, 15)):
            if src in u:
                out = sv_add(out, {dst: u[src]})
        return sv_clean(out)

    def a16_n(u: SparseVec) -> SparseVec:
        out: SparseVec = {}
        for src, dst in ((5, 6), (8, 10), (9, 11), (12, 14), (13, 15)):
            if src in u:
                out = sv_add(out, {dst: u[src]})
        return sv_clean(out)

    verify_sparse_wd_cdga_axioms(degs_16, a16_mul, a16_d, a16_n, phi_16, q, "A_16")
    verify_cohomology_and_h1_h3_sparse(degs_16, a16_mul, a16_d, a16_n, phi_16, q, [1, 0, 2, 0, 1, 0], "A_16")
    k_set = set(range(8, 16))
    for i in range(8, 16):
        check(set(a16_d({i: Fraction(1)}).keys()).issubset(k_set), f"A_16: K not d-stable at {i}")
        check(set(a16_n({i: Fraction(1)}).keys()).issubset(k_set), f"A_16: K not N-stable at {i}")
        for j in range(16):
            check(set(a16_mul({i: Fraction(1)}, {j: Fraction(1)}).keys()).issubset(k_set), f"A_16: K not ideal at ({i},{j})")
    d_k_mat = [[a16_d({8 + c: Fraction(1)}).get(8 + r, Fraction(0)) for c in range(8)] for r in range(8)]
    check(sparse_rank_of_dense(d_k_mat) == 4 and len(sparse_kernel_dense(d_k_mat)) == 4, "A_16: K not acyclic")

    def proj_h4_a16(c4: SparseVec) -> Fraction:
        check(set(c4.keys()).issubset({4, 6}), f"A_16 c4 outside Z^4: {c4}")
        return c4.get(6, Fraction(0))

    uv_tracker: Dict[str, int] = {}
    a16_table: Dict[Tuple[int, int, int], Fraction] = {}
    z3_perts_16 = [{}, {9: Fraction(3)}, {9: Fraction(-5)}]
    for i1, i2, i3 in itertools.product((0, 1), repeat=3):
        vals_16 = set()
        for up_16 in z3_perts_16:
            for vp_16 in z3_perts_16:
                vals_16.add(
                    compute_theta_n_generic(
                        a16_mul, a16_d, a16_n,
                        solve_zero,
                        lambda y3: sv_clean({8: y3.get(9, Fraction(0)), 10: y3.get(11, Fraction(0))}),
                        lambda y4: sv_clean({3: y4.get(4, Fraction(0))}),
                        lambda y5: sv_clean({5: y5.get(7, Fraction(0)), 12: y5.get(13, Fraction(0)), 14: y5.get(15, Fraction(0))}),
                        proj_h4_a16,
                        basis_h2[i1], basis_h2[i2], basis_h2[i3],
                        {1: Fraction(2)}, {2: Fraction(-3)}, {6: Fraction(5)},
                        u_pert=up_16, v_pert=vp_16, shift_tracker=uv_tracker,
                    )
                )
        check(len(vals_16) == 1, f"A_16 Theta_N depended on Z^3 lifts for {(i1, i2, i3)}: {vals_16}")
        a16_table[(i1, i2, i3)] = next(iter(vals_16))
    check(a16_table == theta_table, "A_16 disagreed with Theta_N(A_8)")
    check(
        uv_tracker.get("p_shift", 0) > 0
        and uv_tracker.get("q_shift", 0) > 0
        and uv_tracker.get("h_shift", 0) > 0
        and uv_tracker.get("nh_shift", 0) > 0,
        f"A_16 Z^3 perturbations failed to exercise nontrivial cancellation: {uv_tracker}",
    )
    checks += 1

    # 3. Negative Control 1: Generic Theta_N on A_8|_{Nr=0} vanishes on all 8 triples under perturbations
    _, mul0, d0, n0 = a8_ops(Fraction(0))
    for i1, i2, i3 in itertools.product((0, 1), repeat=3):
        for hp in perts_z4:
            val0 = compute_theta_n_generic(
                mul0, d0, n0, solve_zero, solve_zero, solve_d3_a8, solve_d4_a8, proj_h4_a8,
                basis_h2[i1], basis_h2[i2], basis_h2[i3],
                {1: Fraction(2), 2: Fraction(-3)}, {1: Fraction(-1), 2: Fraction(4)}, hp,
            )
            check(val0 == Fraction(0), "Neg control 1: Theta_N nonzero when Nr=0")
    checks += 1

    # 4. Negative Control 2: Full-axiom 5-dim unital algebra E + I with 4-dim contractible square-zero WD_K-ideal I (N != 0)
    degs_c = [0, 0, 0, 1, 1]
    phi_c_vals = [Fraction(1), Fraction(1), q, Fraction(1), q]

    def d_c_op(u: SparseVec) -> SparseVec:
        out: SparseVec = {}
        if 1 in u:
            out = sv_add(out, {3: u[1]})
        if 2 in u:
            out = sv_add(out, {4: u[2]})
        return sv_clean(out)

    def n_c_op(u: SparseVec) -> SparseVec:
        out: SparseVec = {}
        if 2 in u:
            out = sv_add(out, {1: u[2]})
        if 4 in u:
            out = sv_add(out, {3: u[4]})
        return sv_clean(out)

    def mul_c(u: SparseVec, v: SparseVec) -> SparseVec:
        out: SparseVec = {}
        for i, ui in u.items():
            for j, vj in v.items():
                if i == 0:
                    out = sv_add(out, {j: ui * vj})
                elif j == 0:
                    out = sv_add(out, {i: ui * vj})
        return sv_clean(out)

    verify_sparse_wd_cdga_axioms(degs_c, mul_c, d_c_op, n_c_op, phi_c_vals, q, "NegCtrl2")
    verify_cohomology_and_h1_h3_sparse(degs_c, mul_c, d_c_op, n_c_op, phi_c_vals, q, [1, 0], "NegCtrl2")
    d_c_mat = [[d_c_op({c: Fraction(1)}).get(r, Fraction(0)) for c in range(5)] for r in range(5)]
    n_c_mat = [[n_c_op({c: Fraction(1)}).get(r, Fraction(0)) for c in range(5)] for r in range(5)]
    check(sparse_rank_of_dense(n_c_mat) == 2 and sparse_rank_of_dense(d_c_mat) == 2, "Neg control 2: rank(N) or rank(d) != 2")
    # Confirm I = span(1..4) is a square-zero acyclic WD_K-ideal and pi: E + I -> E is a strict WD_K-cdga qis
    def proj_e(u: SparseVec) -> SparseVec:
        return {0: u[0]} if 0 in u else {}

    check(proj_e({0: Fraction(1)}) == {0: Fraction(1)}, "Neg control 2: pi(1) != 1")
    for idx_i in range(5):
        ei = {idx_i: Fraction(1)}
        if idx_i > 0:
            check(0 not in d_c_op(ei) and 0 not in n_c_op(ei), "Neg control 2: I not WD_K-stable")
            check(proj_e(ei) == {}, "Neg control 2: pi did not kill I")
        check(proj_e(d_c_op(ei)) == {}, "Neg control 2: pi o d != 0")
        check(proj_e(n_c_op(ei)) == {}, "Neg control 2: pi o N != 0")
        phi_ei = {idx_i: phi_c_vals[idx_i]}
        check(proj_e(phi_ei) == proj_e(ei), "Neg control 2: pi not phi-equivariant")
        for idx_j in range(5):
            ej = {idx_j: Fraction(1)}
            if idx_i > 0 and idx_j > 0:
                check(len(mul_c(ei, ej)) == 0, "Neg control 2: I not square-zero")
            check(proj_e(mul_c(ei, ej)) == mul_c(proj_e(ei), proj_e(ej)), "Neg control 2: pi not multiplicative")
    checks += 1

    # 5. Negative Control 3: Generic compute_theta_n_generic on H^*(A_8) gives 0 on all 8 triples
    def mul_h(u: SparseVec, v: SparseVec) -> SparseVec:
        out: SparseVec = {}
        for i, ui in u.items():
            for j, vj in v.items():
                if i == 0:
                    out = sv_add(out, {j: ui * vj})
                elif j == 0:
                    out = sv_add(out, {i: ui * vj})
        return sv_clean(out)

    verify_sparse_wd_cdga_axioms([0, 2, 2, 4], mul_h, solve_zero, solve_zero, [Fraction(1), q, q, q * q], q, "H*(A_8)")

    h_basis2 = [{1: Fraction(1)}, {2: Fraction(1)}]
    for i1, i2, i3 in itertools.product((0, 1), repeat=3):
        for pp in ({}, {1: Fraction(2), 2: Fraction(-5)}):
            for qp in ({}, {1: Fraction(-3), 2: Fraction(7)}):
                for hp in ({}, {3: Fraction(9)}):
                    val_h = compute_theta_n_generic(
                        mul_h, solve_zero, solve_zero,
                        solve_zero, solve_zero, solve_zero, solve_zero, lambda c4: c4.get(3, Fraction(0)),
                        h_basis2[i1], h_basis2[i2], h_basis2[i3], pp, qp, hp,
                    )
                    check(val_h == Fraction(0), f"Neg control 3: Theta_N(H^*(A_8)) nonzero at {(i1,i2,i3)}")
    checks += 1
    return checks


def main() -> None:
    t1 = check_theorem1_independent()
    t2 = check_theorem2_independent()
    t3a = check_theorem3a_independent()
    t3b = check_theorem3b_independent()
    t4 = check_theorem4_independent()
    total = t1 + t2 + t3a + t3b + t4
    print(f"PASS independent.py: T1={t1}, T2={t2}, T3A={t3a}, T3B={t3b}, T4={t4}, TOTAL={total}")


if __name__ == "__main__":
    main()
