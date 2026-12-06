#!/usr/bin/env python3
"""Primary exact rational verifier for Theorems 1-4B.

Uses exact fractions.Fraction arithmetic and stdlib only, with zero bare
asserts so execution under `python3 -E -B -O -W error` enforces every check.
"""
from __future__ import annotations

from fractions import Fraction
import itertools
import math
from typing import Dict, List, Optional, Sequence, Tuple


def require(cond: bool, msg: str) -> None:
    """Raise RuntimeError if condition fails (safe under -O)."""
    if not cond:
        raise RuntimeError(f"Verification failed: {msg}")


# ============================================================================
# Exact Rational Linear Algebra Engine (RREF / Kernel / Image / Charpoly)
# ============================================================================

Matrix = List[List[Fraction]]
Vector = List[Fraction]


def zeros(rows: int, cols: int) -> Matrix:
    return [[Fraction(0) for _ in range(cols)] for _ in range(rows)]


def eye(n: int) -> Matrix:
    m = zeros(n, n)
    for i in range(n):
        m[i][i] = Fraction(1)
    return m


def check_rect(a: Matrix, expected_rows: Optional[int] = None, expected_cols: Optional[int] = None) -> Tuple[int, int]:
    r = len(a)
    c = len(a[0]) if r > 0 else 0
    for row in a:
        require(len(row) == c, f"Ragged matrix row length {len(row)} != {c}")
    if expected_rows is not None:
        require(r == expected_rows, f"Matrix row count {r} != {expected_rows}")
    if expected_cols is not None:
        require(c == expected_cols, f"Matrix col count {c} != {expected_cols}")
    return r, c


def transpose(a: Matrix) -> Matrix:
    if not a:
        return []
    r, c = check_rect(a)
    return [[a[i][j] for i in range(r)] for j in range(c)]


def mat_add(a: Matrix, b: Matrix) -> Matrix:
    r, c = check_rect(a)
    check_rect(b, r, c)
    return [[a[i][j] + b[i][j] for j in range(c)] for i in range(r)]


def mat_sub(a: Matrix, b: Matrix) -> Matrix:
    r, c = check_rect(a)
    check_rect(b, r, c)
    return [[a[i][j] - b[i][j] for j in range(c)] for i in range(r)]


def mat_scale(c_val: Fraction, a: Matrix) -> Matrix:
    r, c = check_rect(a)
    return [[c_val * a[i][j] for j in range(c)] for i in range(r)]


def mat_mul(a: Matrix, b: Matrix) -> Matrix:
    r, k_a = check_rect(a)
    k_b, c = check_rect(b)
    if r > 0 and k_b > 0:
        require(k_a == k_b, f"Matrix multiply dimension mismatch: ({r}x{k_a}) * ({k_b}x{c})")
    out = zeros(r, c)
    for i in range(r):
        ai = a[i]
        oi = out[i]
        for t in range(k_b):
            v = ai[t]
            if v:
                bt = b[t]
                for j in range(c):
                    if bt[j]:
                        oi[j] += v * bt[j]
    return out


def mat_vec(a: Matrix, v: Vector) -> Vector:
    r, c = check_rect(a)
    if r > 0:
        require(c == len(v), f"mat_vec dimension mismatch: ({r}x{c}) * ({len(v)},)")
    return [sum((a[i][j] * v[j] for j in range(len(v))), Fraction(0)) for i in range(r)]


def mat_pow(a: Matrix, p: int) -> Matrix:
    n = len(a)
    res = eye(n)
    base = [row[:] for row in a]
    e = p
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_trace(a: Matrix) -> Fraction:
    return sum((a[i][i] for i in range(len(a))), Fraction(0))


def is_zero_mat(a: Matrix) -> bool:
    return all(val == 0 for row in a for val in row)


def is_zero_vec(v: Vector) -> bool:
    return all(x == 0 for x in v)


def rref(a: Matrix) -> Tuple[Matrix, List[int]]:
    if not a:
        return [], []
    m = [row[:] for row in a]
    rows, cols = len(m), len(m[0])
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
                factor = m[i][c]
                m[i] = [m[i][j] - factor * m[r][j] for j in range(cols)]
        pivots.append(c)
        r += 1
    return m, pivots


def mat_rank(a: Matrix) -> int:
    _, pivs = rref(a)
    return len(pivs)


def mat_det(a: Matrix) -> Fraction:
    n = len(a)
    if n == 0:
        return Fraction(1)
    m = [row[:] for row in a]
    det = Fraction(1)
    for col in range(n):
        piv = None
        for i in range(col, n):
            if m[i][col] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            m[col], m[piv] = m[piv], m[col]
            det = -det
        pv = m[col][col]
        det *= pv
        for i in range(col + 1, n):
            if m[i][col] != 0:
                factor = m[i][col] / pv
                for j in range(col, n):
                    m[i][j] -= factor * m[col][j]
    return det


def charpoly_coeffs(a: Matrix) -> List[Fraction]:
    """Compute exact characteristic polynomial det(xI - A) = sum c[k] x^k via Faddeev-LeVerrier."""
    n = len(a)
    if n == 0:
        return [Fraction(1)]
    coeffs = [Fraction(0)] * (n + 1)
    coeffs[n] = Fraction(1)
    m_k = zeros(n, n)
    for k in range(1, n + 1):
        if k == 1:
            m_k = eye(n)
        else:
            m_k = mat_add(mat_mul(a, m_k), mat_scale(coeffs[n - k + 1], eye(n)))
        c_k = -mat_trace(mat_mul(a, m_k)) / Fraction(k)
        coeffs[n - k] = c_k
    return coeffs


def _poly_trim(p: List[Fraction]) -> List[Fraction]:
    out = list(p)
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def _poly_deriv(p: List[Fraction]) -> List[Fraction]:
    if len(p) <= 1:
        return [Fraction(0)]
    return [p[i] * Fraction(i) for i in range(1, len(p))]


def _poly_divmod(a: List[Fraction], b: List[Fraction]) -> Tuple[List[Fraction], List[Fraction]]:
    a = _poly_trim(a)
    b = _poly_trim(b)
    require(b[-1] != 0, "Polynomial division by zero")
    if len(a) < len(b):
        return [Fraction(0)], a
    rem = list(a)
    q = [Fraction(0)] * (len(a) - len(b) + 1)
    db = len(b) - 1
    lb = b[-1]
    for i in range(len(a) - len(b), -1, -1):
        coeff = rem[i + db] / lb
        q[i] = coeff
        if coeff != 0:
            for j in range(db + 1):
                rem[i + j] -= coeff * b[j]
    return _poly_trim(q), _poly_trim(rem)


def _poly_gcd(a: List[Fraction], b: List[Fraction]) -> List[Fraction]:
    a = _poly_trim(a)
    b = _poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        _, r = _poly_divmod(a, b)
        a, b = b, r
    if a[-1] != 0:
        inv = Fraction(1) / a[-1]
        a = [c * inv for c in a]
    return a


def _prime_factors_divisors(val: int) -> List[int]:
    n = abs(val)
    require(n > 0, "Expected nonzero integer for divisor factorization")
    factors: List[Tuple[int, int]] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            exp = 0
            while n % d == 0:
                n //= d
                exp += 1
            factors.append((d, exp))
        d = 3 if d == 2 else d + 2
    if n > 1:
        factors.append((n, 1))
    divs = [1]
    for p, exp in factors:
        cur: List[int] = []
        pe = 1
        for _ in range(exp + 1):
            for base in divs:
                cur.append(base * pe)
            pe *= p
        divs = cur
    return divs


def _to_primitive_int_poly(p: List[Fraction]) -> List[int]:
    lcm_d = 1
    for c in p:
        lcm_d = math.lcm(lcm_d, c.denominator)
    ip = [int(c * lcm_d) for c in p]
    g = 0
    for c in ip:
        g = math.gcd(g, abs(c))
    if g > 1:
        ip = [c // g for c in ip]
    return ip


def rational_eigenvalues(a: Matrix) -> Dict[Fraction, int]:
    """Extract all rational eigenvalues with exact algebraic multiplicities directly from A."""
    poly = _poly_trim(charpoly_coeffs(a))
    mults: Dict[Fraction, int] = {}
    while len(poly) > 1 and poly[0] == 0:
        mults[Fraction(0)] = mults.get(Fraction(0), 0) + 1
        poly.pop(0)
    if len(poly) <= 1:
        return mults

    def eval_int_poly(p: List[int], x: Fraction) -> Fraction:
        acc = Fraction(0)
        for coeff in reversed(p):
            acc = acc * x + Fraction(coeff)
        return acc

    def eval_frac_poly(p: List[Fraction], x: Fraction) -> Fraction:
        acc = Fraction(0)
        for coeff in reversed(p):
            acc = acc * x + coeff
        return acc

    # Reduce to square-free part first so constant/leading terms stay small
    g = _poly_gcd(poly, _poly_deriv(poly))
    sqfree, rem = _poly_divmod(poly, g)
    require(len(rem) == 1 and rem[0] == 0, "Square-free division remainder nonzero")
    ipoly = _to_primitive_int_poly(sqfree)

    distinct_roots: List[Fraction] = []
    while len(ipoly) > 1:
        p0 = ipoly[0]
        pn = ipoly[-1]
        found_root: Fraction | None = None
        for num in _prime_factors_divisors(p0):
            for den in _prime_factors_divisors(pn):
                if math.gcd(num, den) != 1:
                    continue
                for sgn in (1, -1):
                    cand = Fraction(sgn * num, den)
                    if eval_int_poly(ipoly, cand) == 0:
                        found_root = cand
                        break
                if found_root is not None:
                    break
            if found_root is not None:
                break
        if found_root is None:
            break
        distinct_roots.append(found_root)
        # Synthetic division of square-free ipoly by (x - found_root)
        q_frac: List[Fraction] = [Fraction(0)] * (len(ipoly) - 1)
        srem = Fraction(0)
        for deg in range(len(ipoly) - 1, 0, -1):
            cur = Fraction(ipoly[deg]) + srem * found_root
            q_frac[deg - 1] = cur
            srem = cur
        require(Fraction(ipoly[0]) + srem * found_root == 0, "Synthetic division remainder nonzero")
        ipoly = _to_primitive_int_poly(q_frac)

    # Extract exact algebraic multiplicities directly from full characteristic polynomial
    cur_poly = list(poly)
    for root in distinct_roots:
        m = 0
        while len(cur_poly) > 1 and eval_frac_poly(cur_poly, root) == 0:
            q_poly, r_poly = _poly_divmod(cur_poly, [-root, Fraction(1)])
            require(len(r_poly) == 1 and r_poly[0] == 0, "Root division remainder nonzero")
            cur_poly = q_poly
            m += 1
        if m > 0:
            mults[root] = mults.get(root, 0) + m
    require(sum(mults.values()) == len(a), "Matrix has non-rational eigenvalues")
    return mults


def kernel_basis(a: Matrix) -> List[Vector]:
    if not a:
        return []
    cols = len(a[0])
    red, pivots = rref(a)
    piv_set = set(pivots)
    basis: List[Vector] = []
    for free in range(cols):
        if free in piv_set:
            continue
        vec = [Fraction(0)] * cols
        vec[free] = Fraction(1)
        for row_idx, piv_col in enumerate(pivots):
            vec[piv_col] = -red[row_idx][free]
        basis.append(vec)
    return basis


def image_basis(a: Matrix) -> List[Vector]:
    if not a or not a[0]:
        return []
    _, pivots = rref(a)
    rows = len(a)
    return [[a[i][c] for i in range(rows)] for c in pivots]


def span_basis(vecs: Sequence[Vector], dim: int) -> List[Vector]:
    if not vecs:
        return []
    mat = transpose(list(vecs))
    _, pivots = rref(mat)
    return [list(vecs[c]) for c in pivots]


def in_span(vec: Vector, basis: Sequence[Vector]) -> bool:
    if is_zero_vec(vec):
        return True
    if not basis:
        return False
    aug = transpose(list(basis) + [vec])
    _, pivs = rref(aug)
    return len(basis) not in pivs


def subspace_contained(sub: Sequence[Vector], sup: Sequence[Vector]) -> bool:
    return all(in_span(v, sup) for v in sub)


def subspace_intersection(b1: Sequence[Vector], b2: Sequence[Vector], dim: int) -> List[Vector]:
    if not b1 or not b2:
        return []
    k1 = len(b1)
    k2 = len(b2)
    mat = zeros(dim, k1 + k2)
    for r in range(dim):
        for i in range(k1):
            mat[r][i] = b1[i][r]
        for j in range(k2):
            mat[r][k1 + j] = -b2[j][r]
    ker = kernel_basis(mat)
    vecs: List[Vector] = []
    for sol in ker:
        v = [Fraction(0)] * dim
        for i in range(k1):
            if sol[i]:
                for r in range(dim):
                    v[r] += sol[i] * b1[i][r]
        vecs.append(v)
    return span_basis(vecs, dim)


def solve_linear(a: Matrix, b: Vector) -> Vector | None:
    rows = len(a)
    cols = len(a[0]) if rows else 0
    aug = [a[i][:] + [b[i]] for i in range(rows)]
    red, pivots = rref(aug)
    if cols in pivots:
        return None
    x = [Fraction(0)] * cols
    for row_idx, piv_col in enumerate(pivots):
        x[piv_col] = red[row_idx][cols]
    return x


def generalized_eigenspace(phi: Matrix, lam: Fraction) -> List[Vector]:
    n = len(phi)
    shifted = mat_sub(phi, mat_scale(lam, eye(n)))
    return kernel_basis(mat_pow(shifted, n))


def exact_eigenspace(phi: Matrix, lam: Fraction) -> List[Vector]:
    n = len(phi)
    shifted = mat_sub(phi, mat_scale(lam, eye(n)))
    return kernel_basis(shifted)


def exterior_basis_indices(n: int, d: int) -> List[Tuple[int, ...]]:
    return list(itertools.combinations(range(n), d))


def wedge_vectors(vecs: Sequence[Vector]) -> Vector:
    d = len(vecs)
    n = len(vecs[0])
    combos = exterior_basis_indices(n, d)
    out: Vector = []
    for idx_tuple in combos:
        sub = [[vecs[col][row] for col in range(d)] for row in idx_tuple]
        out.append(mat_det(sub))
    return out


def exterior_derivation_sparse(n_mat: Matrix, d: int) -> Tuple[int, Dict[int, Dict[int, Fraction]]]:
    """Build sparse column representation of derivation N_{Lambda^d V}."""
    n = len(n_mat)
    combos = exterior_basis_indices(n, d)
    idx_map = {c: pos for pos, c in enumerate(combos)}
    cols: Dict[int, Dict[int, Fraction]] = {}
    for col_idx, tup in enumerate(combos):
        col_dict: Dict[int, Fraction] = {}
        for slot in range(d):
            orig = tup[slot]
            for target in range(n):
                coeff = n_mat[target][orig]
                if coeff == 0:
                    continue
                new_list = list(tup)
                new_list[slot] = target
                if len(set(new_list)) < d:
                    continue
                inversions = 0
                for i in range(d):
                    for j in range(i + 1, d):
                        if new_list[i] > new_list[j]:
                            inversions += 1
                sorted_tup = tuple(sorted(new_list))
                sign = -1 if (inversions & 1) else 1
                r_idx = idx_map[sorted_tup]
                nv = col_dict.get(r_idx, Fraction(0)) + sign * coeff
                if nv == 0:
                    col_dict.pop(r_idx, None)
                else:
                    col_dict[r_idx] = nv
        if col_dict:
            cols[col_idx] = col_dict
    return len(combos), cols


def sparse_apply_col_op(cols: Dict[int, Dict[int, Fraction]], vec: Dict[int, Fraction]) -> Dict[int, Fraction]:
    out: Dict[int, Fraction] = {}
    for c, v in vec.items():
        if c not in cols:
            continue
        for r, entry in cols[c].items():
            nv = out.get(r, Fraction(0)) + entry * v
            if nv == 0:
                out.pop(r, None)
            else:
                out[r] = nv
    return out


def sparse_power_apply(cols: Dict[int, Dict[int, Fraction]], k: int, vec: Dict[int, Fraction]) -> Dict[int, Fraction]:
    cur = dict(vec)
    for _ in range(k):
        cur = sparse_apply_col_op(cols, cur)
        if not cur:
            break
    return cur


def sparse_in_image_of_power(dim_ext: int, cols: Dict[int, Dict[int, Fraction]], k: int, target: Vector) -> bool:
    """Exact check whether target lies in im(N_ext^k) using incremental sparse echelon basis."""
    pivots: Dict[int, Dict[int, Fraction]] = {}

    def reduce_vec(v: Dict[int, Fraction]) -> Dict[int, Fraction]:
        cur = {i: x for i, x in v.items() if x != 0}
        while cur:
            p = min(cur.keys())
            if p not in pivots:
                break
            factor = cur[p]
            for j, pv in pivots[p].items():
                nv = cur.get(j, Fraction(0)) - factor * pv
                if nv == 0:
                    cur.pop(j, None)
                else:
                    cur[j] = nv
        return cur

    for c in range(dim_ext):
        img = sparse_power_apply(cols, k, {c: Fraction(1)})
        rem = reduce_vec(img)
        if rem:
            p = min(rem.keys())
            inv = Fraction(1) / rem[p]
            pivots[p] = {j: x * inv for j, x in rem.items()}

    tgt_sparse = {i: x for i, x in enumerate(target) if x != 0}
    return len(reduce_vec(tgt_sparse)) == 0


def weight_of_rational_eigenvalue(val: Fraction, q_sqrt: Fraction) -> int:
    """Extract exact integer weight w such that |val| = q_sqrt^w (no fixed range cutoff)."""
    require(val != 0 and q_sqrt > 1, f"Invalid eigenvalue {val} or q_sqrt {q_sqrt}")
    av = abs(val)
    if av == 1:
        return 0
    if av > 1:
        w = 0
        cur = Fraction(1)
        while cur < av:
            cur *= q_sqrt
            w += 1
        if cur == av:
            return w
    else:
        w = 0
        cur = Fraction(1)
        while cur > av:
            cur /= q_sqrt
            w -= 1
        if cur == av:
            return w
    raise RuntimeError(f"Eigenvalue {val} is not an integral power of {q_sqrt}")


def is_pure_weil_weight(f_mat: Matrix, w: int, q_sqrt: Fraction) -> Tuple[bool, str]:
    """Exact rational decision procedure testing whether EVERY complex eigenvalue of f_mat
    has absolute value q_sqrt^w (pure Weil weight w), using square-free rational-root
    factorization followed by arbitrary-degree self-reciprocality and Joukowsky-Sturm
    root counting on (-2*q_sqrt^w, +2*q_sqrt^w) (zero floats, zero try/except).
    """
    if not f_mat:
        return True, ""
    dim, cols = check_rect(f_mat)
    if dim != cols:
        return False, "Frobenius matrix not square"
    q = q_sqrt * q_sqrt
    q_w = (q ** w) if w >= 0 else Fraction(1) / (q ** (-w))
    q_sqrt_w = (q_sqrt ** w) if w >= 0 else Fraction(1) / (q_sqrt ** (-w))
    poly = _poly_trim(charpoly_coeffs(f_mat))
    if len(poly) != dim + 1 or poly[0] == 0:
        return False, "Frobenius not invertible"
    g = _poly_gcd(poly, _poly_deriv(poly))
    sqfree, rem = _poly_divmod(poly, g)
    if len(rem) != 1 or rem[0] != 0:
        return False, "sqfree remainder nonzero"
    ipoly = _to_primitive_int_poly(sqfree)

    def eval_int_poly(p: List[int], x: Fraction) -> Fraction:
        acc = Fraction(0)
        for coeff in reversed(p):
            acc = acc * x + Fraction(coeff)
        return acc

    while len(ipoly) > 1:
        p0, pn = ipoly[0], ipoly[-1]
        found_root: Optional[Fraction] = None
        for num in _prime_factors_divisors(p0):
            for den in _prime_factors_divisors(pn):
                if math.gcd(num, den) != 1:
                    continue
                for sgn in (1, -1):
                    cand = Fraction(sgn * num, den)
                    if eval_int_poly(ipoly, cand) == 0:
                        found_root = cand
                        break
                if found_root is not None:
                    break
            if found_root is not None:
                break
        if found_root is None:
            break
        if abs(found_root) != q_sqrt_w:
            return False, f"impure rational Frobenius eigenvalue {found_root} (expected |val|={q_sqrt_w})"
        q_frac: List[Fraction] = [Fraction(0)] * (len(ipoly) - 1)
        srem = Fraction(0)
        for deg in range(len(ipoly) - 1, 0, -1):
            cur = Fraction(ipoly[deg]) + srem * found_root
            q_frac[deg - 1] = cur
            srem = cur
        ipoly = _to_primitive_int_poly(q_frac)

    if len(ipoly) == 1:
        return True, ""
    deg_rem = len(ipoly) - 1
    if deg_rem % 2 != 0:
        return False, f"odd-degree irrational Frobenius factor cannot be pure weight {w}"
    s = deg_rem // 2
    a = [Fraction(ipoly[k], ipoly[deg_rem]) for k in range(deg_rem + 1)]
    for k in range(s):
        if a[k] != (q_w ** (s - k)) * a[deg_rem - k]:
            return False, f"Frobenius charpoly not self-reciprocal at radius q^({w}/2)"
    rem_half = [a[s + j] for j in range(s + 1)]
    q_poly = [Fraction(0)] * (s + 1)
    for m_deg in range(s, -1, -1):
        c_m = rem_half[m_deg]
        q_poly[m_deg] = c_m
        for r in range(m_deg // 2 + 1):
            rem_half[m_deg - 2 * r] -= c_m * Fraction(math.comb(m_deg, r)) * (q_w ** r)
    q_poly = _poly_trim(q_poly)
    if len(q_poly) != s + 1:
        return False, "reduced Joukowsky polynomial degree mismatch"
    g_q = _poly_gcd(q_poly, _poly_deriv(q_poly))
    if len(g_q) != 1:
        return False, "reduced Joukowsky polynomial not square-free"

    def eval_poly(p: List[Fraction], x: Fraction) -> Fraction:
        acc = Fraction(0)
        for c in reversed(p):
            acc = acc * x + c
        return acc

    lo, hi = Fraction(-2) * q_sqrt_w, Fraction(2) * q_sqrt_w
    if eval_poly(q_poly, lo) == 0 or eval_poly(q_poly, hi) == 0:
        return False, f"boundary root at +/- 2*q_sqrt^{w}"
    sturm: List[List[Fraction]] = [q_poly, _poly_trim(_poly_deriv(q_poly))]
    while len(sturm[-1]) > 1:
        _, r_st = _poly_divmod(sturm[-2], sturm[-1])
        r_st = _poly_trim([-c for c in r_st])
        if len(r_st) == 1 and r_st[0] == 0:
            break
        sturm.append(r_st)

    def sign_variations(x: Fraction) -> int:
        vals = [eval_poly(p, x) for p in sturm]
        signs = [1 if v > 0 else -1 for v in vals if v != 0]
        return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])

    real_in_interval = sign_variations(lo) - sign_variations(hi)
    if real_in_interval != s:
        return False, f"impure Frobenius factor (only {real_in_interval}/{s} roots on |z|=q_sqrt^{w})"
    return True, ""


def verify_pure_weil_weight(f_mat: Matrix, w: int, q_sqrt: Fraction, label: str = "") -> None:
    """Assert that every complex eigenvalue of f_mat has absolute value q_sqrt^w."""
    ok, reason = is_pure_weil_weight(f_mat, w, q_sqrt)
    require(ok, f"{label}: {reason}")


def build_monodromy_filtration(n_mat: Matrix) -> Tuple[int, Dict[int, List[Vector]]]:
    """Construct Deligne's monodromy filtration M_r V directly from [Del80, Prop. 1.6.1]:
    M_r V = sum_{a - b = r, a, b >= 0} (ker(N^{a+1}) cap im(N^b)),
    and verify N(M_r) <= M_{r-2} and N^r : gr^M_r -> gr^M_{-r} is an isomorphism for all r >= 0.
    """
    dim = len(n_mat)
    if dim == 0:
        return 0, {-1: [], 0: []}
    # Compute nilpotency index e = min {k >= 0 : N^{k+1} = 0}
    powers: List[Matrix] = [eye(dim)]
    cur = eye(dim)
    for k in range(1, dim + 2):
        cur = mat_mul(cur, n_mat)
        powers.append(cur)
        if is_zero_mat(cur):
            break
    require(is_zero_mat(powers[-1]), "N is not nilpotent")
    e = max(0, len(powers) - 2)
    while e > 0 and is_zero_mat(powers[e]):
        e -= 1

    kers: Dict[int, List[Vector]] = {a: kernel_basis(powers[min(a + 1, len(powers) - 1)]) for a in range(e + 1)}
    ims: Dict[int, List[Vector]] = {b: image_basis(powers[min(b, len(powers) - 1)]) for b in range(e + 1)}

    filt: Dict[int, List[Vector]] = {-e - 1: []}
    for r in range(-e, e + 1):
        vecs: List[Vector] = []
        for a in range(e + 1):
            b = a - r
            if 0 <= b <= e:
                vecs.extend(subspace_intersection(kers[a], ims[b], dim))
        filt[r] = span_basis(vecs, dim)
        require(subspace_contained(filt[r - 1], filt[r]), f"Monodromy filtration not increasing at r={r}")
    require(len(filt[e]) == dim, "Top monodromy filtration M_e != V")

    # Verify Deligne's defining axioms: N(M_r) <= M_{r-2} and N^r : gr^M_r -> gr^M_{-r} is an isomorphism
    for r in range(-e, e + 1):
        target_r = max(-e - 1, r - 2)
        for v in filt[r]:
            require(in_span(mat_vec(n_mat, v), filt[target_r]), f"N(M_{r}) not subset M_{r-2}")
    for r in range(0, e + 1):
        gr_pos = len(filt[r]) - len(filt[r - 1])
        gr_neg = len(filt[-r]) - len(filt[-r - 1])
        require(gr_pos == gr_neg, f"gr^M_{r} and gr^M_{-r} dim mismatch")
        if gr_pos > 0:
            n_r = powers[r]
            img_vecs = [mat_vec(n_r, v) for v in filt[r]]
            # Span(N^r(M_r) + M_{-r-1}) must equal M_{-r}
            combined = span_basis(img_vecs + filt[-r - 1], dim)
            require(
                len(combined) == len(filt[-r]) and subspace_contained(combined, filt[-r]),
                f"N^{r} : gr^M_{r} -> gr^M_{-r} failed isomorphism check",
            )
    return e, filt


def is_monodromy_pure(phi: Matrix, n_mat: Matrix, m: int, q_sqrt: Fraction) -> bool:
    """Directly check monodromy-purity of weight m from Deligne's filtration M_r V
    by extracting exact Frobenius eigenvalues on each graded piece gr^M_r V = M_r / M_{r-1}.
    """
    dim = len(phi)
    e, filt = build_monodromy_filtration(n_mat)
    for r in range(-e, e + 1):
        prev_b = filt[r - 1]
        curr_b = filt[r]
        # Verify phi preserves M_r V
        for v in curr_b:
            require(in_span(mat_vec(phi, v), curr_b), f"phi does not preserve M_{r} V")
        # Extract quotient basis reps for gr^M_r V = M_r / M_{r-1}
        reps: List[Vector] = []
        sp = list(prev_b)
        for v in curr_b:
            if not in_span(v, sp):
                reps.append(v)
                sp.append(v)
        k = len(reps)
        if k == 0:
            continue
        # Induced matrix of phi on gr^M_r V
        full_mat = transpose(prev_b + reps)
        k_prev = len(prev_b)
        phi_gr = zeros(k, k)
        for col, v in enumerate(reps):
            sol = solve_linear(full_mat, mat_vec(phi, v))
            require(sol is not None, f"Failed computing induced phi on gr^M_{r}")
            for row in range(k):
                phi_gr[row][col] = sol[k_prev + row]
        gr_eigs = rational_eigenvalues(phi_gr)
        for lam in gr_eigs:
            if weight_of_rational_eigenvalue(lam, q_sqrt) != m + r:
                return False
    return True


def check_dsl_matrix(phi: Matrix, n_mat: Matrix, m: int, q_sqrt: Fraction) -> bool:
    """Check DSL(m) directly on exterior powers Lambda^{d_alpha} V without chain hints."""
    dim = len(phi)
    eigs = rational_eigenvalues(phi)
    ker_n = kernel_basis(n_mat)
    for alpha in eigs:
        w_a = weight_of_rational_eigenvalue(alpha, q_sqrt)
        if w_a > m:
            continue
        e_a = subspace_intersection(generalized_eigenspace(phi, alpha), ker_n, dim)
        if not e_a:
            continue
        d_a = len(e_a)
        omega = wedge_vectors(e_a)
        dim_ext, cols = exterior_derivation_sparse(n_mat, d_a)
        if not sparse_in_image_of_power(dim_ext, cols, d_a * (m - w_a), omega):
            return False
    return True


# ============================================================================
# Suite 1: Theorem 1 (Quadratic Excess, Eigenvalue-Level DSL(m), Dual-Spectrum)
# ============================================================================

def build_coupled_nonsemisimple_wd(
    chains: Sequence[Tuple[int, int, int]],
    couplings: Sequence[Tuple[int, int, Fraction]],
    q_sqrt: Fraction,
) -> Tuple[Matrix, Matrix]:
    """Build (phi, N) from chains (sign_j, w_j, a_j) where bottom eigenvalue is sign_j * q_sqrt^{w_j},
    plus optional off-diagonal Frobenius Jordan couplings between chains sharing (sign, w).
    """
    q = q_sqrt * q_sqrt
    offsets: List[int] = []
    total = 0
    for _, _, a in chains:
        offsets.append(total)
        total += a + 1
    phi = zeros(total, total)
    n_mat = zeros(total, total)
    for idx, (sgn, w, a) in enumerate(chains):
        alpha = Fraction(sgn) * (q_sqrt ** w if w >= 0 else Fraction(1) / (q_sqrt ** (-w)))
        base = offsets[idx]
        for t in range(a + 1):
            phi[base + t][base + t] = alpha * (q ** t)
            if t >= 1:
                n_mat[base + t - 1][base + t] = Fraction(1)
    for j1, j2, coeff in couplings:
        s1, w1, a1 = chains[j1]
        s2, w2, a2 = chains[j2]
        require(s1 == s2 and w1 == w2 and a2 <= a1, "Invalid coupling parameters")
        alpha = Fraction(s1) * (q_sqrt ** w1 if w1 >= 0 else Fraction(1) / (q_sqrt ** (-w1)))
        b1, b2 = offsets[j1], offsets[j2]
        for t in range(a2 + 1):
            phi[b1 + t][b2 + t] += coeff * alpha * (q ** t)
    lhs = mat_mul(phi, n_mat)
    rhs = mat_scale(Fraction(1) / q, mat_mul(n_mat, phi))
    require(is_zero_mat(mat_sub(lhs, rhs)), "Coupled WD failed phi N = q^{-1} N phi")
    return phi, n_mat


def verify_theorem1() -> int:
    checks = 0
    q_sqrt = Fraction(2)  # q = 4
    q = q_sqrt * q_sqrt

    test_cases = [
        # (name, m, chains=(sgn, w_j, a_j), couplings, expect_nonsemisimple)
        ("pure_single_chain", 2, [(1, 0, 2)], [], False),
        ("pure_coupled_nonsemisimple", 3, [(1, 1, 2), (1, 1, 2), (1, 3, 0)], [(0, 1, Fraction(1))], True),
        ("impure_dsl_holds_excess_pos", 2, [(1, 0, 3), (1, 0, 1)], [(0, 1, Fraction(1))], True),
        ("impure_dsl_holds_high_weight", 1, [(1, 0, 2), (1, 2, 1)], [], False),
        ("impure_dsl_fails_neg_sum", 2, [(1, 0, 2), (1, 0, 0)], [(0, 1, Fraction(1))], True),
        ("three_block_mixed_coupled", 2, [(1, 0, 3), (1, 0, 2), (1, 0, 1)], [(0, 1, Fraction(1)), (1, 2, Fraction(2))], True),
        # Eigenvalue-level separation: same weight 0, distinct eigenvalues +1 (a=3) and -1 (a=1) at m=2
        ("eigenvalue_level_separation", 2, [(1, 0, 3), (-1, 0, 1)], [], False),
    ]

    for name, m, chains, couplings, expect_nonss in test_cases:
        phi, n_mat = build_coupled_nonsemisimple_wd(chains, couplings, q_sqrt)
        dim = len(phi)
        # Extract eigenvalues directly from the characteristic polynomial of phi
        eig_mults = rational_eigenvalues(phi)
        if expect_nonss:
            has_jordan = any(
                mat_rank(mat_sub(phi, mat_scale(lam, eye(dim))))
                > mat_rank(mat_pow(mat_sub(phi, mat_scale(lam, eye(dim))), 2))
                for lam in eig_mults
            )
            require(has_jordan, f"{name}: expected non-semisimple phi")

        ker_n = kernel_basis(n_mat)
        extracted: List[Tuple[Fraction, int, int, List[Vector]]] = []
        for alpha in sorted(eig_mults.keys()):
            gen_alpha = generalized_eigenspace(phi, alpha)
            e_alpha = subspace_intersection(gen_alpha, ker_n, dim)
            if not e_alpha:
                continue
            w_alpha = weight_of_rational_eigenvalue(alpha, q_sqrt)
            chosen_bottoms: List[Tuple[Vector, int]] = []
            current_span: List[Vector] = []
            for r in range(dim - 1, -1, -1):
                im_r = image_basis(mat_pow(n_mat, r))
                filt_r = subspace_intersection(e_alpha, im_r, dim)
                for v in filt_r:
                    if not in_span(v, current_span):
                        chosen_bottoms.append((v, r))
                        current_span.append(v)
            require(len(chosen_bottoms) == len(e_alpha), f"{name}: incomplete filtration basis")
            for b_vec, a_j in chosen_bottoms:
                top_lam = alpha * (q ** a_j)
                gen_top = generalized_eigenspace(phi, top_lam)
                n_pow = mat_pow(n_mat, a_j)
                cols_img = [mat_vec(n_pow, g) for g in gen_top]
                coeffs = solve_linear(transpose(cols_img), b_vec)
                require(coeffs is not None, f"{name}: failed homogeneous lift for depth {a_j}")
                top_vec = [
                    sum((coeffs[i] * gen_top[i][row] for i in range(len(gen_top))), Fraction(0))
                    for row in range(dim)
                ]
                chain_vecs: List[Vector] = []
                cur = top_vec
                for t in range(a_j, -1, -1):
                    chain_vecs.append(cur)
                    if t > 0:
                        cur = mat_vec(n_mat, cur)
                chain_vecs.reverse()
                require(chain_vecs[0] == b_vec, f"{name}: chain bottom mismatch")
                for t, u_vec in enumerate(chain_vecs):
                    lam_t = alpha * (q ** t)
                    shifted_t = mat_pow(mat_sub(phi, mat_scale(lam_t, eye(dim))), dim)
                    require(is_zero_vec(mat_vec(shifted_t, u_vec)), f"{name}: u_jt not homogeneous")
                extracted.append((alpha, w_alpha, a_j, chain_vecs))

        all_basis = [u for _, _, _, ch in extracted for u in ch]
        require(len(all_basis) == dim and len(span_basis(all_basis, dim)) == dim, f"{name}: Jordan basis failed")
        checks += 1

        # Verify Quadratic Weight-Excess Identity (1.1) using charpoly eigenvalues
        direct_excess = sum(mult * (weight_of_rational_eigenvalue(lam, q_sqrt) - m) for lam, mult in eig_mults.items())
        rhs_excess = 0
        by_alpha: Dict[Fraction, List[Tuple[int, int, List[Vector]]]] = {}
        for alpha, w_j, a_j, ch in extracted:
            if w_j <= m:
                by_alpha.setdefault(alpha, []).append((w_j, a_j, ch))
            else:
                rhs_excess += (a_j + 1) * (w_j + a_j - m)
        for alpha, items in by_alpha.items():
            w_a = items[0][0]
            xs = [a_j - (m - w_a) for _, a_j, _ in items]
            rhs_excess += sum(x * x for x in xs) + (m - w_a + 1) * sum(xs)
        require(direct_excess == rhs_excess, f"{name}: quadratic excess mismatch")
        checks += 1

        # Verify exterior-power exact depth threshold, multinomial coefficient, and DSL(m)
        dsl_matrix_holds = True
        dsl_sum_holds = True
        for alpha, items in by_alpha.items():
            w_a = items[0][0]
            d_a = len(items)
            a_sum = sum(a_j for _, a_j, _ in items)
            k_req = d_a * (m - w_a)
            omega = wedge_vectors([ch[0] for _, _, ch in items])
            top_wedge = wedge_vectors([ch[-1] for _, _, ch in items])
            require(not is_zero_vec(omega), f"{name}: omega_alpha vanished")

            dim_ext, cols = exterior_derivation_sparse(n_mat, d_a)
            top_sp = {i: x for i, x in enumerate(top_wedge) if x != 0}
            lhs_sp = sparse_power_apply(cols, a_sum, top_sp)
            multinom = Fraction(math.factorial(a_sum))
            for _, a_j, _ in items:
                multinom /= Fraction(math.factorial(a_j))
            exp_sp = {i: multinom * x for i, x in enumerate(omega) if x != 0}
            require(lhs_sp == exp_sp, f"{name}: multinomial identity failed")

            require(sparse_in_image_of_power(dim_ext, cols, a_sum, omega), f"{name}: omega not in im(N^A)")
            require(not sparse_in_image_of_power(dim_ext, cols, a_sum + 1, omega), f"{name}: omega in im(N^(A+1))")

            holds_mat = sparse_in_image_of_power(dim_ext, cols, k_req, omega)
            holds_sum = (a_sum >= k_req)
            require(holds_mat == holds_sum, f"{name}: DSL equivalence failed")
            dsl_matrix_holds = dsl_matrix_holds and holds_mat
            dsl_sum_holds = dsl_sum_holds and holds_sum

        if name == "eigenvalue_level_separation":
            require(not dsl_matrix_holds, "Eigenvalue-level separation should fail DSL(2) at alpha=-1")
            require(
                not check_dsl_matrix(phi, n_mat, m, q_sqrt),
                "check_dsl_matrix must reject eigenvalue_level_separation",
            )
            # Discover weight-0 eigenvalues dynamically and confirm specifically alpha=-1 fails while alpha=+1 passes
            w0_alphas = sorted(a for a in by_alpha if weight_of_rational_eigenvalue(a, q_sqrt) == 0)
            require(w0_alphas == [Fraction(-1), Fraction(1)], f"Expected weight-0 eigenvalues [-1, 1], got {w0_alphas}")
            for a_chk, exp_ok in [(Fraction(-1), False), (Fraction(1), True)]:
                w_chk = weight_of_rational_eigenvalue(a_chk, q_sqrt)
                e_chk = subspace_intersection(generalized_eigenspace(phi, a_chk), ker_n, dim)
                d_chk = len(e_chk)
                om_chk = wedge_vectors(e_chk)
                de_chk, cl_chk = exterior_derivation_sparse(n_mat, d_chk)
                got_ok = sparse_in_image_of_power(de_chk, cl_chk, d_chk * (m - w_chk), om_chk)
                require(got_ok == exp_ok, f"Eigenvalue-level separation mismatch at alpha={a_chk}")
            # Also explicitly verify weight-grouped determinant holds at w = 0 (sum depths = 3 + 1 = 4 >= 2*2)
            v_w0 = span_basis(
                [v for a0 in w0_alphas for v in generalized_eigenspace(phi, a0)], dim
            )
            e_w0 = subspace_intersection(v_w0, ker_n, dim)
            require(len(e_w0) == 2, "Expected dim(V_0 cap ker N) == 2")
            omega_w0 = wedge_vectors(e_w0)
            dim_ext_w0, cols_w0 = exterior_derivation_sparse(n_mat, 2)
            require(
                sparse_in_image_of_power(dim_ext_w0, cols_w0, 4, omega_w0),
                "Weight-grouped determinantal lifting at w=0 should hold",
            )
        if dsl_matrix_holds:
            require(direct_excess >= 0, f"{name}: DSL held yet Delta_m < 0")
            # Independently check purity via Deligne's monodromy filtration M_r V (not Theorem 1(1))
            is_pure_deligne = is_monodromy_pure(phi, n_mat, m, q_sqrt)
            is_pure_chains = all(w_j + a_j == m for _, w_j, a_j, _ in extracted)
            require(is_pure_deligne == is_pure_chains, f"{name}: Deligne purity disagreed with chain criterion")
            require((direct_excess == 0) == is_pure_deligne, f"{name}: equality purity characterization failed")
        checks += 1

    # Verify Theorem 1(3) (a) <=> (b) on explicit matrix dual-spectrum pairs (V, W)
    # Pair 1: m=2, n=2, both pure (non-semisimple V, semisimple W with identical dual spectrum)
    phi_v1, n_v1 = build_coupled_nonsemisimple_wd([(1, 0, 2), (1, 0, 2)], [(0, 1, Fraction(1))], q_sqrt)
    phi_w1, n_w1 = build_coupled_nonsemisimple_wd([(1, 0, 2), (1, 0, 2)], [], q_sqrt)
    # Pair 2: m=1, n=1, V pure (0,1), W impure (0,0)+(2,0) — spectral duals, both (a) and (b) false
    phi_v2, n_v2 = build_coupled_nonsemisimple_wd([(1, 0, 1)], [], q_sqrt)
    phi_w2, n_w2 = build_coupled_nonsemisimple_wd([(1, 0, 0), (1, 2, 0)], [], q_sqrt)
    # Pair 3: m=1, n=2 (dual weight 3): V=(0,2) has weights {0,2,4}, Delta_1(V)=+3, DSL(1) holds;
    # W=(0,2) has weights {0,2,4}, Delta_3(W)=-3, DSL(3) fails (2 < 3)
    phi_v3, n_v3 = build_coupled_nonsemisimple_wd([(1, 0, 2)], [], q_sqrt)
    phi_w3, n_w3 = build_coupled_nonsemisimple_wd([(1, 0, 2)], [], q_sqrt)

    for (pv, nv, pw, nw, m_val, n_val, exp_pures, exp_dsls) in [
        (phi_v1, n_v1, phi_w1, n_w1, 2, 2, (True, True), (True, True)),
        (phi_v2, n_v2, phi_w2, n_w2, 1, 1, (True, False), (True, False)),
        (phi_v3, n_v3, phi_w3, n_w3, 1, 2, (False, False), (True, False)),
    ]:
        ev_v = rational_eigenvalues(pv)
        ev_w = rational_eigenvalues(pw)
        qn = q ** n_val
        dual_ev_v = {qn / lam: mult for lam, mult in ev_v.items()}
        require(dual_ev_v == ev_w, "Matrix pair failed spectral duality")
        dv = sum(mult * (weight_of_rational_eigenvalue(lam, q_sqrt) - m_val) for lam, mult in ev_v.items())
        dw = sum(mult * (weight_of_rational_eigenvalue(lam, q_sqrt) - (2 * n_val - m_val)) for lam, mult in ev_w.items())
        require(dv + dw == 0, "Matrix pair failed Delta_m + Delta_{2n-m} = 0")
        pure_v = is_monodromy_pure(pv, nv, m_val, q_sqrt)
        pure_w = is_monodromy_pure(pw, nw, 2 * n_val - m_val, q_sqrt)
        dsl_v = check_dsl_matrix(pv, nv, m_val, q_sqrt)
        dsl_w = check_dsl_matrix(pw, nw, 2 * n_val - m_val, q_sqrt)
        require((pure_v, pure_w) == exp_pures, f"Individual purity mismatch: got {(pure_v, pure_w)}, expected {exp_pures}")
        require((dsl_v, dsl_w) == exp_dsls, f"Individual DSL mismatch: got {(dsl_v, dsl_w)}, expected {exp_dsls}")
        require((pure_v and pure_w) == (dsl_v and dsl_w), "Theorem 1(3) (a)<=> (b) mismatch on matrix pair")
        checks += 1

    # Basis-change invariance & exterior-derivation sign check: conjugate multi-chain WD reps
    # by a reversing + shearing basis change S so N_conj crosses basis indices and exercises
    # BOTH adjacent (Lambda^2) and non-adjacent (Lambda^3) permutation signs in exterior_derivation_sparse
    saw_neg_ext_sign = False
    saw_nonadj_ext3 = False
    for (ch_spec, coup_spec, m_val, exp_dsl, exp_pure) in [
        ([(1, 0, 2), (1, 0, 0)], [], 1, True, False),
        ([(1, 0, 3), (1, 0, 1)], [(0, 1, Fraction(1))], 2, True, False),
        ([(1, 0, 2), (1, 0, 0)], [], 2, False, False),
    ]:
        phi_0, n_0 = build_coupled_nonsemisimple_wd(ch_spec, coup_spec, q_sqrt)
        d0 = len(phi_0)
        # Reversal matrix J plus shear U: S = U @ J with exact inverse S^{-1} = J @ U^{-1}
        j_rev = zeros(d0, d0)
        for i in range(d0):
            j_rev[i][d0 - 1 - i] = Fraction(1)
        u_sh = eye(d0)
        u_sh[0][d0 - 1] = Fraction(2)
        u_sh[1][d0 - 2] = Fraction(-3)
        u_inv = eye(d0)
        u_inv[0][d0 - 1] = Fraction(-2)
        u_inv[1][d0 - 2] = Fraction(3)
        s_chg = mat_mul(u_sh, j_rev)
        s_inv = mat_mul(j_rev, u_inv)
        require(is_zero_mat(mat_sub(mat_mul(s_chg, s_inv), eye(d0))), "Basis change inverse error")
        phi_c = mat_mul(s_chg, mat_mul(phi_0, s_inv))
        n_c = mat_mul(s_chg, mat_mul(n_0, s_inv))
        # Verify exterior_derivation_sparse against independent determinant-based wedge_vectors
        # Leibniz law N_ext(e_i ^ e_j) = (N_c e_i) ^ e_j + e_i ^ (N_c e_j) across all pairs (i < j),
        # exercising odd-inversion (negative permutation sign) index crossings
        combos2 = exterior_basis_indices(d0, 2)
        idx2 = {c: pos for pos, c in enumerate(combos2)}
        _, cols_chk = exterior_derivation_sparse(n_c, 2)
        basis_e = [eye(d0)[idx] for idx in range(d0)]
        for i in range(d0):
            nei = mat_vec(n_c, basis_e[i])
            for j in range(i + 1, d0):
                nej = mat_vec(n_c, basis_e[j])
                if any(nei[t] != 0 for t in range(j + 1, d0)) or any(nej[t] != 0 for t in range(0, i)):
                    saw_neg_ext_sign = True
                lhs_sp = sparse_apply_col_op(cols_chk, {idx2[(i, j)]: Fraction(1)})
                w_left = wedge_vectors([nei, basis_e[j]])
                w_right = wedge_vectors([basis_e[i], nej])
                rhs_vec = [a + b for a, b in zip(w_left, w_right)]
                rhs_sp = {k: v for k, v in enumerate(rhs_vec) if v != 0}
                require(lhs_sp == rhs_sp, f"Exterior derivation Leibniz law failed on conjugated pair ({i},{j})")
        # Also verify Lambda^3 Leibniz identity on the 6-dim conjugated rep (exercises non-adjacent swaps)
        if d0 == 6:
            combos3 = exterior_basis_indices(d0, 3)
            idx3 = {c: pos for pos, c in enumerate(combos3)}
            _, cols_chk3 = exterior_derivation_sparse(n_c, 3)
            for i, j, k in combos3:
                nei = mat_vec(n_c, basis_e[i])
                nej = mat_vec(n_c, basis_e[j])
                nek = mat_vec(n_c, basis_e[k])
                if any(nei[t] != 0 for t in range(k + 1, d0)) or any(nek[t] != 0 for t in range(0, i)):
                    saw_nonadj_ext3 = True
                lhs3 = sparse_apply_col_op(cols_chk3, {idx3[(i, j, k)]: Fraction(1)})
                w1 = wedge_vectors([nei, basis_e[j], basis_e[k]])
                w2 = wedge_vectors([basis_e[i], nej, basis_e[k]])
                w3 = wedge_vectors([basis_e[i], basis_e[j], nek])
                rhs3_vec = [a + b + c for a, b, c in zip(w1, w2, w3)]
                rhs3 = {idx_r: v for idx_r, v in enumerate(rhs3_vec) if v != 0}
                require(lhs3 == rhs3, f"Lambda^3 exterior derivation Leibniz law failed on ({i},{j},{k})")
        require(check_dsl_matrix(phi_0, n_0, m_val, q_sqrt) == exp_dsl, "Unconjugated DSL mismatch")
        require(check_dsl_matrix(phi_c, n_c, m_val, q_sqrt) == exp_dsl, "Conjugated DSL failed basis invariance")
        require(is_monodromy_pure(phi_c, n_c, m_val, q_sqrt) == exp_pure, "Conjugated purity failed basis invariance")
    require(saw_neg_ext_sign, "Exterior derivation negative permutation sign branch was never exercised")
    require(saw_nonadj_ext3, "Lambda^3 non-adjacent index crossing was never exercised")
    checks += 1
    return checks


# ============================================================================
# Suite 2: Theorem 2 (Monoid Pushout Congruence + Stratum WSS)
# ============================================================================

def verify_monoid_pushout_congruence() -> int:
    """Compute the monoid pushout congruence on a box {0..M}^{sum r_j} of
    N^{r_1} + ... + N^{r_d} modulo 1_j ~ 1_{j'} using union-find, with M = max(4, d + 1)
    chosen so every element in B_1 = {0, 1}^{sum r_j}, every pairwise sum in B_1 + B_1,
    and every single and doubled saturation witness over B_1 x ({0} U {generators})
    fits within the congruence box {0..M}^{sum r_j}.
    Directly verifies normal-form bijection, exhaustive cancellation (integrality) on B_1,
    union-find saturation on every pair in B_1 x ({0} U {generators}), and verticality.
    """
    checks = 0
    configs = [(2, 2), (2, 3), (2, 2, 2)]
    require(len(set(configs)) == len(configs), "Duplicate monoid pushout configs")
    total_sat_pairs = 0
    for rs in configs:
        d = len(rs)
        max_coord = max(4, d + 1)  # fits all single and doubled saturation witnesses inside the box
        ranges = [itertools.product(range(max_coord + 1), repeat=r) for r in rs]
        all_nonneg = list(itertools.product(*ranges))
        idx_of = {tup: i for i, tup in enumerate(all_nonneg)}
        parent = list(range(len(all_nonneg)))

        def find(u: int) -> int:
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            return u

        def union(u: int, v: int) -> None:
            ru, rv = find(u), find(v)
            if ru != rv:
                parent[ru] = rv

        def add_t(a: Tuple[Tuple[int, ...], ...], b: Tuple[Tuple[int, ...], ...]) -> Tuple[Tuple[int, ...], ...]:
            return tuple(tuple(a[j][k] + b[j][k] for k in range(rs[j])) for j in range(d))

        def scale_t(c: int, a: Tuple[Tuple[int, ...], ...]) -> Tuple[Tuple[int, ...], ...]:
            return tuple(tuple(c * x for x in blk) for blk in a)

        # Generate pushout congruence by elementary moves: subtract 1_j from block j, add 1_{j'} to block j'
        for i, tup in enumerate(all_nonneg):
            for j in range(d):
                if min(tup[j]) >= 1:
                    for jp in range(d):
                        if jp == j or max(tup[jp]) >= max_coord:
                            continue
                        nxt = list(tup)
                        nxt[j] = tuple(x - 1 for x in tup[j])
                        nxt[jp] = tuple(x + 1 for x in tup[jp])
                        union(i, idx_of[tuple(nxt)])

        def normal_form(a: Tuple[Tuple[int, ...], ...]) -> Tuple[int, Tuple[Tuple[int, ...], ...]]:
            mins = [min(blk) for blk in a]
            return sum(mins), tuple(tuple(x - mn for x in blk) for blk, mn in zip(a, mins))

        # 1. Exact bijection on all tuples in B_1 = {0, 1}^{sum r_j}
        b1_tups = [t for t in all_nonneg if all(x <= 1 for blk in t for x in blk)]
        rep_by_nf: Dict[Tuple[int, Tuple[Tuple[int, ...], ...]], int] = {}
        nf_by_root: Dict[int, Tuple[int, Tuple[Tuple[int, ...], ...]]] = {}
        for tup in b1_tups:
            nf = normal_form(tup)
            require(nf[0] <= d < max_coord, "B_1 normal form exceeded box")
            rt = find(idx_of[tup])
            if nf in rep_by_nf:
                require(rep_by_nf[nf] == rt, "Two B_1 tuples with same normal form were not congruent")
            else:
                rep_by_nf[nf] = rt
            if rt in nf_by_root:
                require(nf_by_root[rt] == nf, "Congruent B_1 tuples had distinct normal forms")
            else:
                nf_by_root[rt] = nf

        zero_tup = tuple(tuple(0 for _ in range(r)) for r in rs)
        one_p = tuple(tuple(1 if j == 0 else 0 for _ in range(rs[j])) for j in range(d))
        require(normal_form(zero_tup)[0] == 0 and zero_tup in idx_of, "Zero element missing from P")

        # 2. Exhaustive cancellation (integrality) on ALL pairs (a, b) in B_1 x B_1
        #    for both a non-diagonal addend c1 and diagonal addend 1_P
        c_nondiag = tuple(tuple(1 if k == 0 else 0 for k in range(rs[j])) for j in range(d))
        for c_add in (c_nondiag, one_p):
            nontrivial_eq_hits = 0
            nontrivial_neq_hits = 0
            for a in b1_tups:
                ac_rt = find(idx_of[add_t(a, c_add)])
                a_rt = find(idx_of[a])
                for b in b1_tups:
                    bc_rt = find(idx_of[add_t(b, c_add)])
                    b_rt = find(idx_of[b])
                    if ac_rt == bc_rt:
                        require(a_rt == b_rt, "Integrality (cancellation) failed")
                        if a != b:
                            nontrivial_eq_hits += 1
                    else:
                        require(a_rt != b_rt, "Congruence not compatible with addition")
                        nontrivial_neq_hits += 1
            require(nontrivial_eq_hits > 0 and nontrivial_neq_hits > 0, f"Degenerate cancellation test on {rs}")

        # 3. General union-find saturation & 2-torsion-freeness:
        #    (a) 2*a ~ 2*b <=> a ~ b across every pair in B_1 x B_1 (rules out 2*x = 0 with x != 0 in P^gp)
        #    (b) On EVERY pair (a, b) in B_1 x ({0} U {1-hot generators}):
        #        (exists z in box with 2a ~ 2b + z) <=> (exists z' in box with a ~ b + z') <=> sum_min(a - b) >= 0
        for a in b1_tups:
            two_a_rt = find(idx_of[scale_t(2, a)])
            a_rt = find(idx_of[a])
            for b in b1_tups:
                two_b_rt = find(idx_of[scale_t(2, b)])
                b_rt = find(idx_of[b])
                require((two_a_rt == two_b_rt) == (a_rt == b_rt), "Saturation/2-torsion-freeness failed on B_1 x B_1")

        # Test explicit saturation implication (2*(a-b) in P <=> a-b in P) on EVERY pair in B_1 x gen_list
        gen_list = [zero_tup] + [
            tuple(tuple(1 if (jj == j and kk == k) else 0 for kk in range(rs[jj])) for jj in range(d))
            for j in range(d)
            for k in range(rs[j])
        ]
        expected_gens = 1 + sum(rs)
        expected_b1 = 2 ** sum(rs)
        require(
            len(gen_list) == expected_gens and len(set(gen_list)) == expected_gens,
            f"Incomplete generator list on {rs}: {len(gen_list)} != {expected_gens}",
        )
        require(
            all(
                all(x in (0, 1) for blk in g for x in blk)
                and ((g == zero_tup) or (sum(x for blk in g for x in blk) == 1))
                for g in gen_list
            ),
            f"Non-unit generator in gen_list on {rs}",
        )
        require(
            len(b1_tups) == expected_b1 and len(set(b1_tups)) == expected_b1,
            f"Incomplete B_1 set on {rs}: {len(b1_tups)} != {expected_b1}",
        )
        in_p_nonneg_hits = 0
        in_p_neg_hits = 0
        out_p_hits = 0
        for b in gen_list:
            # All congruence classes reachable in the FULL box {0..max_coord}^{sum r_j} as b + z and 2b + z
            b_plus_all = {
                find(idx_of[t])
                for t in all_nonneg
                if all(t[j][k] >= b[j][k] for j in range(d) for k in range(rs[j]))
            }
            two_b = scale_t(2, b)
            two_b_plus_all = {
                find(idx_of[t])
                for t in all_nonneg
                if all(t[j][k] >= two_b[j][k] for j in range(d) for k in range(rs[j]))
            }
            for a in b1_tups:
                a_rt = find(idx_of[a])
                two_a_rt = find(idx_of[scale_t(2, a)])
                diff_min_sum = sum(min(a[j][k] - b[j][k] for k in range(rs[j])) for j in range(d))
                has_neg_coord = any(a[j][k] < b[j][k] for j in range(d) for k in range(rs[j]))
                if diff_min_sum >= 0:
                    if has_neg_coord:
                        # For a - b in P with negative coordinates, place diff_min_sum * e on a block j_put
                        # where b is identically zero so 2*b + 2*z_can always fits inside {0..max_coord}
                        mins_ab = [min(a[j][k] - b[j][k] for k in range(rs[j])) for j in range(d)]
                        j_put = next(j for j in range(d) if all(x == 0 for x in b[j]))
                        z_can = tuple(
                            tuple(
                                (a[j][k] - b[j][k] - mins_ab[j]) + (diff_min_sum if j == j_put else 0)
                                for k in range(rs[j])
                            )
                            for j in range(d)
                        )
                        bz = add_t(b, z_can)
                        two_bz = add_t(two_b, scale_t(2, z_can))
                        require(
                            all(x <= max_coord for blk in two_bz for x in blk),
                            f"Doubled saturation witness exceeded box {max_coord} on {rs}: a={a}, b={b}, two_bz={two_bz}",
                        )
                        require(a_rt == find(idx_of[bz]), "Inside-P negative-coord saturation check failed")
                        require(a_rt in b_plus_all, "Inside-P element missing from b_plus_all")
                        require(
                            two_a_rt == find(idx_of[two_bz]) and two_a_rt in two_b_plus_all,
                            "Inside-P doubled saturation witness failed",
                        )
                        in_p_neg_hits += 1
                    else:
                        z_diff = tuple(tuple(a[j][k] - b[j][k] for k in range(rs[j])) for j in range(d))
                        bz = add_t(b, z_diff)
                        two_bz = add_t(two_b, scale_t(2, z_diff))
                        require(
                            a_rt == find(idx_of[bz]) and a_rt in b_plus_all,
                            "Inside-P nonneg-coord saturation check failed",
                        )
                        require(
                            two_a_rt == find(idx_of[two_bz]) and two_a_rt in two_b_plus_all,
                            "Inside-P nonneg-coord doubled saturation check failed",
                        )
                        in_p_nonneg_hits += 1
                else:
                    require(a_rt not in b_plus_all, "Outside-P element unexpectedly in P")
                    require(two_a_rt not in two_b_plus_all, "Saturation failed: 2*(a-b) landed in P for a-b outside P")
                    out_p_hits += 1
        cfg_pairs = in_p_nonneg_hits + in_p_neg_hits + out_p_hits
        require(
            in_p_nonneg_hits > 0
            and in_p_neg_hits > 0
            and out_p_hits > 0
            and (cfg_pairs == expected_gens * expected_b1),
            f"Incomplete saturation coverage on {rs}",
        )
        total_sat_pairs += cfg_pairs

        # 4. Union-find verticality check: every generator e_{j,k} of P has an explicit y in B_1
        #    such that e_{j,k} + y ~ 1_P in the union-find congruence
        one_p_rt = find(idx_of[one_p])
        for j in range(d):
            for k in range(rs[j]):
                gen_jk = tuple(
                    tuple(1 if (jj == j and kk == k) else 0 for kk in range(rs[jj])) for jj in range(d)
                )
                comp_jk = tuple(
                    tuple(1 if (jj == j and kk != k) else 0 for kk in range(rs[jj])) for jj in range(d)
                )
                require(find(idx_of[add_t(gen_jk, comp_jk)]) == one_p_rt, f"Verticality failed on gen ({j},{k})")
        checks += 1
    require(total_sat_pairs == 720, f"Total saturation pairs mismatch: {total_sat_pairs} != 720")
    return checks


class StratumModel:
    """Exact algebraic cohomology model of a strictly semistable degeneration X = U D_a
    of pure dimension n with Poincare pairings, geometric Frobenius (including non-scalar
    odd-degree actions), and restriction/Gysin maps indexed by cohomological degree deg.
    """

    def __init__(self, n: int, q: Fraction = Fraction(4)) -> None:
        self.n = n
        self.q = q
        self.strata_by_size: Dict[int, List[Tuple[int, ...]]] = {}
        self.dims: Dict[Tuple[Tuple[int, ...], int], int] = {}
        self.pairings: Dict[Tuple[Tuple[int, ...], int], Matrix] = {}
        self.frobs: Dict[Tuple[Tuple[int, ...], int], Matrix] = {}
        self.rhos: Dict[Tuple[Tuple[int, ...], Tuple[int, ...], int], Matrix] = {}
        self.gysins: Dict[Tuple[Tuple[int, ...], Tuple[int, ...], int], Matrix] = {}

    def add_stratum(
        self,
        stratum: Tuple[int, ...],
        deg_dims: Dict[int, int],
        pairings: Dict[int, Matrix],
        frobs: Optional[Dict[int, Matrix]] = None,
    ) -> None:
        sz = len(stratum)
        self.strata_by_size.setdefault(sz, []).append(stratum)
        delta = self.n + 1 - sz
        for deg in range(2 * delta + 1):
            d_loc = deg_dims.get(deg, 0)
            self.dims[(stratum, deg)] = d_loc
            if d_loc > 0:
                require(deg in pairings, f"Missing Poincare pairing for {stratum} deg={deg}")
                check_rect(pairings[deg], d_loc, d_loc)
                self.pairings[(stratum, deg)] = pairings[deg]
                if frobs is not None and deg in frobs:
                    check_rect(frobs[deg], d_loc, d_loc)
                    self.frobs[(stratum, deg)] = frobs[deg]
                else:
                    require(deg % 2 == 0, f"Odd-degree stratum {stratum} deg={deg} requires explicit Frobenius")
                    self.frobs[(stratum, deg)] = mat_scale(self.q ** (deg // 2), eye(d_loc))

    def add_rho(self, small: Tuple[int, ...], big: Tuple[int, ...], deg: int, mat: Matrix) -> None:
        check_rect(mat)
        self.rhos[(small, big, deg)] = mat

    def add_gysin(self, big: Tuple[int, ...], small: Tuple[int, ...], deg: int, mat: Matrix) -> None:
        check_rect(mat)
        self.gysins[(big, small, deg)] = mat

    def verify_projection_formula(self) -> None:
        """Independently verify completeness (even when lower strata are omitted), exact matrix
        shapes, Poincare non-degeneracy, pure Weil-weight Frobenius on every stratum, stratum
        Frobenius similitude, Poincare adjointness (projection formula), and Frobenius equivariance
        across EVERY codimension-1 stratum pair and EVERY cohomological degree.
        """
        require(1 in self.strata_by_size and len(self.strata_by_size[1]) > 0, "Model has no top-dimensional components")
        # Extract exact integer q_sqrt (here q = 4 -> q_sqrt = 2)
        q_sqrt = Fraction(math.isqrt(self.q.numerator), math.isqrt(self.q.denominator))
        require(q_sqrt * q_sqrt == self.q, f"Non-square rational q={self.q}")
        for sz, strata in self.strata_by_size.items():
            delta = self.n + 1 - sz
            q_delta = self.q ** delta
            for st in strata:
                for deg in range(2 * delta + 1):
                    d_l = self.dims.get((st, deg), 0)
                    d_r = self.dims.get((st, 2 * delta - deg), 0)
                    require(d_l == d_r, f"Poincare dim mismatch on {st} deg={deg}")
                    if d_l > 0:
                        p_mat = self.pairings[(st, deg)]
                        p_dual = self.pairings[(st, 2 * delta - deg)]
                        check_rect(p_mat, d_l, d_r)
                        require(mat_det(p_mat) != 0, f"Stratum pairing degenerate on {st} deg={deg}")
                        sgn_pd = Fraction(-1 if ((deg * (2 * delta - deg)) & 1) else 1)
                        require(
                            is_zero_mat(mat_sub(transpose(p_mat), mat_scale(sgn_pd, p_dual))),
                            f"Stratum pairing graded symmetry failed on {st} deg={deg}",
                        )
                        f_l = self.frobs[(st, deg)]
                        f_r = self.frobs[(st, 2 * delta - deg)]
                        check_rect(f_l, d_l, d_l)
                        check_rect(f_r, d_r, d_r)
                        verify_pure_weil_weight(f_l, deg, q_sqrt, f"Stratum {st} deg={deg}")
                        require(
                            is_zero_mat(mat_sub(mat_mul(transpose(f_l), mat_mul(p_mat, f_r)), mat_scale(q_delta, p_mat))),
                            f"Stratum Frobenius similitude failed on {st} deg={deg}",
                        )

        # Iterate over ALL big strata of size >= 2 so omitting an entire lower stratum level is caught
        for big_sz, bigs in self.strata_by_size.items():
            if big_sz <= 1:
                continue
            small_set = set(self.strata_by_size.get(big_sz - 1, []))
            delta_big = self.n + 1 - big_sz
            for big in bigs:
                for pos in range(big_sz):
                    small = big[:pos] + big[pos + 1:]
                    require(small in small_set, f"Missing codim-1 face {small} of {big}")
                    for deg_dual in range(2 * delta_big + 1):
                        deg = 2 * delta_big - deg_dual
                        d_sm_dual = self.dims.get((small, deg_dual), 0)
                        d_bg_dual = self.dims.get((big, deg_dual), 0)
                        if d_sm_dual > 0 and d_bg_dual > 0:
                            require(
                                (small, big, deg_dual) in self.rhos,
                                f"Missing explicit restriction map for {small}->{big}, deg={deg_dual}",
                            )
                            require(
                                (big, small, deg) in self.gysins,
                                f"Missing explicit Gysin map for {big}->{small}, deg={deg}",
                            )
                            rho_mat = self.rhos[(small, big, deg_dual)]
                            g_mat = self.gysins[(big, small, deg)]
                            d_sm_g = self.dims.get((small, deg + 2), 0)
                            d_bg_g = self.dims.get((big, deg), 0)
                            check_rect(rho_mat, d_bg_dual, d_sm_dual)
                            check_rect(g_mat, d_sm_g, d_bg_g)
                            p_big = self.pairings[(big, deg_dual)]
                            p_small = self.pairings[(small, deg_dual)]
                            lhs = mat_mul(p_small, g_mat)
                            rhs = mat_mul(transpose(rho_mat), p_big)
                            require(is_zero_mat(mat_sub(lhs, rhs)), f"Projection formula failed for {big}->{small}, deg={deg}")
                            f_big_d = self.frobs[(big, deg_dual)]
                            f_small_d = self.frobs[(small, deg_dual)]
                            require(
                                is_zero_mat(mat_sub(mat_mul(f_big_d, rho_mat), mat_mul(rho_mat, f_small_d))),
                                f"Restriction Frobenius equivariance failed for {small}->{big}, deg={deg_dual}",
                            )
                            f_small_g = self.frobs[(small, deg + 2)]
                            f_big_g = self.frobs[(big, deg)]
                            require(
                                is_zero_mat(mat_sub(mat_mul(f_small_g, g_mat), mat_scale(self.q, mat_mul(g_mat, f_big_g)))),
                                f"Gysin Frobenius equivariance failed for {big}->{small}, deg={deg}",
                            )

        # Reject any extraneous or mis-shaped restriction/Gysin maps registered for invalid or zero-dim degrees
        all_strata = {st for strata in self.strata_by_size.values() for st in strata}
        for (small, big, deg_r), rho_mat in self.rhos.items():
            require(small in all_strata and big in all_strata and len(big) == len(small) + 1, f"Invalid rho strata {small}->{big}")
            require(any(big[:pos] + big[pos + 1:] == small for pos in range(len(big))), f"Non-face rho {small}->{big}")
            d_sm = self.dims.get((small, deg_r), 0)
            d_bg = self.dims.get((big, deg_r), 0)
            require(d_sm > 0 and d_bg > 0, f"Extraneous rho registered for zero-dim degree {deg_r} on {small}->{big}")
            check_rect(rho_mat, d_bg, d_sm)
        for (big, small, deg_g), g_mat in self.gysins.items():
            require(small in all_strata and big in all_strata and len(big) == len(small) + 1, f"Invalid gysin strata {big}->{small}")
            require(any(big[:pos] + big[pos + 1:] == small for pos in range(len(big))), f"Non-face gysin {big}->{small}")
            d_sm_g = self.dims.get((small, deg_g + 2), 0)
            d_bg_g = self.dims.get((big, deg_g), 0)
            require(d_sm_g > 0 and d_bg_g > 0, f"Extraneous gysin registered for zero-dim degree {deg_g} on {big}->{small}")
            check_rect(g_mat, d_sm_g, d_bg_g)


def make_ngon_model(num_verts: int) -> StratumModel:
    mdl = StratumModel(1)
    for v in range(num_verts):
        mdl.add_stratum((v,), {0: 1, 2: 1}, {0: eye(1), 2: eye(1)})
    edges = sorted({(min(v, (v + 1) % num_verts), max(v, (v + 1) % num_verts)) for v in range(num_verts)})
    for e in edges:
        mdl.add_stratum(e, {0: 1}, {0: eye(1)})
        for v in e:
            mdl.add_rho((v,), e, 0, eye(1))
            # Point pushforward H^0(pt) -> H^2(P^1): 1 |-> [pt]
            mdl.add_gysin(e, (v,), 0, eye(1))
    mdl.verify_projection_formula()
    return mdl


def make_blowup_p2_model() -> StratumModel:
    mdl = StratumModel(2)
    # Bl_p(P^2): H^2 basis (H, E) with H^2 = 1, E^2 = -1; gluing curve C = E has [C] = E on (0) and [C] = L on (1)
    p_h2_bl = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]]
    mdl.add_stratum((0,), {0: 1, 2: 2, 4: 1}, {0: eye(1), 2: p_h2_bl, 4: eye(1)})
    mdl.add_stratum((1,), {0: 1, 2: 1, 4: 1}, {0: eye(1), 2: eye(1), 4: eye(1)})
    mdl.add_stratum((0, 1), {0: 1, 2: 1}, {0: eye(1), 2: eye(1)})
    mdl.add_rho((0,), (0, 1), 0, eye(1))
    mdl.add_rho((0,), (0, 1), 2, [[Fraction(0), Fraction(-1)]])  # (H, E) . E = (0, -1)
    mdl.add_gysin((0, 1), (0,), 0, [[Fraction(0)], [Fraction(1)]])  # 1_E |-> [E]
    mdl.add_gysin((0, 1), (0,), 2, eye(1))  # [pt]_E |-> [pt]
    mdl.add_rho((1,), (0, 1), 0, eye(1))
    mdl.add_rho((1,), (0, 1), 2, eye(1))  # L . L = 1
    mdl.add_gysin((0, 1), (1,), 0, eye(1))  # 1_L |-> [L]
    mdl.add_gysin((0, 1), (1,), 2, eye(1))  # [pt]_L |-> [pt]
    mdl.verify_projection_formula()
    return mdl


def make_kulikov_k3_tetrahedron_model() -> StratumModel:
    mdl = StratumModel(2)
    # Each component is Bl_6(P^2) with H^2 basis (H, E_1..E_6), H^2=1, E_r^2=-1.
    # Each edge curve C_{vu} on component v has class [C_{vu}] = H - E_{2s+1} - E_{2s+2} (self-intersection -1).
    p_h2 = eye(7)
    for idx in range(1, 7):
        p_h2[idx][idx] = Fraction(-1)
    for v in range(4):
        mdl.add_stratum((v,), {0: 1, 2: 7, 4: 1}, {0: eye(1), 2: p_h2, 4: eye(1)})
    edges = list(itertools.combinations(range(4), 2))
    faces = list(itertools.combinations(range(4), 3))
    for e in edges:
        mdl.add_stratum(e, {0: 1, 2: 1}, {0: eye(1), 2: eye(1)})
    for f in faces:
        mdl.add_stratum(f, {0: 1}, {0: eye(1)})
    for v in range(4):
        others = [u for u in range(4) if u != v]
        for slot, u in enumerate(others):
            e = (min(v, u), max(v, u))
            # Restriction H^2(Bl_6(P^2)) -> H^2(C): D |-> D . (H - E_{2s+1} - E_{2s+2})
            # Since E_r^2 = -1, D . (-E_r) = +coeff(E_r)
            rho_row = [Fraction(1)] + [Fraction(0)] * 6
            rho_row[2 * slot + 1] = Fraction(1)
            rho_row[2 * slot + 2] = Fraction(1)
            # Gysin H^0(C) -> H^2(Bl_6(P^2)): 1_C |-> [C] = H - E_{2s+1} - E_{2s+2}
            gys_col = [[Fraction(1)]] + [[Fraction(0)] for _ in range(6)]
            gys_col[2 * slot + 1] = [Fraction(-1)]
            gys_col[2 * slot + 2] = [Fraction(-1)]
            mdl.add_rho((v,), e, 0, eye(1))
            mdl.add_rho((v,), e, 2, [rho_row])
            mdl.add_gysin(e, (v,), 0, gys_col)
            mdl.add_gysin(e, (v,), 2, eye(1))
    for f in faces:
        for pos in range(3):
            e = f[:pos] + f[pos + 1:]
            mdl.add_rho(e, f, 0, eye(1))
            mdl.add_gysin(f, e, 0, eye(1))
    mdl.verify_projection_formula()
    return mdl


def make_blowup_p3_model() -> StratumModel:
    mdl = StratumModel(3)
    # Bl_p(P^3): H^2 basis (H, E), H^4 basis (H^2, -E^2) dual under H^3=1, E^3=1 -> diag(1, 1)
    # Gluing surface E = P^2 has H^2 = Z*h, H^4 = Z*pt; [E]|_E = -h, (-E^2)|_E = +pt
    mdl.add_stratum((0,), {0: 1, 2: 2, 4: 2, 6: 1}, {0: eye(1), 2: eye(2), 4: eye(2), 6: eye(1)})
    mdl.add_stratum((1,), {0: 1, 2: 1, 4: 1, 6: 1}, {0: eye(1), 2: eye(1), 4: eye(1), 6: eye(1)})
    mdl.add_stratum((0, 1), {0: 1, 2: 1, 4: 1}, {0: eye(1), 2: eye(1), 4: eye(1)})
    mdl.add_rho((0,), (0, 1), 0, eye(1))
    mdl.add_rho((0,), (0, 1), 2, [[Fraction(0), Fraction(-1)]])
    mdl.add_rho((0,), (0, 1), 4, [[Fraction(0), Fraction(1)]])
    mdl.add_gysin((0, 1), (0,), 0, [[Fraction(0)], [Fraction(1)]])   # 1_E |-> [E]
    mdl.add_gysin((0, 1), (0,), 2, [[Fraction(0)], [Fraction(-1)]])  # h |-> -[-E^2] = E^2
    mdl.add_gysin((0, 1), (0,), 4, eye(1))                           # [pt]_E |-> [pt]
    mdl.add_rho((1,), (0, 1), 0, eye(1))
    mdl.add_rho((1,), (0, 1), 2, eye(1))
    mdl.add_rho((1,), (0, 1), 4, eye(1))
    mdl.add_gysin((0, 1), (1,), 0, eye(1))
    mdl.add_gysin((0, 1), (1,), 2, eye(1))
    mdl.add_gysin((0, 1), (1,), 4, eye(1))
    mdl.verify_projection_formula()
    return mdl


def make_ruled_elliptic_model() -> StratumModel:
    """Non-Tate strictly semistable degeneration X = (E x P^1) cup_E (E x P^1) of dim n = 2,
    where E is an elliptic curve with H^1(E) = Q^2, symplectic pairing J, and genuinely
    non-scalar irreducible Frobenius phi_E = [[0, -q], [1, 1]] (charpoly x^2 - x + q,
    phi_E^T J phi_E = q J). Smooth deformation is E x P^1 with Betti numbers (1, 2, 2, 2, 1).
    """
    q = Fraction(4)
    mdl = StratumModel(2, q=q)
    j_mat = [[Fraction(0), Fraction(1)], [Fraction(-1), Fraction(0)]]
    phi_e = [[Fraction(0), -q], [Fraction(1), Fraction(1)]]
    q_phi_e = mat_scale(q, phi_e)
    p_h2_ep1 = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    comp_dims = {0: 1, 1: 2, 2: 2, 3: 2, 4: 1}
    comp_pair = {0: eye(1), 1: j_mat, 2: p_h2_ep1, 3: j_mat, 4: eye(1)}
    comp_frob = {
        0: eye(1),
        1: phi_e,
        2: mat_scale(q, eye(2)),
        3: q_phi_e,
        4: mat_scale(q * q, eye(1)),
    }
    for v in (0, 1):
        mdl.add_stratum((v,), comp_dims, comp_pair, comp_frob)
    mdl.add_stratum(
        (0, 1),
        {0: 1, 1: 2, 2: 1},
        {0: eye(1), 1: j_mat, 2: eye(1)},
        {0: eye(1), 1: phi_e, 2: mat_scale(q, eye(1))},
    )
    # Inclusion E x {0} -> E x P^1: H^2 basis is ([pt]_E x 1, 1_E x h)
    for v in (0, 1):
        mdl.add_rho((v,), (0, 1), 0, eye(1))
        mdl.add_rho((v,), (0, 1), 1, eye(2))
        mdl.add_rho((v,), (0, 1), 2, [[Fraction(1), Fraction(0)]])
        mdl.add_gysin((0, 1), (v,), 0, [[Fraction(0)], [Fraction(1)]])
        mdl.add_gysin((0, 1), (v,), 1, eye(2))
        mdl.add_gysin((0, 1), (v,), 2, eye(1))
    mdl.verify_projection_formula()
    return mdl


def check_stratum_wss(
    mdl: StratumModel,
    expected_betti: Dict[int, int],
    expect_nonscalar_frob: bool = False,
) -> int:
    """Verify eq. (2.1) with Tate twist (-i) and row weight b:
    - Frobenius equivariance phi_{p+1,b} d_1^{p,b} = d_1^{p,b} phi_{p,b} (including non-scalar odd rows)
    - Absolute Frobenius similitude F_{p,b}^T P_{p,b} F_{-p,2n-b} = q^n P_{p,b}
    - d_1^2 = 0 under Nakkajima (5.5.1): (-1)^{i+p} G + (-1)^i rho
    - Non-degenerate E_1 pairings det(P_{p,b}) != 0
    - Exact Nakkajima self-adjointness (2.2): d_1^{p,b}^T P_{p+1,b} = P_{p,b} d_1^{-p-1,2n-b}
    - Induced E_2 pairing non-degeneracy det(P_{E_2}) != 0 and E_2 weight balance Delta_m + Delta_{2n-m} = 0
    - Negative controls: wrong twist (-i-p) breaks equivariance; inverted G/rho sign breaks (2.2)
    """
    n = mdl.n
    q = mdl.q
    q_n = q ** n

    def is_scalar_mat(m: Matrix) -> bool:
        d = len(m)
        if d <= 1:
            return True
        diag0 = m[0][0]
        for r in range(d):
            for c in range(d):
                if r == c:
                    if m[r][c] != diag0:
                        return False
                elif m[r][c] != 0:
                    return False
        return True

    def e1_blocks(p: int, b: int) -> List[Tuple[int, Tuple[int, ...], int, int]]:
        blocks: List[Tuple[int, Tuple[int, ...], int, int]] = []
        offset = 0
        for i in range(max(0, -p), n + 2):
            sz = 2 * i + p + 1
            delta = n + 1 - sz
            if delta < 0 or sz not in mdl.strata_by_size:
                continue
            deg = b - 2 * i
            if deg < 0 or deg > 2 * delta:
                continue
            for stratum in mdl.strata_by_size[sz]:
                d_loc = mdl.dims.get((stratum, deg), 0)
                if d_loc > 0:
                    blocks.append((i, stratum, deg, offset))
                    offset += d_loc
        return blocks

    def total_dim(blocks: Sequence[Tuple[int, Tuple[int, ...], int, int]]) -> int:
        if not blocks:
            return 0
        _, st, deg, off = blocks[-1]
        return off + mdl.dims[(st, deg)]

    def frob_matrix(p: int, b: int, wrong_twist: bool = False) -> Matrix:
        """Geometric Frobenius on E_1^{p,b}: on H^{deg}(D_I)(-i), acts by q^i * F_{D_I, deg}
        (pure of weight deg + 2i = b). When wrong_twist=True, uses erroneous twist (-i-p).
        """
        blocks = e1_blocks(p, b)
        dim = total_dim(blocks)
        mat = zeros(dim, dim)
        for i, st, deg, off in blocks:
            twist_exp = i + (p if wrong_twist else 0)
            twist_fac = (q ** twist_exp) if twist_exp >= 0 else Fraction(1) / (q ** (-twist_exp))
            f_loc = mdl.frobs[(st, deg)]
            d_loc = mdl.dims[(st, deg)]
            for r in range(d_loc):
                for c in range(d_loc):
                    mat[off + r][off + c] = twist_fac * f_loc[r][c]
        return mat

    def d1_matrix(p: int, b: int, invert_rel_sign: bool = False) -> Matrix:
        src = e1_blocks(p, b)
        dst = e1_blocks(p + 1, b)
        n_src, n_dst = total_dim(src), total_dim(dst)
        mat = zeros(n_dst, n_src)
        dst_map = {(i, st, deg): off for i, st, deg, off in dst}
        for i, st, deg, src_off in src:
            sz = len(st)
            # Nakkajima (5.5.1) under p = -k_N, i = j_N + k_N:
            # Gysin sign = (-1)^{i+p}, restriction sign = (-1)^i
            rho_sgn = Fraction(-1 if (i & 1) else 1)
            if invert_rel_sign:
                rho_sgn = -rho_sgn
            for big in mdl.strata_by_size.get(sz + 1, []):
                if (st, big, deg) in mdl.rhos and (i, big, deg) in dst_map:
                    inc = Fraction(0)
                    for pos in range(sz + 1):
                        if big[:pos] + big[pos + 1:] == st:
                            inc = Fraction(-1 if (pos & 1) else 1)
                            break
                    rmat = mdl.rhos[(st, big, deg)]
                    doff = dst_map[(i, big, deg)]
                    for r in range(len(rmat)):
                        for c in range(len(rmat[0])):
                            mat[doff + r][src_off + c] += rho_sgn * inc * rmat[r][c]
            if i >= 1:
                g_sgn = Fraction(-1 if ((i + p) & 1) else 1)
                for pos in range(sz):
                    small = st[:pos] + st[pos + 1:]
                    if (st, small, deg) in mdl.gysins and (i - 1, small, deg + 2) in dst_map:
                        inc = Fraction(-1 if (pos & 1) else 1)
                        gmat = mdl.gysins[(st, small, deg)]
                        doff = dst_map[(i - 1, small, deg + 2)]
                        for r in range(len(gmat)):
                            for c in range(len(gmat[0])):
                                mat[doff + r][src_off + c] += g_sgn * inc * gmat[r][c]
        return mat

    def pairing_matrix(p: int, b: int) -> Matrix:
        left = e1_blocks(p, b)
        right = e1_blocks(-p, 2 * n - b)
        n_l, n_r = total_dim(left), total_dim(right)
        mat = zeros(n_l, n_r)
        r_map = {(i, st, deg): off for i, st, deg, off in right}
        for i, st, deg, loff in left:
            j = i + p
            delta = n + 1 - len(st)
            dual_key = (j, st, 2 * delta - deg)
            require(dual_key in r_map, f"Missing dual block {dual_key}")
            roff = r_map[dual_key]
            pmat = mdl.pairings[(st, deg)]
            for r in range(len(pmat)):
                for c in range(len(pmat[0])):
                    mat[loff + r][roff + c] = pmat[r][c]
        return mat

    def e2_rep_basis(p: int, b: int) -> List[Vector]:
        """Return representatives of a basis of E_2^{p,b} = ker(d_1^{p,b}) / im(d_1^{p-1,b})."""
        d_cur = total_dim(e1_blocks(p, b))
        if d_cur == 0:
            return []
        d_out = d1_matrix(p, b)
        ker = kernel_basis(d_out) if d_out and d_out[0] else [
            [Fraction(1 if i == j else 0) for i in range(d_cur)] for j in range(d_cur)
        ]
        d_in = d1_matrix(p - 1, b)
        im_in = image_basis(d_in) if d_in and d_in[0] else []
        reps: List[Vector] = []
        span_so_far = list(im_in)
        for v in ker:
            if not in_span(v, span_so_far):
                reps.append(v)
                span_so_far.append(v)
        return reps

    checks = 0
    q_sqrt = Fraction(math.isqrt(q.numerator), math.isqrt(q.denominator))
    saw_broken_sign = False
    saw_broken_twist = False
    saw_nonscalar_frob = False
    e2_dims: Dict[Tuple[int, int], int] = {}
    for b in range(0, 2 * n + 1):
        row_active = any(len(e1_blocks(p, b)) > 0 for p in range(-n - 1, n + 2))
        # 1. Tate-twist Frobenius purity (exact Weil weight b), absolute similitude F^T P F = q^n P,
        #    wrong-twist negative control, and d_1^2 = 0
        for p in range(-n - 1, n + 1):
            p_curr_f = pairing_matrix(p, b)
            if p_curr_f:
                f_l = frob_matrix(p, b)
                f_r = frob_matrix(-p, 2 * n - b)
                verify_pure_weil_weight(f_l, b, q_sqrt, f"E_1^{{{p},{b}}}")
                require(
                    is_zero_mat(mat_sub(mat_mul(transpose(f_l), mat_mul(p_curr_f, f_r)), mat_scale(q_n, p_curr_f))),
                    f"E_1 absolute Frobenius similitude F^T P F = q^n P failed at n={n}, b={b}, p={p}",
                )
            d_p = d1_matrix(p, b)
            d_p1 = d1_matrix(p + 1, b)
            if d_p and d_p[0]:
                f_src = frob_matrix(p, b)
                f_dst = frob_matrix(p + 1, b)
                require(
                    is_zero_mat(mat_sub(mat_mul(f_dst, d_p), mat_mul(d_p, f_src))),
                    f"d_1 failed Frobenius equivariance at n={n}, b={b}, p={p}",
                )
                if not is_zero_mat(d_p):
                    if (not is_scalar_mat(f_src)) or (not is_scalar_mat(f_dst)):
                        saw_nonscalar_frob = True
                    f_src_bad = frob_matrix(p, b, wrong_twist=True)
                    f_dst_bad = frob_matrix(p + 1, b, wrong_twist=True)
                    require(
                        not is_zero_mat(mat_sub(mat_mul(f_dst_bad, d_p), mat_mul(d_p, f_src_bad))),
                        f"Wrong twist (-i-p) unexpectedly commuted with nonzero d_1 at n={n}, b={b}, p={p}",
                    )
                    saw_broken_twist = True
            if d_p and d_p1 and d_p[0] and d_p1[0]:
                require(is_zero_mat(mat_mul(d_p1, d_p)), f"d_1^2 != 0 at n={n}, b={b}, p={p}")
        if row_active:
            checks += 1

        # 2. Non-degeneracy of E_1 pairing & Nakkajima self-adjointness (2.2):
        #    d_1^{p,b}^T @ P_{p+1,b} == P_{p,b} @ d_1^{-p-1, 2n-b}
        for p in range(-n - 1, n + 1):
            p_curr = pairing_matrix(p, b)
            if p_curr:
                require(mat_det(p_curr) != 0, f"E_1 pairing degenerate at n={n}, b={b}, p={p}")
            d_left = d1_matrix(p, b)
            p_next = pairing_matrix(p + 1, b)
            d_right = d1_matrix(-p - 1, 2 * n - b)
            n_src = total_dim(e1_blocks(p, b))
            n_rhs = total_dim(e1_blocks(-p - 1, 2 * n - b))
            if n_src == 0 or n_rhs == 0:
                continue
            term1 = mat_mul(transpose(d_left), p_next) if p_next and p_next[0] else zeros(n_src, n_rhs)
            term2 = mat_mul(p_curr, d_right) if p_curr and d_right and d_right[0] else zeros(n_src, n_rhs)
            require(is_zero_mat(mat_sub(term1, term2)), f"Nakkajima self-adjointness (2.2) failed at n={n}, b={b}, p={p}")

            # Negative control: inverting relative sign between G and rho breaks (2.2) whenever both sides nonzero
            d_left_bad = d1_matrix(p, b, invert_rel_sign=True)
            d_right_bad = d1_matrix(-p - 1, 2 * n - b, invert_rel_sign=True)
            t1_bad = mat_mul(transpose(d_left_bad), p_next) if p_next and p_next[0] else zeros(n_src, n_rhs)
            t2_bad = mat_mul(p_curr, d_right_bad) if p_curr and d_right_bad and d_right_bad[0] else zeros(n_src, n_rhs)
            if not is_zero_mat(mat_sub(t1_bad, t2_bad)):
                saw_broken_sign = True
        if row_active:
            checks += 1

        # 3. Induced E_2 perfect pairing (nonzero determinant)
        for p in range(-n, n + 1):
            reps_l = e2_rep_basis(p, b)
            reps_r = e2_rep_basis(-p, 2 * n - b)
            require(len(reps_l) == len(reps_r), f"E_2 dim mismatch at n={n}, p={p}, b={b}")
            e2_dims[(p, b)] = len(reps_l)
            if reps_l:
                p_mat = pairing_matrix(p, b)
                dim_l = len(reps_l[0])
                dim_r = len(reps_r[0])
                gram_e2 = [
                    [
                        sum((reps_l[a][r] * p_mat[r][c] * reps_r[c_idx][c] for r in range(dim_l) for c in range(dim_r)), Fraction(0))
                        for c_idx in range(len(reps_r))
                    ]
                    for a in range(len(reps_l))
                ]
                require(mat_det(gram_e2) != 0, f"Induced E_2 pairing degenerate at n={n}, p={p}, b={b}")

    require(saw_broken_sign, f"Sign-inversion negative control did not trigger on n={n}")
    require(saw_broken_twist, f"Wrong-twist negative control did not trigger on n={n}")
    if expect_nonscalar_frob:
        require(saw_nonscalar_frob, "Expected genuinely non-scalar Frobenius equivariance check")
    # Check weight balance Delta_m + Delta_{2n-m} = 0 using true row weight b
    for m in range(0, 2 * n + 1):
        delta_m = sum(e2_dims[(p, b)] * (b - m) for (p, b) in e2_dims if p + b == m)
        delta_dual = sum(e2_dims[(p, b)] * (b - (2 * n - m)) for (p, b) in e2_dims if p + b == 2 * n - m)
        require(delta_m + delta_dual == 0, f"E_2 weight balance failed at n={n}, m={m}")
        if m in expected_betti:
            betti_m = sum(e2_dims[(p, b)] for (p, b) in e2_dims if p + b == m)
            require(betti_m == expected_betti[m], f"Betti b_{m} mismatch: {betti_m} != {expected_betti[m]}")
    checks += 1
    return checks


def verify_higher_degree_weil_purity() -> int:
    """Exercise rational-root, odd-degree, self-reciprocality, and Joukowsky-Sturm
    branches of is_pure_weil_weight across degrees 2, 3, 4, and 6 on pure and impure
    matrices (verifying each distinct rejection branch without try/except).
    """
    q_sqrt = Fraction(2)

    def block_diag_m(mats: Sequence[Matrix]) -> Matrix:
        tot = sum(len(m) for m in mats)
        out = zeros(tot, tot)
        off = 0
        for m in mats:
            k = len(m)
            for r in range(k):
                for c in range(k):
                    out[off + r][off + c] = m[r][c]
            off += k
        return out

    def comp_poly(coeffs: Sequence[Fraction]) -> Matrix:
        # Companion matrix for monic x^d + c_{d-1}*x^{d-1} + ... + c_0, coeffs = [c_0, ..., c_{d-1}, 1]
        d_p = len(coeffs) - 1
        m = zeros(d_p, d_p)
        for i in range(d_p - 1):
            m[i + 1][i] = Fraction(1)
        for i in range(d_p):
            m[i][d_p - 1] = -coeffs[i]
        return m

    # Pure degree-4 (deg_rem = 4): (x^2 - x + 4)(x^2 + x + 4)
    m_pure4 = block_diag_m([
        comp_poly([Fraction(4), Fraction(-1), Fraction(1)]),
        comp_poly([Fraction(4), Fraction(1), Fraction(1)]),
    ])
    ok, reason = is_pure_weil_weight(m_pure4, 1, q_sqrt)
    require(ok, f"Higher-degree pure deg-4 rejected: {reason}")
    # Pure irrational degree-6 (deg_rem = 6, no rational roots): (x^2 - x + 4)(x^2 + x + 4)(x^2 - 2x + 4)
    m_pure6_irr = block_diag_m([
        comp_poly([Fraction(4), Fraction(-1), Fraction(1)]),
        comp_poly([Fraction(4), Fraction(1), Fraction(1)]),
        comp_poly([Fraction(4), Fraction(-2), Fraction(1)]),
    ])
    ok, reason = is_pure_weil_weight(m_pure6_irr, 1, q_sqrt)
    require(ok, f"Higher-degree pure irrational deg-6 rejected: {reason}")
    # Pure mixed rational + irrational degree-6: (x - 2)(x + 2)(x^2 - 3x + 4)(x^2 + 2x + 4)
    m_pure6_mix = block_diag_m([
        [[Fraction(2)]],
        [[Fraction(-2)]],
        comp_poly([Fraction(4), Fraction(-3), Fraction(1)]),
        comp_poly([Fraction(4), Fraction(2), Fraction(1)]),
    ])
    ok, reason = is_pure_weil_weight(m_pure6_mix, 1, q_sqrt)
    require(ok, f"Higher-degree pure mixed deg-6 rejected: {reason}")

    # Impure negative controls isolating each distinct rejection branch via exact reason substring:
    # 1. Non-self-reciprocal irrational deg-4: x^4 + 7x^2 + x + 16 (no rational roots; naive Q(y)=y^2-1 sits in (-4,4))
    # 2. Self-reciprocal deg-4 with 1/2 Sturm roots inside (-4,4): (x^2 - x + 4)(x^2 - 6x + 4) (roots 3 +/- sqrt(5))
    # 3. Self-reciprocal deg-4 with 0/2 Sturm roots inside (-4,4) yet inside (-6,6): x^4 - 13x^2 + 16 (y = +/- sqrt(21))
    # 4. Self-reciprocal deg-4 with non-real Joukowsky roots: (x^2 + 1)(x^2 + 16) (Q(y) = y^2 + 9)
    # 5. Self-reciprocal irrational deg-6 with 1/3 Sturm roots inside (-4,4): (x^2 - x + 4)(x^4 - 13x^2 + 16)
    # 6. Rational impure factor in deg-4, diag(4, 1), and non-power rational diag(3, 3)
    impure_cases = [
        ("impure_nonrecip_irr_deg4", comp_poly([Fraction(16), Fraction(1), Fraction(7), Fraction(0), Fraction(1)]), "not self-reciprocal"),
        ("impure_sturm_1of2", block_diag_m([
            comp_poly([Fraction(4), Fraction(-1), Fraction(1)]),
            comp_poly([Fraction(4), Fraction(-6), Fraction(1)]),
        ]), "only 1/2"),
        ("impure_sturm_near_outside", comp_poly([Fraction(16), Fraction(0), Fraction(-13), Fraction(0), Fraction(1)]), "only 0/2"),
        ("impure_sturm_nonreal", block_diag_m([
            comp_poly([Fraction(1), Fraction(0), Fraction(1)]),
            comp_poly([Fraction(16), Fraction(0), Fraction(1)]),
        ]), "only 0/2"),
        ("impure_sturm_irr_deg6", block_diag_m([
            comp_poly([Fraction(4), Fraction(-1), Fraction(1)]),
            comp_poly([Fraction(16), Fraction(0), Fraction(-13), Fraction(0), Fraction(1)]),
        ]), "only 1/3"),
        ("impure_odd_irr_deg3", comp_poly([Fraction(-2), Fraction(0), Fraction(0), Fraction(1)]), "odd-degree irrational"),
        ("impure_rat_deg4", block_diag_m([
            comp_poly([Fraction(4), Fraction(-5), Fraction(1)]),
            comp_poly([Fraction(4), Fraction(1), Fraction(1)]),
        ]), "impure rational"),
        ("impure_diag41", [[Fraction(4), Fraction(0)], [Fraction(0), Fraction(1)]], "impure rational"),
        ("impure_diag33", [[Fraction(3), Fraction(0)], [Fraction(0), Fraction(3)]], "impure rational"),
    ]
    for lbl, mat_i, exp_sub in impure_cases:
        ok_i, reason_i = is_pure_weil_weight(mat_i, 1, q_sqrt)
        require(not ok_i, f"Higher-degree Weil purity failed to reject {lbl}")
        require(exp_sub in reason_i, f"{lbl} rejected by wrong branch: got {reason_i!r}, expected {exp_sub!r}")
    return 1


def verify_theorem2() -> int:
    checks = 0
    checks += verify_monoid_pushout_congruence()
    checks += verify_higher_degree_weil_purity()
    checks += check_stratum_wss(make_ngon_model(3), expected_betti={0: 1, 1: 2, 2: 1})
    checks += check_stratum_wss(make_ngon_model(5), expected_betti={0: 1, 1: 2, 2: 1})
    checks += check_stratum_wss(make_blowup_p2_model(), expected_betti={0: 1, 1: 0, 2: 1, 3: 0, 4: 1})
    checks += check_stratum_wss(make_kulikov_k3_tetrahedron_model(), expected_betti={0: 1, 1: 0, 2: 22, 3: 0, 4: 1})
    checks += check_stratum_wss(make_blowup_p3_model(), expected_betti={0: 1, 1: 0, 2: 1, 3: 0, 4: 1, 5: 0, 6: 1})
    checks += check_stratum_wss(
        make_ruled_elliptic_model(),
        expected_betti={0: 1, 1: 2, 2: 2, 3: 2, 4: 1},
        expect_nonscalar_frob=True,
    )
    return checks


# ============================================================================
# Suite 3: Theorem 3A (60/60 Polarized Minimal Counterexamples + Full DSL Check)
# ============================================================================

def build_min_counterexample_even(m: int, w: int, q_sqrt: Fraction) -> Tuple[Matrix, Matrix, Matrix]:
    require(w < m and (w % 2 == 0), "Even-w construction requires even w < m")
    k = m - w
    q = q_sqrt * q_sqrt
    alpha = q_sqrt ** w if w >= 0 else Fraction(1) / (q_sqrt ** (-w))
    dim = k + 3
    idx_b, idx_u = k + 1, k + 2
    phi = zeros(dim, dim)
    n_mat = zeros(dim, dim)
    b_mat = zeros(dim, dim)
    for i in range(k):
        phi[i][i] = alpha * (q ** i)
    phi[k][k] = alpha * (q ** k)
    phi[idx_u][k] = -alpha * (q ** k)
    phi[idx_b][idx_b] = alpha
    phi[0][idx_b] = alpha
    phi[idx_u][idx_u] = alpha * (q ** k)
    for i in range(1, k + 1):
        n_mat[i - 1][i] = Fraction(1)
    for i in range(k + 1):
        b_mat[i][k - i] = Fraction(-1 if (i & 1) else 1)
    b_mat[idx_b][idx_u] = Fraction(1)
    b_mat[idx_u][idx_b] = Fraction(-1 if (m & 1) else 1)
    return phi, n_mat, b_mat


def build_min_counterexample_odd(m: int, w: int, q_sqrt: Fraction) -> Tuple[Matrix, Matrix, Matrix]:
    require(w < m and (w % 2 != 0), "Odd-w construction requires odd w < m")
    k = m - w
    q = q_sqrt * q_sqrt
    alpha = q_sqrt ** w if w >= 0 else Fraction(1) / (q_sqrt ** (-w))
    d_w = k + 2
    phi_w = zeros(d_w, d_w)
    n_w = zeros(d_w, d_w)
    for i in range(k + 1):
        phi_w[i][i] = alpha * (q ** i)
    phi_w[k + 1][k + 1] = alpha
    phi_w[0][k + 1] = alpha
    for i in range(1, k + 1):
        n_w[i - 1][i] = Fraction(1)
    phi_w_inv = zeros(d_w, d_w)
    for i in range(k + 1):
        phi_w_inv[i][i] = Fraction(1) / (alpha * (q ** i))
    phi_w_inv[k + 1][k + 1] = Fraction(1) / alpha
    phi_w_inv[0][k + 1] = Fraction(-1) / alpha
    require(is_zero_mat(mat_sub(mat_mul(phi_w, phi_w_inv), eye(d_w))), "phi_w_inv error")
    q_m = q ** m if m >= 0 else Fraction(1) / (q ** (-m))
    phi_dual = mat_scale(q_m, transpose(phi_w_inv))
    n_dual = mat_scale(Fraction(-1), transpose(n_w))
    dim = 2 * d_w
    phi = zeros(dim, dim)
    n_mat = zeros(dim, dim)
    b_mat = zeros(dim, dim)
    sign_m = Fraction(-1 if (m & 1) else 1)
    for i in range(d_w):
        for j in range(d_w):
            phi[i][j] = phi_w[i][j]
            phi[d_w + i][d_w + j] = phi_dual[i][j]
            n_mat[i][j] = n_w[i][j]
            n_mat[d_w + i][d_w + j] = n_dual[i][j]
        b_mat[i][d_w + i] = Fraction(1)
        b_mat[d_w + i][i] = sign_m
    return phi, n_mat, b_mat


def verify_polarized_sl1_weak_counterexample(
    phi: Matrix, n_mat: Matrix, b_mat: Matrix, m: int, w: int, q_sqrt: Fraction
) -> None:
    q = q_sqrt * q_sqrt
    q_m = q ** m if m >= 0 else Fraction(1) / (q ** (-m))
    sign_m = Fraction(-1 if (m & 1) else 1)
    dim = len(phi)
    k = m - w

    require(is_zero_mat(mat_sub(mat_mul(n_mat, phi), mat_scale(q, mat_mul(phi, n_mat)))), "WD relation failed")
    require(is_zero_mat(mat_sub(transpose(b_mat), mat_scale(sign_m, b_mat))), "B symmetry failed")
    require(mat_det(b_mat) != 0, "B degenerate")
    require(is_zero_mat(mat_sub(mat_mul(transpose(phi), mat_mul(b_mat, phi)), mat_scale(q_m, b_mat))), "phi similitude failed")
    require(is_zero_mat(mat_add(mat_mul(transpose(n_mat), b_mat), mat_mul(b_mat, n_mat))), "N anti-self-adjointness failed")

    # Extract actual eigenvalues of phi directly (covers positive & negative eigenvalues)
    eig_mults = rational_eigenvalues(phi)
    ker_n = kernel_basis(n_mat)
    for lam in eig_mults:
        w_lam = weight_of_rational_eigenvalue(lam, q_sqrt)
        if w_lam > m:
            continue
        actual_ker = subspace_intersection(exact_eigenspace(phi, lam), ker_n, dim)
        if actual_ker:
            im_req = image_basis(mat_pow(n_mat, m - w_lam))
            require(subspace_contained(actual_ker, im_req), f"SL_1^weak failed at lam={lam}")

    # Check failure of monodromy-depth at weight w across ALL weight-w eigenvalues (no hardcoded sign)
    v_w_vecs = [
        v
        for lam in eig_mults
        if weight_of_rational_eigenvalue(lam, q_sqrt) == w
        for v in generalized_eigenspace(phi, lam)
    ]
    v_w = span_basis(v_w_vecs, dim)
    v_w_ker = subspace_intersection(v_w, ker_n, dim)
    im_k = image_basis(mat_pow(n_mat, k))
    require(not subspace_contained(v_w_ker, im_k), "Defect V_w cap ker(N) not subset im(N^k) failed")

    # Exterior-power DSL(m) failure check across all 60 cases
    d_a = len(v_w_ker)
    omega = wedge_vectors(v_w_ker)
    dim_ext, cols = exterior_derivation_sparse(n_mat, d_a)
    require(not sparse_in_image_of_power(dim_ext, cols, d_a * k, omega), "DSL(m) unexpectedly held")


def verify_theorem3a() -> int:
    checks = 0
    q_sqrts = [Fraction(2), Fraction(3), Fraction(4)]
    even_pairs = [
        (1, 0), (2, 0), (3, 0), (4, 0), (5, 0),
        (3, 2), (4, 2), (5, 2), (0, -2), (1, -2),
    ]
    odd_pairs = [
        (2, 1), (3, 1), (4, 1), (5, 1), (6, 1),
        (0, -1), (1, -1), (2, -1), (4, 3), (5, 3),
    ]
    for q_sqrt in q_sqrts:
        for m, w in even_pairs:
            phi, n_mat, b_mat = build_min_counterexample_even(m, w, q_sqrt)
            require(len(phi) == m - w + 3, "Even-w dim mismatch")
            verify_polarized_sl1_weak_counterexample(phi, n_mat, b_mat, m, w, q_sqrt)
            checks += 1
        for m, w in odd_pairs:
            phi, n_mat, b_mat = build_min_counterexample_odd(m, w, q_sqrt)
            require(len(phi) == 2 * (m - w) + 4, "Odd-w dim mismatch")
            verify_polarized_sl1_weak_counterexample(phi, n_mat, b_mat, m, w, q_sqrt)
            checks += 1
    require(checks == 60, f"Expected 60 Theorem 3A grid checks, got {checks}")
    return checks


# ============================================================================
# Suite 4: Theorem 3B (Non-Unipotent Lemma 3.1 + Neg Controls + Dual Splitting)
# ============================================================================

def coinvariant_map_rank(psi: Matrix, t1: Matrix, t2: Matrix) -> Tuple[int, int, int]:
    """Compute (rank(psi_bar), dim(M1/t1 M1), dim(M2/t2 M2)) for E[t]-linear psi : M1 -> M2."""
    d1, d2 = len(t1), len(t2)
    im_t1 = image_basis(t1)
    im_t2 = image_basis(t2)
    # Quotient basis representatives of M1 / t1 M1 and M2 / t2 M2
    q1_reps: List[Vector] = []
    span1 = list(im_t1)
    for i in range(d1):
        ei = [Fraction(1 if j == i else 0) for j in range(d1)]
        if not in_span(ei, span1):
            q1_reps.append(ei)
            span1.append(ei)
    q2_reps: List[Vector] = []
    span2 = list(im_t2)
    for i in range(d2):
        ei = [Fraction(1 if j == i else 0) for j in range(d2)]
        if not in_span(ei, span2):
            q2_reps.append(ei)
            span2.append(ei)
    # Represent psi(q1_reps[j]) in basis (im_t2 + q2_reps) and extract coordinates on q2_reps
    full_m2 = transpose(im_t2 + q2_reps)
    k_im2 = len(im_t2)
    mat_bar = zeros(len(q2_reps), len(q1_reps))
    for col, v in enumerate(q1_reps):
        sol = solve_linear(full_m2, mat_vec(psi, v))
        require(sol is not None, "Failed solving quotient coordinates")
        for r in range(len(q2_reps)):
            mat_bar[r][col] = sol[k_im2 + r]
    return mat_rank(mat_bar), len(q1_reps), len(q2_reps)


def hom_space_et(t1: Matrix, t2: Matrix) -> List[Matrix]:
    """Compute an exact basis of Hom_{E[t]}(M_1, M_2) = {psi : T_2 psi - psi T_1 = 0}."""
    d1 = len(t1)
    d2 = len(t2)
    # Unknowns are entries psi[r][c] indexed by r * d1 + c (total d2 * d1 unknowns)
    # Equations: sum_k t2[r][k] psi[k][c] - sum_l psi[r][l] t1[l][c] = 0 for all (r, c)
    n_vars = d2 * d1
    eqs: Matrix = []
    for r in range(d2):
        for c in range(d1):
            row = [Fraction(0)] * n_vars
            for k in range(d2):
                if t2[r][k] != 0:
                    row[k * d1 + c] += t2[r][k]
            for ell in range(d1):
                if t1[ell][c] != 0:
                    row[r * d1 + ell] -= t1[ell][c]
            if any(x != 0 for x in row):
                eqs.append(row)
    ker = kernel_basis(eqs) if eqs else [
        [Fraction(1 if i == j else 0) for j in range(n_vars)] for i in range(n_vars)
    ]
    mats: List[Matrix] = []
    for vec in ker:
        m = [[vec[r * d1 + c] for c in range(d1)] for r in range(d2)]
        require(is_zero_mat(mat_sub(mat_mul(t2, m), mat_mul(m, t1))), "Hom basis element not E[t]-linear")
        mats.append(m)
    return mats


def make_jordan_t(part: Sequence[int]) -> Matrix:
    dim = sum(part)
    t_mat = zeros(dim, dim)
    pos = 0
    for sz in part:
        for i in range(sz - 1):
            t_mat[pos + i][pos + i + 1] = Fraction(1)
        pos += sz
    return t_mat


def verify_lemma31_t_primary() -> int:
    """Verify Lemma 3.1 by computing the full space Hom_{E[t]}(M_1, M_2)
    on both isomorphic and non-isomorphic t-primary E[t]-module pairs (with t != 0),
    sampling arbitrary linear combinations of Hom basis matrices,
    verifying (Hyp 1 and Hyp 2) => det(psi) != 0, plus same-dimension t != 0 negative controls.
    """
    checks = 0

    # 1. Sample arbitrary E[t]-maps on isomorphic (distinct-basis) and non-isomorphic pairs
    #    including unequal-block-count pairs so BOTH (hyp1 & not hyp2) and (not hyp1 & hyp2) occur inside the Hom loop
    module_pairs = [
        ([2, 1], [2, 1], True),
        ([3, 1], [3, 1], True),
        ([2, 2], [2, 2], True),
        ([2, 2], [3, 1], False),      # same dim=4, same #blocks=2, non-isomorphic
        ([2, 1, 1], [3, 1], False),   # same dim=4, #blocks 3 -> 2 (hits hyp1 & not hyp2)
        ([3, 1], [2, 1, 1], False),   # same dim=4, #blocks 2 -> 3 (hits hyp2 & not hyp1)
    ]
    total_hyp1_only = 0
    total_hyp2_only = 0
    for p1, p2, expect_iso_hit in module_pairs:
        t1 = make_jordan_t(p1)
        t2_raw = make_jordan_t(p2)
        dim = len(t1)
        # Apply non-unipotent basis change S to M2 so T2 != T1 even when p1 == p2
        s_mat = eye(dim)
        s_mat[0][0] = Fraction(3)
        s_mat[0][dim - 1] = Fraction(2)
        s_inv = eye(dim)
        s_inv[0][0] = Fraction(1, 3)
        s_inv[0][dim - 1] = Fraction(-2, 3)
        t2 = mat_mul(s_mat, mat_mul(t2_raw, s_inv))
        hom_basis = hom_space_et(t1, t2)
        soc1 = kernel_basis(t1)
        soc2 = kernel_basis(t2)

        both_hyp_hits = 0
        noniso_hits = 0
        # Deterministic single basis maps and 25 pseudo-random linear combinations in Hom_{E[t]}(M_1, M_2)
        n_hom = len(hom_basis)
        combos: List[List[int]] = []
        for i in range(n_hom):
            v = [0] * n_hom
            v[i] = 1
            combos.append(v)
        for seed in range(25):
            x = seed * 37 + dim * 11 + 5
            vec = []
            for _ in range(n_hom):
                vec.append((x % 5) - 2)
                x = (x * 29 + 7) % 101
            combos.append(vec)

        for coeffs in combos:
            psi = zeros(dim, dim)
            for c, bm in zip(coeffs, hom_basis):
                if c != 0:
                    psi = mat_add(psi, mat_scale(Fraction(c), bm))
            psi_soc1 = span_basis([mat_vec(psi, v) for v in soc1], dim)
            hyp1 = (len(psi_soc1) == len(soc2)) and subspace_contained(soc2, psi_soc1)
            rk_bar, dq1, dq2 = coinvariant_map_rank(psi, t1, t2)
            hyp2 = (rk_bar == dq1)
            det_psi = mat_det(psi)
            if hyp1 and not hyp2:
                total_hyp1_only += 1
            if hyp2 and not hyp1:
                total_hyp2_only += 1
            if hyp1 and hyp2:
                require(det_psi != 0, "Lemma 3.1 failed: Hyp (1) & (2) held yet det(psi) == 0")
                both_hyp_hits += 1
            if det_psi == 0:
                require(not (hyp1 and hyp2), "Non-isomorphism satisfied both Hyp (1) and Hyp (2)")
                noniso_hits += 1
        if expect_iso_hit:
            require(both_hyp_hits > 0 and noniso_hits > 0, f"Degenerate Hom sample for {p1}->{p2}")
        else:
            require(both_hyp_hits == 0 and noniso_hits == len(combos), f"Non-isomorphic pair {p1}->{p2} hit iso")
        checks += 1
    require(
        total_hyp1_only > 0 and total_hyp2_only > 0,
        f"Hom loop failed to exercise single-hypothesis maps: hyp1_only={total_hyp1_only}, hyp2_only={total_hyp2_only}",
    )

    # 2. Same-dimension (4x4), nontrivial t != 0 Negative Controls A and B:
    #    M_1 = E[t]/(t^2) + E[t]/(t) + E[t]/(t) (dim 4, 3 Jordan blocks, basis e0, e1, u, v; t e1 = e0)
    #    M_2 = E[t]/(t^3) + E[t]/(t)            (dim 4, 2 Jordan blocks, basis g0, g1, g2, h0; t g2 = g1, t g1 = g0)
    t1_c = make_jordan_t([2, 1, 1])
    t2_c = make_jordan_t([3, 1])
    # NegCtrl A: psi_a : M_1 -> M_2 sending (e0, e1) |-> (g0, g1), u |-> h0, v |-> 0.
    #   soc(M_1) = span(e0, u, v) maps onto span(g0, h0) = soc(M_2) (Hyp 1 holds);
    #   coinvariants dim 3 -> dim 2 fails injectivity (Hyp 2 fails), and det(psi_a) == 0.
    psi_a = zeros(4, 4)
    psi_a[0][0] = Fraction(1)  # e0 -> g0
    psi_a[1][1] = Fraction(1)  # e1 -> g1
    psi_a[3][2] = Fraction(1)  # u -> h0
    require(is_zero_mat(mat_sub(mat_mul(t2_c, psi_a), mat_mul(psi_a, t1_c))), "NegCtrl A not E[t]-linear")
    require(not is_zero_mat(t1_c) and not is_zero_mat(t2_c), "NegCtrl A modules had t == 0")
    psi_soc1_a = span_basis([mat_vec(psi_a, v) for v in kernel_basis(t1_c)], 4)
    require(subspace_contained(kernel_basis(t2_c), psi_soc1_a), "NegCtrl A: Hyp (1) should hold")
    rk_a, dq1_a, _ = coinvariant_map_rank(psi_a, t1_c, t2_c)
    require(rk_a < dq1_a, "NegCtrl A: Hyp (2) should fail")
    require(mat_det(psi_a) == 0, "NegCtrl A: map unexpectedly invertible")

    # NegCtrl B: psi_b : M_2 -> M_1 sending (g2, g1, g0) |-> (e1, e0, 0), h0 |-> u.
    #   E[t]-linear: t(g2)=g1 |-> e0 = t(e1); t(g1)=g0 |-> 0 = t(e0); t(h0)=0 |-> t(u)=0.
    #   coinvariants (g2, h0) |-> (e1, u) has rank 2 == dim (M_2)_t (Hyp 2 HOLDS).
    #   soc(M_2)=span(g0, h0) maps to span(u) (dim 1 < 3 = dim soc(M_1), Hyp 1 FAILS), and det(psi_b) == 0.
    psi_b = zeros(4, 4)
    psi_b[0][1] = Fraction(1)  # g1 -> e0
    psi_b[1][2] = Fraction(1)  # g2 -> e1
    psi_b[2][3] = Fraction(1)  # h0 -> u
    require(is_zero_mat(mat_sub(mat_mul(t1_c, psi_b), mat_mul(psi_b, t2_c))), "NegCtrl B not E[t]-linear")
    rk_b, dq1_b, _ = coinvariant_map_rank(psi_b, t2_c, t1_c)
    require(rk_b == dq1_b, "NegCtrl B: Hyp (2) should hold")
    psi_soc1_b = span_basis([mat_vec(psi_b, v) for v in kernel_basis(t2_c)], 4)
    require(not subspace_contained(kernel_basis(t1_c), psi_soc1_b), "NegCtrl B: Hyp (1) should fail")
    require(mat_det(psi_b) == 0, "NegCtrl B: map unexpectedly invertible")
    checks += 1
    return checks


def dual_wd_from_pairing(phi_v: Matrix, n_v: Matrix, b_mat: Matrix, n_twist: int, q: Fraction) -> Tuple[Matrix, Matrix]:
    dim = len(phi_v)
    q_n = q ** n_twist if n_twist >= 0 else Fraction(1) / (q ** (-n_twist))
    lhs_phi = mat_mul(transpose(phi_v), b_mat)
    rhs_phi = mat_scale(q_n, b_mat)
    rhs_n = mat_scale(Fraction(-1), mat_mul(transpose(n_v), b_mat))
    phi_w_cols: List[Vector] = []
    n_w_cols: List[Vector] = []
    for col in range(dim):
        c_phi = solve_linear(lhs_phi, [rhs_phi[r][col] for r in range(dim)])
        c_n = solve_linear(b_mat, [rhs_n[r][col] for r in range(dim)])
        require(c_phi is not None and c_n is not None, "Failed solving dual WD operators")
        phi_w_cols.append(c_phi)
        n_w_cols.append(c_n)
    return transpose(phi_w_cols), transpose(n_w_cols)


def check_sl1_strong(phi: Matrix, n_mat: Matrix, m: int, q_sqrt: Fraction) -> bool:
    dim = len(phi)
    q = q_sqrt * q_sqrt
    eigs = rational_eigenvalues(phi)
    ker_n = kernel_basis(n_mat)
    for alpha in eigs:
        w_a = weight_of_rational_eigenvalue(alpha, q_sqrt)
        if w_a > m:
            continue
        k = m - w_a
        soc_bot = subspace_intersection(exact_eigenspace(phi, alpha), ker_n, dim)
        if not soc_bot:
            continue
        top_lam = alpha * (q ** k)
        soc_top = exact_eigenspace(phi, top_lam)
        n_k = mat_pow(n_mat, k)
        img_top = span_basis([mat_vec(n_k, v) for v in soc_top], dim)
        if not subspace_contained(soc_bot, img_top):
            return False
    return True


def verify_orthogonal_splitting_theorem3b(
    phi_v: Matrix, n_v: Matrix, b_mat: Matrix, m: int, n_twist: int, q_sqrt: Fraction
) -> None:
    q = q_sqrt * q_sqrt
    q_n = q ** n_twist if n_twist >= 0 else Fraction(1) / (q ** (-n_twist))
    phi_w, n_w = dual_wd_from_pairing(phi_v, n_v, b_mat, n_twist, q)
    require(mat_det(b_mat) != 0, "Pairing B degenerate")
    require(is_zero_mat(mat_sub(mat_mul(n_v, phi_v), mat_scale(q, mat_mul(phi_v, n_v)))), "V WD relation failed")
    require(is_zero_mat(mat_sub(mat_mul(n_w, phi_w), mat_scale(q, mat_mul(phi_w, n_w)))), "Dual WD relation failed")
    require(
        is_zero_mat(mat_sub(mat_mul(transpose(phi_v), mat_mul(b_mat, phi_w)), mat_scale(q_n, b_mat))),
        "Pairing Frobenius similitude phi_V^T B phi_W = q^n B failed",
    )
    require(
        is_zero_mat(mat_add(mat_mul(transpose(n_v), b_mat), mat_mul(b_mat, n_w))),
        "Pairing monodromy compatibility N_V^T B + B N_W = 0 failed",
    )
    require(check_sl1_strong(phi_v, n_v, m, q_sqrt), "V failed SL_1^str(m)")
    require(check_sl1_strong(phi_w, n_w, 2 * n_twist - m, q_sqrt), "W failed SL_1^str(2n-m)")

    cur_phi_v, cur_n_v = phi_v, n_v
    cur_phi_w, cur_n_w = phi_w, n_w
    cur_b = b_mat
    while len(cur_phi_v) > 0:
        dim = len(cur_phi_v)
        eigs_v = rational_eigenvalues(cur_phi_v)
        active_w = [weight_of_rational_eigenvalue(lam, q_sqrt) for lam in eigs_v]
        k = max(abs(w_c - m) for w_c in active_w)
        if k == 0:
            require(is_zero_mat(cur_n_v) and is_zero_mat(cur_n_w), "k=0 yet N != 0")
            break
        v_top_vecs: List[Vector] = []
        v_bot_vecs: List[Vector] = []
        for lam in eigs_v:
            wl = weight_of_rational_eigenvalue(lam, q_sqrt)
            if wl == m + k:
                v_top_vecs.extend(generalized_eigenspace(cur_phi_v, lam))
            elif wl == m - k:
                v_bot_vecs.extend(generalized_eigenspace(cur_phi_v, lam))
        v_top = span_basis(v_top_vecs, dim)
        v_bot = span_basis(v_bot_vecs, dim)
        require(len(v_top) == len(v_bot) and len(v_top) > 0, "Top/bottom weight space mismatch")
        n_vk = mat_pow(cur_n_v, k)
        img_vk = span_basis([mat_vec(n_vk, v) for v in v_top], dim)
        require(len(img_vk) == len(v_bot) and subspace_contained(v_bot, img_vk), "N_V^k not isomorphism")

        s_k = span_basis([mat_vec(mat_pow(cur_n_v, r), v) for r in range(k + 1) for v in v_top], dim)
        m_w = 2 * n_twist - m
        eigs_w = rational_eigenvalues(cur_phi_w)
        w_top = span_basis(
            [v for lam in eigs_w if weight_of_rational_eigenvalue(lam, q_sqrt) == m_w + k for v in generalized_eigenspace(cur_phi_w, lam)],
            dim,
        )
        s_k_star = span_basis([mat_vec(mat_pow(cur_n_w, r), w) for r in range(k + 1) for w in w_top], dim)
        require(len(s_k) == len(s_k_star), "dim S_k != dim S_k^*")

        gram = [
            [
                sum((s_k[i][r] * cur_b[r][c] * s_k_star[j][c] for r in range(dim) for c in range(dim)), Fraction(0))
                for j in range(len(s_k_star))
            ]
            for i in range(len(s_k))
        ]
        require(mat_det(gram) != 0, "S_k x S_k^* pairing degenerate")

        eq_v = [
            [sum((cur_b[r][c] * s_vec[c] for c in range(dim)), Fraction(0)) for r in range(dim)]
            for s_vec in s_k_star
        ]
        v_perp = kernel_basis(eq_v)
        eq_w = [
            [sum((s_vec[r] * cur_b[r][c] for r in range(dim)), Fraction(0)) for c in range(dim)]
            for s_vec in s_k
        ]
        w_perp = kernel_basis(eq_w)
        require(len(v_perp) == dim - len(s_k) and len(w_perp) == dim - len(s_k_star), "Orthogonal complement dim error")

        if not v_perp:
            break
        d_new = len(v_perp)
        v_mat = transpose(v_perp)
        w_mat = transpose(w_perp)
        next_phi_v_cols = [solve_linear(v_mat, mat_vec(cur_phi_v, v)) for v in v_perp]
        next_n_v_cols = [solve_linear(v_mat, mat_vec(cur_n_v, v)) for v in v_perp]
        next_phi_w_cols = [solve_linear(w_mat, mat_vec(cur_phi_w, w_vec)) for w_vec in w_perp]
        next_n_w_cols = [solve_linear(w_mat, mat_vec(cur_n_w, w_vec)) for w_vec in w_perp]
        require(all(c is not None for c in next_phi_v_cols + next_n_v_cols + next_phi_w_cols + next_n_w_cols), "Complement not WD-stable")
        cur_phi_v = transpose(next_phi_v_cols)  # type: ignore[arg-type]
        cur_n_v = transpose(next_n_v_cols)  # type: ignore[arg-type]
        cur_phi_w = transpose(next_phi_w_cols)  # type: ignore[arg-type]
        cur_n_w = transpose(next_n_w_cols)  # type: ignore[arg-type]
        cur_b = [
            [
                sum((v_perp[i][r] * cur_b[r][c] * w_perp[j][c] for r in range(dim) for c in range(dim)), Fraction(0))
                for j in range(d_new)
            ]
            for i in range(d_new)
        ]
        require(mat_det(cur_b) != 0, "Restricted pairing degenerate")
        require(check_sl1_strong(cur_phi_v, cur_n_v, m, q_sqrt), "Inherited SL_1^str(m) failed")
        require(check_sl1_strong(cur_phi_w, cur_n_w, 2 * n_twist - m, q_sqrt), "Inherited SL_1^str(2n-m) failed")
    # Explicitly verify Theorem 3B conclusion via Deligne's monodromy filtration on both V and W
    require(is_monodromy_pure(phi_v, n_v, m, q_sqrt), "Theorem 3B conclusion failed: V not monodromy-pure")
    require(is_monodromy_pure(phi_w, n_w, 2 * n_twist - m, q_sqrt), "Theorem 3B conclusion failed: W not monodromy-pure")


def verify_theorem3b() -> int:
    checks = 0
    checks += verify_lemma31_t_primary()
    q_sqrt = Fraction(2)

    phi_v, n_v = build_coupled_nonsemisimple_wd(
        [(1, 0, 2), (1, 0, 2), (1, 1, 1), (1, 2, 0)],
        [(0, 1, Fraction(1))],
        q_sqrt,
    )
    dim = len(phi_v)
    b_asym = eye(dim)
    b_asym[0][1] = Fraction(3)
    b_asym[2][4] = Fraction(-2)
    b_asym[5][0] = Fraction(5)
    verify_orthogonal_splitting_theorem3b(phi_v, n_v, b_asym, m=2, n_twist=3, q_sqrt=q_sqrt)
    checks += 1

    phi_v2, n_v2 = build_coupled_nonsemisimple_wd(
        [(1, 1, 2), (1, 1, 2), (1, 1, 2), (1, 3, 0), (1, 3, 0)],
        [(0, 1, Fraction(1)), (1, 2, Fraction(1)), (3, 4, Fraction(2))],
        q_sqrt,
    )
    dim2 = len(phi_v2)
    b2 = eye(dim2)
    for i in range(dim2 - 1):
        b2[i][i + 1] = Fraction(i + 1)
    verify_orthogonal_splitting_theorem3b(phi_v2, n_v2, b2, m=3, n_twist=2, q_sqrt=q_sqrt)
    checks += 1

    # Negative control: Theorem 3A polarized counterexample (m=2, w=0) fails SL_1^str(2)
    phi_bad, n_bad, b_bad = build_min_counterexample_even(2, 0, q_sqrt)
    require(not check_sl1_strong(phi_bad, n_bad, 2, q_sqrt), "Neg control: impure polarized rep passed SL_1^str")
    checks += 1
    return checks


# ============================================================================
# Suite 5: Proposition 4A & Theorem 4B (Koszul, Dynamic N=0 Zig-Zag, A_8, Tot_N)
# ============================================================================

def wd_koszul_cohomology_dims(phi: Matrix, n_mat: Matrix, q: Fraction) -> Tuple[int, int, int]:
    d = len(phi)
    d0 = zeros(2 * d, d)
    phi_m_i = mat_sub(phi, eye(d))
    for i in range(d):
        for j in range(d):
            d0[i][j] = phi_m_i[i][j]
            d0[d + i][j] = n_mat[i][j]
    d1 = zeros(d, 2 * d)
    i_m_qphi = mat_sub(eye(d), mat_scale(q, phi))
    for i in range(d):
        for j in range(d):
            d1[i][j] = n_mat[i][j]
            d1[i][d + j] = i_m_qphi[i][j]
    require(is_zero_mat(mat_mul(d1, d0)), "Koszul complex d1 o d0 != 0")
    # Compute H^0, H^1, H^2 from explicit kernel and image bases
    h0 = len(kernel_basis(d0))
    ker_d1 = kernel_basis(d1)
    im_d0 = image_basis(d0)
    require(subspace_contained(im_d0, ker_d1), "im(d0) not in ker(d1)")
    h1 = len(ker_d1) - len(im_d0)
    h2 = d - len(image_basis(d1))
    return h0, h1, h2


class FiniteCDGA:
    """Exact finite-dimensional graded-commutative dg-algebra with (phi, N)."""

    def __init__(
        self,
        names: Sequence[str],
        degs: Sequence[int],
        d_mat: Matrix,
        n_mat: Matrix,
        phi_mat: Matrix,
        mult: Dict[Tuple[int, int], Dict[int, Fraction]],
        q: Fraction,
    ) -> None:
        self.names = list(names)
        self.degs = list(degs)
        self.dim = len(names)
        self.d_mat = d_mat
        self.n_mat = n_mat
        self.phi_mat = phi_mat
        self.mult = mult
        self.q = q

    def mul_vecs(self, u: Vector, v: Vector) -> Vector:
        out = [Fraction(0)] * self.dim
        for i, ui in enumerate(u):
            if ui == 0:
                continue
            for j, vj in enumerate(v):
                if vj == 0:
                    continue
                terms = self.mult.get((i, j))
                if terms:
                    prod = ui * vj
                    for k, coeff in terms.items():
                        out[k] += prod * coeff
        return out

    def basis_vec(self, idx: int) -> Vector:
        v = [Fraction(0)] * self.dim
        v[idx] = Fraction(1)
        return v

    def verify_all_axioms(self) -> None:
        n = self.dim
        require(n >= 1 and self.degs[0] == 0, "Unit element must have degree 0")
        require(mat_det(self.phi_mat) != 0, "Frobenius phi is not invertible")
        require(is_zero_mat(mat_mul(self.d_mat, self.d_mat)), "d^2 != 0")
        require(is_zero_mat(mat_pow(self.n_mat, n)), "N not nilpotent")
        require(is_zero_mat(mat_sub(mat_mul(self.d_mat, self.n_mat), mat_mul(self.n_mat, self.d_mat))), "dN != Nd")
        require(is_zero_mat(mat_sub(mat_mul(self.phi_mat, self.d_mat), mat_mul(self.d_mat, self.phi_mat))), "phi d != d phi")
        require(
            is_zero_mat(mat_sub(mat_mul(self.phi_mat, self.n_mat), mat_scale(Fraction(1) / self.q, mat_mul(self.n_mat, self.phi_mat)))),
            "phi N != q^{-1} N phi",
        )
        for j in range(n):
            for i in range(n):
                if self.d_mat[i][j] != 0:
                    require(self.degs[i] == self.degs[j] + 1, "d wrong degree")
                if self.n_mat[i][j] != 0:
                    require(self.degs[i] == self.degs[j], "N wrong degree")
                if self.phi_mat[i][j] != 0:
                    require(self.degs[i] == self.degs[j], "phi wrong degree")
        basis = [self.basis_vec(i) for i in range(n)]
        # Verify unit axioms: 1*e_i = e_i*1 = e_i, d(1)=0, N(1)=0, phi(1)=1
        require(is_zero_vec(mat_vec(self.d_mat, basis[0])), "d(1) != 0")
        require(is_zero_vec(mat_vec(self.n_mat, basis[0])), "N(1) != 0")
        require(mat_vec(self.phi_mat, basis[0]) == basis[0], "phi(1) != 1")
        for i in range(n):
            require(self.mul_vecs(basis[0], basis[i]) == basis[i], f"Left unit failed on {i}")
            require(self.mul_vecs(basis[i], basis[0]) == basis[i], f"Right unit failed on {i}")
        for i in range(n):
            for j in range(n):
                ij = self.mul_vecs(basis[i], basis[j])
                ji = self.mul_vecs(basis[j], basis[i])
                sign = Fraction(-1 if ((self.degs[i] * self.degs[j]) & 1) else 1)
                require(ij == [sign * x for x in ji], f"Graded commutativity failed on ({i},{j})")
                for k, val in enumerate(ij):
                    if val != 0:
                        require(self.degs[k] == self.degs[i] + self.degs[j], "Mult wrong degree")
                d_ij = mat_vec(self.d_mat, ij)
                da_b = self.mul_vecs(mat_vec(self.d_mat, basis[i]), basis[j])
                a_db = self.mul_vecs(basis[i], mat_vec(self.d_mat, basis[j]))
                s_i = Fraction(-1 if (self.degs[i] & 1) else 1)
                require(d_ij == [da_b[k] + s_i * a_db[k] for k in range(n)], f"d-Leibniz failed on ({i},{j})")
                n_ij = mat_vec(self.n_mat, ij)
                na_b = self.mul_vecs(mat_vec(self.n_mat, basis[i]), basis[j])
                a_nb = self.mul_vecs(basis[i], mat_vec(self.n_mat, basis[j]))
                require(n_ij == [na_b[k] + a_nb[k] for k in range(n)], f"N-derivation failed on ({i},{j})")
                phi_ij = mat_vec(self.phi_mat, ij)
                phi_a_phi_b = self.mul_vecs(mat_vec(self.phi_mat, basis[i]), mat_vec(self.phi_mat, basis[j]))
                require(phi_ij == phi_a_phi_b, f"phi-multiplicativity failed on ({i},{j})")
        for i in range(n):
            for j in range(n):
                ij = self.mul_vecs(basis[i], basis[j])
                for k in range(n):
                    require(
                        self.mul_vecs(ij, basis[k]) == self.mul_vecs(basis[i], self.mul_vecs(basis[j], basis[k])),
                        f"Associativity failed on ({i},{j},{k})",
                    )

    def degree_cycles_boundaries(self, deg_k: int) -> Tuple[List[Vector], List[Vector]]:
        cur = [i for i in range(self.dim) if self.degs[i] == deg_k]
        prev = [i for i in range(self.dim) if self.degs[i] == deg_k - 1]
        deg_basis = [self.basis_vec(i) for i in cur]
        z_k = subspace_intersection(kernel_basis(self.d_mat), deg_basis, self.dim)
        b_k = span_basis([mat_vec(self.d_mat, self.basis_vec(i)) for i in prev], self.dim)
        require(subspace_contained(b_k, z_k), "B^k not subset Z^k")
        return z_k, b_k

    def cohomology_reps(self, deg_k: int) -> Tuple[List[Vector], List[Vector]]:
        """Return (representatives of H^k, basis of B^k)."""
        z_k, b_k = self.degree_cycles_boundaries(deg_k)
        reps: List[Vector] = []
        span_so_far = list(b_k)
        for v in z_k:
            if not in_span(v, span_so_far):
                reps.append(v)
                span_so_far.append(v)
        return reps, b_k

    def cohomology_dims(self, max_deg: int) -> List[int]:
        return [len(self.cohomology_reps(k)[0]) for k in range(max_deg + 1)]


def verify_prop4a() -> int:
    checks = 0
    q_sqrt = Fraction(2)
    q = q_sqrt * q_sqrt

    # 1. Koszul vanishing and Euler characteristic chi = 0 for monodromy-pure U of weights w in {-3..2}
    for w in range(-3, 3):
        phi, n_mat = build_coupled_nonsemisimple_wd(
            [(1, w - 1, 1), (1, w - 1, 1), (1, w, 0)],
            [(0, 1, Fraction(1))],
            q_sqrt,
        )
        require(is_monodromy_pure(phi, n_mat, w, q_sqrt), f"Koszul test U not monodromy-pure of weight {w}")
        h0, h1, h2 = wd_koszul_cohomology_dims(phi, n_mat, q)
        require(h0 - h1 + h2 == 0, f"Koszul Euler characteristic != 0 at w={w}")
        if w < 0:
            require(h0 == 0, f"H^0 != 0 for pure w={w} < 0")
        if w >= -1:
            require(h2 == 0, f"H^2 != 0 for pure w={w} >= -1")
        if w == -1:
            require((h0, h1, h2) == (0, 0, 0), "H^* != 0 for pure w=-1")
        checks += 1

    # 2. Check H^*(WD_K, E(1)) = (0, 1, 1) (Ext^2(E(-1), E) = E) and chi = 0
    h0, h1, h2 = wd_koszul_cohomology_dims([[Fraction(1) / q]], [[Fraction(0)]], q)
    require((h0, h1, h2) == (0, 1, 1) and h0 - h1 + h2 == 0, f"Expected H^*(E(1))=(0,1,1), got {(h0,h1,h2)}")
    checks += 1

    # 3. Prop 4A(2): Genuinely multiplicative N=0 cdga with non-semisimple phi and finite inertia Z/2
    # Basis (10 dims):
    #   0: 1 (deg 0, wt 0, I=+1)
    #   1: x1 (deg 2, wt 2, I=+1), 2: x2 (deg 2, wt 2, I=+1)
    #   3: y  (deg 4, wt 4, I=+1) with nontrivial product x1 * x2 = y
    #   4: u1 (deg 1, wt 2, I=-1), 5: u2 (deg 1, wt 2, I=-1) [non-semisimple phi Jordan block]
    #   6: v1 (deg 2, wt 2, I=-1), 7: v2 (deg 2, wt 2, I=-1) [du1=v1, du2=v2, Jordan block]
    #   8: z  (deg 2, wt 2, I=+1), 9: w  (deg 3, wt 2, I=+1) [dz=w, killed by tau^{<=2} A_2]
    names = ["1", "x1", "x2", "y", "u1", "u2", "v1", "v2", "z", "w"]
    degs = [0, 2, 2, 4, 1, 1, 2, 2, 2, 3]
    d_mat = zeros(10, 10)
    d_mat[6][4] = Fraction(1)
    d_mat[7][5] = Fraction(1)
    d_mat[9][8] = Fraction(1)
    n_mat = zeros(10, 10)
    phi_a = zeros(10, 10)
    phi_a[0][0] = Fraction(1)
    for idx in (1, 2, 4, 5, 6, 7, 8, 9):
        phi_a[idx][idx] = q
    phi_a[3][3] = q * q
    phi_a[4][5] = q
    phi_a[6][7] = q
    sigma = eye(10)
    for idx in (4, 5, 6, 7):
        sigma[idx][idx] = Fraction(-1)
    mult: Dict[Tuple[int, int], Dict[int, Fraction]] = {}
    for i in range(10):
        mult[(0, i)] = {i: Fraction(1)}
        mult[(i, 0)] = {i: Fraction(1)}
    mult[(1, 2)] = {3: Fraction(1)}
    mult[(2, 1)] = {3: Fraction(1)}
    cdga_a = FiniteCDGA(names, degs, d_mat, n_mat, phi_a, mult, q)
    cdga_a.verify_all_axioms()
    # Explicitly verify phi_a is genuinely non-semisimple (Jordan block at eigenvalue q)
    phi_mq = mat_sub(phi_a, mat_scale(q, eye(10)))
    require(mat_rank(phi_mq) > mat_rank(mat_pow(phi_mq, 2)), "Prop4A_pos: phi_a unexpectedly semisimple")

    def verify_inertia_involution(alg: FiniteCDGA, sig: Matrix, label: str) -> None:
        d_s = alg.dim
        check_rect(sig, d_s, d_s)
        require(mat_det(sig) != 0, f"{label}: sigma not invertible")
        require(is_zero_mat(mat_sub(mat_mul(sig, sig), eye(d_s))), f"{label}: sigma^2 != I")
        require(not is_zero_mat(mat_sub(sig, eye(d_s))), f"{label}: sigma unexpectedly trivial identity")
        for r_i in range(d_s):
            for c_j in range(d_s):
                if sig[r_i][c_j] != 0:
                    require(alg.degs[r_i] == alg.degs[c_j], f"{label}: sigma does not preserve grading at ({r_i},{c_j})")
        require(is_zero_mat(mat_sub(mat_mul(sig, alg.d_mat), mat_mul(alg.d_mat, sig))), f"{label}: sigma d != d sigma")
        require(is_zero_mat(mat_sub(mat_mul(sig, alg.n_mat), mat_mul(alg.n_mat, sig))), f"{label}: sigma N != N sigma")
        require(is_zero_mat(mat_sub(mat_mul(sig, alg.phi_mat), mat_mul(alg.phi_mat, sig))), f"{label}: sigma phi != phi sigma")
        for i in range(d_s):
            for j in range(d_s):
                lhs = mat_vec(sig, alg.mul_vecs(alg.basis_vec(i), alg.basis_vec(j)))
                rhs = alg.mul_vecs(mat_vec(sig, alg.basis_vec(i)), mat_vec(sig, alg.basis_vec(j)))
                require(lhs == rhs, f"{label}: sigma not multiplicative")

    verify_inertia_involution(cdga_a, sigma, "Prop4A_pos")

    def check_weight_truncation_zigzag(
        alg: FiniteCDGA,
        sig: Matrix,
        max_deg: int,
        expected_b_dim: int,
        expected_h_dims: Sequence[int],
        expected_failing_degs: Sequence[int] = (),
    ) -> None:
        """Dynamically construct B = sum_w tau^{<= w} A_w and BOTH cdga maps
        A <-(incl)- B -(q_right)-> H^*(A), verifying exact dim(B), sub-cdga closure,
        d-compatibility, W_K-equivariance, unit preservation, strict multiplicativity of
        q_right, left inclusion quasi-isomorphism in ALL degrees, and exact per-degree
        rank behavior of q_right_*.
        """
        dim_a = alg.dim
        require(
            min(alg.degs) >= 0 and max(alg.degs) <= max_deg,
            f"Basis degree outside [0, {max_deg}]: {alg.degs}",
        )
        require(
            len(expected_h_dims) == max_deg + 1,
            f"expected_h_dims length mismatch: {len(expected_h_dims)} != {max_deg + 1}",
        )
        eigs_alg = rational_eigenvalues(alg.phi_mat)
        # Collect basis of B tagged with (deg, weight) directly from generalized eigenspaces
        b_tagged: List[Tuple[Vector, int, int]] = []
        b_all: List[Vector] = []
        for lam in sorted(eigs_alg.keys()):
            w_l = weight_of_rational_eigenvalue(lam, q_sqrt)
            gen_l = generalized_eigenspace(alg.phi_mat, lam)
            for deg_k in range(max_deg + 1):
                deg_sp = [alg.basis_vec(i) for i in range(dim_a) if alg.degs[i] == deg_k]
                a_w_k = subspace_intersection(gen_l, deg_sp, dim_a)
                chosen: List[Vector] = []
                if deg_k < w_l:
                    chosen = a_w_k
                elif deg_k == w_l:
                    chosen = subspace_intersection(a_w_k, kernel_basis(alg.d_mat), dim_a)
                for v in chosen:
                    if not in_span(v, b_all):
                        b_tagged.append((v, deg_k, w_l))
                        b_all.append(v)

        require(
            len(b_all) == expected_b_dim,
            f"Weight-truncated sub-cdga B dim mismatch: got {len(b_all)}, expected {expected_b_dim}",
        )

        # Verify B is closed under d, phi, sigma, and multiplication
        for v in b_all:
            require(in_span(mat_vec(alg.d_mat, v), b_all), "B not d-stable")
            require(in_span(mat_vec(alg.phi_mat, v), b_all), "B not phi-stable")
            require(in_span(mat_vec(sig, v), b_all), "B not sigma-stable")
            for u in b_all:
                require(in_span(alg.mul_vecs(u, v), b_all), "B not closed under multiplication")

        # Construct the explicit cohomology algebra H^*(A) with basis reps_all across degrees 0..max_deg
        h_reps: List[Tuple[Vector, int]] = []
        b_cob_by_deg: Dict[int, List[Vector]] = {}
        z_by_deg: Dict[int, List[Vector]] = {}
        h_range_by_deg: Dict[int, List[int]] = {}
        for deg_k in range(max_deg + 1):
            z_k, b_k = alg.degree_cycles_boundaries(deg_k)
            z_by_deg[deg_k] = z_k
            b_cob_by_deg[deg_k] = b_k
            reps_k, _ = alg.cohomology_reps(deg_k)
            h_range_by_deg[deg_k] = list(range(len(h_reps), len(h_reps) + len(reps_k)))
            for r in reps_k:
                h_reps.append((r, deg_k))
        got_h_dims = [len(h_range_by_deg[k]) for k in range(max_deg + 1)]
        require(got_h_dims == list(expected_h_dims), f"Cohomology dims mismatch: got {got_h_dims}, expected {list(expected_h_dims)}")
        dim_h = len(h_reps)

        def class_coords(vec: Vector, deg_k: int) -> Vector:
            """Project a cocycle vec in Z^{deg_k}(A) to coordinates in H^{deg_k}(A) = Z^k / B^k."""
            b_k = b_cob_by_deg[deg_k]
            idxs = h_range_by_deg[deg_k]
            reps_k = [h_reps[i][0] for i in idxs]
            if not reps_k:
                require(in_span(vec, b_k), f"Expected cocycle in B^{deg_k}")
                return [Fraction(0)] * dim_h
            mat = transpose(b_k + reps_k)
            sol = solve_linear(mat, vec)
            require(sol is not None, f"Vector not a cocycle in Z^{deg_k}")
            out = [Fraction(0)] * dim_h
            k_b = len(b_k)
            for pos, gi in enumerate(idxs):
                out[gi] = sol[k_b + pos]
            return out

        def h_mul(c1: Vector, c2: Vector) -> Vector:
            """Compute cup product in H^*(A) from coordinates."""
            out = [Fraction(0)] * dim_h
            for i, ci in enumerate(c1):
                if ci == 0:
                    continue
                vi, di = h_reps[i]
                for j, cj in enumerate(c2):
                    if cj == 0:
                        continue
                    vj, dj = h_reps[j]
                    if di + dj <= max_deg:
                        prod_v = alg.mul_vecs(vi, vj)
                        pc = class_coords(prod_v, di + dj)
                        for idx_h in range(dim_h):
                            out[idx_h] += ci * cj * pc[idx_h]
            return out

        # Construct the explicit right map q_right : B -> H^*(A):
        # sends (v, deg_k, w_l) to 0 if deg_k < w_l, and to [v] in H^{deg_k}(A) if deg_k == w_l
        # (since B = sum_w tau^{<= w} A_w has only deg_k <= w_l).
        dim_b = len(b_all)
        q_cols: List[Vector] = []
        for v, deg_k, w_l in b_tagged:
            if deg_k < w_l:
                q_cols.append([Fraction(0)] * dim_h)
            else:
                require(deg_k == w_l, "Unexpected deg_k > w_l in B")
                q_cols.append(class_coords(v, deg_k))
        q_mat = transpose(q_cols)  # dim_h x dim_b

        def b_coords(v: Vector) -> Vector:
            sol = solve_linear(transpose(b_all), v)
            require(sol is not None, "Vector not in B")
            return sol

        # Induced matrices of d, phi, sigma on B and on H^*(A)
        d_b = transpose([b_coords(mat_vec(alg.d_mat, v)) for v in b_all])
        phi_b = transpose([b_coords(mat_vec(alg.phi_mat, v)) for v in b_all])
        sig_b = transpose([b_coords(mat_vec(sig, v)) for v in b_all])
        phi_h = transpose([class_coords(mat_vec(alg.phi_mat, v), dk) for v, dk in h_reps])
        sig_h = transpose([class_coords(mat_vec(sig, v), dk) for v, dk in h_reps])

        # Verify q_right preserves the unit 1, is a W_K-equivariant cochain map, and is strictly multiplicative
        unit_h = class_coords(alg.basis_vec(0), 0)
        require(not is_zero_vec(unit_h), "Unit class [1] vanished in H^0(A)")
        require(mat_vec(q_mat, b_coords(alg.basis_vec(0))) == unit_h, "q_right failed to preserve unit 1")
        require(is_zero_mat(mat_mul(q_mat, d_b)), "q_right o d_B != 0")
        require(is_zero_mat(mat_sub(mat_mul(phi_h, q_mat), mat_mul(q_mat, phi_b))), "q_right not phi-equivariant")
        require(is_zero_mat(mat_sub(mat_mul(sig_h, q_mat), mat_mul(q_mat, sig_b))), "q_right not sigma-equivariant")
        for i in range(dim_b):
            for j in range(dim_b):
                prod_ij = alg.mul_vecs(b_all[i], b_all[j])
                lhs = mat_vec(q_mat, b_coords(prod_ij))
                rhs = h_mul(q_cols[i], q_cols[j])
                require(lhs == rhs, f"q_right not multiplicative on B basis pair ({i},{j})")

        # Verify BOTH inclusion H^k(B) -> H^k(A) (iso in EVERY degree on both controls)
        # AND exact per-degree behavior of q_right_* : H^k(B) -> H^k(A)
        fail_set = set(expected_failing_degs)
        for deg_k in range(max_deg + 1):
            deg_sp = [alg.basis_vec(i) for i in range(dim_a) if alg.degs[i] == deg_k]
            b_k = subspace_intersection(b_all, deg_sp, dim_a)
            z_b_k = subspace_intersection(b_k, kernel_basis(alg.d_mat), dim_a)
            deg_prev = [alg.basis_vec(i) for i in range(dim_a) if alg.degs[i] == deg_k - 1]
            b_prev = subspace_intersection(b_all, deg_prev, dim_a)
            im_b_k = span_basis([mat_vec(alg.d_mat, v) for v in b_prev], dim_a)

            reps_b: List[Vector] = []
            sp_b = list(im_b_k)
            for v in z_b_k:
                if not in_span(v, sp_b):
                    reps_b.append(v)
                    sp_b.append(v)

            h_k_idxs = h_range_by_deg[deg_k]
            require(len(reps_b) == len(h_k_idxs), f"Inclusion H^{deg_k}(B)->H^{deg_k}(A) dim mismatch")
            if h_k_idxs:
                combined = span_basis(reps_b + b_cob_by_deg[deg_k], dim_a)
                require(
                    len(combined) == len(h_k_idxs) + len(b_cob_by_deg[deg_k]),
                    f"Inclusion H^{deg_k}(B)->H^{deg_k}(A) not iso",
                )
            # Check induced right map q_right_* : H^k(B) -> H^k(A)
            img_q_k = [mat_vec(q_mat, b_coords(v)) for v in reps_b]
            rk_q_k = len(span_basis(img_q_k, dim_h))
            if deg_k in fail_set:
                require(
                    rk_q_k == len(h_k_idxs) - 1,
                    f"Expected rank drop of 1 on H^{deg_k} under q_right, got {rk_q_k}/{len(h_k_idxs)}",
                )
            else:
                require(
                    rk_q_k == len(h_k_idxs),
                    f"Expected q_right iso on H^{deg_k}, got rank {rk_q_k}/{len(h_k_idxs)}",
                )

        if not fail_set:
            # Confirm the nontrivial product [x1][x2] = [y] survives in H^*(A) under q_right
            q_x1 = mat_vec(q_mat, b_coords(alg.basis_vec(1)))
            q_x2 = mat_vec(q_mat, b_coords(alg.basis_vec(2)))
            q_y = mat_vec(q_mat, b_coords(alg.basis_vec(3)))
            require(not is_zero_vec(q_y) and h_mul(q_x1, q_x2) == q_y, "Nontrivial product [x1][x2]=[y] failed under q_right")

    check_weight_truncation_zigzag(
        cdga_a, sigma, max_deg=4, expected_b_dim=8, expected_h_dims=(1, 0, 2, 0, 1), expected_failing_degs=()
    )
    checks += 1

    # 4. Negative control for Prop 4A(2): adding an impure cohomology class (deg 2, weight 4)
    #    keeps the left inclusion B -> A a quasi-isomorphism (dim B = 9) while breaking ONLY q_right on H^2 (rank 2/3)
    names_imp = names + ["imp2"]
    degs_imp = degs + [2]
    d_imp = zeros(11, 11)
    for r in range(10):
        for c in range(10):
            d_imp[r][c] = d_mat[r][c]
    n_imp = zeros(11, 11)
    phi_imp = zeros(11, 11)
    for r in range(10):
        for c in range(10):
            phi_imp[r][c] = phi_a[r][c]
    phi_imp[10][10] = q * q  # weight 4 in degree 2 (impure)
    sig_imp = eye(11)
    for idx in (4, 5, 6, 7):
        sig_imp[idx][idx] = Fraction(-1)
    mult_imp = dict(mult)
    mult_imp[(0, 10)] = {10: Fraction(1)}
    mult_imp[(10, 0)] = {10: Fraction(1)}
    cdga_imp = FiniteCDGA(names_imp, degs_imp, d_imp, n_imp, phi_imp, mult_imp, q)
    cdga_imp.verify_all_axioms()
    verify_inertia_involution(cdga_imp, sig_imp, "Prop4A_neg")
    check_weight_truncation_zigzag(
        cdga_imp, sig_imp, max_deg=4, expected_b_dim=9, expected_h_dims=(1, 0, 3, 0, 1), expected_failing_degs=(2,)
    )
    checks += 1
    return checks


def build_a8(q: Fraction, nr_coeff: Fraction = Fraction(1)) -> FiniteCDGA:
    names = ["1", "x", "y", "v", "b", "r", "e", "s"]
    degs = [0, 2, 2, 3, 4, 4, 4, 5]
    d_mat = zeros(8, 8)
    d_mat[4][3] = Fraction(1)
    d_mat[7][5] = Fraction(1)
    n_mat = zeros(8, 8)
    n_mat[6][5] = nr_coeff
    phi_mat = zeros(8, 8)
    for i, val in enumerate([Fraction(1), q, q, q * q, q * q, q ** 3, q * q, q ** 3]):
        phi_mat[i][i] = val
    mult: Dict[Tuple[int, int], Dict[int, Fraction]] = {}
    for i in range(8):
        mult[(0, i)] = {i: Fraction(1)}
        mult[(i, 0)] = {i: Fraction(1)}
    mult[(1, 2)] = {4: Fraction(1)}
    mult[(2, 1)] = {4: Fraction(1)}
    mult[(1, 3)] = {7: Fraction(1)}
    mult[(3, 1)] = {7: Fraction(1)}
    return FiniteCDGA(names, degs, d_mat, n_mat, phi_mat, mult, q)


def build_tot_n(cdga: FiniteCDGA) -> FiniteCDGA:
    n = cdga.dim
    names = cdga.names + [f"{nm}*eps" for nm in cdga.names]
    degs = cdga.degs + [d + 1 for d in cdga.degs]
    d_tot = zeros(2 * n, 2 * n)
    n_tot = zeros(2 * n, 2 * n)
    phi_tot = zeros(2 * n, 2 * n)
    for i in range(n):
        for j in range(n):
            d_tot[i][j] = cdga.d_mat[i][j]
            d_tot[n + i][n + j] = cdga.d_mat[i][j]
            sign_j = Fraction(-1 if (cdga.degs[j] & 1) else 1)
            d_tot[n + i][j] = sign_j * cdga.n_mat[i][j]
            phi_tot[i][j] = cdga.phi_mat[i][j]
            phi_tot[n + i][n + j] = cdga.q * cdga.phi_mat[i][j]
    mult: Dict[Tuple[int, int], Dict[int, Fraction]] = {}
    for (i, j), terms in cdga.mult.items():
        mult[(i, j)] = dict(terms)
        mult[(i, n + j)] = {n + k: c for k, c in terms.items()}
        sign_j = Fraction(-1 if (cdga.degs[j] & 1) else 1)
        mult[(n + i, j)] = {n + k: sign_j * c for k, c in terms.items()}
    return FiniteCDGA(names, degs, d_tot, n_tot, phi_tot, mult, cdga.q)


def verify_theorem4b() -> int:
    checks = 0
    q = Fraction(4)
    a8 = build_a8(q)
    a8.verify_all_axioms()
    checks += 1

    # 1. Verify H^*(A_8) = (1, 0, 2, 0, 1, 0), MONODROMY-PURITY on H^*(A_8),
    #    over-E formality via acyclic ideal I = span(v, b, r, s), and WD_K complex splitting
    require(a8.cohomology_dims(5) == [1, 0, 2, 0, 1, 0], "H^*(A_8) dims mismatch")
    # Explicitly verify phi acts by q^{k/2} and N acts by 0 on H^k(A_8) for k in {0, 2, 4}
    for deg_k, exp_frob in [(0, Fraction(1)), (2, q), (4, q * q)]:
        reps, b_k = a8.cohomology_reps(deg_k)
        for v in reps:
            # phi(v) - exp_frob * v in B^k
            diff_phi = [mat_vec(a8.phi_mat, v)[i] - exp_frob * v[i] for i in range(8)]
            require(in_span(diff_phi, b_k), f"H^{deg_k}(A_8) failed Frobenius purity weight {deg_k}")
            require(in_span(mat_vec(a8.n_mat, v), b_k), f"H^{deg_k}(A_8) failed N=0")

    # Verify I = span(v, b, r, s) = {3, 4, 5, 7} is an ACYCLIC dg-ideal and A_8 -> A_8/I is a cdga qis
    ideal_idx = [3, 4, 5, 7]
    ideal_set = set(ideal_idx)
    for i in ideal_idx:
        for r in range(8):
            if a8.d_mat[r][i] != 0:
                require(r in ideal_set, "I not d-stable")
        for j in range(8):
            for k, val in a8.mult.get((j, i), {}).items():
                if val != 0:
                    require(k in ideal_set, "I not an ideal")
    # Check I is strictly acyclic (dim ker(d|_I) == dim im(d|_I) == 2)
    d_ideal = [[a8.d_mat[r][c] for c in ideal_idx] for r in ideal_idx]
    require(mat_rank(d_ideal) == 2 and len(kernel_basis(d_ideal)) == 2, "Ideal I is not acyclic")
    # Check quotient A_8/I has basis {0,1,2,6}, zero differential, zero positive-degree product,
    # and quotient map induces isomorphisms on H^0, H^2, H^4
    quot_idx = [0, 1, 2, 6]
    for i in quot_idx:
        require(is_zero_vec(mat_vec(a8.d_mat, a8.basis_vec(i))), "Quotient rep not d-closed")
        require(is_zero_vec(mat_vec(a8.n_mat, a8.basis_vec(i))), "Splitting rep not N-invariant")
        for r in range(8):
            if a8.phi_mat[r][i] != 0:
                require(r in quot_idx, "Splitting rep not phi-stable")
        if i != 0:
            for j in quot_idx:
                if j != 0:
                    prod_ij = a8.mul_vecs(a8.basis_vec(i), a8.basis_vec(j))
                    for q_i in quot_idx:
                        require(prod_ij[q_i] == 0, "A_8/I has nonzero positive-degree product")
    checks += 1

    # 2. Build 16-dim Tot_N(A_8) and verify ALL axioms, inherited Frobenius on all 16 basis vectors,
    #    mixed products (4.1), exact cohomology, plus odd-degree-N sign check in build_tot_n
    tot = build_tot_n(a8)
    tot.verify_all_axioms()
    # Explicitly verify eq. (4.1) inherited Frobenius on ALL 16 basis vectors and mixed products
    eps_vec = tot.basis_vec(8)
    require(is_zero_vec(mat_vec(tot.d_mat, eps_vec)), "D(eps) != 0")
    require(is_zero_vec(tot.mul_vecs(eps_vec, eps_vec)), "eps^2 != 0")
    require(mat_vec(tot.phi_mat, eps_vec) == [q * val for val in eps_vec], "phi(eps) != q*eps")
    for i in range(8):
        ai_tot = tot.basis_vec(i)
        ai_eps = tot.mul_vecs(ai_tot, eps_vec)
        require(ai_eps == tot.basis_vec(8 + i), f"a*eps mismatch on basis {i}")
        phi_ai = mat_vec(a8.phi_mat, a8.basis_vec(i))
        require(mat_vec(tot.phi_mat, ai_tot) == phi_ai + [Fraction(0)] * 8, f"Inherited phi(a_{i}) mismatch")
        require(
            mat_vec(tot.phi_mat, ai_eps) == [Fraction(0)] * 8 + [q * x for x in phi_ai],
            f"Inherited phi(a_{i}*eps) mismatch",
        )
        for j in range(8):
            aj_tot = tot.basis_vec(j)
            aj_eps = tot.basis_vec(8 + j)
            prod_a8 = a8.mul_vecs(a8.basis_vec(i), a8.basis_vec(j))
            exp_r = [Fraction(0)] * 8 + prod_a8
            sign_j = Fraction(-1 if (a8.degs[j] & 1) else 1)
            exp_l = [Fraction(0)] * 8 + [sign_j * x for x in prod_a8]
            require(tot.mul_vecs(ai_tot, aj_eps) == exp_r, f"Mixed product a*(a'*eps) failed on ({i},{j})")
            require(tot.mul_vecs(ai_eps, aj_tot) == exp_l, f"Mixed product (a*eps)*a' failed on ({i},{j})")
            require(is_zero_vec(tot.mul_vecs(ai_eps, aj_eps)), f"(a*eps)*(a'*eps) != 0 on ({i},{j})")
    require(tot.cohomology_dims(6) == [1, 1, 2, 2, 1, 1, 0], "H^*(Tot_N(A_8)) dims mismatch")
    # Exercise odd-degree-N Koszul sign (-1)^{|a|} in build_tot_n on a 6-dim odd-degree cdga A_odd:
    # Basis: 0:1(d0,1), 1:a(d1,q), 2:c(d1,1), 3:b(d1,1), 4:ab(d2,q), 5:cb(d2,1); N(a)=c, N(ab)=cb
    d_odd = zeros(6, 6)
    n_odd = zeros(6, 6)
    n_odd[2][1] = Fraction(1)
    n_odd[5][4] = Fraction(1)
    phi_odd = zeros(6, 6)
    for idx_o, val_o in enumerate([Fraction(1), q, Fraction(1), Fraction(1), q, Fraction(1)]):
        phi_odd[idx_o][idx_o] = val_o
    mult_odd: Dict[Tuple[int, int], Dict[int, Fraction]] = {}
    for idx_o in range(6):
        mult_odd[(0, idx_o)] = {idx_o: Fraction(1)}
        mult_odd[(idx_o, 0)] = {idx_o: Fraction(1)}
    mult_odd[(1, 3)] = {4: Fraction(1)}
    mult_odd[(3, 1)] = {4: Fraction(-1)}
    mult_odd[(2, 3)] = {5: Fraction(1)}
    mult_odd[(3, 2)] = {5: Fraction(-1)}
    a_odd = FiniteCDGA(["1", "a", "c", "b", "ab", "cb"], [0, 1, 1, 1, 2, 2], d_odd, n_odd, phi_odd, mult_odd, q)
    a_odd.verify_all_axioms()
    tot_odd = build_tot_n(a_odd)
    tot_odd.verify_all_axioms()
    require(mat_vec(tot_odd.d_mat, tot_odd.basis_vec(1)) == [-x for x in tot_odd.basis_vec(8)], "Tot_N(A_odd): D(a) != -c*eps")
    checks += 1

    # 3. Verify zero Massey indeterminacy dynamically on extracted H^2(Tot) & H^3(Tot) reps,
    #    and BOTH <x, x, y> = -[e*eps] != 0 and <x, y, y> = 0
    _, b5_basis = tot.degree_cycles_boundaries(5)
    h2_reps, _ = tot.cohomology_reps(2)
    h3_reps, _ = tot.cohomology_reps(3)
    require(len(h2_reps) == 2 and len(h3_reps) == 2, "Unexpected H^2 or H^3 dims on Tot_N(A_8)")
    for g2_vec in h2_reps:
        for g3_vec in h3_reps:
            require(in_span(tot.mul_vecs(g2_vec, g3_vec), b5_basis), "Left indeterminacy nonzero")
            require(in_span(tot.mul_vecs(g3_vec, g2_vec), b5_basis), "Right indeterminacy nonzero")

    x_vec = tot.basis_vec(1)
    y_vec = tot.basis_vec(2)
    v_vec = tot.basis_vec(3)
    r_vec = tot.basis_vec(5)
    e_vec = tot.basis_vec(6)
    e_eps = tot.mul_vecs(e_vec, eps_vec)  # dynamically computed iota([e]) = [e]*[eps]

    # Triple <x, x, y>: DU = x*x = 0 => U = 0; DV = x*y => V = v; massey = x*V - U*y = x*v
    require(is_zero_vec(tot.mul_vecs(x_vec, x_vec)), "x^2 != 0")
    require(mat_vec(tot.d_mat, v_vec) == tot.mul_vecs(x_vec, y_vec), "Dv != xy")
    massey_xxy = tot.mul_vecs(x_vec, v_vec)
    require(is_zero_vec(mat_vec(tot.d_mat, massey_xxy)), "Massey <x,x,y> not D-closed")
    dr = mat_vec(tot.d_mat, r_vec)
    require([massey_xxy[i] - dr[i] for i in range(16)] == [-val for val in e_eps], "Massey - Dr != -e*eps")
    require(not in_span(e_eps, b5_basis) and not in_span(massey_xxy, b5_basis), "<x,x,y> unexpectedly zero")

    # Triple <x, y, y>: DU = x*y => U = v; DV = y*y = 0 => V = 0; massey = x*V - U*y = -v*y = 0 in H^5(Tot)
    require(is_zero_vec(tot.mul_vecs(y_vec, y_vec)), "y^2 != 0")
    massey_xyy = [-val for val in tot.mul_vecs(v_vec, y_vec)]
    require(is_zero_vec(mat_vec(tot.d_mat, massey_xyy)), "Massey <x,y,y> not D-closed")
    require(in_span(massey_xyy, b5_basis), "<x,y,y> unexpectedly nonzero")
    checks += 1
    return checks


def main() -> None:
    t1 = verify_theorem1()
    t2 = verify_theorem2()
    t3a = verify_theorem3a()
    t3b = verify_theorem3b()
    t4a = verify_prop4a()
    t4b = verify_theorem4b()
    total = t1 + t2 + t3a + t3b + t4a + t4b
    print(
        f"PASS verify.py: T1={t1}, T2={t2}, T3A={t3a}, T3B={t3b}, P4A={t4a}, T4B={t4b}, TOTAL={total}"
    )


if __name__ == "__main__":
    main()
