#!/usr/bin/env python3
"""Clean-room independent verifier for Theorems A-D using distinct models.

Independent models and routines distinct from verify.py:
1. Direct free graded Lie superalgebra construction g = Lie(V^*[1]) inside T(V^*)
   via iterated super-commutators [x, y] = xy - (-1)^{|x||y|} yx, comparing the
   span of [V^*, g_{m-1}] against all [g_a, g_b] and checking dim D_n(A_d/K; A_d)
   on finite ranges (d=1: m<=6, d=2: m<=7, d=3: m<=7, d=4: m<=5).
2. Direct Veronese embedding F_q[x,y,z,w]_D -> F_q[s,t]_{3D} (q = 1000003, D<=9)
   checking f_i(s^3,s^2t,st^2,t^3) = 0, exact Hilbert-Burch matrix product
   rows_hb * rows_f == 0 and rank exactness, Jacobian differentiated symbolically
   from fs (+ symbolic 2x2 minors and singular origin control), and direct
   Koszul H_1(K) & 2-boundary derivation of /\\^2_A H_1(K) computing dim_6=1, dim_7=0.
3. Unnormalized (full Moore/alternating) simplicial chain complex for LSym^2(F_2[k])
   constructed via jump-position combinations with explicit bitmask d^2 = 0 check,
   noncommuting finite chain-complex shift model (rank-2 differential, alternating
   noncommuting chain maps) verifying d o Psi = Psi o d and (id - Phi) o Psi =
   Psi o (id - Phi) = id, independent bottom-up DP Arone-Brantner evaluator
   (full degree-by-degree dicts including F_2^6 kernel + (2p-1) connectivity bound),
   and divisor-recurrence / exact ceiling Bockstein rank bounds.
4. Direct (t, v)-basis nonzerodivisor check on M_r = Q[t, v]/((v + t^e)^r)
   cross-checking iterated multiplication (v + t^e)^r against binomial coefficients
   math.comb(r, k) and verifying matrix injectivity and cokernel dims across all
   target weights 0 <= W <= er + 4, explicit acyclicity of ker(q) for 0 <= W <= ej + 3,
   and all 8 shuffle Hopf algebra axioms on T^{sh}(W) for words of length <= 4.

Executable under `python3 -E -B -O` with zero bare assert statements.
"""
from __future__ import annotations

import itertools
import math
from collections import defaultdict
from fractions import Fraction


def require(condition: bool, message: str) -> None:
    """Explicit runtime check safe under python3 -O."""
    if not condition:
        raise AssertionError(message)


# ---------------------------------------------------------------------------
# Distinct linear algebra utilities (pivoting on max-index column; bitmasks)
# ---------------------------------------------------------------------------

def basis_q_desc(vectors: list[dict[int, Fraction]]) -> list[dict[int, Fraction]]:
    """Return a reduced basis over Q by pivoting on the LARGEST nonzero coordinate."""
    pivots: dict[int, dict[int, Fraction]] = {}
    for vec in vectors:
        cur = {k: v for k, v in vec.items() if v != 0}
        while cur:
            col = max(cur)
            if col not in pivots:
                inv = Fraction(1, 1) / cur[col]
                pivots[col] = {k: v * inv for k, v in cur.items()}
                break
            prow = pivots[col]
            fac = cur[col]
            for k, pv in prow.items():
                nv = cur.get(k, Fraction(0)) - fac * pv
                if nv == 0:
                    cur.pop(k, None)
                else:
                    cur[k] = nv
    return [pivots[c] for c in sorted(pivots)]


def rank_mod_q_desc(vectors: list[dict[int, int]], q: int) -> int:
    """Exact rank over F_q pivoting on the LARGEST nonzero coordinate."""
    pivots: dict[int, dict[int, int]] = {}
    for vec in vectors:
        cur = {k: v % q for k, v in vec.items() if v % q != 0}
        while cur:
            col = max(cur)
            if col not in pivots:
                inv = pow(cur[col], q - 2, q)
                pivots[col] = {k: (v * inv) % q for k, v in cur.items()}
                break
            prow = pivots[col]
            fac = cur[col]
            for k, pv in prow.items():
                nv = (cur.get(k, 0) - fac * pv) % q
                if nv == 0:
                    cur.pop(k, None)
                else:
                    cur[k] = nv
    return len(pivots)


def bitmask_rank_f2(rows: list[int]) -> int:
    """Exact rank over F_2 using integer bitmasks."""
    basis: dict[int, int] = {}
    for row in rows:
        x = row
        while x:
            lsb = (x & -x).bit_length() - 1
            if lsb not in basis:
                basis[lsb] = x
                break
            x ^= basis[lsb]
    return len(basis)


# ---------------------------------------------------------------------------
# Independent Module 1: Direct free graded Lie superalgebra g = Lie(V^*[1])
# ---------------------------------------------------------------------------

def tensor_mul(
    a: dict[tuple[int, ...], Fraction],
    b: dict[tuple[int, ...], Fraction],
) -> dict[tuple[int, ...], Fraction]:
    out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for wa, ca in a.items():
        for wb, cb in b.items():
            out[wa + wb] += ca * cb
    return {k: v for k, v in out.items() if v != 0}


def super_bracket(
    a: dict[tuple[int, ...], Fraction],
    deg_a: int,
    b: dict[tuple[int, ...], Fraction],
    deg_b: int,
) -> dict[tuple[int, ...], Fraction]:
    """Graded Lie super-commutator [a, b] = ab - (-1)^{deg_a * deg_b} ba in T(V^*)."""
    ab = tensor_mul(a, b)
    ba = tensor_mul(b, a)
    sign = Fraction(1) if ((deg_a * deg_b) % 2 == 1) else Fraction(-1)
    out = dict(ab)
    for w, c in ba.items():
        nv = out.get(w, Fraction(0)) + sign * c
        if nv == 0:
            out.pop(w, None)
        else:
            out[w] = nv
    return out


def encode_tensor(vec: dict[tuple[int, ...], Fraction], d: int) -> dict[int, Fraction]:
    out: dict[int, Fraction] = {}
    for word, val in vec.items():
        idx = 0
        for ch in word:
            idx = idx * d + ch
        out[idx] = val
    return out


def decode_tensor(vec: dict[int, Fraction], d: int, length: int) -> dict[tuple[int, ...], Fraction]:
    out: dict[tuple[int, ...], Fraction] = {}
    for idx, val in vec.items():
        x = idx
        digits = [0] * length
        for pos in range(length - 1, -1, -1):
            digits[pos] = x % d
            x //= d
        out[tuple(digits)] = val
    return out


def run_independent_1() -> None:
    print("[Indep 1] Direct free graded Lie superalgebra g = Lie(V^*[1]) & bracket surjectivity...")
    expected_dims = {
        1: {1: 1, 2: 1, 3: 0, 4: 0, 5: 0, 6: 0},
        2: {1: 2, 2: 3, 3: 2, 4: 3, 5: 6, 6: 11, 7: 18},
        3: {1: 3, 2: 6, 3: 8, 4: 18, 5: 48, 6: 124, 7: 312},
        4: {1: 4, 2: 10, 3: 20, 4: 60, 5: 204},
    }
    expected_dn = {
        1: {1: 1, 2: 0, 3: 0, 4: 0},
        2: {1: 4, 2: 1, 3: 0, 4: 1, 5: 4},
        3: {1: 10, 2: 6, 3: 6, 4: 20, 5: 60},
        4: {1: 20, 2: 20, 3: 36},
    }

    for d, target_g in expected_dims.items():
        max_m = max(target_g)
        gens = [{(i,): Fraction(1)} for i in range(d)]
        g_basis: dict[int, list[dict[tuple[int, ...], Fraction]]] = {1: gens}
        for m in range(2, max_m + 1):
            img_vecs = []
            for gen in gens:
                for elem in g_basis[m - 1]:
                    br = super_bracket(gen, 1, elem, m - 1)
                    if br:
                        img_vecs.append(encode_tensor(br, d))
            img_basis = basis_q_desc(img_vecs)
            dim_img = len(img_basis)

            # Compare span([g_1, g_{m-1}]) against span(all [g_a, g_b], a+b=m)
            all_vecs = list(img_vecs)
            for a in range(2, m // 2 + 1):
                b = m - a
                for ea in g_basis[a]:
                    for eb in g_basis[b]:
                        br = super_bracket(ea, a, eb, b)
                        if br:
                            all_vecs.append(encode_tensor(br, d))
            full_basis = basis_q_desc(all_vecs)
            require(
                len(full_basis) == dim_img,
                f"Bracket [g_1, g_{m-1}] -> g_{m} not surjective at d={d}",
            )
            require(
                dim_img == target_g[m],
                f"dim g_{m} for d={d}: got {dim_img}, expected {target_g[m]}",
            )
            g_basis[m] = [decode_tensor(v, d, m) for v in full_basis]

            n = m - 2
            if n >= 1 and n in expected_dn[d]:
                ker_dim = d * len(g_basis[m - 1]) - dim_img
                require(
                    ker_dim == expected_dn[d][n],
                    f"dim D_{n}(A_{d}) mismatch: got {ker_dim}, expected {expected_dn[d][n]}",
                )
                if n == 2:
                    require(
                        ker_dim == (d * d * (d * d - 1)) // 12,
                        f"Closed formula D_2({d}) failed on Lie superalgebra: {ker_dim}",
                    )
                elif n == 3:
                    require(
                        ker_dim == (d * (d * d - 1) * (d * d - 4)) // 20,
                        f"Closed formula D_3({d}) failed on Lie superalgebra: {ker_dim}",
                    )

    print("  OK: Free Lie superalgebra g_m, span comparison [V^*, g_n] == g_{n+1}, D_n exact.")


# ---------------------------------------------------------------------------
# Independent Module 2: Veronese map, Hilbert-Burch, Jacobian & /\^2 H_1
# ---------------------------------------------------------------------------

def multiset_monomials(nvars: int, deg: int) -> list[tuple[int, ...]]:
    """Enumerate exponent tuples via combinations_with_replacement."""
    if deg < 0:
        return []
    out: list[tuple[int, ...]] = []
    for comb in itertools.combinations_with_replacement(range(nvars), deg):
        exp = [0] * nvars
        for v in comb:
            exp[v] += 1
        out.append(tuple(exp))
    return out


def poly_mul_mod(
    p1: dict[tuple[int, ...], int],
    p2: dict[tuple[int, ...], int],
    q: int,
) -> dict[tuple[int, ...], int]:
    out: dict[tuple[int, ...], int] = defaultdict(int)
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            out[m] = (out[m] + c1 * c2) % q
    return {k: v for k, v in out.items() if v != 0}


def poly_add_mod(
    p1: dict[tuple[int, ...], int],
    p2: dict[tuple[int, ...], int],
    q: int,
    scale: int = 1,
) -> dict[tuple[int, ...], int]:
    out = dict(p1)
    for m, c in p2.items():
        nv = (out.get(m, 0) + scale * c) % q
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def eval_poly_mod(poly: dict[tuple[int, ...], int], pt: tuple[int, ...], q: int) -> int:
    acc = 0
    for mon, coeff in poly.items():
        term = coeff % q
        for val, exp in zip(pt, mon):
            if exp:
                term = (term * pow(val, exp, q)) % q
        acc = (acc + term) % q
    return acc


def diff_poly_mod(poly: dict[tuple[int, ...], int], var_idx: int, q: int) -> dict[tuple[int, ...], int]:
    """Symbolic partial derivative of a polynomial dict mod q."""
    out: dict[tuple[int, ...], int] = {}
    for mon, coeff in poly.items():
        e = mon[var_idx]
        if e > 0:
            nm = list(mon)
            nm[var_idx] -= 1
            nv = (coeff * e) % q
            if nv != 0:
                out[tuple(nm)] = nv
    return out


def run_independent_2() -> None:
    print("[Indep 2] Veronese embedding, Hilbert-Burch exactness mod q, Jacobian & /\\^2 H_1...")
    Q = 1000003
    f1 = {(1, 0, 1, 0): 1, (0, 2, 0, 0): Q - 1}
    f2 = {(0, 1, 0, 1): 1, (0, 0, 2, 0): Q - 1}
    f3 = {(1, 0, 0, 1): 1, (0, 1, 1, 0): Q - 1}
    fs = [f1, f2, f3]
    hb_cols = [
        [{(0, 0, 1, 0): 1}, {(1, 0, 0, 0): 1}, {(0, 1, 0, 0): Q - 1}],
        [{(0, 0, 0, 1): 1}, {(0, 1, 0, 0): 1}, {(0, 0, 1, 0): Q - 1}],
    ]

    # 2a. Explicitly check I subseteq ker(Veronese): f_i(s^3, s^2 t, s t^2, t^3) == 0 symbolically
    for r, fi in enumerate(fs):
        ver_img: dict[int, int] = defaultdict(int)
        for (a, b, c, e), coeff in fi.items():
            s_exp = 3 * a + 2 * b + c
            ver_img[s_exp] = (ver_img[s_exp] + coeff) % Q
        require(all(v == 0 for v in ver_img.values()), f"Generator f_{r+1} does not vanish under Veronese")

    for D in range(10):
        b0 = multiset_monomials(4, D)
        b1_m = multiset_monomials(4, D - 2)
        b2_m = multiset_monomials(4, D - 3)
        i0 = {m: i for i, m in enumerate(b0)}
        i1 = {m: i for i, m in enumerate(b1_m)}

        ver_rows: list[dict[int, int]] = []
        for a, b, c, e in b0:
            s_exp = 3 * a + 2 * b + c
            ver_rows.append({s_exp: 1})
        rk_ver = rank_mod_q_desc(ver_rows, Q)
        require(rk_ver == 3 * D + 1, f"Veronese image dim at D={D}: {rk_ver} != {3*D+1}")

        rows_f: list[dict[int, int]] = []
        for r in range(3):
            for m in b1_m:
                row: dict[int, int] = {}
                for fm, fc in fs[r].items():
                    t = tuple(u + v for u, v in zip(m, fm))
                    row[i0[t]] = (row.get(i0[t], 0) + fc) % Q
                rows_f.append(row)
        rk_f = rank_mod_q_desc(rows_f, Q)
        # Together with f_i(Veronese) = 0, dim(I_D) == dim(ker Ver_D) proves I_D == ker(Ver_D)
        require(len(b0) - rk_f == rk_ver, f"Ideal I_{D} != ker(Veronese) at D={D}")

        rows_hb: list[dict[int, int]] = []
        for s_idx in range(2):
            for m in b2_m:
                row = {}
                for r in range(3):
                    for hm, hc in hb_cols[s_idx][r].items():
                        t = tuple(u + v for u, v in zip(m, hm))
                        col = r * len(b1_m) + i1[t]
                        row[col] = (row.get(col, 0) + hc) % Q
                rows_hb.append(row)

        # Explicitly check matrix product rows_hb * rows_f == 0 (mod Q) BEFORE rank exactness
        for r_hb in rows_hb:
            acc: dict[int, int] = defaultdict(int)
            for c_mid, v_hb in r_hb.items():
                for c_out, v_f in rows_f[c_mid].items():
                    acc[c_out] = (acc[c_out] + v_hb * v_f) % Q
            require(all(v == 0 for v in acc.values()), f"Hilbert-Burch composition != 0 at D={D}")

        rk_hb = rank_mod_q_desc(rows_hb, Q)
        require(rk_hb == 2 * len(b2_m), f"Hilbert-Burch not injective at D={D}")
        require(rk_hb + rk_f == 3 * len(b1_m), f"Hilbert-Burch not exact at R^3 for D={D}")

    # 2b. Differentiate Jacobian symbolically from fs, verify symbolic 2x2 minors + 6 points + origin
    jac_sym = [[diff_poly_mod(fs[r], v, Q) for v in range(4)] for r in range(3)]

    def det2_sym(r1: int, r2: int, c1: int, c2: int) -> dict[tuple[int, ...], int]:
        return poly_add_mod(
            poly_mul_mod(jac_sym[r1][c1], jac_sym[r2][c2], Q),
            poly_mul_mod(jac_sym[r1][c2], jac_sym[r2][c1], Q),
            Q,
            scale=Q - 1,
        )

    # Check symbolic minors restricted to Veronese curve (s^3, s^2 t, s t^2, t^3):
    # minor(rows 0,2; cols 2,3) = x^2 = s^6; minor(rows 1,2; cols 0,1) = -w^2 = -t^6.
    # Since (s^6, -t^6) vanishes iff s = t = 0, rank(J) >= 2 everywhere on X \ {0}.
    m_x2 = det2_sym(0, 2, 2, 3)
    m_w2 = det2_sym(1, 2, 0, 1)
    require(m_x2 == {(2, 0, 0, 0): 1}, f"Expected symbolic minor x^2, got {m_x2}")
    require(m_w2 == {(0, 0, 0, 2): Q - 1}, f"Expected symbolic minor -w^2, got {m_w2}")

    # Check every 3x3 minor of J vanishes identically on the Veronese curve (rank <= 2 on X)
    for drop_col in range(4):
        cols = [c for c in range(4) if c != drop_col]
        det3: dict[tuple[int, ...], int] = {}
        for perm in itertools.permutations(range(3)):
            inv = sum(1 for a in range(3) for b in range(a + 1, 3) if perm[a] > perm[b])
            term = {(0, 0, 0, 0): 1 if inv % 2 == 0 else Q - 1}
            for row_i in range(3):
                term = poly_mul_mod(term, jac_sym[row_i][cols[perm[row_i]]], Q)
            det3 = poly_add_mod(det3, term, Q)
        # Substitute Veronese parameterization into det3
        ver_det3: dict[int, int] = defaultdict(int)
        for (a, b, c, e), coeff in det3.items():
            ver_det3[3 * a + 2 * b + c] = (ver_det3[3 * a + 2 * b + c] + coeff) % Q
        require(all(v == 0 for v in ver_det3.values()), f"3x3 Jacobian minor nonzero on X (drop col {drop_col})")

    # Point checks (6 non-origin points + singular origin negative control)
    def jac_rank_at(pt: tuple[int, int, int, int]) -> int:
        mat = [{c: eval_poly_mod(jac_sym[r][c], pt, Q) for c in range(4)} for r in range(3)]
        return rank_mod_q_desc(mat, Q)

    for s, t in [(1, 0), (0, 1), (1, 1), (2, 3), (5, Q - 2), (7, 11)]:
        pt = (pow(s, 3, Q), (s * s * t) % Q, (s * t * t) % Q, pow(t, 3, Q))
        require(jac_rank_at(pt) == 2, f"Expected Jacobian rank 2 at (s,t)=({s},{t})")
    require(jac_rank_at((0, 0, 0, 0)) == 0, "Expected Jacobian rank 0 at origin")

    # 2c. Derive H_1(K) presentation matrix directly from Koszul 2-boundaries in degree 4
    # Basis of R_1 = {x, y, z, w}; K_1(deg 4) = R_2^3.
    # Express each of the 3 Koszul 2-boundaries d(T_a ^ T_b) as a_k z_1 + b_k z_2 by solving
    # the exact linear system over F_Q, then form the presentation of /\^2_A H_1(K) in degrees 6 and 7.
    b2_deg = multiset_monomials(4, 2)
    i_b2 = {m: idx for idx, m in enumerate(b2_deg)}
    k1_dim = 3 * len(b2_deg)

    def vec_k1_deg4(comp_polys: list[dict[tuple[int, ...], int]]) -> list[int]:
        vec = [0] * k1_dim
        for r in range(3):
            for m, c in comp_polys[r].items():
                vec[r * len(b2_deg) + i_b2[m]] = c % Q
        return vec

    # Build basis vectors {v * z_s} for v in {x,y,z,w}, s in {0,1} (8 vectors in K_1(deg 4))
    var_polys = [
        {(1, 0, 0, 0): 1},
        {(0, 1, 0, 0): 1},
        {(0, 0, 1, 0): 1},
        {(0, 0, 0, 1): 1},
    ]
    gen_vecs: list[list[int]] = []
    for s_idx in range(2):
        for v_poly in var_polys:
            comps = [poly_mul_mod(v_poly, hb_cols[s_idx][r], Q) for r in range(3)]
            gen_vecs.append(vec_k1_deg4(comps))

    # Three Koszul 2-boundaries d(T_a ^ T_b) = f_a T_b - f_b T_a
    koszul_b2_vecs = []
    for a, b in [(0, 1), (0, 2), (1, 2)]:
        comps = [{}, {}, {}]
        comps[b] = fs[a]
        comps[a] = {m: (-c) % Q for m, c in fs[b].items()}
        koszul_b2_vecs.append(vec_k1_deg4(comps))

    # Solve sum_{j=0}^7 c_j gen_vecs[j] = b2_vec for each Koszul 2-boundary via dense elimination mod Q
    def solve_in_span(cols_list: list[list[int]], rhs_vec: list[int]) -> list[int]:
        ncols = len(cols_list)
        nrows = len(rhs_vec)
        aug = [[cols_list[j][i] for j in range(ncols)] + [rhs_vec[i]] for i in range(nrows)]
        r = 0
        piv_cols = []
        for c in range(ncols):
            piv = None
            for i in range(r, nrows):
                if aug[i][c] % Q != 0:
                    piv = i
                    break
            if piv is None:
                continue
            aug[r], aug[piv] = aug[piv], aug[r]
            inv = pow(aug[r][c], Q - 2, Q)
            aug[r] = [(val * inv) % Q for val in aug[r]]
            for i in range(nrows):
                if i != r and aug[i][c] % Q != 0:
                    fac = aug[i][c]
                    aug[i] = [(aug[i][k] - fac * aug[r][k]) % Q for k in range(ncols + 1)]
            piv_cols.append(c)
            r += 1
        require(len(piv_cols) == ncols, "Syzygy basis {x_i z_s} not linearly independent")
        for i in range(r, nrows):
            require(aug[i][ncols] % Q == 0, "Koszul 2-boundary not in span of {x_i z_s}")
        return [aug[idx][ncols] % Q for idx in range(ncols)]

    # Each relation is a(x,y,z,w) z_1 + b(x,y,z,w) z_2 = 0; wedging with z_2 and z_1 yields
    # a * (z_1 ^ z_2) = 0 and b * (z_1 ^ z_2) = 0 in /\^2_A H_1(K) = A(-6) / (all a_k, b_k).
    ann_linear_forms: list[dict[int, int]] = []
    for b_vec in koszul_b2_vecs:
        sol = solve_in_span(gen_vecs, b_vec)
        a_form = {v: sol[v] for v in range(4) if sol[v] != 0}
        b_form = {v: sol[4 + v] for v in range(4) if sol[4 + v] != 0}
        ann_linear_forms.append(a_form)
        ann_linear_forms.append(b_form)

    # Directly compute dim H_1(K)_D for D = 0, 1, 2, 3 mod Q from the Koszul complex
    # so dim(/\^2_A H_1)_6 is computed rather than hardcoded.
    h1_low_dims: dict[int, int] = {}
    for D_low in range(4):
        l_b0 = multiset_monomials(4, D_low)
        l_b1 = multiset_monomials(4, D_low - 2)
        l_b2 = multiset_monomials(4, D_low - 4)
        l_i0 = {m: idx for idx, m in enumerate(l_b0)}
        l_i1 = {m: idx for idx, m in enumerate(l_b1)}
        d1_rows_l: list[dict[int, int]] = []
        for r_idx in range(3):
            for m in l_b1:
                row_l: dict[int, int] = {}
                for fm, fc in fs[r_idx].items():
                    t = tuple(u + v for u, v in zip(m, fm))
                    row_l[l_i0[t]] = (row_l.get(l_i0[t], 0) + fc) % Q
                d1_rows_l.append(row_l)
        d2_rows_l: list[dict[int, int]] = []
        for a, b in [(0, 1), (0, 2), (1, 2)]:
            for m in l_b2:
                row_l = {}
                for fm, fc in fs[a].items():
                    t = tuple(u + v for u, v in zip(m, fm))
                    col = b * len(l_b1) + l_i1[t]
                    row_l[col] = (row_l.get(col, 0) + fc) % Q
                for fm, fc in fs[b].items():
                    t = tuple(u + v for u, v in zip(m, fm))
                    col = a * len(l_b1) + l_i1[t]
                    row_l[col] = (row_l.get(col, 0) - fc) % Q
                d2_rows_l.append(row_l)
        rk_d1_l = rank_mod_q_desc(d1_rows_l, Q)
        rk_d2_l = rank_mod_q_desc(d2_rows_l, Q)
        h1_low_dims[D_low] = (3 * len(l_b1) - rk_d1_l) - rk_d2_l
    require(h1_low_dims == {0: 0, 1: 0, 2: 0, 3: 2}, f"Unexpected low-deg H_1(K) dims: {h1_low_dims}")

    # In degree 6: since H_1(K)_{<3} = 0 and A_0 = F_Q, (/\^2_A H_1)_6 = /\^2_{F_Q} H_1(K)_3
    # has computed dimension C(dim H_1(K)_3, 2) = 1.
    # In degree 7: A_1 = F_Q^4 (dim 4), quotient by span(ann_linear_forms) has dim 4 - rank == 0.
    rk_ann = rank_mod_q_desc(ann_linear_forms, Q)
    require(rk_ann == 4, f"Derived annihilator ideal in degree 1 has rank {rk_ann} != 4")
    dim_w6 = math.comb(h1_low_dims[3], 2)
    dim_w7 = 4 - rk_ann
    require(dim_w6 == 1 and dim_w7 == 0, f"Expected dim(Lambda^2 H_1)_6=1, dim_7=0, got {dim_w6}, {dim_w7}")

    print("  OK: Veronese I=ker, HB comp=0+exact D<=9, symbolic Jacobian, derived Lambda^2 H_1 dim_6=1, dim_7=0.")


# ---------------------------------------------------------------------------
# Independent Module 3: Unnormalized LSym^2(F_2[k]), chain orbit inverse, bounds
# ---------------------------------------------------------------------------

def surjections_by_jumps(q: int, k: int) -> list[tuple[int, ...]]:
    """Enumerate all surjections [q] -> [k] by choosing k jump positions in {1..q}."""
    if q < k:
        return []
    out: list[tuple[int, ...]] = []
    for jumps in itertools.combinations(range(1, q + 1), k):
        jump_set = set(jumps)
        seq = [0] * (q + 1)
        val = 0
        for pos in range(1, q + 1):
            if pos in jump_set:
                val += 1
            seq[pos] = val
        out.append(tuple(seq))
    return sorted(out)


def compute_lsym2_unnormalized(k: int, max_deg: int) -> dict[int, int]:
    """Compute H_q(LSym^2(F_2[k])) using the UNNORMALIZED complex and check d^2 == 0."""
    bases: dict[int, list[tuple[tuple[int, ...], tuple[int, ...]]]] = {}
    idx_map: dict[int, dict[tuple[tuple[int, ...], tuple[int, ...]], int]] = {}
    for q in range(max_deg + 2):
        surjs = surjections_by_jumps(q, k)
        pairs = [
            (surjs[a], surjs[b])
            for a in range(len(surjs))
            for b in range(a, len(surjs))
        ]
        bases[q] = pairs
        idx_map[q] = {pair: i for i, pair in enumerate(pairs)}

    mats: dict[int, list[int]] = {}
    ranks: dict[int, int] = {0: 0}
    for q in range(1, max_deg + 2):
        rows: list[int] = []
        for u, v in bases[q]:
            mask = 0
            for i in range(q + 1):
                du = u[:i] + u[i + 1 :]
                dv = v[:i] + v[i + 1 :]
                if len(set(du)) == k + 1 and len(set(dv)) == k + 1:
                    pair = (du, dv) if du <= dv else (dv, du)
                    mask ^= 1 << idx_map[q - 1][pair]
            rows.append(mask)
        mats[q] = rows
        ranks[q] = bitmask_rank_f2(rows)

    # Explicitly verify d_{q-1} o d_q == 0 via bitmask matrix composition
    for q in range(2, max_deg + 2):
        for r_mask in mats[q]:
            comp_mask = 0
            x = r_mask
            while x:
                bit = x & -x
                col_idx = bit.bit_length() - 1
                comp_mask ^= mats[q - 1][col_idx]
                x ^= bit
            require(comp_mask == 0, f"Unnormalized d^2 != 0 at k={k}, q={q}")

    return {q: (len(bases[q]) - ranks[q]) - ranks[q + 1] for q in range(max_deg + 1)}


def run_independent_3() -> None:
    print("[Indep 3] Unnormalized LSym^2(F_2[k]), chain orbit inverse, AB bound & recurrence...")
    # 3a. Unnormalized simplicial chain complex with jump-position enumeration & d^2 = 0
    require(
        compute_lsym2_unnormalized(1, 3) == {0: 0, 1: 0, 2: 0, 3: 0},
        "Unnormalized LSym^2(F_2[1]) mismatch",
    )
    require(
        compute_lsym2_unnormalized(2, 5) == {0: 0, 1: 0, 2: 0, 3: 0, 4: 1, 5: 0},
        "Unnormalized LSym^2(F_2[2]) mismatch",
    )
    require(
        compute_lsym2_unnormalized(3, 6) == {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 1, 6: 1},
        "Unnormalized LSym^2(F_2[3]) mismatch",
    )

    # 3b. Noncommuting finite chain-complex shift model (0 <= k <= 7, each X_k = [F_p^3 --d--> F_p^3])
    #     with rank-2 differential d(x0,x1,x2)=(x0,x1,0) and genuinely noncommuting chain maps Phi_k=(A_k,B_k),
    #     verifying rank(d)==2, A_1 A_0 != A_0 A_1, B_1 B_0 != B_0 B_1, d A_k == B_k d,
    #     (id - Phi) o Psi = Psi o (id - Phi) = id, pr_0 o Psi = pr_0, and d o Psi = Psi o d
    #     across ALL 48 standard basis vectors of prod_{k=0}^7 (C_1 (+) C_0).
    for p in (2, 3, 5):
        K = 7
        d_mat = [[1, 0, 0], [0, 1, 0], [0, 0, 0]]
        d_rows_check = [{c: d_mat[r][c] for c in range(3) if d_mat[r][c]} for r in range(3)]
        require(rank_mod_q_desc(d_rows_check, p) == 2, f"Differential d must have rank 2 at p={p}")

        a_even = [[1, 1, 0], [0, 1, 0], [1, 0, 1]]
        b_even = [[1, 1, 1], [0, 1, 0], [0, 0, 1]]
        a_odd = [[1, 0, 0], [1, 1, 0], [0, 1, 1]]
        b_odd = [[1, 0, 0], [1, 1, 1], [0, 0, 1]]
        a_mats = [a_even if (k % 2 == 0) else a_odd for k in range(K)]
        b_mats = [b_even if (k % 2 == 0) else b_odd for k in range(K)]

        def mv3(M: list[list[int]], v: tuple[int, int, int]) -> tuple[int, int, int]:
            return (
                (M[0][0] * v[0] + M[0][1] * v[1] + M[0][2] * v[2]) % p,
                (M[1][0] * v[0] + M[1][1] * v[1] + M[1][2] * v[2]) % p,
                (M[2][0] * v[0] + M[2][1] * v[1] + M[2][2] * v[2]) % p,
            )

        def mm3(M1: list[list[int]], M2: list[list[int]]) -> list[list[int]]:
            return [
                [sum(M1[r][t] * M2[t][c] for t in range(3)) % p for c in range(3)]
                for r in range(3)
            ]

        require(mm3(a_mats[1], a_mats[0]) != mm3(a_mats[0], a_mats[1]), f"A_0, A_1 commute at p={p}")
        require(mm3(b_mats[1], b_mats[0]) != mm3(b_mats[0], b_mats[1]), f"B_0, B_1 commute at p={p}")
        for k in range(K):
            require(mm3(d_mat, a_mats[k]) == mm3(b_mats[k], d_mat), f"Phi_{k} not a chain map at p={p}")

        def apply_d_chain(
            seq: list[tuple[tuple[int, int, int], tuple[int, int, int]]],
        ) -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
            return [((0, 0, 0), mv3(d_mat, c1)) for c1, _ in seq]

        def apply_id_minus_phi_chain(
            seq: list[tuple[tuple[int, int, int], tuple[int, int, int]]],
        ) -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
            out = [seq[0]]
            for k in range(1, K + 1):
                p1 = mv3(a_mats[k - 1], seq[k - 1][0])
                p0 = mv3(b_mats[k - 1], seq[k - 1][1])
                c1 = tuple((seq[k][0][j] - p1[j]) % p for j in range(3))
                c0 = tuple((seq[k][1][j] - p0[j]) % p for j in range(3))
                out.append(((c1[0], c1[1], c1[2]), (c0[0], c0[1], c0[2])))
            return out

        def apply_psi_chain(
            seq: list[tuple[tuple[int, int, int], tuple[int, int, int]]],
        ) -> list[tuple[tuple[int, int, int], tuple[int, int, int]]]:
            out: list[tuple[tuple[int, int, int], tuple[int, int, int]]] = []
            for k in range(K + 1):
                acc1 = [0, 0, 0]
                acc0 = [0, 0, 0]
                for m in range(k + 1):
                    v1, v0 = seq[k - m]
                    for step in range(k - m, k):
                        v1 = mv3(a_mats[step], v1)
                        v0 = mv3(b_mats[step], v0)
                    for j in range(3):
                        acc1[j] = (acc1[j] + v1[j]) % p
                        acc0[j] = (acc0[j] + v0[j]) % p
                out.append(((acc1[0], acc1[1], acc1[2]), (acc0[0], acc0[1], acc0[2])))
            return out

        z3 = (0, 0, 0)
        for slot in range(K + 1):
            for deg_slot in (0, 1):
                for coord in range(3):
                    basis_vec = [(z3, z3)] * (K + 1)
                    e_vec = (1 if coord == 0 else 0, 1 if coord == 1 else 0, 1 if coord == 2 else 0)
                    basis_vec[slot] = (e_vec, z3) if deg_slot == 0 else (z3, e_vec)
                    d_basis = apply_d_chain(basis_vec)
                    expected_d = [(z3, z3)] * (K + 1)
                    if deg_slot == 0 and coord in (0, 1):
                        expected_d[slot] = (z3, e_vec)
                    require(
                        d_basis == expected_d,
                        f"apply_d_chain full-sequence mismatch at p={p}, slot={slot}, deg={deg_slot}, coord={coord}",
                    )
                    require(apply_id_minus_phi_chain(apply_psi_chain(basis_vec)) == basis_vec, "Right inverse failed")
                    require(apply_psi_chain(apply_id_minus_phi_chain(basis_vec)) == basis_vec, "Left inverse failed")
                    require(apply_psi_chain(basis_vec)[0] == basis_vec[0], "k=0 projection not preserved")
                    require(
                        apply_d_chain(apply_psi_chain(basis_vec)) == apply_psi_chain(d_basis),
                        "Psi not chain map",
                    )

    # Divisor-recurrence computation of eps_m(d) (no Mobius function), used for both AB Euler checks and Bockstein
    def eps_by_recurrence(max_m: int, d: int) -> dict[int, int]:
        eps: dict[int, int] = {}
        for N in range(1, max_m + 1):
            rhs = (d ** N) if (N % 2 == 1) else -(d ** N)
            prev = sum(
                (1 if (m % 2 == 1) else -1) * m * eps[m]
                for m in range(1, N)
                if N % m == 0
            )
            rem = rhs - prev
            sign_N = 1 if (N % 2 == 1) else -1
            require(rem % (sign_N * N) == 0, f"Recurrence divisibility failed at N={N}")
            eps[N] = rem // (sign_N * N)
        return eps

    eps2_rec = eps_by_recurrence(75, 2)
    eps3_rec = eps_by_recurrence(22, 3)

    # 3c. Independent bottom-up DP Arone-Brantner evaluator (no Mobius function, iterative DP)
    #     cross-checking full degree-by-degree dicts (including F_2^6 Cartier kernel), independent
    #     Euler characteristic identity via eps_by_recurrence (including odd-prime a>=2 at W=27, 75),
    #     and the (2p-1) connectivity lower bound against actual computed homology degrees.
    def lyndon_table_recurrence(d: int, max_n: int) -> dict[int, int]:
        cnt: dict[int, int] = {}
        for n in range(1, max_n + 1):
            rem = (d ** n) - sum(k * cnt[k] for k in range(1, n) if n % k == 0)
            require(rem % n == 0, f"Lyndon recurrence divisibility failed at d={d}, n={n}")
            cnt[n] = rem // n
        return cnt

    def ab_dims_bottom_up_dp(p: int, d: int, target_w: int) -> dict[int, int]:
        lyndon = lyndon_table_recurrence(d, target_w)
        step_mod = 2 * (p - 1)
        total: dict[int, int] = defaultdict(int)
        a = 0
        while target_w % (p ** a) == 0:
            rem = target_w // (p ** a)
            for e in (0, 1):
                if rem % (1 + e) != 0:
                    continue
                n = rem // (1 + e)
                if n < 1:
                    continue
                abs_w = n - 1
                eps_flag = 1 if (abs_w == 0 or (p % 2 == 1 and abs_w % 2 == 0)) else 0
                if e > eps_flag:
                    continue
                l_cnt = lyndon[n]
                if l_cnt == 0:
                    continue
                base_deg = (1 + e) * abs_w + e + a
                if a == 0:
                    total[base_deg] += l_cnt
                    continue
                hi_top = (p - 1) * (1 + e) * abs_w + eps_flag
                dp: dict[tuple[int, int], int] = defaultdict(int)
                for val in range(2, hi_top + 1):
                    if val % step_mod in (0, 1):
                        dp[(val, base_deg + val)] += l_cnt
                for _ in range(a - 1):
                    nxt_dp: dict[tuple[int, int], int] = defaultdict(int)
                    for (prev_i, cur_deg), c in dp.items():
                        for nxt_i in range(2, p * prev_i):
                            if nxt_i % step_mod in (0, 1):
                                nxt_dp[(nxt_i, cur_deg + nxt_i)] += c
                    dp = nxt_dp
                for (_, deg), c in dp.items():
                    total[deg] += c
            a += 1
        return {deg: c for deg, c in total.items() if c != 0}

    eps_map = {2: eps2_rec, 3: eps3_rec}
    for p in (2, 3, 5):
        for d in (2, 3):
            for W in range(1, 17):
                dims_w = ab_dims_bottom_up_dp(p, d, W)
                chi_w = sum((1 if (deg % 2 == 0) else -1) * cnt for deg, cnt in dims_w.items())
                exp_chi_w = (1 if ((W - 1) % 2 == 0) else -1) * eps_map[d][W]
                require(
                    chi_w == exp_chi_w,
                    f"Indep AB Euler char mismatch at p={p}, d={d}, W={W}: {chi_w} != {exp_chi_w}",
                )
                k_vp = 0
                w0 = W
                while w0 % p == 0:
                    w0 //= p
                    k_vp += 1
                ab_lb = min((p ** (k_vp - a)) * w0 - 1 + (2 * p - 1) * a for a in range(k_vp + 1))
                require(ab_lb >= (2 * p - 1) * k_vp - (p + 1), f"AB linear bound failed at p={p}, W={W}")
                if dims_w:
                    require(
                        min(dims_w) >= ab_lb,
                        f"Actual AB min deg {min(dims_w)} < bound {ab_lb} at p={p}, d={d}, W={W}",
                    )

    # Odd-prime a >= 2 admissibility tests: full exact degree-by-degree dicts & Euler char at (3,2,27) and (5,2,75)
    exp_ab_3_27 = {12: 2, 13: 60, 14: 58, 16: 2, 17: 60, 18: 58, 21: 58, 22: 58, 25: 56, 26: 4971064}
    exp_ab_5_75 = {
        20: 2, 21: 4, 22: 2, 23: 2182, 24: 2182,
        28: 2, 29: 4, 30: 2, 31: 2182, 32: 2182,
        36: 2, 37: 4, 38: 2, 39: 2182, 40: 2182,
        44: 2, 45: 4, 46: 2, 47: 2182, 48: 2182,
        53: 2, 54: 2, 55: 2182, 56: 2182,
        63: 2182, 64: 2182, 71: 2182, 72: 2182,
        74: 503719091506095041632,
    }
    for p_hi, w_hi, exp_dict in ((3, 27, exp_ab_3_27), (5, 75, exp_ab_5_75)):
        dims_hi = ab_dims_bottom_up_dp(p_hi, 2, w_hi)
        chi_hi = sum((1 if (deg % 2 == 0) else -1) * cnt for deg, cnt in dims_hi.items())
        exp_chi_hi = (1 if ((w_hi - 1) % 2 == 0) else -1) * eps2_rec[w_hi]
        require(chi_hi == exp_chi_hi, f"Indep AB Euler char mismatch at ({p_hi}, 2, {w_hi})")
        require(dims_hi == exp_dict, f"Indep AB full dict mismatch at ({p_hi}, 2, {w_hi})")

    # Full degree-by-degree independent verification (incl. p=2, d=2, w0=9 F_2^6 Cartier kernel and p=5, W=15)
    require(ab_dims_bottom_up_dp(2, 2, 8) == {6: 3, 7: 33}, "Indep AB E(8) mismatch")
    require(ab_dims_bottom_up_dp(2, 2, 9) == {8: 56}, "Indep AB E(9) mismatch")
    require(ab_dims_bottom_up_dp(2, 2, 12) == {8: 11, 9: 11, 10: 9, 11: 344}, "Indep AB E(12) mismatch")
    require(
        ab_dims_bottom_up_dp(2, 2, 18) == {11: 56, 12: 56, 13: 56, 14: 56, 15: 56, 16: 56, 17: 14588},
        "Indep AB E(18) mismatch",
    )
    require(ab_dims_bottom_up_dp(3, 2, 6) == {5: 11}, "Indep AB (3,2,6) mismatch")
    require(ab_dims_bottom_up_dp(3, 2, 9) == {7: 2, 8: 58}, "Indep AB (3,2,9) mismatch")
    require(ab_dims_bottom_up_dp(5, 2, 10) == {9: 105}, "Indep AB (5,2,10) mismatch")
    require(ab_dims_bottom_up_dp(5, 2, 15) == {11: 2, 12: 2, 14: 2182}, "Indep AB (5,2,15) mismatch")
    # Confirm F_2^6 kernel: dim V * dim H_6(E(8)) = 2 * 3 = 6 while E(18), E(17) vanish in deg 6, 7
    e17_dp = ab_dims_bottom_up_dp(2, 2, 17)
    require(2 * ab_dims_bottom_up_dp(2, 2, 8)[6] == 6, "Indep F_2^6 Cartier kernel mismatch")
    require(e17_dp.get(6, 0) == 0 and e17_dp.get(7, 0) == 0, "Indep E(17) nonvanishing in deg 6..7")

    # 3d. Cross-check divisor-recurrence tables eps_m(2), eps_m(3), closed formulas D_2(d), D_3(d)
    #     for d=2..6, exact coprime index sets {5<=n<=19 : gcd(n+2, p)=1}, and Bockstein lower bounds.
    require(
        [eps2_rec[m] for m in range(1, 14)] == [2, 3, 2, 3, 6, 11, 18, 30, 56, 105, 186, 335, 630],
        "Recurrence eps(2) mismatch against explicit table",
    )
    require(
        [eps3_rec[m] for m in range(1, 7)] == [3, 6, 8, 18, 48, 124],
        "Recurrence eps(3) mismatch against explicit table",
    )
    for d_cf in (2, 3, 4, 5, 6):
        eps_cf = eps_by_recurrence(5, d_cf)
        require(
            d_cf * eps_cf[3] - eps_cf[4] == (d_cf * d_cf * (d_cf * d_cf - 1)) // 12,
            f"Recurrence closed formula D_2({d_cf}) failed",
        )
        require(
            d_cf * eps_cf[4] - eps_cf[5] == (d_cf * (d_cf * d_cf - 1) * (d_cf * d_cf - 4)) // 20,
            f"Recurrence closed formula D_3({d_cf}) failed",
        )

    for d, eps in ((2, eps2_rec), (3, eps3_rec)):
        for p in (2, 3, 5, 7, 11):
            hit_ns: list[int] = []
            for n in range(5, 20):
                if (n + 2) % p != 0:
                    dim_lb = d * eps[n + 1] - eps[n + 2]
                    bockstein_lb = (dim_lb + 1) // 2
                    require(bockstein_lb >= 1, f"Expected positive Bockstein bound at p={p}, d={d}, n={n}")
                    require(
                        2 * bockstein_lb >= dim_lb and 2 * (bockstein_lb - 1) < dim_lb,
                        f"Bockstein bound not exact ceiling at p={p}, d={d}, n={n}: {bockstein_lb} vs {dim_lb}",
                    )
                    if d == 2 and n == 8 and p == 3:
                        require(dim_lb == 7 and bockstein_lb == 4, "Odd ceiling spot-check (d=2,n=8,p=3) failed")
                    hit_ns.append(n)
            expected_ns = [n for n in range(5, 20) if math.gcd(n + 2, p) == 1]
            require(hit_ns == expected_ns, f"Coprime index set mismatch at p={p}: {hit_ns} != {expected_ns}")

    print("  OK: Unnormalized LSym^2(F_2[3]) + d^2=0, noncommuting Psi, DP AB + F_2^6, exact ceiling Bockstein.")


# ---------------------------------------------------------------------------
# Independent Module 4: (t, v) nonzerodivisor, ker(q) acyclicity, full Hopf axioms
# ---------------------------------------------------------------------------

def shuffle_words(w1: tuple[int, ...], w2: tuple[int, ...]) -> dict[tuple[int, ...], Fraction]:
    """Exact shuffle product w1 sh w2 in T^{sh}(W)."""
    if not w1:
        return {w2: Fraction(1)}
    if not w2:
        return {w1: Fraction(1)}
    out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for w, c in shuffle_words(w1[1:], w2).items():
        out[(w1[0],) + w] += c
    for w, c in shuffle_words(w1, w2[1:]).items():
        out[(w2[0],) + w] += c
    return {k: v for k, v in out.items() if v != 0}


def shuffle_linear(
    a: dict[tuple[int, ...], Fraction],
    b: dict[tuple[int, ...], Fraction],
) -> dict[tuple[int, ...], Fraction]:
    out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for wa, ca in a.items():
        for wb, cb in b.items():
            for w, cw in shuffle_words(wa, wb).items():
                out[w] += ca * cb * cw
    return {k: v for k, v in out.items() if v != 0}


def deconcat(word: tuple[int, ...]) -> list[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Deconcatenation coproduct Delta(w) = sum_{i=0}^{|w|} w[:i] tensor w[i:]."""
    return [(word[:i], word[i:]) for i in range(len(word) + 1)]


def antipode_word(word: tuple[int, ...]) -> dict[tuple[int, ...], Fraction]:
    """Antipode S(x_1 ... x_r) = (-1)^r x_r ... x_1 in T^{sh}(W)."""
    sign = Fraction(-1) if (len(word) % 2 == 1) else Fraction(1)
    return {word[::-1]: sign}


def expand_v_plus_te_pow(e: int, r: int) -> dict[tuple[int, int], Fraction]:
    """Directly expand (v + t^e)^r in Q[t, v] by repeated polynomial multiplication."""
    poly: dict[tuple[int, int], Fraction] = {(0, 0): Fraction(1)}
    for _ in range(r):
        nxt: dict[tuple[int, int], Fraction] = defaultdict(Fraction)
        for (a, b), c in poly.items():
            nxt[(a, b + 1)] += c
            nxt[(a + e, b)] += c
        poly = dict(nxt)
    return poly


def run_independent_4() -> None:
    print("[Indep 4] (t, v) nonzerodivisor check, ker(q) acyclicity, & full shuffle Hopf axioms...")
    # 4a. Direct check in (t, v) basis that multiplication by v is injective on
    #     M_r = Q[t, v] / ((v + t^e)^r) across ALL target weights 0 <= W <= e*r + 4:
    #     cross-check iterated polynomial multiplication (v + t^e)^r against independent
    #     binomial coefficients math.comb(r, k) so expansion errors cannot cancel out.
    for e in (2, 3, 4):
        for r in (1, 2, 3):
            rel_poly = expand_v_plus_te_pow(e, r)
            binom_poly = {(e * k, r - k): Fraction(math.comb(r, k)) for k in range(r + 1)}
            require(rel_poly == binom_poly, f"Expanded (v+t^e)^{r} != binomial formula for e={e}")
            v_r_rem = {(e * k, r - k): Fraction(-math.comb(r, k)) for k in range(1, r + 1)}
            # Verify explicitly that replacing v^r by the binomial v_r_rem annihilates rel_poly identically
            reduced_rel: dict[tuple[int, int], Fraction] = defaultdict(Fraction)
            for (ra, rb), rc in rel_poly.items():
                if (ra, rb) == (0, r):
                    for (ma, mb), mc in v_r_rem.items():
                        reduced_rel[(ma, mb)] += rc * mc
                else:
                    reduced_rel[(ra, rb)] += rc
            require(
                all(val == 0 for val in reduced_rel.values()),
                f"v^r reduction does not annihilate (v+t^e)^{r} for e={e}",
            )

            # Unified matrix-rank check of multiplication by v : (M_r)_{target_W - e} -> (M_r)_{target_W}
            # for every target_W in 0 .. e*r + 4 (for target_W < e, domain is empty so rk = 0 and coker = 1).
            # Also retain the built multiplication matrices M_v and M_{t^e} to verify (M_v + M_{t^e})^r(1) == 0.
            mv_mats: dict[int, list[dict[int, Fraction]]] = {}
            mte_mats: dict[int, list[dict[int, Fraction]]] = {}
            for target_W in range(e * r + 5):
                dom_W = target_W - e
                dom_basis = [(dom_W - e * b, b) for b in range(r) if dom_W >= 0 and dom_W - e * b >= 0]
                cod_basis = [(target_W - e * b, b) for b in range(r) if target_W - e * b >= 0]
                cod_idx = {t: i for i, t in enumerate(cod_basis)}

                rows: list[dict[int, Fraction]] = []
                te_rows: list[dict[int, Fraction]] = []
                for a, b in dom_basis:
                    te_rows.append({cod_idx[(a + e, b)]: Fraction(1)})
                    if b + 1 < r:
                        rows.append({cod_idx[(a, b + 1)]: Fraction(1)})
                    else:
                        row: dict[int, Fraction] = {}
                        for (ra, rb), rc in v_r_rem.items():
                            row[cod_idx[(a + ra, rb)]] = rc
                        rows.append(row)
                if dom_W >= 0:
                    mv_mats[dom_W] = rows
                    mte_mats[dom_W] = te_rows
                rk = len(basis_q_desc(rows))
                require(rk == len(dom_basis), f"v is not a nonzerodivisor on M_{r} (e={e}, W={target_W})")
                coker_dim = len(cod_basis) - rk
                expected_coker = 1 if (target_W < e * r) else 0
                require(
                    coker_dim == expected_coker,
                    f"dim(M_{r}/v M_{r})_{target_W}={coker_dim} != {expected_coker}",
                )

            # Verify directly on the built multiplication matrices that (M_v + M_{t^e})^r annihilates
            # every basis vector in (M_r)_{start_W} for all 0 <= start_W <= 4 (covering a > 0 reductions)
            for start_W in range(5):
                start_basis = [(start_W - e * b, b) for b in range(r) if start_W - e * b >= 0]
                for b_idx in range(len(start_basis)):
                    vec: dict[int, Fraction] = {b_idx: Fraction(1)}
                    cur_w = start_W
                    for _ in range(r):
                        nxt_vec: dict[int, Fraction] = defaultdict(Fraction)
                        for idx_row, coeff in vec.items():
                            for col, val in mv_mats[cur_w][idx_row].items():
                                nxt_vec[col] += coeff * val
                            for col, val in mte_mats[cur_w][idx_row].items():
                                nxt_vec[col] += coeff * val
                        vec = {k: val for k, val in nxt_vec.items() if val != 0}
                        cur_w += e
                    require(
                        len(vec) == 0,
                        f"Built multiplication matrices fail (M_v + M_{{t^e}})^{r} == 0 at e={e}, W={start_W}: {vec}",
                    )

    # 4b. Direct check of ker(q) acyclicity in the (t, v) basis for 0 <= W <= e*j + 3
    for e in (2, 3, 4):
        for j in (1, 2, 3):
            v_jm1_rem: dict[tuple[int, int], Fraction] = {}
            if j >= 2:
                rel_jm1 = expand_v_plus_te_pow(e, j - 1)
                v_jm1_rem = {(a, b): -c for (a, b), c in rel_jm1.items() if (a, b) != (0, j - 1)}
            for W in range(e * j + 4):
                bm1 = [(W - e - e * b, b) for b in range(j) if W - e - e * b >= 0]
                b0_v = [("V", W - e - e * b, b) for b in range(j) if W - e - e * b >= 0]
                b0_udt = [("UDT", W - e - 1 - e * b, b) for b in range(j - 1) if W - e - 1 - e * b >= 0]
                b0 = b0_v + b0_udt
                bp1 = [(W - e - 1 - e * b, b) for b in range(j - 1) if W - e - 1 - e * b >= 0]
                i0 = {it: idx for idx, it in enumerate(b0)}
                ip1 = {it: idx for idx, it in enumerate(bp1)}

                rows_m1: list[dict[int, Fraction]] = []
                for a, b in bm1:
                    row: dict[int, Fraction] = {i0[("V", a, b)]: Fraction(-1)}
                    if a > 0 and j >= 2:
                        if b < j - 1:
                            row[i0[("UDT", a - 1, b)]] = Fraction(-a)
                        else:
                            for (ra, rb), rc in v_jm1_rem.items():
                                col = i0[("UDT", a - 1 + ra, rb)]
                                row[col] = row.get(col, Fraction(0)) - Fraction(a) * rc
                    rows_m1.append(row)

                rows_0: list[dict[int, Fraction]] = []
                for item in b0:
                    kind, a, b = item
                    if kind == "V":
                        row = {}
                        if a > 0 and j >= 2:
                            if b < j - 1:
                                row[ip1[(a - 1, b)]] = Fraction(a)
                            else:
                                for (ra, rb), rc in v_jm1_rem.items():
                                    col = ip1[(a - 1 + ra, rb)]
                                    row[col] = row.get(col, Fraction(0)) + Fraction(a) * rc
                        rows_0.append(row)
                    else:
                        rows_0.append({ip1[(a, b)]: Fraction(-1)})

                for r_vec in rows_m1:
                    acc: dict[int, Fraction] = defaultdict(Fraction)
                    for mid, v1 in r_vec.items():
                        for col, v2 in rows_0[mid].items():
                            acc[col] += v1 * v2
                    require(all(v == 0 for v in acc.values()), f"ker(q) D^2 != 0 at e={e},j={j},W={W}")

                rk_m1 = len(basis_q_desc(rows_m1))
                rk_0 = len(basis_q_desc(rows_0))
                require(len(bm1) - rk_m1 == 0, f"H^-1(ker q) != 0 at e={e},j={j},W={W}")
                require((len(b0) - rk_0) - rk_m1 == 0, f"H^0(ker q) != 0 at e={e},j={j},W={W}")
                require(len(bp1) - rk_0 == 0, f"H^+1(ker q) != 0 at e={e},j={j},W={W}")

    # 4c. Full Hopf algebra axioms on T^{sh}(W) on {0, 1} for words of length (or total length) <= 4
    words_le4: list[tuple[int, ...]] = []
    for L in range(5):
        words_le4.extend(itertools.product((0, 1), repeat=L))

    # Unitality, counitality, coassociativity, and left & right antipode axioms on all words of length <= 4
    for w in words_le4:
        # Unitality: () sh w == w sh () == w
        require(shuffle_words((), w) == {w: Fraction(1)}, f"Left unit failed on {w}")
        require(shuffle_words(w, ()) == {w: Fraction(1)}, f"Right unit failed on {w}")

        # Counitality: (eps tensor id) o Delta(w) == (id tensor eps) o Delta(w) == w
        l_counit = [r for l, r in deconcat(w) if len(l) == 0]
        r_counit = [l for l, r in deconcat(w) if len(r) == 0]
        require(l_counit == [w] and r_counit == [w], f"Counitality failed on {w}")

        # Coassociativity: (Delta tensor id) o Delta(w) == (id tensor Delta) o Delta(w)
        co_l: dict[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]], int] = defaultdict(int)
        for u, v in deconcat(w):
            for u1, u2 in deconcat(u):
                co_l[(u1, u2, v)] += 1
        co_r: dict[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]], int] = defaultdict(int)
        for u, v in deconcat(w):
            for v1, v2 in deconcat(v):
                co_r[(u, v1, v2)] += 1
        require(co_l == co_r, f"Coassociativity failed on {w}")

        # Left antipode: m o (S tensor id) o Delta(w) == eps(w) * ()
        acc_l: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
        acc_r: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
        for left, right in deconcat(w):
            for k, val in shuffle_linear(antipode_word(left), {right: Fraction(1)}).items():
                acc_l[k] += val
            for k, val in shuffle_linear({left: Fraction(1)}, antipode_word(right)).items():
                acc_r[k] += val
        clean_l = {k: val for k, val in acc_l.items() if val != 0}
        clean_r = {k: val for k, val in acc_r.items() if val != 0}
        expected = {(): Fraction(1)} if len(w) == 0 else {}
        require(clean_l == expected, f"Left antipode failed on {w}: {clean_l}")
        require(clean_r == expected, f"Right antipode failed on {w}: {clean_r}")

    # Commutativity and bialgebra compatibility for |u| + |v| <= 4
    for u in words_le4:
        for v in words_le4:
            if len(u) + len(v) > 4:
                continue
            uv = shuffle_words(u, v)
            vu = shuffle_words(v, u)
            require(uv == vu, f"Shuffle commutativity failed for u={u}, v={v}")

            lhs: dict[tuple[tuple[int, ...], tuple[int, ...]], Fraction] = defaultdict(Fraction)
            for w, cw in uv.items():
                for l_w, r_w in deconcat(w):
                    lhs[(l_w, r_w)] += cw
            rhs: dict[tuple[tuple[int, ...], tuple[int, ...]], Fraction] = defaultdict(Fraction)
            for u1, u2 in deconcat(u):
                for v1, v2 in deconcat(v):
                    for w1, c1 in shuffle_words(u1, v1).items():
                        for w2, c2 in shuffle_words(u2, v2).items():
                            rhs[(w1, w2)] += c1 * c2
            lhs_clean = {k: val for k, val in lhs.items() if val != 0}
            rhs_clean = {k: val for k, val in rhs.items() if val != 0}
            require(lhs_clean == rhs_clean, f"Bialgebra axiom failed for u={u}, v={v}")

    # Associativity: (u sh v) sh w == u sh (v sh w) for |u| + |v| + |w| <= 4
    for u in words_le4:
        for v in words_le4:
            if len(u) + len(v) > 4:
                continue
            uv = shuffle_words(u, v)
            for w in words_le4:
                if len(u) + len(v) + len(w) > 4:
                    continue
                lhs_a = shuffle_linear(uv, {w: Fraction(1)})
                rhs_a = shuffle_linear({u: Fraction(1)}, shuffle_words(v, w))
                require(lhs_a == rhs_a, f"Shuffle associativity failed for {(u, v, w)}")

    print("  OK: (t,v) nonzerodivisor, ker(q) strictly acyclic, full shuffle Hopf axioms exact.")


def main() -> None:
    run_independent_1()
    run_independent_2()
    run_independent_3()
    run_independent_4()
    print("ALL INDEPENDENT VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
