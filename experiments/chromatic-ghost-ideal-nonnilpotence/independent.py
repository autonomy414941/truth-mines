#!/usr/bin/env python3
"""Clean-room independent verification for:
'Non-Nilpotence of Topological Chromatic Ghost Ideals and Infinite Ghost
Dimension of L_h S^0 and L_{K(h)} S^0 at All Heights and Primes'.

Uses completely distinct representations and algorithms from verify.py:
1. Direct Q-logarithm/exponential formula [u]_{F_H}(t) = exp(u * log(t)) with
   p-integrality check, non-mod-p linear-term checks, and direct iterative
   polynomial substitution (no binary FGL sum, no Frobenius shortcut).
2. Exact linear-algebra group cohomology H^s(G; M) over F_p via Gaussian
   elimination (no bar-homotopy formula sigma^s) confirming central-element
   triviality on H^s, with non-central and matrix-verified non-inner
   G-module automorphism negative controls.
3. Explicit height-1 KU_p^wedge homology Adams exact-sequence outer terms
   ker(chi * g^s * (M_g^{-1})^T - I) and coker(chi * g^s * (M_g^{-1})^T - I)
   over Z/p^r across all Pic_1 twists chi and Bott degrees s = 0, 1, exact
   additive order p^r of (T_hom^2)^j, and twisted u_bad negative control
   falsifying both ker and coker annihilation individually.
4. Independent p-adic LTE check (with p=2, N=1 negative control through the same
   helper) and p-torsion-free G_h criterion via explicit cyclic Galois torsion
   search and the (p-1) | h divisibility condition across boundary pairs
   (3,2), (3,3), (3,5), (5,3), (5,4), (5,6).

Replayable under `python3 -E -B -O independent.py` using Python stdlib only.
"""

from __future__ import annotations

import math
from fractions import Fraction


def check(ok: bool, msg: str) -> None:
    if not ok:
        raise RuntimeError(f"INDEPENDENT CHECK FAILED: {msg}")


# ---------------------------------------------------------------------------
# 1. Clean-room Q-logarithm [u]_{F_H}(t) = exp(u * log(t)) and iterative substitution
# ---------------------------------------------------------------------------

def series_mul_q(a: list[Fraction], b: list[Fraction], deg: int) -> list[Fraction]:
    out = [Fraction(0)] * (deg + 1)
    for i in range(deg + 1):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(deg + 1 - i):
            bj = b[j]
            if bj != 0:
                out[i + j] += ai * bj
    return out


def series_compose_q(f: list[Fraction], g: list[Fraction], deg: int) -> list[Fraction]:
    check(g[0] == 0, "g(0) must be zero")
    out = [Fraction(0)] * (deg + 1)
    out[0] = f[0]
    pw = [Fraction(0)] * (deg + 1)
    pw[0] = Fraction(1)
    for k in range(1, deg + 1):
        pw = series_mul_q(pw, g, deg)
        fk = f[k]
        if fk != 0:
            for i in range(deg + 1):
                out[i] += fk * pw[i]
    return out


def honda_u_series_via_log(p: int, h: int, u: int, deg: int) -> list[Fraction]:
    """Compute [u]_{F_H}(t) = exp_{F_H}(u * log_{F_H}(t)) directly over Q."""
    log_s = [Fraction(0)] * (deg + 1)
    j = 0
    while True:
        e = p ** (h * j)
        if e > deg:
            break
        log_s[e] = Fraction(1, p ** j)
        j += 1

    exp_s = [Fraction(0)] * (deg + 1)
    exp_s[1] = Fraction(1)
    for n in range(2, deg + 1):
        val = Fraction(0)
        j = 1
        while True:
            e = p ** (h * j)
            if e > n:
                break
            pw = [Fraction(0)] * (n + 1)
            pw[0] = Fraction(1)
            base = exp_s[:n + 1]
            rem = e
            while rem > 0:
                if rem & 1:
                    pw = series_mul_q(pw, base, n)
                rem >>= 1
                if rem > 0:
                    base = series_mul_q(base, base, n)
            val += pw[n] / Fraction(p ** j)
            j += 1
        exp_s[n] = -val

    comp_id = series_compose_q(log_s, exp_s, deg)
    expected_id = [Fraction(0)] * (deg + 1)
    if deg >= 1:
        expected_id[1] = Fraction(1)
    check(comp_id == expected_id, "exp_s is not the exact inverse of log_s")

    u_log = [Fraction(u) * c for c in log_s]
    u_ser = series_compose_q(exp_s, u_log, deg)
    for idx, c in enumerate(u_ser):
        check(math.gcd(c.denominator, p) == 1, f"Non-p-integral coeff at t^{idx}: {c}")
    return u_ser


def reduce_q_series_mod(series: list[Fraction], mod: int, p: int) -> list[int]:
    out = []
    for c in series:
        check(math.gcd(c.denominator, p) == 1, "Denominator divisible by p")
        inv_d = pow(c.denominator % mod, -1, mod)
        out.append((c.numerator * inv_d) % mod)
    return out


def independent_check_honda_reversion() -> None:
    print("[Indep 1] Honda logarithm reversion over Q, p-integrality, and iterative polynomial substitution...")
    cases = [
        # (p, h, r, N, a, d, k) — all satisfy N >= max(r, 2) and p^a >= d * k
        (2, 1, 2, 2, 1, 2, 1),  # m = 8, mod 4
        (2, 1, 3, 3, 2, 2, 2),  # m = 32, mod 8
        (2, 2, 2, 2, 0, 1, 1),  # m = 16, mod 4
        (3, 1, 2, 2, 1, 2, 1),  # m = 27, mod 9
        (3, 1, 3, 3, 0, 1, 1),  # m = 27, mod 27
        (5, 1, 2, 2, 0, 1, 1),  # m = 25, mod 25
    ]
    for p, h, r, N, a, d, k in cases:
        check(N >= max(r, 2) and (p ** a) >= d * k, "Independent Honda case violates Prop 6.1 hypotheses")
        mod = p ** r
        u = 1 + p ** N
        m = p ** (h * (N + a))
        u_ser_q = honda_u_series_via_log(p, h, u, m)
        u_ser = reduce_q_series_mod(u_ser_q, mod, p)
        # Verify genuine mixed-char precision (catches dropping series reduction to mod p)
        u_ser_up = reduce_q_series_mod(u_ser_q, mod * p, p)
        check(u_ser_up[1] == u % (mod * p) and u_ser_up[1] != 1, "[u]_F linear term must retain p^N mod p^(r+1)")

        p_ser_q = honda_u_series_via_log(p, h, p, m)
        p_ser_mod = reduce_q_series_mod(p_ser_q, mod, p)
        check(p_ser_mod[1] == p % mod and p_ser_mod[1] != 0, "[p]_F linear term must be p mod p^r")
        p_ser_p = [c % p for c in p_ser_mod]
        exp_p_ser = [0] * (m + 1)
        if p ** h <= m:
            exp_p_ser[p ** h] = 1
        check(p_ser_p == exp_p_ser, f"[p]_F mod p mismatch for (p={p}, h={h})")

        def apply_q_u(poly: list[int], trunc: int, modulus: int) -> list[int]:
            res = [0] * (trunc + 1)
            pw = [0] * (trunc + 1)
            pw[0] = 1 % modulus
            for deg_k in range(1, trunc + 1):
                nxt = [0] * (trunc + 1)
                for i in range(trunc + 1):
                    if pw[i] == 0:
                        continue
                    for j in range(trunc + 1 - i):
                        if u_ser[j] != 0:
                            nxt[i + j] = (nxt[i + j] + pw[i] * u_ser[j]) % modulus
                pw = nxt
                ck = poly[deg_k] % modulus
                if ck != 0:
                    for i in range(trunc + 1):
                        res[i] = (res[i] + ck * pw[i]) % modulus
            return res

        # Verify directly on the active `u_ser` inside `apply_q_u` that full mod-p^r precision
        # is retained (not reduced to mod p): since u = 1 + p^r (r >= 2), the t^(p^h) coefficient
        # of [u]_F(t) is (u - u^(p^h))/p == p^(r-1) mod p^r (which vanishes mod p), and
        # apply_q_u(u_inv_ser) computes [u^{-1}]_F([u]_F(t)) == t mod p^r.
        t_poly = [0, 1] + [0] * (m - 1)
        q_of_t = apply_q_u(t_poly, m, mod)
        check(
            q_of_t[p ** h] == p ** (r - 1) and q_of_t[p ** h] != 0,
            f"Active u_ser failed non-mod-p precision at t^(p^h) for (p={p}, h={h}, r={r})",
        )
        u_inv_int = pow(u, -1, p ** (r + h + 2))
        u_inv_ser = reduce_q_series_mod(honda_u_series_via_log(p, h, u_inv_int, m), mod, p)
        check(
            apply_q_u(u_inv_ser, m, mod) == t_poly,
            f"Active u_ser failed inverse composition [u^-1]_F([u]_F(t)) == t mod p^r for (p={p}, h={h}, r={r})",
        )

        def apply_T(poly: list[int], trunc: int, modulus: int) -> list[int]:
            q_poly = apply_q_u(poly, trunc, modulus)
            return [(poly[i] - q_poly[i]) % modulus for i in range(trunc + 1)]

        vec = [0] * (m + 1)
        vec[1] = 1
        scale = p ** (r - 1)
        steps = p ** a
        checked_powers = 0
        for step in range(1, steps + 1):
            vec = apply_T(vec, m, mod)
            if step % d == 0 and (step // d) <= k:
                scaled_step = [(scale * x) % mod for x in vec]
                check(any(x != 0 for x in scaled_step), f"p^(r-1) * psi^{step // d}(t) vanished")
                checked_powers += 1
        check(checked_powers == k, f"Expected all {k} ghost powers to be checked, got {checked_powers}")

        scaled_final = [(scale * x) % mod for x in vec]
        c_lte = ((u ** (p ** a) - 1) // (p ** (N + a))) % p
        expected_final = [0] * m + [((-c_lte) * scale) % mod]
        check(
            scaled_final == expected_final,
            f"Direct iterative T^{steps}(t) * p^{r-1} mismatch for (p={p}, h={h}, r={r})",
        )

        # Negative control: truncating at m - 1 makes p^{r-1} * T^{p^a}(t) identically 0
        vec_short = [0] * m
        vec_short[1] = 1
        for _ in range(steps):
            vec_short = apply_T(vec_short, m - 1, mod)
        scaled_short = [(scale * x) % mod for x in vec_short]
        check(all(x == 0 for x in scaled_short), "Negative control failed: m-1 truncation did not kill T^{p^a}(t)")

    print("  PASS: Q-logarithm reversion, Honda p-integrality, iterative substitution, and m-1 negative controls verified.")


# ---------------------------------------------------------------------------
# 2. Clean-room Linear-Algebra Cohomology Solver over F_p (NO homotopy sigma^s)
# ---------------------------------------------------------------------------

def fp_rref(matrix: list[list[int]], p: int) -> tuple[list[list[int]], list[int]]:
    """Return (rref_matrix, pivot_cols) over F_p."""
    if not matrix:
        return [], []
    m = len(matrix)
    n = len(matrix[0])
    A = [[x % p for x in row] for row in matrix]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], -1, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return A, pivots


def fp_nullspace_basis(matrix: list[list[int]], n_cols: int, p: int) -> list[list[int]]:
    """Return basis vectors for ker(matrix) over F_p."""
    A, pivots = fp_rref(matrix, p)
    piv_set = set(pivots)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * n_cols
        vec[fc] = 1
        for row_idx, pc in enumerate(pivots):
            vec[pc] = (-A[row_idx][fc]) % p
        basis.append(vec)
    return basis


def fp_in_colspace(matrix: list[list[int]], vec: list[int], p: int) -> bool:
    """Test whether vec lies in colspace(matrix) over F_p."""
    if not matrix:
        return all(x % p == 0 for x in vec)
    n_rows = len(matrix)
    n_cols = len(matrix[0])
    aug = [matrix[i][:] + [vec[i] % p] for i in range(n_rows)]
    _, pivots = fp_rref(aug, p)
    return n_cols not in pivots


def fp_mat_mul(A: list[list[int]], B: list[list[int]], p: int) -> list[list[int]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)]
        for i in range(n)
    ]


def fp_mat_inv(M: list[list[int]], p: int) -> list[list[int]]:
    """Invert square matrix M over F_p by Gauss-Jordan elimination (raises if singular)."""
    n = len(M)
    aug = [[M[i][j] % p for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    rref, pivots = fp_rref(aug, p)
    check(pivots[:n] == list(range(n)), "Matrix is not invertible over F_p")
    return [row[n:] for row in rref]


def verify_g_module_automorphism(
    alpha_mat: list[list[int]],
    gen_mats: list[list[list[int]]],
    p: int,
) -> None:
    """Verify alpha_mat is invertible over F_p and commutes with every generator matrix in gen_mats."""
    n = len(alpha_mat)
    inv_mat = fp_mat_inv(alpha_mat, p)
    prod = fp_mat_mul(alpha_mat, inv_mat, p)
    check(
        all(prod[i][j] == (1 if i == j else 0) for i in range(n) for j in range(n)),
        "Automorphism inverse check failed",
    )
    for Gmat in gen_mats:
        check(
            fp_mat_mul(alpha_mat, Gmat, p) == fp_mat_mul(Gmat, alpha_mat, p),
            "Matrix failed G-equivariance",
        )


def independent_check_cohomology_linear_algebra() -> None:
    print("[Indep 2] Exact F_p linear-algebra group cohomology H^s(G; M) (no homotopy sigma^s)...")
    # Model 1: D_8 acting on M = F_2[r]/(r^4 - 1) = F_2^4
    D8 = [(a, b) for a in range(4) for b in range(2)]

    def d8_mul(x, y):
        a1, b1 = x
        a2, b2 = y
        return ((a1 + a2) % 4, b2) if b1 == 0 else ((a1 - a2) % 4, (b1 + b2) % 2)

    def d8_act(g, v):
        a, b = g
        w = list(v)
        if b == 1:
            w = [w[0], w[3], w[2], w[1]]
        w = w[-a:] + w[:-a] if a else w
        return w

    dim_M = 4
    p = 2
    z_d8 = (2, 0)
    check(d8_act(z_d8, [1, 0, 0, 0]) == [0, 0, 1, 0], "z must act nontrivially on M")
    for g1 in D8:
        for g2 in D8:
            v = [1, 0, 1, 1]
            check(d8_act(d8_mul(g1, g2), v) == d8_act(g1, d8_act(g2, v)), "D8 action associativity failed")

    non_id = [g for g in D8 if g != (0, 0)]
    n1 = len(non_id)

    def build_D0() -> list[list[int]]:
        rows = n1 * dim_M
        mat = [[0] * dim_M for _ in range(rows)]
        for c in range(dim_M):
            e = [1 if i == c else 0 for i in range(dim_M)]
            for gi, g in enumerate(non_id):
                gv = d8_act(g, e)
                for j in range(dim_M):
                    mat[gi * dim_M + j][c] = (gv[j] - e[j]) % p
        return mat

    def build_D1() -> list[list[int]]:
        rows = n1 * n1 * dim_M
        cols = n1 * dim_M
        mat = [[0] * cols for _ in range(rows)]
        for ci_g, g_basis in enumerate(non_id):
            for ci_v in range(dim_M):
                col = ci_g * dim_M + ci_v
                e = [1 if i == ci_v else 0 for i in range(dim_M)]
                for i1, g1 in enumerate(non_id):
                    for i2, g2 in enumerate(non_id):
                        acc = [0] * dim_M
                        if g2 == g_basis:
                            gv = d8_act(g1, e)
                            for k in range(dim_M):
                                acc[k] = (acc[k] + gv[k]) % p
                        prod = d8_mul(g1, g2)
                        if prod == g_basis:
                            for k in range(dim_M):
                                acc[k] = (acc[k] - e[k]) % p
                        if g1 == g_basis:
                            for k in range(dim_M):
                                acc[k] = (acc[k] + e[k]) % p
                        base_row = (i1 * n1 + i2) * dim_M
                        for k in range(dim_M):
                            mat[base_row + k][col] = acc[k]
        return mat

    D0 = build_D0()
    D1 = build_D1()

    for c in range(dim_M):
        v = [D0[r][c] for r in range(len(D0))]
        for r in range(len(D1)):
            s = sum(D1[r][k] * v[k] for k in range(len(v))) % p
            check(s == 0, "D1 * D0 != 0")

    ker_D0 = fp_nullspace_basis(D0, dim_M, p)
    ker_D1 = fp_nullspace_basis(D1, n1 * dim_M, p)
    _, piv_D0 = fp_rref(D0, p)
    dim_H0 = len(ker_D0)
    dim_H1 = len(ker_D1) - len(piv_D0)
    check(dim_H0 >= 1 and dim_H1 >= 1, f"Expected nontrivial cohomology, got dim H^0={dim_H0}, H^1={dim_H1}")

    for v in ker_D0:
        zv = d8_act(z_d8, v)
        diff = [(zv[k] - v[k]) % p for k in range(dim_M)]
        check(all(x == 0 for x in diff), "lambda_z - id failed to vanish on H^0(D_8; M)")

    found_z_nontrivial_d8 = False
    for cocyc in ker_D1:
        diff = [0] * (n1 * dim_M)
        for gi in range(n1):
            seg = cocyc[gi * dim_M : (gi + 1) * dim_M]
            zseg = d8_act(z_d8, seg)
            for k in range(dim_M):
                diff[gi * dim_M + k] = (zseg[k] - seg[k]) % p
        if any(x != 0 for x in diff):
            found_z_nontrivial_d8 = True
        check(
            fp_in_colspace(D0, diff, p),
            "Independent linear-algebra check failed: (lambda_z - id)(cocycle) not in im(D0)",
        )
    check(found_z_nontrivial_d8, "Expected z to act nontrivially on D_8 1-cocycles")

    # Negative control 1 (D_8): non-central element g_bad = r = (1, 0) breaks ker(D1)
    g_bad = (1, 0)
    breaks_cocycles = False
    for cocyc in ker_D1:
        shifted = [0] * (n1 * dim_M)
        for gi in range(n1):
            seg = cocyc[gi * dim_M : (gi + 1) * dim_M]
            gseg = d8_act(g_bad, seg)
            for k in range(dim_M):
                shifted[gi * dim_M + k] = gseg[k]
        for row in D1:
            if sum(row[j] * shifted[j] for j in range(len(shifted))) % p != 0:
                breaks_cocycles = True
                break
        if breaks_cocycles:
            break
    check(breaks_cocycles, "Negative control failed: non-central element preserved all 1-cocycles")

    # Model 2: Heis_3(F_3) over F_3 on M_9 = Ind_{<x>}^{Heis_3}(F_3)
    H3 = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]
    non_id_h3 = [g for g in H3 if g != (0, 0, 0)]

    def h3_mul(x, y):
        return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2] + x[0] * y[1]) % 3)

    dim_h3 = 9

    def h3_act(g, v):
        a1, b1, c1 = g
        out = [0] * dim_h3
        for b in range(3):
            for c in range(3):
                val = v[3 * b + c]
                if val:
                    nb = (b1 + b) % 3
                    nc = (c1 + c + a1 * b) % 3
                    out[3 * nb + nc] = (out[3 * nb + nc] + val) % 3
        return out

    def h3_rep_matrix(g) -> list[list[int]]:
        cols = [h3_act(g, [1 if i == j else 0 for i in range(dim_h3)]) for j in range(dim_h3)]
        return [[cols[j][i] for j in range(dim_h3)] for i in range(dim_h3)]

    test_v = [1, 2, 0, 1, 0, 2, 0, 1, 1]
    for g1 in [(1, 0, 0), (0, 1, 0), (1, 2, 1)]:
        for g2 in [(1, 0, 0), (0, 1, 0), (2, 1, 2)]:
            check(h3_act(h3_mul(g1, g2), test_v) == h3_act(g1, h3_act(g2, test_v)), "Heis_3 M_9 action failed")

    D0_h3 = [[0] * dim_h3 for _ in range(len(non_id_h3) * dim_h3)]
    for col in range(dim_h3):
        e = [1 if i == col else 0 for i in range(dim_h3)]
        for gi, g in enumerate(non_id_h3):
            gv = h3_act(g, e)
            for k in range(dim_h3):
                D0_h3[gi * dim_h3 + k][col] = (gv[k] - e[k]) % 3

    x_gen = (1, 0, 0)
    y_gen = (0, 1, 0)
    z_h3 = (0, 0, 1)
    z_word = [x_gen, y_gen, x_gen, x_gen, y_gen, y_gen]
    word_for = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                w = [y_gen] * b + [x_gen] * a + z_word * c
                prod = (0, 0, 0)
                for step in w:
                    prod = h3_mul(prod, step)
                check(prod == (a, b, c), "Word factorization mismatch in Heis_3(F_3)")
                word_for[(a, b, c)] = w

    def eval_word_cocycle(fx, fy, w):
        val = [0] * dim_h3
        cur_g = (0, 0, 0)
        for step in w:
            f_step = fx if step == x_gen else fy
            add = h3_act(cur_g, f_step)
            val = [(val[k] + add[k]) % 3 for k in range(dim_h3)]
            cur_g = h3_mul(cur_g, step)
        return val

    n_vars = 2 * dim_h3
    basis_maps = []
    for var in range(n_vars):
        fx = [1 if var == k else 0 for k in range(dim_h3)]
        fy = [1 if var == dim_h3 + k else 0 for k in range(dim_h3)]
        basis_maps.append({g: eval_word_cocycle(fx, fy, word_for[g]) for g in H3})

    rel_rows = []
    for g1 in [x_gen, y_gen, z_h3, (1, 1, 0), (2, 1, 2)]:
        for g2 in H3:
            g12 = h3_mul(g1, g2)
            for k in range(dim_h3):
                row = [
                    (h3_act(g1, basis_maps[var][g2])[k] - basis_maps[var][g12][k] + basis_maps[var][g1][k]) % 3
                    for var in range(n_vars)
                ]
                if any(x != 0 for x in row):
                    rel_rows.append(row)
    cocyc_h3_basis = fp_nullspace_basis(rel_rows, n_vars, 3)
    check(len(cocyc_h3_basis) >= 1, "Expected 1-cocycles on Heis_3(F_3)")

    gen_mats = [h3_rep_matrix(x_gen), h3_rep_matrix(y_gen)]
    rho_z_mat = h3_rep_matrix(z_h3)
    alpha_mat = [[2 if i == j else 0 for j in range(dim_h3)] for i in range(dim_h3)]
    verify_g_module_automorphism(rho_z_mat, gen_mats, 3)
    verify_g_module_automorphism(alpha_mat, gen_mats, 3)

    def apply_mat_minus_id_to_cocycle(M: list[list[int]], cocyc_dict: dict) -> list[int]:
        out = []
        for g in non_id_h3:
            v = cocyc_dict[g]
            mv = [sum(M[i][j] * v[j] for j in range(dim_h3)) % 3 for i in range(dim_h3)]
            for k in range(dim_h3):
                out.append((mv[k] - v[k]) % 3)
        return out

    found_nontrivial_H1_h3 = False
    found_z_nontrivial_values = False
    for coeff in cocyc_h3_basis:
        cocyc_h3 = {}
        for g in H3:
            cocyc_h3[g] = [
                sum(coeff[var] * basis_maps[var][g][k] for var in range(n_vars)) % 3
                for k in range(dim_h3)
            ]
        for g1 in H3:
            for g2 in H3:
                g12 = h3_mul(g1, g2)
                lhs = h3_act(g1, cocyc_h3[g2])
                for k in range(dim_h3):
                    check((lhs[k] - cocyc_h3[g12][k] + cocyc_h3[g1][k]) % 3 == 0, "Full Heis_3 cocycle check failed")

        cocyc_flat = [cocyc_h3[g][k] for g in non_id_h3 for k in range(dim_h3)]
        diff_z_h3 = apply_mat_minus_id_to_cocycle(rho_z_mat, cocyc_h3)
        if any(x != 0 for x in diff_z_h3):
            found_z_nontrivial_values = True
        check(fp_in_colspace(D0_h3, diff_z_h3, 3), "(rho(z) - id)(cocycle) must be a coboundary in Heis_3(F_3)")

        if not fp_in_colspace(D0_h3, cocyc_flat, 3):
            found_nontrivial_H1_h3 = True
            diff_alpha_h3 = apply_mat_minus_id_to_cocycle(alpha_mat, cocyc_h3)
            check(
                not fp_in_colspace(D0_h3, diff_alpha_h3, 3),
                "Negative control failed: matrix-verified non-inner G-module automorphism should act nontrivially on H^1",
            )

    check(found_nontrivial_H1_h3, "Expected H^1(Heis_3(F_3); M_9) != 0")
    check(found_z_nontrivial_values, "Expected z to act nontrivially on at least one cocycle of Heis_3(F_3)")

    print("  PASS: Independent linear-algebra cohomology checks on D_8 (H^0, H^1) and Heis_3(F_3) (H^1), plus non-central and matrix-automorphism controls verified.")


# ---------------------------------------------------------------------------
# 3. Height-1 KU_p^wedge Homology Adams Exact-Sequence Outer Terms and Exact Order p^r (Cor 5.4(2))
# ---------------------------------------------------------------------------

def mat_inv_mod_pk(mat: list[list[int]], mod: int, p: int) -> list[list[int]]:
    """Invert an n x n matrix in GL_n(Z/p^r) directly over the local ring Z/p^r."""
    n = len(mat)
    aug = [[mat[i][j] % mod for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] % p != 0:
                piv = r
                break
        check(piv is not None, "Matrix is not invertible over Z/p^r")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_u = pow(aug[col][col], -1, mod)
        aug[col] = [(x * inv_u) % mod for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [(aug[r][j] - fac * aug[col][j]) % mod for j in range(2 * n)]
    inv_mat = [row[n:] for row in aug]
    for i in range(n):
        for j in range(n):
            s = sum(mat[i][k] * inv_mat[k][j] for k in range(n)) % mod
            check(s == (1 if i == j else 0), "Matrix inverse verification over Z/p^r failed")
    return inv_mat


def solve_mod_pk_kernel_and_image_test(mat: list[list[int]], mod: int, p: int):
    """For an n x n matrix A over Z/mod (mod = p^r), compute:
    - a generating set of ker(A) mod mod,
    - a membership predicate testing whether v lies in im(A) mod mod,
    via exact Smith normal form reduction directly over the local ring Z/p^r.
    """
    n = len(mat)
    A = [[mat[i][j] % mod for j in range(n)] for i in range(n)]
    U = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    V = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def val_p(x: int) -> int:
        x = x % mod
        if x == 0:
            return 10 ** 9
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v

    for r in range(n):
        best = None
        for i in range(r, n):
            for j in range(r, n):
                v = val_p(A[i][j])
                if v < 10 ** 9 and (best is None or v < best[0]):
                    best = (v, i, j)
        if best is None:
            break
        v_min, bi, bj = best
        A[r], A[bi] = A[bi], A[r]
        U[r], U[bi] = U[bi], U[r]
        for i in range(n):
            A[i][r], A[i][bj] = A[i][bj], A[i][r]
            V[i][r], V[i][bj] = V[i][bj], V[i][r]
        unit_part = (A[r][r] // (p ** v_min)) % mod
        inv_u = pow(unit_part, -1, mod)
        A[r] = [(x * inv_u) % mod for x in A[r]]
        U[r] = [(x * inv_u) % mod for x in U[r]]
        piv = A[r][r]
        check(piv == (p ** v_min) % mod, "Pivot normalization failed")

        for i in range(r + 1, n):
            if A[i][r] != 0:
                q = (A[i][r] // piv) % mod
                A[i] = [(A[i][j] - q * A[r][j]) % mod for j in range(n)]
                U[i] = [(U[i][j] - q * U[r][j]) % mod for j in range(n)]
        for j in range(r + 1, n):
            if A[r][j] != 0:
                q = (A[r][j] // piv) % mod
                for i in range(n):
                    A[i][j] = (A[i][j] - q * A[i][r]) % mod
                    V[i][j] = (V[i][j] - q * V[i][r]) % mod

    diag = [A[i][i] % mod for i in range(n)]
    for i in range(n):
        for j in range(n):
            s = 0
            for k1 in range(n):
                uik = U[i][k1]
                if uik == 0:
                    continue
                for k2 in range(n):
                    s = (s + uik * mat[k1][k2] * V[k2][j]) % mod
            check(s == (diag[i] if i == j else 0), "SNF factorization U*A*V == diag failed")

    ker_gens = []
    for i in range(n):
        d_i = diag[i]
        if d_i == 0:
            ker_gens.append([V[row][i] % mod for row in range(n)])
        else:
            step = mod // math.gcd(d_i, mod)
            if step < mod:
                ker_gens.append([(step * V[row][i]) % mod for row in range(n)])

    def in_image(vec: list[int]) -> bool:
        for i in range(n):
            uv_i = sum(U[i][j] * vec[j] for j in range(n)) % mod
            d_i = diag[i]
            if d_i == 0:
                if uv_i != 0:
                    return False
            else:
                if uv_i % d_i != 0:
                    return False
        return True

    return ker_gens, in_image


def ku_adams_matrix(u: int, m: int, mod: int) -> list[list[int]]:
    """Matrix of psi^u on reduced KU^0(CP^m) / mod = (t)/(t^(m+1)) where psi^u(t) = (1+t)^u - 1."""
    t_img = [0] * (m + 1)
    for k in range(1, m + 1):
        t_img[k] = math.comb(u, k) % mod
    cols = []
    pw = [1 % mod] + [0] * m
    for _ in range(1, m + 1):
        nxt = [0] * (m + 1)
        for i in range(m + 1):
            if pw[i] == 0:
                continue
            for j in range(m + 1 - i):
                if t_img[j] != 0:
                    nxt[i + j] = (nxt[i + j] + pw[i] * t_img[j]) % mod
        pw = nxt
        cols.append(pw[1:])
    return [[cols[c][r] for c in range(m)] for r in range(m)]


def transpose_mat(M: list[list[int]]) -> list[list[int]]:
    n = len(M)
    return [[M[c][r] for c in range(n)] for r in range(n)]


def independent_check_height1_ku_exact_sequence() -> None:
    print("[Indep 3] Height-1 KU_p^wedge homology Adams outer terms (ker/coker, Bott s=0,1) and exact order p^r...")
    # On homology (KU_p^wedge)_{2s}(P^{-1} otimes CP^m ^ M(p^r)):
    # - geometric pushforward (q_u)_* = (Psi_{u^{-1}} ^ id)_* acts as H_u = M_u^T;
    # - twisted Adams operation psi^g_* in Bott degree 2s acts as chi_g * g^s * (M_g^{-1})^T (Lemma 3.1(2),(4));
    # - fiber sequence gives pi_{2s} = ker(psi^g_* - 1)_{2s} and pi_{2s-1} = coker(psi^g_* - 1)_{2s}
    #   (for even-parity P; odd-parity P shifts degree parity uniformly).
    configs = [
        (3, 1, 2, 1, 1),  # mod 3, u=4, m=9, p^a=3 >= 2*1
        (3, 1, 2, 2, 4),  # mod 3, u=4, m=27, p^a=9 >= 2*4
        (3, 2, 2, 1, 1),  # mod 9, u=10, m=27, p^a=3 >= 2*1
        (5, 1, 2, 1, 2),  # mod 5, u=6, m=25, p^a=5 >= 2*2
    ]
    for p, r, g, a, k in configs:
        mod = p ** r
        u = 1 + p ** r
        m = p ** (r + a)
        M_u = ku_adams_matrix(u, m, mod)
        M_g = ku_adams_matrix(g, m, mod)
        H_u = transpose_mat(M_u)
        H_g = transpose_mat(mat_inv_mod_pk(M_g, mod, p))
        T_hom = [[((1 if i == j else 0) - H_u[i][j]) % mod for j in range(m)] for i in range(m)]

        # Verify homology conventions directly (catching dropped inverse, dropped transposes, or dropped Bott factor):
        # 1. Kronecker pairing invariance: <psi^g(f), psi^g_*(b)> = <f, b>, i.e. M_g^T * H_g == I_m mod p^r.
        Mg_T = transpose_mat(M_g)
        for i in range(m):
            for j in range(m):
                entry = sum(Mg_T[i][s] * H_g[s][j] for s in range(m)) % mod
                check(entry == (1 if i == j else 0), "Homology H_g failed Kronecker pairing invariance M_g^T * H_g == I")
        # 2. Upper-triangular orientation of H_u = M_u^T (pushforward lowers degree in dual basis {b_1,...,b_m}).
        for i in range(m):
            for j in range(i):
                check(H_u[i][j] == 0, "Homology H_u must be upper triangular (transpose of cohomology M_u)")
        check(
            [H_u[0][j] for j in range(m)] == [math.comb(u, j + 1) % mod for j in range(m)],
            "Top row of H_u must match binomial coefficients of q_u^*(t) = (1+t)^u - 1",
        )
        check(
            any(H_u[0][j] != 0 for j in range(1, m)),
            "H_u must have a nonzero strictly upper-triangular entry",
        )
        # 3. Exact eigenvalue of H_g on bottom class b_1 (dual to t) is g^{-1} mod p^r.
        g_inv = pow(g, -1, mod)
        check(H_g[0][0] == g_inv, "Homology H_g[0][0] must equal g^{-1} mod p^r on bottom class b_1")

        units_mod = [c for c in range(1, mod) if math.gcd(c, p) == 1]
        check(len(units_mod) == (p - 1) * (p ** (r - 1)), "Unit twist enumeration incomplete")
        nontrivial_ker_cases = 0
        nontrivial_coker_cases = 0
        nontrivial_twist_cases = 0

        for bott_s in (0, 1):
            g_bott = pow(g, bott_s, mod)
            D_untwisted = [[(g_bott * H_g[i][j] - (1 if i == j else 0)) % mod for j in range(m)] for i in range(m)]
            for chi_g in units_mod:
                scale_chi = (chi_g * g_bott) % mod
                D_chi = [[(scale_chi * H_g[i][j] - (1 if i == j else 0)) % mod for j in range(m)] for i in range(m)]
                # Verify exact Bott degree-2s eigenvalue on b_1 directly on D_chi, computed
                # independently of g_bott and g_inv as chi_g * g^(s-1) - 1 mod p^r:
                # psi^g_*(beta^s (x) b_1) = chi_g * g^(s-1) * (beta^s (x) b_1), so for chi_g = 1,
                # D_chi[0][0] == 0 at s = 1 (psi^g-invariance on (KU_p^wedge)_2(S^2)) and g^{-1} - 1 != 0 at s = 0.
                expected_d00 = (chi_g * pow(g, bott_s - 1, mod) - 1) % mod
                check(
                    D_chi[0][0] == expected_d00,
                    f"Bott degree-2s eigenvalue mismatch at s={bott_s}, chi={chi_g}, p={p}, r={r}",
                )
                if chi_g == 1:
                    check(D_chi == D_untwisted, "chi_g == 1 must match D_untwisted")
                    if bott_s == 1:
                        check(D_chi[0][0] == 0, "Expected D_chi[0][0] == 0 at chi=1, Bott degree s=1")
                    else:
                        check(D_chi[0][0] != 0, "Expected D_chi[0][0] != 0 at chi=1, Bott degree s=0")
                elif D_chi != D_untwisted:
                    nontrivial_twist_cases += 1

                for i in range(m):
                    for j in range(m):
                        td = sum(T_hom[i][s] * D_chi[s][j] for s in range(m)) % mod
                        dt = sum(D_chi[i][s] * T_hom[s][j] for s in range(m)) % mod
                        check(td == dt, "Homology T_hom must commute with twisted psi^g_* - 1")

                ker_gens, in_im_D = solve_mod_pk_kernel_and_image_test(D_chi, mod, p)
                if any(any(x != 0 for x in v) for v in ker_gens):
                    nontrivial_ker_cases += 1
                if any(not in_im_D([1 if i == col else 0 for i in range(m)]) for col in range(m)):
                    nontrivial_coker_cases += 1

                # Verify ker_gens truly lie in ker(D_chi) and are killed by T_hom
                for v in ker_gens:
                    dv = [sum(D_chi[i][j] * v[j] for j in range(m)) % mod for i in range(m)]
                    check(all(x == 0 for x in dv), "Kernel generator failed D_chi * v == 0")
                    tv = [sum(T_hom[i][j] * v[j] for j in range(m)) % mod for i in range(m)]
                    check(all(x == 0 for x in tv), f"T_hom failed to kill ker(D_chi) for p={p}, r={r}, chi={chi_g}, s={bott_s}")
                # Verify every column of T_hom lands in im(D_chi) (vanishes on coker)
                for col in range(m):
                    col_vec = [T_hom[i][col] for i in range(m)]
                    check(in_im_D(col_vec), f"T_hom failed to kill coker(D_chi) for p={p}, r={r}, chi={chi_g}, s={bott_s}")

        # Ensure non-vacuous ker, coker, and nontrivial Pic_1 twists were genuinely exercised
        check(nontrivial_ker_cases >= 2, "Expected nontrivial ker(D_chi) in both Bott degrees")
        check(nontrivial_coker_cases >= 2, "Expected nontrivial coker(D_chi) in both Bott degrees")
        check(nontrivial_twist_cases >= 2, "Expected nontrivial Pic_1 twists to be exercised")

        def mat_mul(A, B):
            out = [[0] * m for _ in range(m)]
            for i in range(m):
                for s in range(m):
                    ais = A[i][s]
                    if ais == 0:
                        continue
                    for j in range(m):
                        out[i][j] = (out[i][j] + ais * B[s][j]) % mod
            return out

        psi = mat_mul(T_hom, T_hom)
        cur = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
        scale = p ** (r - 1)
        for j in range(1, k + 1):
            cur = mat_mul(cur, psi)
            has_nz = any((scale * cur[i][c_idx]) % mod != 0 for i in range(m) for c_idx in range(m))
            check(has_nz, f"Height-1 exact order failed: p^{r-1} * psi^{j} == 0 for p={p}, r={r}")

    # Negative control: u_bad = 1 + 3 = 4 at (p=3, r=2, chi_g=2, bott_s=0) falsifies BOTH ker AND coker vanishing individually
    p_nc, mod_nc, g_nc, m_nc = 3, 9, 2, 9
    H_4_nc = transpose_mat(ku_adams_matrix(4, m_nc, mod_nc))
    H_2_nc = transpose_mat(mat_inv_mod_pk(ku_adams_matrix(g_nc, m_nc, mod_nc), mod_nc, p_nc))
    T_bad = [[((1 if i == j else 0) - H_4_nc[i][j]) % mod_nc for j in range(m_nc)] for i in range(m_nc)]
    D_twist = [[(2 * H_2_nc[i][j] - (1 if i == j else 0)) % mod_nc for j in range(m_nc)] for i in range(m_nc)]
    ker_bad, in_im_bad = solve_mod_pk_kernel_and_image_test(D_twist, mod_nc, p_nc)
    check(len(ker_bad) >= 1, "Negative control D_twist must have nontrivial kernel")
    kills_ker = all(
        all(sum(T_bad[i][j] * v[j] for j in range(m_nc)) % mod_nc == 0 for i in range(m_nc))
        for v in ker_bad
    )
    kills_coker = all(in_im_bad([T_bad[i][col] for i in range(m_nc)]) for col in range(m_nc))
    check(not kills_ker, "Negative control failed: u_bad = 4 should fail first-order vanishing on ker(D_twist)")
    check(not kills_coker, "Negative control failed: u_bad = 4 should fail first-order vanishing on coker(D_twist)")
    print("  PASS: Height-1 KU_p^wedge homology ker/coker annihilation (s=0,1), exact order p^r, and individual ker/coker controls verified.")


# ---------------------------------------------------------------------------
# 4. Clean-room LTE and p-Torsion-Free G_h Criterion
# ---------------------------------------------------------------------------

def vp(n: int, p: int) -> int:
    check(n != 0, "vp(0) undefined")
    v = 0
    x = abs(n)
    while x % p == 0:
        x //= p
        v += 1
    return v


def lte_formula_holds(p: int, N: int, a: int) -> bool:
    """Evaluate directly whether v_p((1 + p^N)^(p^a) - 1) == N + a."""
    u = 1 + p ** N
    return vp(u ** (p ** a) - 1, p) == N + a


def has_p_torsion_in_galois(p: int, h: int) -> bool:
    """Explicitly search the cyclic group Gal(F_{p^h}/F_p) = Z/hZ for a nonzero element of order p."""
    for x in range(1, h):
        if (p * x) % h == 0:
            return True
    return False


def has_p_torsion_in_sh(p: int, h: int) -> bool:
    """Evaluate the known divisibility criterion (p - 1) | h for Q_p(zeta_p) to embed in D_{1/h}."""
    return Fraction(h, p - 1).denominator == 1


def is_gh_p_torsion_free(p: int, h: int) -> bool:
    """G_h = S_h rtimes Gal(F_{p^h}/F_p) is p-torsion-free iff neither S_h nor Gal(F_{p^h}/F_p) has p-torsion."""
    return (not has_p_torsion_in_sh(p, h)) and (not has_p_torsion_in_galois(p, h))


def independent_check_lte_and_cd() -> None:
    print("[Indep 4] Independent p-adic LTE and p-torsion-free G_h criterion...")
    for p in (2, 3, 5, 7, 11):
        for N in (2, 3, 4):
            for a in (0, 1, 2, 3):
                if (p ** a) > 125 and p >= 5:
                    continue
                check(lte_formula_holds(p, N, a), f"LTE mismatch for p={p}, N={N}, a={a}")

    for p in (3, 5, 7):
        for a in (0, 1, 2):
            check(lte_formula_holds(p, 1, a), f"Odd-prime N=1 LTE mismatch for p={p}, a={a}")

    for a in (1, 2, 3):
        check(not lte_formula_holds(2, 1, a), f"Expected p=2, N=1 LTE failure at a={a}")
        check(vp((1 + 2) ** (2 ** a) - 1, 2) == 1 + a + 1, "Expected 2-adic LTE extra +1 jump at N=1")

    for p in (2, 3, 5, 7, 11, 13):
        for h in range(1, 13):
            gh_free = is_gh_p_torsion_free(p, h)
            if p > h + 1:
                check(gh_free, f"p={p} > h+1={h+1} must force G_h to be p-torsion-free")
            if p == 2:
                check(not gh_free, "At p=2, S_h always has 2-torsion (-1)")
            if h % p == 0:
                check(not gh_free, f"p={p} | h={h} creates Galois p-torsion in G_h")

    # Explicit boundary checks through the shared helper catching both one-sided mutations:
    # 1. (p=3, h=3): S_3 is 3-torsion-free, but Gal(F_27/F_3) = Z/3Z has 3-torsion -> NOT 3-torsion-free
    check(not has_p_torsion_in_sh(3, 3) and has_p_torsion_in_galois(3, 3), "Expected Galois-only 3-torsion at (3,3)")
    check(not is_gh_p_torsion_free(3, 3), "G_3 at p=3 must NOT be 3-torsion-free")
    # 2. (p=3, h=2) and (p=5, h=4): odd-prime S_h torsion without Galois torsion -> NOT p-torsion-free
    check(has_p_torsion_in_sh(3, 2) and not has_p_torsion_in_galois(3, 2), "Expected S_2-only 3-torsion at (3,2)")
    check(not is_gh_p_torsion_free(3, 2), "G_2 at p=3 must NOT be 3-torsion-free")
    check(has_p_torsion_in_sh(5, 4) and not has_p_torsion_in_galois(5, 4), "Expected S_4-only 5-torsion at (5,4)")
    check(not is_gh_p_torsion_free(5, 4), "G_4 at p=5 must NOT be 5-torsion-free")
    # 3. (p=3, h=5) and (p=5, h=6): p <= h + 1 yet p nmid h and (p-1) nmid h -> IS p-torsion-free.
    #    (p=5, h=3): p > h + 1 -> IS p-torsion-free.
    check(not has_p_torsion_in_sh(3, 5) and not has_p_torsion_in_galois(3, 5), "Expected no 3-torsion at (3,5)")
    check(is_gh_p_torsion_free(3, 5), "G_5 at p=3 must be 3-torsion-free despite p <= h + 1")
    check(not has_p_torsion_in_sh(5, 6) and not has_p_torsion_in_galois(5, 6), "Expected no 5-torsion at (5,6)")
    check(is_gh_p_torsion_free(5, 6), "G_6 at p=5 must be 5-torsion-free despite p <= h + 1")
    check(is_gh_p_torsion_free(5, 3), "G_3 at p=5 must be 5-torsion-free")

    print("  PASS: LTE (with p=2, N=1 control) and p-torsion-free G_h criterion (with odd-p S_h, Galois, and p<=h+1 boundaries) verified.")


def main() -> None:
    independent_check_honda_reversion()
    independent_check_cohomology_linear_algebra()
    independent_check_height1_ku_exact_sequence()
    independent_check_lte_and_cd()
    print("ALL INDEPENDENT.PY CHECKS PASSED.")


if __name__ == "__main__":
    main()
