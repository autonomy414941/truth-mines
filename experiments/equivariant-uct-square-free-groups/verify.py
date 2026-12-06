#!/usr/bin/env python3
"""
Exact self-contained stdlib-only verifier for:
  Unlocalized Equivariant Universal Coefficient Theorem for Finite Groups of Square-Free Order

Verifies (with zero bare `assert` statements so `python3 -E -B -O` executes every check):
  Suite 1: Kohler projective modules for p in {2, 3, 5} (including true integral Z-exactness)
           and Lemma 3.1 true geometric strict Aut(Z/p)-action psi_r on K_p (zero 2-cocycle) for p in {3, 5, 7}.
  Suite 2: Full exact 74-dimensional Z/2-graded integral category ring Lambda_{S_3} (true geometric
           psi_{-1} twist), Yoneda |det| = 1 on all 50 graded Hom blocks, 5-dim center and primitive
           central idempotents, exact 1/3 (3-block) and 1/2 (2-block) cleared-denominator Morita
           transfers, live zero-division Z/36Z-torsion splitting (-15*81 + 38*32 = 1) with genuinely
           perturbed partial sections on both K_2 and K_3 corners (including a K_3-central shift
           surviving W_0-averaging), and 3 negative controls.
  Suite 3: Lemma 4.1 (Holder splitting N_G(K) = A_1 rtimes N_0), Lemma 3.4(1) (normal
           prime-order central idempotent e_Q in R(N)[1/q]), Lemma 3.4(2) (A_1-conjugacy criterion
           g ~_{A_1} pi(g) in N_0 for all A_1-prime g in N), and Lemma 3.4(3) (character-value
           divisibility of e^{rep}_{A_1-triv} * rho_perm) across 13 non-abelian square-free groups up to order 273.
  Suite 4: Lemma 3.3 (Closed-form Cyclotomic Galois Descent: integral c with Tr_P(c) = 1,
           integral e = c N_P, integral U_j, V_j with sum U_j V_j = q*1, e*b*e in R_0*e across
           the full Z-basis b = zeta_d^k g^l, plus direct V_i*b*U_j in R_0*e on full Z-basis for
           all i, j when phi(d) <= 12 and 1 <= i, j <= min(q-1, 2) when phi(d) > 12) inside
           full composite Z[zeta_d] rtimes P across 42 pairs.
  Suite 5: Negative controls (A_4, A_5 failure of Holder cyclic normal complement; true integral
           Z-exactness rejection of a rationally exact, integrally non-exact K_2-module with Z/2Z homology).
"""
from __future__ import annotations

from fractions import Fraction
import math
import random


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ==============================================================================
# Linear algebra utilities (exact integer and Fraction arithmetic)
# ==============================================================================

def mat_zero(r: int, c: int) -> list[list[int]]:
    return [[0] * c for _ in range(r)]


def mat_eye(n: int) -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    if not A or not B:
        return mat_zero(len(A), len(B[0]) if B else 0)
    r, k, c = len(A), len(A[0]), len(B[0])
    check(k == len(B), f"mat_mul shape mismatch {r}x{k} vs {len(B)}x{c}")
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(c)] for i in range(r)]


def mat_add(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(s: int, A: list[list[int]]) -> list[list[int]]:
    return [[s * x for x in row] for row in A]


def mat_pow(A: list[list[int]], n: int) -> list[list[int]]:
    res = mat_eye(len(A))
    for _ in range(n):
        res = mat_mul(res, A)
    return res


def mat_N(A: list[list[int]], p: int) -> list[list[int]]:
    res = mat_zero(len(A), len(A))
    cur = mat_eye(len(A))
    for _ in range(p):
        res = mat_add(res, cur)
        cur = mat_mul(cur, A)
    return res


def block_diag(*mats: list[list[int]]) -> list[list[int]]:
    tot_r = sum(len(M) for M in mats)
    tot_c = sum(len(M[0]) if M else 0 for M in mats)
    res = mat_zero(tot_r, tot_c)
    r0 = c0 = 0
    for M in mats:
        r, c = len(M), (len(M[0]) if M else 0)
        for i in range(r):
            for j in range(c):
                res[r0 + i][c0 + j] = M[i][j]
        r0 += r
        c0 += c
    return res


def inv_q(M: list[list[Fraction | int]]) -> list[list[Fraction]]:
    n = len(M)
    if n == 0:
        return []
    A = [
        [Fraction(M[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        check(piv is not None, "Singular matrix in inv_q")
        A[c], A[piv] = A[piv], A[c]
        inv = Fraction(1) / A[c][c]
        A[c] = [x * inv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[c][j] for j in range(2 * n)]
    return [row[n:] for row in A]


def inv_int_mat(M: list[list[int]]) -> list[list[int]]:
    inv = inv_q(M)
    n = len(M)
    res = [[int(inv[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            check(inv[i][j].denominator == 1, "Matrix is not unimodular over Z")
    return res


def det_abs_int(M: list[list[int]]) -> int:
    n = len(M)
    if n == 0:
        return 1
    A = [[Fraction(x) for x in row] for row in M]
    d = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return 0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        inv = Fraction(1) / A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = A[i][c] * inv
                for j in range(c, n):
                    A[i][j] -= f * A[c][j]
    check(d.denominator == 1, "Non-integral determinant of integer matrix")
    return abs(d.numerator)


def rref_q(M: list[list[Fraction | int]]) -> tuple[list[list[Fraction]], list[int]]:
    A = [[Fraction(x) for x in row] for row in M]
    m = len(A)
    if m == 0:
        return A, []
    n = len(A[0])
    pivs: list[int] = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        pivs.append(c)
        r += 1
    return A, pivs


def rank_q(M: list[list[int]]) -> int:
    if not M or not M[0]:
        return 0
    _, pivs = rref_q(M)
    return len(pivs)


def int_nullspace_basis(eqs: list[list[int]], nvars: int) -> list[list[int]]:
    """Exact Z-basis of ker_Z(eqs) via column Hermite reduction with unimodular tracker."""
    if not eqs:
        return [[1 if i == j else 0 for j in range(nvars)] for i in range(nvars)]
    M = [list(row) for row in eqs]
    m = len(M)
    U = [[1 if i == j else 0 for j in range(nvars)] for i in range(nvars)]
    col = 0
    for row in range(m):
        while True:
            nz = [c for c in range(col, nvars) if M[row][c] != 0]
            if not nz:
                break
            if len(nz) == 1:
                c0 = nz[0]
                if c0 != col:
                    for i in range(m):
                        M[i][col], M[i][c0] = M[i][c0], M[i][col]
                    for i in range(nvars):
                        U[i][col], U[i][c0] = U[i][c0], U[i][col]
                if M[row][col] < 0:
                    for i in range(m):
                        M[i][col] = -M[i][col]
                    for i in range(nvars):
                        U[i][col] = -U[i][col]
                col += 1
                break
            cmin = min(nz, key=lambda c: abs(M[row][c]))
            if cmin != col:
                for i in range(m):
                    M[i][col], M[i][cmin] = M[i][cmin], M[i][col]
                for i in range(nvars):
                    U[i][col], U[i][cmin] = U[i][cmin], U[i][col]
            piv = M[row][col]
            for c in range(col + 1, nvars):
                if M[row][c] != 0:
                    q = M[row][c] // piv
                    for i in range(m):
                        M[i][c] -= q * M[i][col]
                    for i in range(nvars):
                        U[i][c] -= q * U[i][col]
    basis = [[U[i][c] for i in range(nvars)] for c in range(col, nvars)]
    for v in basis:
        for row in eqs:
            check(sum(row[j] * v[j] for j in range(nvars)) == 0, "Nullspace vector residual nonzero")
    return basis


# ==============================================================================
# SUITE 1: Kohler rings K_p and Lemma 3.1 strict Aut(Z/p)-action
# ==============================================================================

def verify_kp_module(p: int, mod: dict, name: str = "", require_exact: bool = True) -> dict:
    dims = [sum(mod["dims"][i]) for i in range(3)]
    edims = [mod["dims"][i][0] for i in range(3)]
    a = mod["a"]
    for j in range(3):
        for k in range(3):
            if j == k:
                continue
            M = a[(j, k)]
            check(
                len(M) == dims[j] and (len(M[0]) if dims[j] else dims[k]) == dims[k],
                f"{name}: bad shape a[{j},{k}]",
            )
            odd = {j, k} == {1, 2}
            for r in range(dims[j]):
                r_par = 0 if r < edims[j] else 1
                for c in range(dims[k]):
                    c_par = 0 if c < edims[k] else 1
                    if M[r][c] != 0:
                        check((r_par ^ c_par) == (1 if odd else 0), f"{name}: grading error at a[{j},{k}]")
    for j in range(3):
        for k in range(3):
            for m in range(3):
                if len({j, k, m}) == 3:
                    check(mat_mul(a[(j, k)], a[(k, m)]) == mat_zero(dims[j], dims[m]), f"{name}: nonzero triple product")
    I = [mat_eye(dims[i]) for i in range(3)]
    t0 = mat_sub(I[0], mat_mul(a[(0, 2)], a[(2, 0)]))
    s1 = mat_sub(I[1], mat_mul(a[(1, 2)], a[(2, 1)]))
    t2 = mat_sub(I[2], mat_mul(a[(2, 0)], a[(0, 2)]))
    s2 = mat_sub(I[2], mat_mul(a[(2, 1)], a[(1, 2)]))
    check(mat_mul(a[(0, 1)], a[(1, 0)]) == mat_N(t0, p), f"{name}: a01 a10 != N(t0)")
    check(mat_mul(a[(1, 0)], a[(0, 1)]) == mat_N(s1, p), f"{name}: a10 a01 != N(s1)")
    check(mat_scale(p, I[2]) == mat_add(mat_N(t2, p), mat_N(s2, p)), f"{name}: p*1_2 != N(t2)+N(s2)")
    check(mat_pow(t0, p) == I[0], f"{name}: t0^p != 1")
    check(mat_pow(s1, p) == I[1], f"{name}: s1^p != 1")
    check(mat_pow(t2, p) == I[2], f"{name}: t2^p != 1")
    check(mat_pow(s2, p) == I[2], f"{name}: s2^p != 1")
    is_exact = True
    homology_orders: dict[tuple[tuple[int, int, int], int], int | None] = {}
    for cyc in [(0, 1, 2), (0, 2, 1)]:
        for idx in range(3):
            u, v, w = cyc[idx], cyc[(idx + 1) % 3], cyc[(idx + 2) % 3]
            A_in = a[(v, u)]
            B_out = a[(w, v)]
            dv, du = dims[v], dims[u]
            if dv == 0:
                homology_orders[(cyc, v)] = 1
                continue
            ker_basis = int_nullspace_basis(B_out, dv)
            r = len(ker_basis)
            if r == 0:
                homology_orders[(cyc, v)] = 1
                continue
            # Rational rank check first (free part of homology)
            if rank_q(A_in) < r:
                is_exact = False
                homology_orders[(cyc, v)] = None  # infinite (positive free rank)
                if require_exact:
                    raise RuntimeError(f"VERIFICATION FAILED: {name}: non-zero free homology at vertex {v} in {cyc}")
                continue
            # Express columns of A_in in the saturated Z-basis ker_basis of ker_Z(B_out)
            # K_mat has shape (r x dv) with rows = ker_basis; select r pivot columns of K_mat
            _, piv_rows = rref_q(ker_basis)
            check(len(piv_rows) == r, f"{name}: ker_basis rank mismatch")
            K_sq = [[Fraction(ker_basis[t][row]) for t in range(r)] for row in piv_rows]
            K_inv = inv_q(K_sq)
            Y: list[list[int]] = [[0] * du for _ in range(r)]
            for c in range(du):
                rhs = [Fraction(A_in[row][c]) for row in piv_rows]
                sol = [sum(K_inv[t][j] * rhs[j] for j in range(r)) for t in range(r)]
                for t in range(r):
                    check(sol[t].denominator == 1, f"{name}: column of a[{v},{u}] not in integral ker_Z(a[{w},{v}])")
                    Y[t][c] = sol[t].numerator
                for row in range(dv):
                    check(
                        sum(Y[t][c] * ker_basis[t][row] for t in range(r)) == A_in[row][c],
                        f"{name}: basis reconstruction failed at vertex {v}",
                    )
            # Exact integer column Hermite reduction of Y (r x du) to compute |ker_Z(B_out) / im_Z(A_in)|
            H = [list(row) for row in Y]
            col_idx = 0
            for row_idx in range(r):
                while True:
                    nz = [c for c in range(col_idx, du) if H[row_idx][c] != 0]
                    check(len(nz) >= 1, f"{name}: unexpected rank deficiency in integral HNF")
                    if len(nz) == 1:
                        c0 = nz[0]
                        if c0 != col_idx:
                            for i in range(r):
                                H[i][col_idx], H[i][c0] = H[i][c0], H[i][col_idx]
                        if H[row_idx][col_idx] < 0:
                            for i in range(r):
                                H[i][col_idx] = -H[i][col_idx]
                        col_idx += 1
                        break
                    c_min = min(nz, key=lambda c: abs(H[row_idx][c]))
                    if c_min != col_idx:
                        for i in range(r):
                            H[i][col_idx], H[i][c_min] = H[i][c_min], H[i][col_idx]
                    if H[row_idx][col_idx] < 0:
                        for i in range(r):
                            H[i][col_idx] = -H[i][col_idx]
                    piv = H[row_idx][col_idx]
                    for c in range(col_idx + 1, du):
                        if H[row_idx][c] != 0:
                            q_div = H[row_idx][c] // piv
                            for i in range(r):
                                H[i][c] -= q_div * H[i][col_idx]
            hom_order = 1
            for i in range(r):
                hom_order *= abs(H[i][i])
            homology_orders[(cyc, v)] = hom_order
            if hom_order != 1:
                is_exact = False
                if require_exact:
                    raise RuntimeError(
                        f"VERIFICATION FAILED: {name}: integral homology order {hom_order} != 1 at vertex {v} in {cyc}"
                    )
    return {"t0": t0, "s1": s1, "t2": t2, "s2": s2, "is_exact": is_exact, "homology_orders": homology_orders}


def proj_C(p: int) -> dict:
    a10 = [[1] * p]
    a01 = [[1] for _ in range(p)]
    a20 = [[1 if i == j else (-1 if j == p - 1 else 0) for j in range(p)] for i in range(p - 1)]
    a02 = mat_zero(p, p - 1)
    for j in range(p - 1):
        a02[j][j] = 1
        a02[j + 1][j] = -1
    mod = {
        "dims": [(p, 0), (1, 0), (p - 1, 0)],
        "a": {
            (0, 1): a01,
            (1, 0): a10,
            (0, 2): a02,
            (2, 0): a20,
            (1, 2): mat_zero(1, p - 1),
            (2, 1): mat_zero(p - 1, 1),
        },
    }
    verify_kp_module(p, mod, f"U(C)_{p}")
    return mod


def proj_CZp(p: int) -> dict:
    a01 = [[1] * p]
    a10 = [[1] for _ in range(p)]
    a21 = [[1 if i == j else (-1 if j == p - 1 else 0) for j in range(p)] for i in range(p - 1)]
    a12 = mat_zero(p, p - 1)
    for j in range(p - 1):
        a12[j][j] = 1
        a12[j + 1][j] = -1
    mod = {
        "dims": [(1, 0), (p, 0), (0, p - 1)],
        "a": {
            (0, 1): a01,
            (1, 0): a10,
            (0, 2): mat_zero(1, p - 1),
            (2, 0): mat_zero(p - 1, 1),
            (1, 2): a12,
            (2, 1): a21,
        },
    }
    verify_kp_module(p, mod, f"U(CZp)_{p}")
    return mod


def proj_Cp(p: int) -> dict:
    n = p - 1
    T = mat_zero(n, n)
    for j in range(n - 1):
        T[j + 1][j] = 1
    for i in range(n):
        T[i][n - 1] = -1
    In = mat_eye(n)
    Znn = mat_zero(n, n)
    ImT = mat_sub(In, T)
    a20 = In + Znn
    a12 = [Znn[i] + In[i] for i in range(n)]
    a02 = [ImT[i] + In[i] for i in range(n)]
    a21 = mat_scale(-1, In) + ImT
    mod = {
        "dims": [(n, 0), (0, n), (2 * n, 0)],
        "a": {(0, 1): Znn, (1, 0): Znn, (0, 2): a02, (2, 0): a20, (1, 2): a12, (2, 1): a21},
    }
    verify_kp_module(p, mod, f"U(Cp)_{p}")
    return mod


def verify_suite_1_kohler_and_aut() -> None:
    print("[Suite 1] Verifying Kohler projectives and Lemma 3.1 strict Aut(Z/p)-action...")
    for p in (2, 3, 5):
        m0, m1, m2 = proj_C(p), proj_CZp(p), proj_Cp(p)
        rk_kp = sum(sum(d) for m in (m0, m1, m2) for d in m["dims"])
        check(rk_kp == 8 * p - 4, f"Unexpected rank({p})={rk_kp} != {8*p-4}")

    # Verify Lemma 3.1 true geometric strict Aut(Z/p)-action psi_r on U(C)+U(CZp)+U(Cp):
    # fixes a01, a10, a20, a12; sends a02 -> u_{r^{-1}}(t0)*a02 and a21 -> a21*u_r(s1) = u_r(s2)*a21.
    for p in (3, 5, 7):
        mods = [proj_C(p), proj_CZp(p), proj_Cp(p)]
        for idx_m, mod in enumerate(mods):
            info = verify_kp_module(p, mod, f"AutTest(p={p},m={idx_m})")
            t0, s1, s2 = info["t0"], info["s1"], info["s2"]
            a = mod["a"]

            def u_poly(mat_x: list[list[int]], r: int) -> list[list[int]]:
                res = mat_zero(len(mat_x), len(mat_x))
                cur = mat_eye(len(mat_x))
                for _ in range(r):
                    res = mat_add(res, cur)
                    cur = mat_mul(cur, mat_x)
                return res

            def psi_action(r: int) -> dict:
                r_inv = pow(r, -1, p)
                a21_right = mat_mul(a[(2, 1)], u_poly(s1, r))
                a21_left = mat_mul(u_poly(s2, r), a[(2, 1)])
                check(a21_right == a21_left, f"u_r(s2)*a21 != a21*u_r(s1) for p={p}, r={r}")
                new_a = {
                    (0, 1): a[(0, 1)],
                    (1, 0): a[(1, 0)],
                    (2, 0): a[(2, 0)],
                    (1, 2): a[(1, 2)],
                    (0, 2): mat_mul(u_poly(t0, r_inv), a[(0, 2)]),
                    (2, 1): a21_right,
                }
                return {"dims": mod["dims"], "a": new_a}

            # Check every r in (Z/pZ)^x gives a valid exact K_p-module with psi_r(t0) = t0^{r^{-1}}, psi_r(s1) = s1^r
            for r in range(1, p):
                r_inv = pow(r, -1, p)
                mr = psi_action(r)
                ir = verify_kp_module(p, mr, f"psi_{r}(p={p},m={idx_m})")
                check(ir["t0"] == mat_pow(t0, r_inv), f"psi_{r}(t0) != t0^{r_inv}")
                check(ir["s1"] == mat_pow(s1, r), f"psi_{r}(s1) != s1^{r}")

            # Check strict homomorphism psi_{r2}(psi_{r1}(x)) == psi_{r1*r2 mod p}(x) (zero 2-cocycle)
            for r1 in range(1, p):
                for r2 in range(1, p):
                    r12 = (r1 * r2) % p
                    r1i, r2i, r12i = pow(r1, -1, p), pow(r2, -1, p), pow(r12, -1, p)
                    lhs02 = mat_mul(mat_mul(u_poly(mat_pow(t0, r2i), r1i), u_poly(t0, r2i)), a[(0, 2)])
                    rhs02 = mat_mul(u_poly(t0, r12i), a[(0, 2)])
                    check(lhs02 == rhs02, f"2-cocycle mismatch on a02 for p={p}, r1={r1}, r2={r2}")
                    lhs21 = mat_mul(a[(2, 1)], mat_mul(u_poly(s1, r2), u_poly(mat_pow(s1, r2), r1)))
                    rhs21 = mat_mul(a[(2, 1)], u_poly(s1, r12))
                    check(lhs21 == rhs21, f"2-cocycle mismatch on a21 for p={p}, r1={r1}, r2={r2}")
    print("  PASS Suite 1: Kohler projectives (rank 8p-4) and true geometric Aut(Z/p)-action verified for p=3,5,7.")


# ==============================================================================
# SUITE 2: Full exact 74-dim integral category ring Lambda_{S_3} & live mod-6 torsion splitting
# ==============================================================================

def shift_kp(mod: dict) -> dict:
    dims = [(o, e) for (e, o) in mod["dims"]]

    def perm_mat(e: int, o: int) -> list[list[int]]:
        n = e + o
        P = mat_zero(n, n)
        for i in range(o):
            P[i][e + i] = 1
        for i in range(e):
            P[o + i][i] = 1
        return P

    P = [perm_mat(*mod["dims"][j]) for j in range(3)]
    Pinv = [perm_mat(o, e) for (e, o) in mod["dims"]]
    a = {(j, k): mat_mul(mat_mul(P[j], M), Pinv[k]) for (j, k), M in mod["a"].items()}
    return {"dims": dims, "a": a}


def dsum_kp(mods: list[dict]) -> dict:
    dims = [(sum(m["dims"][j][0] for m in mods), sum(m["dims"][j][1] for m in mods)) for j in range(3)]
    a = {}
    for j in range(3):
        for k in range(3):
            if j == k:
                continue
            M = mat_zero(sum(dims[j]), sum(dims[k]))
            er0, or0 = 0, dims[j][0]
            ec0, oc0 = 0, dims[k][0]
            for m in mods:
                ej, oj = m["dims"][j]
                ek, ok = m["dims"][k]
                B = m["a"][(j, k)]
                for r in range(ej + oj):
                    tr = (er0 + r) if r < ej else (or0 + r - ej)
                    for c in range(ek + ok):
                        tc = (ec0 + c) if c < ek else (oc0 + c - ek)
                        M[tr][tc] = B[r][c]
                er0 += ej
                or0 += oj
                ec0 += ek
                oc0 += ok
            a[(j, k)] = M
    return {"dims": dims, "a": a}


def change_basis_M1(mod: dict, P: list[list[int]]) -> dict:
    Pinv = inv_int_mat(P)
    a = dict(mod["a"])
    a[(1, 0)] = mat_mul(P, a[(1, 0)])
    a[(1, 2)] = mat_mul(P, a[(1, 2)])
    a[(0, 1)] = mat_mul(a[(0, 1)], Pinv)
    a[(2, 1)] = mat_mul(a[(2, 1)], Pinv)
    return {"dims": mod["dims"], "a": a}


def swap_blocks(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    Z = mat_zero(n, n)
    return [Z[i] + A[i] for i in range(n)] + [A[i] + Z[i] for i in range(n)]


def verify_s_action_k3(mod: dict, S0: list[list[int]], S1: list[list[int]], S2: list[list[int]], name: str) -> None:
    """Verify the true geometric psi_{-1} action of W_0 = Z/2 on K_3 (fixing a01, a10, a20, a12)."""
    info = verify_kp_module(3, mod, name)
    a = mod["a"]
    t0sq = mat_mul(info["t0"], info["t0"])
    s1sq = mat_mul(info["s1"], info["s1"])
    S = [S0, S1, S2]
    for j in range(3):
        check(mat_mul(S[j], S[j]) == mat_eye(len(S[j])), f"{name}: S[{j}]^2 != I")
    targets = {
        (0, 1): a[(0, 1)],
        (1, 0): a[(1, 0)],
        (2, 0): a[(2, 0)],
        (0, 2): mat_mul(mat_scale(-1, t0sq), a[(0, 2)]),
        (1, 2): a[(1, 2)],
        (2, 1): mat_mul(a[(2, 1)], mat_scale(-1, s1sq)),
    }
    for (j, k), tgt in targets.items():
        check(mat_mul(mat_mul(S[j], a[(j, k)]), S[k]) == tgt, f"{name}: s-action mismatch on a[{j},{k}]")


def verify_suite_2_s3_and_torsion() -> dict:
    print("[Suite 2] Building exact 74-dim integral Lambda_{S_3} and running live Z/36Z-torsion splitting...")
    uC2, uCZ2, uCp2 = proj_C(2), proj_CZp(2), proj_Cp(2)
    uC3, uCZ3, uCp3 = proj_C(3), proj_CZp(3), proj_Cp(3)

    # True geometric psi_{-1} involutions on U(C)_3, U(C(Z/3))_3, and U(C_3)_3:
    S0_C3, S1_C3, S2_C3 = [[1, 0, 0], [0, 0, 1], [0, 1, 0]], [[1]], [[1, -1], [0, -1]]
    S0_CZ3, S1_CZ3, S2_CZ3 = [[1]], [[1, 0, 0], [0, 0, 1], [0, 1, 0]], [[1, 0], [1, -1]]
    S0_Cp3, T3 = [[1, 0], [1, -1]], [[0, -1], [1, -1]]
    S1_Cp3 = mat_mul(mat_scale(-1, T3), S0_Cp3)  # [[1, -1], [0, -1]]: exact geometric inversion on K_1(C_3)
    S2_Cp3 = block_diag(S0_Cp3, S1_Cp3)

    m2_X0 = dsum_kp([uC2, uCZ2])
    m3_X0, S_X0 = uCZ3, (S0_CZ3, S1_CZ3, S2_CZ3)

    P_X1 = mat_zero(6, 6)
    for new_i, old_i in enumerate([0, 2, 4, 1, 5, 3]):
        P_X1[new_i][old_i] = 1
    m2_X1 = change_basis_M1(dsum_kp([uCZ2, uCZ2, uCZ2]), P_X1)
    m3_X1 = dsum_kp([uCZ3, uCZ3])
    S_X1 = (swap_blocks(S0_CZ3), swap_blocks(S1_CZ3), swap_blocks(S2_CZ3))

    m2_X2 = change_basis_M1(dsum_kp([uCp2, shift_kp(uCZ2)]), [[1, 0, 0], [0, 1, 0], [0, 0, -1]])
    m3_X2 = shift_kp(uCZ3)
    S_X2 = (mat_scale(-1, S0_CZ3), mat_scale(-1, S1_CZ3), mat_scale(-1, S2_CZ3))

    m2_Y0 = uCZ2
    m3_Y0 = dsum_kp([uC3, uC3])
    S_Y0 = (swap_blocks(S0_C3), swap_blocks(S1_C3), swap_blocks(S2_C3))

    m3_Y2 = dsum_kp([uCp3, uCp3])
    S_Y2 = (swap_blocks(S0_Cp3), swap_blocks(S1_Cp3), swap_blocks(S2_Cp3))
    S1_Y2 = S_Y2[1]
    cols_Y2 = []
    for idx_b in range(2):
        eb = [1 if t == idx_b else 0 for t in range(4)]
        seb = [S1_Y2[t][idx_b] for t in range(4)]
        cols_Y2.extend([eb, seb])
    P_Y2 = [[cols_Y2[c][r] for c in range(4)] for r in range(4)]
    m2_Y2 = change_basis_M1(dsum_kp([shift_kp(uCZ2), shift_kp(uCZ2)]), P_Y2)

    objs = [
        ("X0", m2_X0, m3_X0, S_X0),
        ("X1", m2_X1, m3_X1, S_X1),
        ("X2", m2_X2, m3_X2, S_X2),
        ("Y0", m2_Y0, m3_Y0, S_Y0),
        ("Y2", m2_Y2, m3_Y2, S_Y2),
    ]
    for name, m2, m3, (S0, S1, S2) in objs:
        i2 = verify_kp_module(2, m2, f"{name}(K2)")
        verify_s_action_k3(m3, S0, S1, S2, f"{name}(K3)")
        check(m2["dims"][1] == m3["dims"][1], f"{name}: M1 dims mismatch")
        check(i2["s1"] == S1, f"{name}: s1^(2) != S1^(3)")
        r1 = verify_kp_module(3, m3)["s1"]
        check(mat_mul(mat_mul(S1, r1), S1) == mat_mul(r1, r1), f"{name}: S_3 relation failed on M1")

    def compute_hom_compat(U_obj: tuple, V_obj: tuple, deg: int) -> tuple[list[list[int]], tuple]:
        _, u2, u3, Su = U_obj
        _, v2, v3, Sv = V_obj
        u_dims = [u2["dims"][0], u2["dims"][1], u2["dims"][2], u3["dims"][0], u3["dims"][2]]
        v_dims = [v2["dims"][0], v2["dims"][1], v2["dims"][2], v3["dims"][0], v3["dims"][2]]
        var_idx: dict[tuple[int, int, int], int] = {}
        idx = 0
        for comp in range(5):
            ue, uo = u_dims[comp]
            ve, vo = v_dims[comp]
            for r in range(ve + vo):
                rp = 0 if r < ve else 1
                for c in range(ue + uo):
                    cp = 0 if c < ue else 1
                    if (rp ^ cp) == deg:
                        var_idx[(comp, r, c)] = idx
                        idx += 1
        nvars = idx
        if nvars == 0:
            return [], (u_dims, v_dims, var_idx)
        eqs: list[list[int]] = []

        def add_comm_eq(comp_out: int, comp_in: int, A_v: list[list[int]], A_u: list[list[int]]) -> None:
            rows = len(A_v)
            cols = len(A_u[0]) if A_u else 0
            mid_u = len(A_u)
            mid_v = len(A_v[0]) if A_v else 0
            for r in range(rows):
                for c in range(cols):
                    row = [0] * nvars
                    nz = False
                    for t in range(mid_u):
                        if A_u[t][c] != 0 and (comp_out, r, t) in var_idx:
                            row[var_idx[(comp_out, r, t)]] += A_u[t][c]
                            nz = True
                    for t in range(mid_v):
                        if A_v[r][t] != 0 and (comp_in, t, c) in var_idx:
                            row[var_idx[(comp_in, t, c)]] -= A_v[r][t]
                            nz = True
                    if nz and any(x != 0 for x in row):
                        eqs.append(row)

        for j, k in [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]:
            add_comm_eq(j, k, v2["a"][(j, k)], u2["a"][(j, k)])
        c3 = {0: 3, 1: 1, 2: 4}
        for j, k in [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]:
            add_comm_eq(c3[j], c3[k], v3["a"][(j, k)], u3["a"][(j, k)])
        for j in range(3):
            add_comm_eq(c3[j], c3[j], Sv[j], Su[j])
        return int_nullspace_basis(eqs, nvars), (u_dims, v_dims, var_idx)

    def unpack_hom(vec: list[int], meta: tuple) -> list[list[list[int]]]:
        u_dims, v_dims, var_idx = meta
        mats = []
        for comp in range(5):
            ue, uo = u_dims[comp]
            ve, vo = v_dims[comp]
            M = mat_zero(ve + vo, ue + uo)
            for r in range(ve + vo):
                for c in range(ue + uo):
                    if (comp, r, c) in var_idx:
                        M[r][c] = vec[var_idx[(comp, r, c)]]
            mats.append(M)
        return mats

    hom_bases = {}
    tot_e = tot_o = 0
    for i, U in enumerate(objs):
        for j, V in enumerate(objs):
            be, me = compute_hom_compat(U, V, 0)
            bo, mo = compute_hom_compat(U, V, 1)
            hom_bases[(i, j, 0)] = (be, me)
            hom_bases[(i, j, 1)] = (bo, mo)
            tot_e += len(be)
            tot_o += len(bo)
    check((tot_e, tot_o) == (52, 22), f"Expected (52, 22) rank, got ({tot_e}, {tot_o})")

    unit_spec = [
        (0, [1, 0, 0]),
        (1, [1, 0, 0, 0, 0, 0]),
        (2, [0, 1, 0]),
        (3, [1, 0, 0, 0, 0, 0]),
        (4, [0, 0, 1, 0, 0, 0, 0, 0]),
    ]

    yoneda_basis = []
    yoneda_idx: dict[tuple[int, int, int, int], int] = {}
    block_indices: dict[tuple[int, int, int], list[int]] = {}
    for i in range(5):
        slot, uvec = unit_spec[i]
        for j in range(5):
            for deg in (0, 1):
                b_list, meta = hom_bases[(i, j, deg)]
                ve, vo = meta[1][slot]
                tgt_len = ve if deg == 0 else vo
                tgt_off = 0 if deg == 0 else ve
                check(len(b_list) == tgt_len, f"Yoneda rank mismatch on ({i},{j},{deg})")
                if tgt_len == 0:
                    block_indices[(i, j, deg)] = []
                    continue
                unpacked = [unpack_hom(b, meta) for b in b_list]
                cols = []
                for mats in unpacked:
                    M = mats[slot]
                    cols.append(
                        [sum(M[r][c] * uvec[c] for c in range(len(uvec))) for r in range(tgt_off, tgt_off + tgt_len)]
                    )
                E = [[cols[c][r] for c in range(tgt_len)] for r in range(tgt_len)]
                check(det_abs_int(E) == 1, f"Yoneda |det| != 1 on ({i},{j},{deg})")
                Einv = inv_q(E)
                idxs = []
                for k in range(tgt_len):
                    mats_k = []
                    for comp in range(5):
                        ue, uo = meta[0][comp]
                        ve_c, vo_c = meta[1][comp]
                        M = mat_zero(ve_c + vo_c, ue + uo)
                        for m in range(tgt_len):
                            cf = int(Einv[m][k])
                            if cf != 0:
                                B = unpacked[m][comp]
                                for r in range(ve_c + vo_c):
                                    for c in range(ue + uo):
                                        M[r][c] += cf * B[r][c]
                        mats_k.append(M)
                    gidx = len(yoneda_basis)
                    yoneda_basis.append((i, j, deg, k, mats_k))
                    yoneda_idx[(i, j, deg, k)] = gidx
                    idxs.append(gidx)
                block_indices[(i, j, deg)] = idxs
    check(len(yoneda_basis) == 74, f"Expected 74 basis elements, got {len(yoneda_basis)}")

    struct_const: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for a, (i1, j1, d1, k1, ma) in enumerate(yoneda_basis):
        slot1, _ = unit_spec[i1]
        for b, (i2, j2, d2, k2, mb) in enumerate(yoneda_basis):
            if j1 != i2:
                continue
            d3 = (d1 + d2) % 2
            _, meta_a = hom_bases[(i1, j1, d1)]
            ve1, _ = meta_a[1][slot1]
            mid_idx = (0 if d1 == 0 else ve1) + k1
            _, meta_c = hom_bases[(i1, j2, d3)]
            ve2, vo2 = meta_c[1][slot1]
            tgt_len2 = ve2 if d3 == 0 else vo2
            tgt_off2 = 0 if d3 == 0 else ve2
            M = mb[slot1]
            terms = []
            for k3 in range(tgt_len2):
                val = M[tgt_off2 + k3][mid_idx]
                if val != 0:
                    terms.append((yoneda_idx[(i1, j2, d3, k3)], val))
            for comp in range(5):
                prod_c = mat_mul(mb[comp], ma[comp])
                rec_c = mat_zero(len(prod_c), len(prod_c[0]) if prod_c else 0)
                for c_idx, val in terms:
                    B = yoneda_basis[c_idx][4][comp]
                    for r in range(len(rec_c)):
                        for c in range(len(rec_c[0])):
                            rec_c[r][c] += val * B[r][c]
                check(prod_c == rec_c, f"Structure constant mismatch at ({a},{b},comp={comp})")
            if terms:
                struct_const[(a, b)] = terms
    check(len(struct_const) == 914, f"Expected 914 nonzero products, got {len(struct_const)}")

    def z_add(x: dict, y: dict) -> dict:
        res = dict(x)
        for k, v in y.items():
            nv = res.get(k, Fraction(0)) + v
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
        return res

    def z_sub(x: dict, y: dict) -> dict:
        res = dict(x)
        for k, v in y.items():
            nv = res.get(k, Fraction(0)) - v
            if nv == 0:
                res.pop(k, None)
            else:
                res[k] = nv
        return res

    def z_scale(s: Fraction | int, x: dict) -> dict:
        sf = Fraction(s)
        return {} if sf == 0 else {k: sf * v for k, v in x.items()}

    def z_mul(x: dict, y: dict) -> dict:
        res: dict[int, Fraction] = {}
        for a, va in x.items():
            for b, vb in y.items():
                terms = struct_const.get((a, b))
                if terms:
                    ab = va * vb
                    for c, vc in terms:
                        nv = res.get(c, Fraction(0)) + ab * vc
                        if nv == 0:
                            res.pop(c, None)
                        else:
                            res[c] = nv
        return res

    def z_denom(x: dict) -> int:
        d = 1
        for v in x.values():
            d = math.lcm(d, v.denominator)
        return d

    def z_elem(i: int, j: int, deg: int, vec: list[int]) -> dict:
        idxs = block_indices[(i, j, deg)]
        check(len(vec) == len(idxs), f"z_elem length mismatch on ({i},{j},{deg})")
        return {idx: Fraction(val) for idx, val in zip(idxs, vec) if val != 0}

    def z_N(x: dict, e_id: dict, p: int) -> dict:
        res: dict[int, Fraction] = {}
        cur = e_id
        for _ in range(p):
            res = z_add(res, cur)
            cur = z_mul(cur, x)
        return res

    def to_v74(x: dict) -> list[Fraction]:
        return [x.get(i, Fraction(0)) for i in range(74)]

    e_obj = [z_elem(i, i, 0, unit_spec[i][1]) for i in range(5)]
    one_L: dict[int, Fraction] = {}
    for e in e_obj:
        one_L = z_add(one_L, e)
    p2_id = z_add(z_add(e_obj[0], e_obj[1]), e_obj[2])
    p3_id = z_add(z_add(e_obj[3], e_obj[1]), e_obj[4])

    a2_01, a2_10 = z_elem(0, 1, 0, [1, 0, 0]), z_elem(1, 0, 0, [1, 0, 0])
    a2_02, a2_20 = z_elem(0, 2, 0, [1]), z_elem(2, 0, 0, [1])
    a2_12, a2_21 = z_elem(1, 2, 1, [1, 0, 0]), z_elem(2, 1, 1, [1, 0, 0])
    t0_2 = z_sub(e_obj[0], z_mul(a2_02, a2_20))
    s1_2 = z_sub(e_obj[1], z_mul(a2_12, a2_21))
    t2_2 = z_sub(e_obj[2], z_mul(a2_20, a2_02))
    s2_2 = z_sub(e_obj[2], z_mul(a2_21, a2_12))
    check(z_mul(a2_01, a2_10) == z_N(t0_2, e_obj[0], 2), "K2 a01 a10 != N(t0)")
    check(z_mul(a2_10, a2_01) == z_N(s1_2, e_obj[1], 2), "K2 a10 a01 != N(s1)")
    check(z_scale(2, e_obj[2]) == z_add(z_N(t2_2, e_obj[2], 2), z_N(s2_2, e_obj[2], 2)), "K2 norm sum failed")

    a3_01, a3_10 = z_elem(3, 1, 0, [1, 0]), z_elem(1, 3, 0, [1, 0])
    a3_02, a3_20 = z_elem(3, 4, 0, [1, 0, 0, 0]), z_elem(4, 3, 0, [1, 0, 0, 0])
    a3_12, a3_21 = z_elem(1, 4, 1, [1, 0, 0, 0]), z_elem(4, 1, 1, [1, 0, 0, 0])
    t0_3 = z_sub(e_obj[3], z_mul(a3_02, a3_20))
    s1_3 = z_sub(e_obj[1], z_mul(a3_12, a3_21))
    t2_3 = z_sub(e_obj[4], z_mul(a3_20, a3_02))
    s2_3 = z_sub(e_obj[4], z_mul(a3_21, a3_12))
    check(z_mul(a3_01, a3_10) == z_N(t0_3, e_obj[3], 3), "K3 a01 a10 != N(t0)")
    check(z_mul(a3_10, a3_01) == z_N(s1_3, e_obj[1], 3), "K3 a10 a01 != N(s1)")
    check(z_scale(3, e_obj[4]) == z_add(z_N(t2_3, e_obj[4], 3), z_N(s2_3, e_obj[4], 3)), "K3 norm sum failed")

    s_Y0 = z_elem(3, 3, 0, [0, 0, 0, 1, 0, 0])
    s_X1 = z_elem(1, 1, 0, [0, 0, 0, 1, 0, 0])
    s_Y2 = z_elem(4, 4, 0, [0, 0, 0, 0, 0, 0, 1, 0])
    s_p3 = z_add(z_add(s_Y0, s_X1), s_Y2)
    check(z_mul(s_p3, s_p3) == p3_id, "s_p3^2 != p3_id")

    # Compute exact 5-dimensional center and all 5 primitive central idempotents
    k2_gens = [e_obj[0], e_obj[1], e_obj[2], a2_01, a2_10, a2_02, a2_20, a2_12, a2_21]
    k3_gens = [e_obj[3], e_obj[1], e_obj[4], a3_01, a3_10, a3_02, a3_20, a3_12, a3_21]
    cent_eqs = []
    for g in k2_gens + k3_gens + [s_p3]:
        diffs = [z_sub(z_mul({a: Fraction(1)}, g), z_mul(g, {a: Fraction(1)})) for a in range(74)]
        active = sorted({r for d in diffs for r in d.keys()})
        for r in active:
            cent_eqs.append([diffs[a].get(r, Fraction(0)) for a in range(74)])
    A_c, piv_c = rref_q(cent_eqs)
    free_c = [c for c in range(74) if c not in set(piv_c)]
    check(len(free_c) == 5, f"Center dimension = {len(free_c)} != 5")
    cent_basis = []
    for fc in free_c:
        el = {fc: Fraction(1)}
        for r_idx, pc in enumerate(piv_c):
            if A_c[r_idx][fc] != 0:
                el[pc] = -A_c[r_idx][fc]
        for a in range(74):
            check(z_mul(el, {a: Fraction(1)}) == z_mul({a: Fraction(1)}, el), "Center element failed commutation")
        cent_basis.append(el)

    probes = [
        ("S1_triv", z_mul(z_scale(Fraction(1, 3), z_N(t0_3, e_obj[3], 3)), z_scale(Fraction(1, 2), z_add(e_obj[3], s_Y0)))),
        ("S2_sign", z_mul(z_scale(Fraction(1, 3), z_N(t0_3, e_obj[3], 3)), z_scale(Fraction(1, 2), z_sub(e_obj[3], s_Y0)))),
        ("S3_std", z_sub(e_obj[1], z_scale(Fraction(1, 3), z_N(s1_3, e_obj[1], 3)))),
        ("S4_P2", z_scale(Fraction(1, 2), z_sub(e_obj[0], t0_2))),
        ("S5_P3", z_sub(e_obj[3], z_scale(Fraction(1, 3), z_N(t0_3, e_obj[3], 3)))),
    ]
    eig_mat = [[Fraction(0)] * 5 for _ in range(5)]
    for pi, (_, pr) in enumerate(probes):
        nz_k = next(iter(pr.keys()))
        for ci, cm in enumerate(cent_basis):
            prod = z_mul(cm, pr)
            lam = prod.get(nz_k, Fraction(0)) / pr[nz_k]
            check(prod == z_scale(lam, pr), "Central probe is not an eigenvector")
            eig_mat[pi][ci] = lam
    eig_inv = inv_q(eig_mat)
    e_sec: dict[str, dict] = {}
    expected_denoms = {"S1_triv": 6, "S2_sign": 6, "S3_std": 3, "S4_P2": 2, "S5_P3": 3}
    for pi, (pname, _) in enumerate(probes):
        el: dict[int, Fraction] = {}
        for ci in range(5):
            if eig_inv[ci][pi] != 0:
                el = z_add(el, z_scale(eig_inv[ci][pi], cent_basis[ci]))
        check(z_mul(el, el) == el, f"Primitive central idempotent {pname} not idempotent")
        check(z_denom(el) == expected_denoms[pname], f"Denom mismatch for {pname}: {z_denom(el)}")
        e_sec[pname] = el
    check(
        z_add(z_add(e_sec["S1_triv"], e_sec["S2_sign"]), z_add(z_add(e_sec["S3_std"], e_sec["S4_P2"]), e_sec["S5_P3"])) == one_L,
        "Primitive central idempotents do not sum to 1",
    )

    def subalg_z_basis(gens: list[dict]) -> list[dict]:
        vecs: list[list[Fraction]] = []
        els: list[dict] = []

        def add(el: dict) -> None:
            if not el:
                return
            v = to_v74(el)
            _, pivs = rref_q(vecs + [v])
            if len(pivs) > len(vecs):
                vecs.append(v)
                els.append(el)

        for g in gens:
            add(g)
        idx = 0
        while idx < len(els):
            cur = els[idx]
            for g in gens:
                add(z_mul(cur, g))
                add(z_mul(g, cur))
            idx += 1
        return els

    k2_els = subalg_z_basis(k2_gens)
    k3s_els = subalg_z_basis(k3_gens + [s_p3])
    check(len(k2_els) == 12 and len(k3s_els) == 40, f"Subring dims ({len(k2_els)}, {len(k3s_els)}) != (12, 40)")
    for el in k2_els + k3s_els:
        check(z_denom(el) == 1, "Subring basis element not integral")

    # Construct the 3 blocks at 1/3 and 2 blocks at 1/2
    e3_B1 = z_add(z_add(e_sec["S1_triv"], e_sec["S2_sign"]), e_sec["S4_P2"])
    e3_B2 = e_sec["S5_P3"]
    e3_B3 = e_sec["S3_std"]
    check(z_denom(e3_B1) == 3 and z_denom(e3_B2) == 3 and z_denom(e3_B3) == 3, "1/3 block idempotent denom != 3")

    u_Y0, v_Y0 = z_scale(Fraction(1, 3), z_mul(e3_B1, a3_01)), z_mul(a3_10, e3_B1)
    e_gal_Y0 = z_mul(z_mul(e3_B2, z_scale(-1, t0_3)), z_add(e_obj[3], s_Y0))
    Ns_Y0 = z_mul(e3_B2, z_add(e_obj[3], s_Y0))
    t0_3_sq = z_mul(t0_3, t0_3)
    b1_Y0 = z_scale(Fraction(1, 3), z_sub(e_obj[3], t0_3))
    b2_Y0 = z_scale(Fraction(1, 3), z_sub(t0_3_sq, t0_3))
    u_B2_Y0 = [Ns_Y0, z_mul(t0_3, Ns_Y0)]
    v_B2_Y0 = [z_mul(e_gal_Y0, b1_Y0), z_mul(e_gal_Y0, b2_Y0)]
    inv_1mw = z_scale(Fraction(1, 3), z_sub(e_obj[3], t0_3_sq))
    u_B2 = u_B2_Y0 + [z_mul(z_mul(a3_20, inv_1mw), u) for u in u_B2_Y0]
    v_B2 = v_B2_Y0 + [z_mul(v, a3_02) for v in v_B2_Y0]

    f_B3 = z_mul(e3_B3, e_obj[0])
    nz_f3 = next(iter(f_B3.keys()))
    u_B3, v_B3 = [f_B3], [f_B3]
    for j, deg in [(1, 0), (2, 1), (4, 1)]:
        Us, Uv = [], []
        for idx in block_indices[(j, 0, deg)]:
            m = z_mul(z_mul(e3_B3, {idx: Fraction(1)}), f_B3)
            if m:
                v = to_v74(m)
                _, pivs = rref_q(Uv + [v])
                if len(pivs) > len(Uv):
                    Uv.append(v)
                    Us.append(m)
        Vs, Vv = [], []
        for idx in block_indices[(0, j, deg)]:
            m = z_mul(z_mul(f_B3, {idx: Fraction(1)}), e3_B3)
            if m:
                v = to_v74(m)
                _, pivs = rref_q(Vv + [v])
                if len(pivs) > len(Vv):
                    Vv.append(v)
                    Vs.append(m)
        r = len(Us)
        check(r == len(Vs), "Block3_1/3 left/right Morita count mismatch")
        G = [[z_mul(Vs[a], Us[b]).get(nz_f3, Fraction(0)) / f_B3[nz_f3] for b in range(r)] for a in range(r)]
        Ginv = inv_q(G)
        for b in range(r):
            vd: dict[int, Fraction] = {}
            for a in range(r):
                if Ginv[b][a] != 0:
                    vd = z_add(vd, z_scale(Ginv[b][a], Vs[a]))
            u_B3.append(Us[b])
            v_B3.append(vd)

    e2_B1 = e_sec["S4_P2"]
    e2_B2 = z_add(z_add(e_sec["S1_triv"], e_sec["S2_sign"]), z_add(e_sec["S3_std"], e_sec["S5_P3"]))
    check(z_denom(e2_B1) == 2 and z_denom(e2_B2) == 2, "1/2 block idempotent denom != 2")
    f_B1p = z_mul(e2_B1, e_obj[0])
    u_B1p = [f_B1p, z_scale(Fraction(1, 2), z_mul(e2_B1, a2_20))]
    v_B1p = [f_B1p, z_mul(a2_02, e2_B1)]
    u_X0, v_X0 = z_scale(Fraction(1, 2), z_mul(e2_B2, a2_01)), z_mul(a2_10, e2_B2)
    u_X2, v_X2 = z_scale(Fraction(1, 2), z_mul(e2_B2, a2_21)), z_mul(a2_12, e2_B2)

    def check_cleared_morita_block(name: str, e_B: dict, f_cor: dict, pairs_uv: list[tuple[dict, dict]], corner_basis: list[dict], p_inv: int) -> tuple:
        s: dict[int, Fraction] = {}
        for u, v in pairs_uv:
            check(z_mul(u, f_cor) == u and z_mul(f_cor, v) == v, f"{name}: pair not supported on corner")
            s = z_add(s, z_mul(u, v))
        check(s == e_B, f"{name}: sum u_a v_a != e_B")
        d1 = 1
        for u, v in pairs_uv:
            d1 = math.lcm(d1, z_denom(u), z_denom(v))
        t = d1
        while t % p_inv == 0:
            t //= p_inv
        check(t == 1, f"{name}: d1={d1} not a power of {p_inv}")
        UV_int = [(z_scale(d1, u), z_scale(d1, v)) for u, v in pairs_uv]
        s_int: dict[int, Fraction] = {}
        for U, V in UV_int:
            check(z_denom(U) == 1 and z_denom(V) == 1, f"{name}: cleared U/V not integral")
            s_int = z_add(s_int, z_mul(U, V))
        check(s_int == z_scale(d1 * d1, e_B) and z_denom(s_int) == 1, f"{name}: sum U_a V_a != d1^2 e_B")
        for k in range(74):
            bk = {k: Fraction(1)}
            for U, V in UV_int:
                check(z_mul(z_mul(V, bk), s_int) == z_scale(d1 * d1, z_mul(V, bk)), f"{name}: right block id failed")
                check(z_mul(z_mul(s_int, bk), U) == z_scale(d1 * d1, z_mul(bk, U)), f"{name}: left block id failed")
        proj_c: list[list[Fraction]] = []
        proj_orig: list[dict] = []
        for c_el in corner_basis:
            pc = z_mul(f_cor, c_el)
            if not pc:
                continue
            v = to_v74(pc)
            _, pivs = rref_q(proj_c + [v])
            if len(pivs) > len(proj_c):
                proj_c.append(v)
                proj_orig.append(c_el)
        _, piv_c = rref_q(proj_c)
        C_sq = [[proj_c[j][col] for j in range(len(proj_c))] for col in piv_c]
        C_inv = inv_q(C_sq)
        d2 = 1
        for k in range(74):
            bk = {k: Fraction(1)}
            for Ua, Va in UV_int:
                for Ub, Vb in UV_int:
                    x = z_mul(z_mul(Va, bk), Ub)
                    if not x:
                        continue
                    vx = to_v74(x)
                    vr = [vx[col] for col in piv_c]
                    cfs = [sum(C_inv[i][j] * vr[j] for j in range(len(proj_c))) for i in range(len(proj_c))]
                    for coord in range(74):
                        check(sum(cfs[j] * proj_c[j][coord] for j in range(len(proj_c))) == vx[coord], f"{name}: not in corner span")
                    for cf in cfs:
                        d2 = math.lcm(d2, cf.denominator)
        t2 = d2
        while t2 % p_inv == 0:
            t2 //= p_inv
        check(t2 == 1, f"{name}: d2={d2} not a power of {p_inv}")
        for k in range(0, 74, 5):
            bk = {k: Fraction(1)}
            for Ua, Va in UV_int:
                for Ub, Vb in UV_int:
                    x = z_mul(z_mul(Va, bk), Ub)
                    if not x:
                        continue
                    vx = to_v74(x)
                    vr = [vx[col] for col in piv_c]
                    cfs = [sum(C_inv[i][j] * vr[j] for j in range(len(proj_c))) for i in range(len(proj_c))]
                    c_ab: dict[int, Fraction] = {}
                    for cf, orig in zip(cfs, proj_orig):
                        if cf != 0:
                            c_ab = z_add(c_ab, z_scale(d2 * cf, orig))
                    check(z_denom(c_ab) == 1, f"{name}: c_ab not integral")
                    check(z_mul(Ua, c_ab) == z_scale(d2, z_mul(Ua, x)), f"{name}: left integral identity failed")
                    check(z_mul(c_ab, Vb) == z_scale(d2, z_mul(x, Vb)), f"{name}: right integral identity failed")
        tot_mult = (d1 ** 4) * d2
        return (UV_int, d1, d2, tot_mult)

    b1_3 = check_cleared_morita_block("Block1_1/3", e3_B1, z_mul(e3_B1, p2_id), [(z_mul(e3_B1, p2_id), z_mul(e3_B1, p2_id)), (u_Y0, v_Y0)], k2_els, 3)
    b2_3 = check_cleared_morita_block("Block2_1/3", e3_B2, e_gal_Y0, list(zip(u_B2, v_B2)), [one_L], 3)
    b3_3 = check_cleared_morita_block("Block3_1/3", e3_B3, f_B3, list(zip(u_B3, v_B3)), [one_L], 3)
    b1_2 = check_cleared_morita_block("Block1'_1/2", e2_B1, f_B1p, list(zip(u_B1p, v_B1p)), [one_L], 2)
    b2_2 = check_cleared_morita_block("Block2'_1/2", e2_B2, z_mul(e2_B2, p3_id), [(z_mul(e2_B2, p3_id), z_mul(e2_B2, p3_id)), (u_X0, v_X0), (u_X2, v_X2)], k3s_els, 2)

    # Fast exact matrix-based live Z/36Z-torsion extension splitting test (both 2^2 and 3^2 torsion)!
    # Use M = Lambda*(e_X0 + e_Y0) and N = (Lambda*(e_X0 + e_Y0))/36 so ALL FIVE blocks are simultaneously active!
    MOD = 36
    M_idxs = [idx for idx, (_, j, _, _, _) in enumerate(yoneda_basis) if j in (0, 3)]
    N_idxs = [idx for idx, (_, j, _, _, _) in enumerate(yoneda_basis) if j in (0, 3)]
    dimM, dimN = len(M_idxs), len(N_idxs)
    M_pos = {idx: p for p, idx in enumerate(M_idxs)}
    N_pos = {idx: p for p, idx in enumerate(N_idxs)}
    M_degs = [yoneda_basis[idx][2] for idx in M_idxs]
    N_degs = [yoneda_basis[idx][2] for idx in N_idxs]

    def mat_act_M(r_dict: dict) -> list[list[int]]:
        A = mat_zero(dimM, dimM)
        for a, va in r_dict.items():
            vi = int(va)
            for p, midx in enumerate(M_idxs):
                terms = struct_const.get((a, midx))
                if terms:
                    for c, vc in terms:
                        A[M_pos[c]][p] += vi * vc
        return A

    def mat_act_N_mod(r_dict: dict) -> list[list[int]]:
        A = mat_zero(dimN, dimN)
        for a, va in r_dict.items():
            vi = int(va)
            for p, nidx in enumerate(N_idxs):
                terms = struct_const.get((a, nidx))
                if terms:
                    for c, vc in terms:
                        A[N_pos[c]][p] = (A[N_pos[c]][p] + vi * vc) % MOD
        return A

    rng = random.Random(2026)

    def rand_deg0() -> list[list[int]]:
        return [[rng.randrange(MOD) if M_degs[c] == N_degs[r] else 0 for c in range(dimM)] for r in range(dimN)]

    H_twist = rand_deg0()

    def mm_mod(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
        r, k, c = len(A), len(A[0]), len(B[0])
        return [[sum(A[i][t] * B[t][j] for t in range(k)) % MOD for j in range(c)] for i in range(r)]

    def add_mod(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
        return [[(A[i][j] + B[i][j]) % MOD for j in range(len(A[0]))] for i in range(len(A))]

    def scale_mod(s: int, A: list[list[int]]) -> list[list[int]]:
        return [[(s * x) % MOD for x in row] for row in A]

    # Action of r on a section map m |-> (c*m, G*m mod MOD) inside the twisted extension E:
    #   r * (c*m, G*m) = (c * M(r)*m, (N(r)*G + c*(N(r)*H - H*M(r))) * m mod MOD)!
    def act_section(r_dict: dict, sec: tuple[list[list[int]], list[list[int]]]) -> tuple[list[list[int]], list[list[int]]]:
        C_m, G_n = sec
        Mr = mat_act_M(r_dict)
        Nr = mat_act_N_mod(r_dict)
        new_C = mat_mul(Mr, C_m)
        t1 = mm_mod(Nr, G_n)
        NrH = mm_mod(Nr, H_twist)
        HMr = mm_mod(H_twist, Mr)
        diff = [[(NrH[i][j] - HMr[i][j]) % MOD for j in range(dimM)] for i in range(dimN)]
        t2 = mm_mod(diff, C_m)
        return (new_C, add_mod(t1, t2))

    def comp_right(sec: tuple[list[list[int]], list[list[int]]], r_dict: dict) -> tuple[list[list[int]], list[list[int]]]:
        Mr = mat_act_M(r_dict)
        return (mat_mul(sec[0], Mr), mm_mod(sec[1], Mr))

    def add_sec(s1: tuple, s2: tuple) -> tuple:
        return (mat_add(s1[0], s2[0]), add_mod(s1[1], s2[1]))

    def scale_sec(k: int, s1: tuple) -> tuple:
        return (mat_scale(k, s1[0]), scale_mod(k, s1[1]))

    negH = scale_mod(-1, H_twist)
    R0 = rand_deg0()
    sec_0 = (mat_eye(dimM), add_mod(negH, R0))

    # Construct genuinely non-zero K_2-central (non-Lambda_{S_3}-central) and K_3-central (anti-commuting with s_p3)
    # perturbations so BOTH sec_2 and sec_3 genuinely differ from -H on their own corners!
    z_triv2 = z_add(z_add(e_obj[0], t0_2), z_add(e_obj[1], s1_2))
    z_s1_2 = z_add(z_sub(e_obj[1], s1_2), z_sub(e_obj[2], s2_2))
    z_k2_pert = z_add(z_triv2, z_scale(3, z_s1_2))
    for g_el in k2_gens:
        check(z_mul(z_k2_pert, g_el) == z_mul(g_el, z_k2_pert), "z_k2_pert not central in K_2")
    check(z_mul(z_k2_pert, a3_01) != z_mul(a3_01, z_k2_pert), "z_k2_pert accidentally central in Lambda_{S_3}")
    Mz_k2_pert = mat_act_N_mod(z_k2_pert)
    check(any(any(x != 0 for x in row) for row in Mz_k2_pert), "Mz_k2_pert vanished on N")

    # z_k3_sym = N(t0_3) + N(s1_3) is central in K_3, COMMUTES with s_p3 (so it SURVIVES W_0-averaging!),
    # and is NOT central in Lambda_{S_3}; z_anti is central in K_3 and anti-commutes with s_p3.
    z_k3_sym = z_add(z_N(t0_3, e_obj[3], 3), z_N(s1_3, e_obj[1], 3))
    for g_el in k3_gens:
        check(z_mul(z_k3_sym, g_el) == z_mul(g_el, z_k3_sym), "z_k3_sym not central in K_3")
    check(z_mul(z_mul(s_p3, z_k3_sym), s_p3) == z_k3_sym, "z_k3_sym does not commute with s_p3")
    check(z_mul(z_k3_sym, a2_01) != z_mul(a2_01, z_k3_sym), "z_k3_sym accidentally central in Lambda_{S_3}")
    Mz_k3_sym = mat_act_N_mod(z_k3_sym)
    check(any(any(x != 0 for x in row) for row in Mz_k3_sym), "Mz_k3_sym vanished on N")

    z_anti = z_add(
        z_add(z_sub(t0_3, z_mul(t0_3, t0_3)), z_sub(s1_3, z_mul(s1_3, s1_3))),
        z_add(z_sub(t2_3, z_mul(t2_3, t2_3)), z_sub(s2_3, z_mul(s2_3, s2_3))),
    )
    for g_el in k3_gens:
        check(z_mul(z_anti, g_el) == z_mul(g_el, z_anti), "z_anti not central in K_3")
    check(z_mul(z_mul(s_p3, z_anti), s_p3) == z_scale(-1, z_anti), "z_anti does not anti-commute with s_p3")
    Mz_anti = mat_act_N_mod(z_anti)
    check(any(any(x != 0 for x in row) for row in Mz_anti), "Mz_anti vanished on N")

    R2 = rand_deg0()
    M_in_p2 = [yoneda_basis[idx][0] in (0, 1, 2) for idx in M_idxs]
    N_in_p2 = [yoneda_basis[idx][0] in (0, 1, 2) for idx in N_idxs]
    for r in range(dimN):
        for c in range(dimM):
            if M_in_p2[c] or N_in_p2[r]:
                R2[r][c] = 0
    sec_2 = (mat_eye(dimM), add_mod(add_mod(negH, R2), Mz_k2_pert))

    R3 = rand_deg0()
    M_in_p3 = [yoneda_basis[idx][0] in (3, 1, 4) for idx in M_idxs]
    N_in_p3 = [yoneda_basis[idx][0] in (3, 1, 4) for idx in N_idxs]
    for r in range(dimN):
        for c in range(dimM):
            if M_in_p3[c] or N_in_p3[r]:
                R3[r][c] = 0
    sec_3 = (mat_eye(dimM), add_mod(add_mod(add_mod(negH, R3), Mz_k3_sym), Mz_anti))

    def is_lambda_linear_sec(sec: tuple) -> bool:
        for k in range(74):
            bk = {k: Fraction(1)}
            if act_section(bk, sec) != comp_right(sec, bk):
                return False
        return True

    check(not is_lambda_linear_sec(sec_0), "sec_0 accidentally Lambda-linear")
    check(not is_lambda_linear_sec(sec_2), "sec_2 accidentally Lambda-linear")
    check(not is_lambda_linear_sec(sec_3), "sec_3 accidentally Lambda-linear")

    # Verify sec_2 is strictly K_2-linear on p2*M (and genuinely differs from -H on p2*M)
    # and sec_3 is strictly K_3-linear on p3*M (and genuinely differs from -H on p3*M).
    Mp2_mod = mat_act_N_mod(p2_id)
    Mp3_mod = mat_act_N_mod(p3_id)
    check(mm_mod(sec_2[1], Mp2_mod) != mm_mod(negH, Mp2_mod), "sec_2 accidentally equals -H on p2*M")
    check(mm_mod(sec_3[1], Mp3_mod) != mm_mod(negH, Mp3_mod), "sec_3 accidentally equals -H on p3*M")
    for g_el in k2_els:
        check(act_section(g_el, comp_right(sec_2, p2_id)) == comp_right(sec_2, z_mul(g_el, p2_id)), "sec_2 not K_2-linear")
    for g_el in k3_gens:
        check(act_section(g_el, comp_right(sec_3, p3_id)) == comp_right(sec_3, z_mul(g_el, p3_id)), "sec_3 not K_3-linear")

    def morita_sec(blk: tuple, sec_corner: tuple, include_K: bool = True) -> tuple:
        UV_int, d1, d2, _ = blk
        acc = (mat_zero(dimM, dimM), mat_zero(dimN, dimM))
        for U, V in UV_int:
            term = act_section(U, comp_right(sec_corner, V))
            acc = add_sec(acc, term)
        return scale_sec(d1 * d1 * d2, acc) if include_K else acc

    N3 = math.lcm(b1_3[3], b2_3[3], b3_3[3])
    gamma_at_3 = add_sec(
        add_sec(scale_sec(N3 // b1_3[3], morita_sec(b1_3, sec_2)), scale_sec(N3 // b2_3[3], morita_sec(b2_3, sec_0))),
        scale_sec(N3 // b3_3[3], morita_sec(b3_3, sec_0)),
    )
    sec_3_avg = add_sec(sec_3, act_section(s_p3, comp_right(sec_3, s_p3)))
    # Verify that AFTER W_0-averaging, sec_3_avg STILL genuinely differs from 2*(-H) on p3*M and is NOT Lambda-linear!
    check(
        mm_mod(sec_3_avg[1], Mp3_mod) != mm_mod(scale_mod(2, negH), Mp3_mod),
        "sec_3_avg collapsed to 2*(-H) on p3*M",
    )
    check(not is_lambda_linear_sec(sec_3_avg), "sec_3_avg accidentally Lambda-linear")
    N2 = math.lcm(b1_2[3], 2 * b2_2[3])
    gamma_at_2 = add_sec(
        scale_sec(N2 // b1_2[3], morita_sec(b1_2, sec_0)),
        scale_sec(N2 // (2 * b2_2[3]), morita_sec(b2_2, sec_3_avg)),
    )
    check(is_lambda_linear_sec(gamma_at_3), "gamma_at_3 failed strict Lambda-linearity on Z/36Z torsion")
    check(is_lambda_linear_sec(gamma_at_2), "gamma_at_2 failed strict Lambda-linearity on Z/36Z torsion")
    check(gamma_at_3[0] == mat_scale(N3, mat_eye(dimM)), "gamma_at_3 beta-factor mismatch")
    check(gamma_at_2[0] == mat_scale(N2, mat_eye(dimM)), "gamma_at_2 beta-factor mismatch")

    def egcd(a: int, b: int) -> tuple[int, int, int]:
        if b == 0:
            return (a, 1, 0)
        g, x, y = egcd(b, a % b)
        return (g, y, x - (a // b) * y)

    g_bez, u_bez, v_bez = egcd(N3, N2)
    check(g_bez == 1 and u_bez * N3 + v_bez * N2 == 1, "Bezout identity failed")
    gamma_final = add_sec(scale_sec(u_bez, gamma_at_3), scale_sec(v_bez, gamma_at_2))
    check(is_lambda_linear_sec(gamma_final), "gamma_final failed strict Lambda-linearity on Z/36Z torsion")
    check(gamma_final[0] == mat_eye(dimM), "gamma_final is not a section of beta")

    # Negative controls on live Z/36Z torsion:
    # (A) Using non-K_2-linear sec_0 in Block1_1/3 must FAIL Lambda_{S_3}-linearity.
    gamma_at_3_bad_k2 = add_sec(
        add_sec(scale_sec(N3 // b1_3[3], morita_sec(b1_3, sec_0)), scale_sec(N3 // b2_3[3], morita_sec(b2_3, sec_0))),
        scale_sec(N3 // b3_3[3], morita_sec(b3_3, sec_0)),
    )
    check(not is_lambda_linear_sec(gamma_at_3_bad_k2), "Negative control A failed: non-K_2-linear sec_0 in Block1 unexpectedly worked")
    # (B) Using non-K_3-linear sec_0 in Block2'_1/2 (even after s_p3-averaging) must FAIL Lambda_{S_3}-linearity.
    sec_0_avg = add_sec(sec_0, act_section(s_p3, comp_right(sec_0, s_p3)))
    gamma_at_2_bad_k3 = add_sec(
        scale_sec(N2 // b1_2[3], morita_sec(b1_2, sec_0)),
        scale_sec(N2 // (2 * b2_2[3]), morita_sec(b2_2, sec_0_avg)),
    )
    check(not is_lambda_linear_sec(gamma_at_2_bad_k3), "Negative control B failed: non-K_3-linear sec_0 in Block2' unexpectedly worked")
    # (C) Without W_0-averaging (s_p3-averaging), the strictly K_3-linear sec_3 (perturbed by z_anti) MUST FAIL Lambda_{S_3}-linearity!
    gamma_at_2_no_avg = add_sec(
        scale_sec(N2 // b1_2[3], morita_sec(b1_2, sec_0)),
        scale_sec(N2 // b2_2[3], morita_sec(b2_2, sec_3)),
    )
    check(not is_lambda_linear_sec(gamma_at_2_no_avg), "Negative control C failed: un-averaged K_3 section unexpectedly stayed Lambda-linear")

    print(
        f"  PASS Suite 2: Lambda_{{S_3}} (74-dim, 914 products, Yoneda |det|=1 on all 50 blocks, "
        f"Bezout {u_bez}*{N3} + {v_bez}*{N2} = 1 on live Z/{MOD}Z torsion) verified."
    )
    return {"N3": N3, "N2": N2, "u_bez": u_bez, "v_bez": v_bez}


# ==============================================================================
# SUITE 3: Holder splitting, normal idempotent e_Q, and rho_perm across 13 groups
# ==============================================================================

def prime_factors(n: int) -> list[int]:
    res = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            res.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        res.append(n)
    return res


def is_squarefree(n: int) -> bool:
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def make_metacyclic(m: int, n: int, r: int) -> tuple[list[tuple[int, int]], dict]:
    """Construct G = Z/m rtimes_r Z/n with b a b^{-1} = a^r."""
    check(pow(r, n, m) == 1 and math.gcd(r, m) == 1, f"Invalid metacyclic parameters ({m},{n},{r})")
    elems = [(a, b) for a in range(m) for b in range(n)]
    r_pows = [pow(r, b, m) for b in range(n)]

    def mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] + r_pows[x[1]] * y[0]) % m, (x[1] + y[1]) % n)

    def inv(x: tuple[int, int]) -> tuple[int, int]:
        bi = (-x[1]) % n
        return ((-r_pows[bi] * x[0]) % m, bi)

    return elems, {"mul": mul, "inv": inv, "id": (0, 0)}


def elem_order(g, op: dict) -> int:
    cur = g
    k = 1
    while cur != op["id"]:
        cur = op["mul"](cur, g)
        k += 1
    return k


def cyclic_subgroup(g, op: dict) -> frozenset:
    res = set()
    cur = op["id"]
    while cur not in res:
        res.add(cur)
        cur = op["mul"](cur, g)
    return frozenset(res)


def conj(g, x, op: dict):
    return op["mul"](op["mul"](g, x), op["inv"](g))


def verify_group_pillars(name: str, elems: list, op: dict) -> tuple[int, int]:
    G_set = frozenset(elems)
    order = len(elems)
    check(is_squarefree(order), f"{name}: order {order} not square-free")
    primes = prime_factors(order)

    # All cyclic subgroups up to conjugacy
    cyc_subs = {cyclic_subgroup(g, op) for g in elems}
    conj_classes_sub: list[frozenset] = []
    seen_subs: set[frozenset] = set()
    for H in sorted(cyc_subs, key=lambda s: len(s)):
        if H in seen_subs:
            continue
        conj_classes_sub.append(H)
        for g in elems:
            seen_subs.add(frozenset(conj(g, h, op) for h in H))

    case1_cnt = 0
    case2_cnt = 0
    for p in primes:
        for K in conj_classes_sub:
            if len(K) % p == 0:
                continue
            # Normalizer N = N_G(K) and centralizer C = C_G(K)
            N = frozenset(g for g in elems if all(conj(g, k, op) in K for k in K))
            C = frozenset(g for g in elems if all(conj(g, k, op) == k for k in K))
            if len(C) % p != 0:
                case1_cnt += 1
                # Verify Case I: if p | |N/K|, Sylow p-subgroup of N/K acts faithfully on K
                if (len(N) // len(K)) % p == 0:
                    g_p = next(g for g in N if elem_order(g, op) == p)
                    check(any(conj(g_p, k, op) != k for k in K), f"{name}: Case I Sylow p acts trivially on K")
                continue

            case2_cnt += 1
            # Case II: pick P_K <= C of order p, H_K = K * P_K, N_0 = N_N(H_K)
            g_p = next(g for g in C if elem_order(g, op) == p)
            P_K = cyclic_subgroup(g_p, op)
            H_K = frozenset(op["mul"](k, u) for k in K for u in P_K)
            N0 = frozenset(g for g in N if all(conj(g, h, op) in H_K for h in H_K))
            # Construct A_1 = unique cyclic normal Hall complement inside C_0 = {c in C : gcd(ord(c), |K|) = 1}
            C0 = frozenset(g for g in C if math.gcd(elem_order(g, op), len(K)) == 1)
            # Commutator subgroup A_0 = [C0, C0]
            A0_gens = {
                op["mul"](op["mul"](x, y), op["mul"](op["inv"](x), op["inv"](y))) for x in C0 for y in C0
            }
            # Close A0 under multiplication
            A0 = set(A0_gens) | {op["id"]}
            changed = True
            while changed:
                changed = False
                for x in list(A0):
                    for y in list(A0_gens):
                        z = op["mul"](x, y)
                        if z not in A0:
                            A0.add(z)
                            changed = True
            A0_f = frozenset(A0)
            if len(A0_f) % p == 0:
                A1 = frozenset({op["id"]})
            else:
                # Partition prime-order subgroups of A0 by whether P_K acts nontrivially
                A1_set = {op["id"]}
                for q in prime_factors(len(A0_f)):
                    g_q = next(g for g in A0_f if elem_order(g, op) == q)
                    if conj(g_p, g_q, op) != g_q:
                        Q = cyclic_subgroup(g_q, op)
                        A1_set = {op["mul"](x, y) for x in A1_set for y in Q}
                A1 = frozenset(A1_set)

            # Verify ALL assertions of Lemma 4.1!
            check(A1 <= C and A1.intersection(K) == {op["id"]}, f"{name}: A_1 not in C or intersects K")
            check(all(conj(n, a, op) in A1 for n in N for a in A1), f"{name}: A_1 not normal in N")
            check(any(len(cyclic_subgroup(a, op)) == len(A1) for a in A1), f"{name}: A_1 not cyclic")
            check(all(conj(g_p, a, op) != a for a in A1 if a != op["id"]), f"{name}: P_K not FPF on A_1\\{{1}}")
            check(A1.intersection(N0) == {op["id"]}, f"{name}: A_1 cap N_0 != {{1}}")
            check(len(A1) * len(N0) == len(N), f"{name}: |A_1|*|N_0| != |N|")

            # Verify Lemma 3.4(1) for every prime q | |A_1|!
            for q in prime_factors(len(A1)):
                g_q = next(a for a in A1 if elem_order(a, op) == q)
                Q = cyclic_subgroup(g_q, op)
                C_Q = frozenset(n for n in N if conj(n, g_q, op) == g_q)
                d_Q = len(N) // len(C_Q)
                check((q - 1) % d_Q == 0, f"{name}: d_Q does not divide q-1")
                # Complement M_Q = (A_1 / Q) rtimes N_0
                A1_no_q = frozenset(a for a in A1 if elem_order(a, op) % q != 0)
                M_Q = frozenset(op["mul"](a, n0) for a in A1_no_q for n0 in N0)
                check(len(M_Q) * q == len(N), f"{name}: |M_Q|*q != |N|")
                for g in N:
                    # Compute exact character values of ind_{C_Q}^N(1) and ind_{M_Q}^N(1)
                    chi_CQ = len(N) // len(C_Q) if g in C_Q else 0
                    # Fixed points of g on N/M_Q = {x M_Q : g x M_Q = x M_Q} = (1/|M_Q|) * |{x in N : x^{-1} g x in M_Q}|
                    cnt_MQ = sum(1 for x in N if conj(op["inv"](x), g, op) in M_Q) // len(M_Q)
                    val_q = ((q - 1) // d_Q) * chi_CQ - cnt_MQ + 1
                    expected = q if (elem_order(g, op) % q == 0) else 0
                    check(val_q == expected, f"{name}: e_Q character mismatch at q={q}, g={g}: {val_q} vs {expected}")

            # Verify Lemma 3.4(2) & Lemma 3.4(3):
            if len(A1) > 1:
                # Build exact quotient projection pi: N -> N0 (unique decomposition g = a * n0, a in A1, n0 in N0)
                pi_map: dict[tuple[int, int], tuple[int, int]] = {}
                for a in A1:
                    for n0 in N0:
                        pi_map[op["mul"](a, n0)] = n0
                check(len(pi_map) == len(N), f"{name}: A_1 * N_0 did not biject onto N")
                # Lemma 3.4(2): (a) every n0 in N0 has gcd(ord(n0), |A_1|) = 1 (so res o Psi = id);
                #               (b) every g in N with gcd(ord(g), |A_1|) = 1 is A_1-conjugate to pi(g) in N0
                #                   (so chi(g) = chi(pi(g)) for every class function, giving Psi o res = id)!
                for n0 in N0:
                    check(math.gcd(elem_order(n0, op), len(A1)) == 1, f"{name}: N_0 element shares factor with |A_1|")
                for g in N:
                    if math.gcd(elem_order(g, op), len(A1)) == 1:
                        pg = pi_map[g]
                        check(
                            any(conj(a, g, op) == pg for a in A1),
                            f"{name}: Lemma 3.4(2) conjugacy failed for g={g}, pi(g)={pg}",
                        )
                        # Lemma 3.4(3): chi_{rho_perm}(g) divides |A_1|!
                        chi_perm = sum(1 for x in N if conj(op["inv"](x), g, op) in N0) // len(N0)
                        check(chi_perm >= 1 and len(A1) % chi_perm == 0, f"{name}: rho_perm char {chi_perm} does not divide |A_1|={len(A1)}")
    return case1_cnt, case2_cnt


def verify_suite_3_squarefree_groups() -> None:
    print("[Suite 3] Verifying Lemmas 4.1 & 3.4 across 13 non-abelian square-free groups (orders 6..273)...")
    groups = [
        ("S3", 3, 2, 2),
        ("D10", 5, 2, 4),
        ("D14", 7, 2, 6),
        ("F21", 7, 3, 2),
        ("D30", 15, 2, 14),
        ("D10xC3", 15, 2, 4),
        ("C7_rtimes_C6", 7, 6, 3),
        ("F21xC2", 7, 6, 2),
        ("F39", 13, 3, 3),
        ("C13_rtimes_C6", 13, 6, 4),
        ("C35_rtimes_C6_partial", 35, 6, 9),   # order 210: 3 acts on 7 (9=2 mod 7), 2 acts on 5 (9=4 mod 5)
        ("C35_rtimes_C3", 35, 3, 16),          # order 105: 3 acts on 7, trivial on 5
        ("C91_rtimes_C3", 91, 3, 16),          # order 273: 3 acts on both 7 and 13
    ]
    tot_c1 = tot_c2 = 0
    for name, m, n, r in groups:
        elems, op = make_metacyclic(m, n, r)
        c1, c2 = verify_group_pillars(name, elems, op)
        tot_c1 += c1
        tot_c2 += c2
    print(f"  PASS Suite 3: All 13 non-abelian square-free groups verified ({tot_c1} Case I + {tot_c2} Case II pairs).")


# ==============================================================================
# SUITE 4: Closed-form Cyclotomic Galois Descent (Lemma 3.3) in FULL Z[zeta_d] rtimes P
# ==============================================================================

def cyclotomic_poly(d: int) -> list[int]:
    """Compute exact monic cyclotomic polynomial Phi_d(x) in Z[x] (low-to-high coefficients)."""
    def poly_div(num: list[int], den: list[int]) -> list[int]:
        num = list(num)
        dn = len(den) - 1
        while len(num) - 1 >= dn:
            c = num[-1]
            check(c % den[-1] == 0, "Exact polynomial division failed")
            q_coeff = c // den[-1]
            shift = len(num) - 1 - dn
            for i in range(dn + 1):
                num[shift + i] -= q_coeff * den[i]
            while num and num[-1] == 0:
                num.pop()
            if shift == 0:
                break
        return num

    def poly_quot(num: list[int], den: list[int]) -> list[int]:
        rem = list(num)
        dn = len(den) - 1
        q = [0] * (len(num) - dn)
        for shift in range(len(num) - 1 - dn, -1, -1):
            c = rem[shift + dn]
            check(c % den[-1] == 0, "Non-integral quotient in Phi_d")
            qc = c // den[-1]
            q[shift] = qc
            for i in range(dn + 1):
                rem[shift + i] -= qc * den[i]
        check(all(x == 0 for x in rem), "Nonzero remainder in Phi_d")
        return q

    polys: dict[int, list[int]] = {}
    divs = [k for k in range(1, d + 1) if d % k == 0]
    for k in divs:
        p = [-1] + [0] * (k - 1) + [1]  # x^k - 1
        for m in divs:
            if m < k and k % m == 0:
                p = poly_quot(p, polys[m])
        polys[k] = p
    return polys[d]


def verify_suite_4_cyclotomic_galois() -> None:
    print("[Suite 4] Verifying Lemma 3.3 in FULL composite ring Z[zeta_d] rtimes P across 42 pairs (d, r, p)...")
    tested = 0
    for d in [3, 5, 7, 11, 13, 15, 21, 35, 91, 105]:
        phi_poly = cyclotomic_poly(d)
        deg = len(phi_poly) - 1  # phi(d)
        # Precompute exact reduction of zeta_d^k mod Phi_d(x) for 0 <= k < d
        zpow_table: list[list[int]] = []
        cur = [0] * deg
        cur[0] = 1
        for _ in range(d):
            zpow_table.append(cur)
            nxt = [0] + cur[:-1]
            lead = cur[-1]
            if lead != 0:
                for i in range(deg):
                    nxt[i] -= lead * phi_poly[i]
            cur = nxt
        check(cur == zpow_table[0], f"zeta_{d}^{d} != 1 mod Phi_{d}")

        def zpow_d(k: int) -> list[int]:
            return zpow_table[k % d]

        def vadd(u: list[int], v: list[int]) -> list[int]:
            return [a + b for a, b in zip(u, v)]

        def vsub(u: list[int], v: list[int]) -> list[int]:
            return [a - b for a, b in zip(u, v)]

        def vmul(u: list[int], v: list[int]) -> list[int]:
            # Polynomial multiply then reduce mod Phi_d(x)
            prod = [0] * (2 * deg - 1)
            for i, ui in enumerate(u):
                if ui == 0:
                    continue
                for j, vj in enumerate(v):
                    if vj != 0:
                        prod[i + j] += ui * vj
            for idx in range(2 * deg - 2, deg - 1, -1):
                c = prod[idx]
                if c != 0:
                    shift = idx - deg
                    for i in range(deg):
                        prod[shift + i] -= c * phi_poly[i]
            return prod[:deg]

        def gact(g_exp: int, u: list[int]) -> list[int]:
            res = [0] * deg
            for i, ui in enumerate(u):
                if ui != 0:
                    pi = zpow_table[(i * g_exp) % d]
                    for k in range(deg):
                        res[k] += ui * pi[k]
            return res

        one_v = zpow_table[0]
        zero_v = [0] * deg

        for r in range(2, d):
            if math.gcd(r, d) != 1:
                continue
            ord_r = 1
            cur_r = r % d
            while cur_r != 1:
                cur_r = (cur_r * r) % d
                ord_r += 1
            if ord_r > 1 and prime_factors(ord_r) == [ord_r] and d % ord_r != 0:
                p = ord_r
                q = next(qq for qq in prime_factors(d) if r % qq != 1)
                step_q = d // q  # zeta_q = zeta_d^(d/q) inside full Z[zeta_d]!

                # 1. Integral c = -sum_{j in R_q} zeta_q^j in Z[zeta_d] with Tr_P(c) = 1
                seen: set[int] = set()
                reps: list[int] = []
                for j in range(1, q):
                    if j not in seen:
                        reps.append(j)
                        for k in range(p):
                            seen.add((j * pow(r, k, q)) % q)
                c_int = zero_v
                for j in reps:
                    c_int = vsub(c_int, zpow_d(j * step_q))
                tr_c = zero_v
                for k in range(p):
                    tr_c = vadd(tr_c, gact(pow(r, k, d), c_int))
                check(tr_c == one_v, f"Tr_P(c) != 1 in Z[zeta_{d}] for (d={d}, r={r}, p={p}, q={q})")

                # 2. Full twisted group ring Z[zeta_d] rtimes P
                def sr_mul(X: dict[int, list[int]], Y: dict[int, list[int]]) -> dict[int, list[int]]:
                    out = {k: [0] * deg for k in range(p)}
                    # Fast path when Y = {k: v_const for all k in range(p)} (e.g., N_P, e_id, U_j):
                    # every output slot k12 gets the identical sum sum_{k1} v1 * g1(v_const).
                    if len(Y) == p and all(Y[k] == Y[0] for k in range(1, p)):
                        y0 = Y[0]
                        if not any(y0):
                            return out
                        acc = [0] * deg
                        for k1, v1 in X.items():
                            if not any(v1):
                                continue
                            g1 = pow(r, k1, d)
                            acc = vadd(acc, vmul(v1, gact(g1, y0)))
                        return {k: list(acc) for k in range(p)}
                    for k1, v1 in X.items():
                        if not any(v1):
                            continue
                        g1 = pow(r, k1, d)
                        for k2, v2 in Y.items():
                            if not any(v2):
                                continue
                            prod = vmul(v1, gact(g1, v2))
                            k12 = (k1 + k2) % p
                            out[k12] = vadd(out[k12], prod)
                    return out

                N_P = {k: one_v for k in range(p)}
                e_id = sr_mul({0: c_int}, N_P)
                check(sr_mul(e_id, e_id) == e_id, f"e^2 != e in Z[zeta_{d}] rtimes P for (d={d}, r={r}, p={p})")
                check(sr_mul(N_P, e_id) == N_P, f"N_P * e != N_P in Z[zeta_{d}] rtimes P")
                U_list = [sr_mul({0: zpow_d(j * step_q)}, N_P) for j in range(1, q)]
                V_list = [sr_mul(e_id, {0: vsub(zpow_d(-j * step_q), one_v)}) for j in range(1, q)]
                tot_UV = {k: [0] * deg for k in range(p)}
                for Uj, Vj in zip(U_list, V_list):
                    check(sr_mul(Uj, e_id) == Uj and sr_mul(e_id, Vj) == Vj, "U_j/V_j not supported on e")
                    prod = sr_mul(Uj, Vj)
                    for k in range(p):
                        tot_UV[k] = vadd(tot_UV[k], prod[k])
                expected_q = {k: ([q] + [0] * (deg - 1) if k == 0 else zero_v) for k in range(p)}
                check(tot_UV == expected_q, f"sum U_j V_j != q*1 in Z[zeta_{d}] rtimes P for (d={d}, r={r}, p={p})")

                # 3. Verify e * b * e in R_0 * e across the FULL Z-basis b = zeta_d^k * g^l (0 <= k < phi(d), 0 <= l < p)
                #    of Z[zeta_d] rtimes P (which by Z-linearity establishes e*(S rtimes P)*e = R_0*e and hence
                #    V_i * r * U_j = e * ((zeta_q^{-i}-1) * r * zeta_q^j * N_P) * e in R_0*e for ALL r and ALL i,j),
                #    and also directly check V_i * b * U_j in R_0 * e on the full Z-basis.
                def sr_mul_monomial_right(X: dict[int, list[int]], k_pow: int, l_grp: int) -> dict[int, list[int]]:
                    out = {k: [0] * deg for k in range(p)}
                    for k1, v1 in X.items():
                        if not any(v1):
                            continue
                        g1 = pow(r, k1, d)
                        prod = vmul(v1, zpow_d(k_pow * g1))
                        out[(k1 + l_grp) % p] = vadd(out[(k1 + l_grp) % p], prod)
                    return out

                for l_grp in range(p):
                    for k_pow in range(deg):
                        eb = sr_mul_monomial_right(e_id, k_pow, l_grp)
                        ebe = sr_mul(eb, e_id)
                        gamma_e = sr_mul(N_P, ebe)[0]
                        check(gact(r, gamma_e) == gamma_e, f"e*b*e coeff not P-invariant in Z[zeta_{d}]")
                        check(sr_mul({0: gamma_e}, e_id) == ebe, f"e*b*e != gamma*e in Z[zeta_{d}] rtimes P")
                ij_bound = q - 1 if deg <= 12 else min(q - 1, 2)
                for l_grp in range(p):
                    for k_pow in range(deg):
                        for i_idx in range(ij_bound):
                            vib = sr_mul_monomial_right(V_list[i_idx], k_pow, l_grp)
                            for j_idx in range(ij_bound):
                                X = sr_mul(vib, U_list[j_idx])
                                gamma = sr_mul(N_P, X)[0]
                                check(gact(r, gamma) == gamma, f"V_i*b*U_j coeff not P-invariant in Z[zeta_{d}]")
                                check(sr_mul({0: gamma}, e_id) == X, f"V_i*b*U_j != gamma*e in Z[zeta_{d}] rtimes P")
                tested += 1
    check(tested == 42, f"Expected 42 pairs, tested {tested}")
    print(f"  PASS Suite 4: All {tested} pairs verified on FULL Z-basis of composite Z[zeta_d] rtimes P (e*b*e and V_i*b*U_j in R_0*e).")


# ==============================================================================
# SUITE 5: Negative Controls (Boundary Failure beyond Square-Free Order & Exactness)
# ==============================================================================

def verify_suite_5_negative_controls() -> None:
    print("[Suite 5] Running negative controls (A_4, A_5 boundary failures; non-exact K_2 module)...")
    # 1. Build A_4 (order 12) and A_5 (order 60) as even permutations
    def perm_mul(p1: tuple[int, ...], p2: tuple[int, ...]) -> tuple[int, ...]:
        return tuple(p1[i] for i in p2)

    def perm_inv(p1: tuple[int, ...]) -> tuple[int, ...]:
        inv = [0] * len(p1)
        for i, x in enumerate(p1):
            inv[x] = i
        return tuple(inv)

    def generate_group(gens: list[tuple[int, ...]], n: int) -> list[tuple[int, ...]]:
        res = {tuple(range(n))}
        queue = list(res)
        while queue:
            cur = queue.pop()
            for g in gens:
                nxt = perm_mul(cur, g)
                if nxt not in res:
                    res.add(nxt)
                    queue.append(nxt)
        return sorted(res)

    # A_4: K = {1}, p = 3, P_K = <(0,1,2)> has normalizer P_K (order 3); normal 3'-complement V_4 is NOT cyclic!
    A4 = generate_group([(1, 2, 0, 3), (1, 0, 3, 2)], 4)
    check(len(A4) == 12, "A_4 size != 12")
    V4 = [g for g in A4 if perm_mul(g, g) == (0, 1, 2, 3)]
    check(len(V4) == 4, "V_4 size != 4")
    has_order_4 = any(perm_mul(g, g) != (0, 1, 2, 3) for g in V4)
    check(not has_order_4, "Negative control failed: V_4 should not be cyclic")

    # A_5: K = {1}, p = 5, P_K = <(0,1,2,3,4)> has normalizer D_10 (order 10); NO normal 5'-complement of order 6!
    A5 = generate_group([(1, 2, 0, 3, 4), (1, 2, 3, 4, 0)], 5)
    check(len(A5) == 60, "A_5 size != 60")
    g5 = (1, 2, 3, 4, 0)
    P5 = {tuple(range(5))}
    cur = g5
    while cur not in P5:
        P5.add(cur)
        cur = perm_mul(cur, g5)
    N_P5 = [g for g in A5 if all(perm_mul(perm_mul(g, u), perm_inv(g)) in P5 for u in P5)]
    check(len(N_P5) == 10, f"Expected |N_{{A_5}}(P_5)| = 10, got {len(N_P5)}")
    # Check A_5 has NO normal subgroup of order 6 (in fact no nontrivial proper normal subgroup at all!)
    # Conjugacy class of any non-identity element in A_5 has size >= 12 > 6!
    non_id_min_cc = min(
        len({perm_mul(perm_mul(x, g), perm_inv(x)) for x in A5}) for g in A5 if g != (0, 1, 2, 3, 4)
    )
    check(non_id_min_cc == 12, f"Expected min conjugacy class size 12 in A_5, got {non_id_min_cc}")

    # 2. Non-exact Z-free K_2-module negative control:
    # M_0 = Z (even, t0=-1), M_1 = Z (odd, s1=-1), M_2 = Z^2 (even, t2=diag(-1,1), s2=diag(1,-1)):
    # satisfies ALL K_2 ring relations and is rationally exact, yet im_Z(a02) = 2Z != Z = ker_Z(a10)
    # (homology Z/2Z at M_0 and M_1, NOT exact over Z).
    non_exact_k2 = {
        "dims": [(1, 0), (0, 1), (2, 0)],
        "a": {
            (0, 1): [[0]],
            (1, 0): [[0]],
            (0, 2): [[2, 0]],
            (2, 0): [[1], [0]],
            (1, 2): [[0, 2]],
            (2, 1): [[0], [1]],
        },
    }
    res_ne = verify_kp_module(2, non_exact_k2, "NonExact_Z_K2", require_exact=False)
    check(not res_ne["is_exact"], "Negative control failed: verify_kp_module failed to detect Z/2Z homology")
    check(res_ne["homology_orders"][((0, 1, 2), 0)] == 2, "Expected homology order 2 at M_0 in (0,1,2)")
    check(res_ne["homology_orders"][((0, 2, 1), 1)] == 2, "Expected homology order 2 at M_1 in (0,2,1)")
    rejected_by_strict = False
    try:
        verify_kp_module(2, non_exact_k2, "NonExact_Z_K2", require_exact=True)
    except RuntimeError:
        rejected_by_strict = True
    check(rejected_by_strict, "Negative control failed: require_exact=True did not reject non-exact K_2-module")
    print("  PASS Suite 5: All negative controls (A_4 non-cyclic V_4, A_5 simple, integral non-exact K_2 rejection) verified.")


def main() -> None:
    verify_suite_1_kohler_and_aut()
    verify_suite_2_s3_and_torsion()
    verify_suite_3_squarefree_groups()
    verify_suite_4_cyclotomic_galois()
    verify_suite_5_negative_controls()
    print("\nALL 5 VERIFICATION SUITES PASSED WITH ZERO ERRORS.")


if __name__ == "__main__":
    main()
