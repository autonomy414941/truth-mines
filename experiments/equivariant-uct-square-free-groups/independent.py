#!/usr/bin/env python3
"""
Separately implemented stdlib-only verifier (zero shared code with verify.py, zero bare `assert`s):

  Part A: Full exact integral category ring Lambda_{D_10} for the SECOND non-abelian
          square-free group D_10 = Z/5 rtimes Z/2 (order 10).
          - Constructs all 5 generators X0, X1, X2, Y0, Y2 as glued (K_2, K_5 rtimes Z/2)-modules.
          - Verifies Yoneda |det| = 1 on ALL 50 graded Hom blocks and computes exact structure constants.
          - Computes the exact 7-dimensional rational center of Lambda_{D_10} and verifies the
            5-block rational decomposition containing TWO copies of the non-trivial rank-2 Dedekind
            domain R_0 = Z[zeta_5]^{Z/2} = Z[(1 + sqrt(5))/2] != Z (Case I and Case II-free).
          - Verifies exact 1/5 (3-block) and 1/2 (2-block) decompositions with exact coprime denominators
            (5-power vs 2-power) and full Morita completeness sum u_a v_a = e_B on all 5 blocks,
            including both rank-2 Dedekind corners Z[(1+sqrt(5))/2, 1/5].

  Part B: Live end-to-end verification of the 4-step Case I Dedekind-domain descent + coset averaging
          (Section 5.2) on R(Z/7) rtimes Z/6 (where R_0^{int} = Z[(1+sqrt(-7))/2] != Z AND coset index
          [Z/6 : Z/3] = 2 > 1) on a live Z/1372Z-torsion extension (2^2 * 7^3 torsion, zero division in E):
          - Verifies D = 7 * p_{7,7} kills Phi_7(z) identically on E_1' = D*E -> M_1' = D*M.
          - Verifies e = c N_P (c = -(zeta_7 + zeta_7^3)) gives integral Dedekind subextension E_2' -> M_2'.
          - Verifies cleared-denominator descent gamma_P = 7 * sum U_j gamma_0(V_j -) + coset averaging
            produces a strictly (R(Z/7) rtimes Z/6)-linear map with beta-factor 2 * 7^2 = 98 (coprime to 3).
          - Negative Control 1: Replacing R_0^{int}-linear gamma_0 with a purely Z-linear section fails linearity.
          - Negative Control 2: Before Step 4 coset averaging, gamma_P fails g-linearity.
          - Negative Control 3: Dynamically computed ker_Z(Phi_3) on Z[z]/(z^3-1) has index 3 in Z[zeta_3]
            (failing surjectivity), whereas im(D) surjects onto D*Z[zeta_3].
"""
from __future__ import annotations

from fractions import Fraction
import math
import random


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"INDEPENDENT CHECK FAILED: {msg}")


# ==============================================================================
# Independent exact integer/rational linear algebra (separate implementation)
# ==============================================================================

def zeros(r: int, c: int) -> list[list[int]]:
    return [[0] * c for _ in range(r)]


def eye(n: int) -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mm(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    if not A or not B:
        return zeros(len(A), len(B[0]) if B else 0)
    r, k, c = len(A), len(A[0]), len(B[0])
    must(k == len(B), f"mm shape mismatch {r}x{k} vs {len(B)}x{c}")
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(c)] for i in range(r)]


def madd(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def msub(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mscale(s: int, A: list[list[int]]) -> list[list[int]]:
    return [[s * x for x in row] for row in A]


def mpow(A: list[list[int]], e: int) -> list[list[int]]:
    res = eye(len(A))
    for _ in range(e):
        res = mm(res, A)
    return res


def mnorm(A: list[list[int]], p: int) -> list[list[int]]:
    res = zeros(len(A), len(A))
    cur = eye(len(A))
    for _ in range(p):
        res = madd(res, cur)
        cur = mm(cur, A)
    return res


def bdiag(*blocks: list[list[int]]) -> list[list[int]]:
    nr = sum(len(b) for b in blocks)
    nc = sum(len(b[0]) if b else 0 for b in blocks)
    out = zeros(nr, nc)
    r = c = 0
    for b in blocks:
        br, bc = len(b), (len(b[0]) if b else 0)
        for i in range(br):
            for j in range(bc):
                out[r + i][c + j] = b[i][j]
        r += br
        c += bc
    return out


def swap2(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    Z = zeros(n, n)
    return [Z[i] + A[i] for i in range(n)] + [A[i] + Z[i] for i in range(n)]


def gauss_rref(rows: list[list[Fraction | int]]) -> tuple[list[list[Fraction]], list[int]]:
    """Sparse incremental exact Fraction RREF (orders of magnitude faster on sparse systems)."""
    if not rows:
        return [], []
    n = len(rows[0])
    piv_row: dict[int, dict[int, Fraction]] = {}
    for raw in rows:
        r = {c: Fraction(v) for c, v in enumerate(raw) if v != 0}
        while r:
            lead = min(r.keys())
            if lead in piv_row:
                f = r[lead]
                pr = piv_row[lead]
                for c, pv in pr.items():
                    nv = r.get(c, Fraction(0)) - f * pv
                    if nv == 0:
                        r.pop(c, None)
                    else:
                        r[c] = nv
            else:
                inv = Fraction(1) / r[lead]
                piv_row[lead] = {c: v * inv for c, v in r.items()}
                break
    pivs = sorted(piv_row.keys())
    # Back-substitute from largest pivot down so every pivot column is unit vector
    for idx in range(len(pivs) - 1, -1, -1):
        pc = pivs[idx]
        pr = piv_row[pc]
        for earlier in pivs[:idx]:
            er = piv_row[earlier]
            if pc in er:
                f = er[pc]
                for c, pv in pr.items():
                    nv = er.get(c, Fraction(0)) - f * pv
                    if nv == 0:
                        er.pop(c, None)
                    else:
                        er[c] = nv
    out = [[piv_row[pc].get(c, Fraction(0)) for c in range(n)] for pc in pivs]
    return out, pivs


def mat_inv_q(M: list[list[Fraction | int]]) -> list[list[Fraction]]:
    n = len(M)
    if n == 0:
        return []
    aug = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    R, pivs = gauss_rref(aug)
    must(len(pivs) == n and pivs[-1] == n - 1, "Singular matrix in mat_inv_q")
    return [row[n:] for row in R]


def mat_inv_z(M: list[list[int]]) -> list[list[int]]:
    Q = mat_inv_q(M)
    out = []
    for row in Q:
        out_r = []
        for x in row:
            must(x.denominator == 1, "Matrix not unimodular over Z")
            out_r.append(int(x))
        out.append(out_r)
    return out


def abs_det_z(M: list[list[int]]) -> int:
    n = len(M)
    if n == 0:
        return 1
    A = [[Fraction(x) for x in row] for row in M]
    d = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if A[i][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        inv = Fraction(1) / A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                f = A[i][c] * inv
                for j in range(c, n):
                    A[i][j] -= f * A[c][j]
    must(d.denominator == 1, "Non-integral determinant")
    return abs(d.numerator)


def ker_z_via_saturation(eqs: list[list[int]], nvars: int) -> list[list[int]]:
    """
    Independent algorithm from verify.py's column HNF:
    First compute rational nullspace via Gauss RREF, clear denominators, then saturate
    to a primitive Z-basis using exact integer row Hermite normal form on the basis matrix!
    """
    if not eqs:
        return eye(nvars)
    R, pivs = gauss_rref(eqs)
    piv_set = set(pivs)
    free = [c for c in range(nvars) if c not in piv_set]
    if not free:
        return []
    # Rational basis vectors (rows of B, len(free) x nvars)
    B: list[list[int]] = []
    for fc in free:
        vec = [Fraction(0)] * nvars
        vec[fc] = Fraction(1)
        for ri, pc in enumerate(pivs):
            vec[pc] = -R[ri][fc]
        den = 1
        for x in vec:
            den = math.lcm(den, x.denominator)
        B.append([int(x * den) for x in vec])
    # Saturate the row lattice of B (k x nvars) inside Z^nvars by unimodular column reduction:
    # find unimodular V (nvars x nvars) with B * V = [H, 0] (H invertible k x k), so the first k
    # rows of V^{-1} form an exact saturated Z-basis of Q-span(B) cap Z^nvars.
    k = len(B)
    M = [list(row) for row in B]
    V = eye(nvars)
    col = 0
    for row in range(k):
        while True:
            nz = [c for c in range(col, nvars) if M[row][c] != 0]
            must(len(nz) >= 1, "Rank deficiency in nullspace basis")
            if len(nz) == 1:
                c0 = nz[0]
                if c0 != col:
                    for i in range(k):
                        M[i][col], M[i][c0] = M[i][c0], M[i][col]
                    for i in range(nvars):
                        V[i][col], V[i][c0] = V[i][c0], V[i][col]
                if M[row][col] < 0:
                    for i in range(k):
                        M[i][col] = -M[i][col]
                    for i in range(nvars):
                        V[i][col] = -V[i][col]
                col += 1
                break
            cmin = min(nz, key=lambda c: abs(M[row][c]))
            if cmin != col:
                for i in range(k):
                    M[i][col], M[i][cmin] = M[i][cmin], M[i][col]
                for i in range(nvars):
                    V[i][col], V[i][cmin] = V[i][cmin], V[i][col]
            piv = M[row][col]
            for c in range(col + 1, nvars):
                if M[row][c] != 0:
                    q = M[row][c] // piv
                    for i in range(k):
                        M[i][c] -= q * M[i][col]
                    for i in range(nvars):
                        V[i][c] -= q * V[i][col]
    # Now B * V = [H, 0] where H is k x k invertible, so H^{-1} * B * V = [I_k, 0],
    # meaning sat_B := H^{-1} * B = first k rows of V^{-1} is INTEGRAL and SATURATED!
    H = [[M[i][j] for j in range(k)] for i in range(k)]
    Hinv = mat_inv_q(H)
    sat: list[list[int]] = []
    for i in range(k):
        vec_q = [sum(Hinv[i][t] * B[t][j] for t in range(k)) for j in range(nvars)]
        vec_z = []
        for x in vec_q:
            must(x.denominator == 1, "Saturated basis vector is not integral")
            vec_z.append(int(x))
        sat.append(vec_z)
    for v in sat:
        for row in eqs:
            must(sum(row[j] * v[j] for j in range(nvars)) == 0, "Saturated basis fails eqs")
    return sat


# ==============================================================================
# PART A: Complete Exact Integral Category Ring Lambda_{D_10} (D_10 = Z/5 rtimes Z/2)
# ==============================================================================

def check_kp(p: int, mod: dict, tag: str) -> dict:
    dims = [sum(mod["dims"][i]) for i in range(3)]
    a = mod["a"]
    for j in range(3):
        for k in range(3):
            for m in range(3):
                if len({j, k, m}) == 3:
                    must(mm(a[(j, k)], a[(k, m)]) == zeros(dims[j], dims[m]), f"{tag}: triple product nonzero")
    I = [eye(dims[i]) for i in range(3)]
    t0 = msub(I[0], mm(a[(0, 2)], a[(2, 0)]))
    s1 = msub(I[1], mm(a[(1, 2)], a[(2, 1)]))
    t2 = msub(I[2], mm(a[(2, 0)], a[(0, 2)]))
    s2 = msub(I[2], mm(a[(2, 1)], a[(1, 2)]))
    must(mm(a[(0, 1)], a[(1, 0)]) == mnorm(t0, p), f"{tag}: a01 a10 != N(t0)")
    must(mm(a[(1, 0)], a[(0, 1)]) == mnorm(s1, p), f"{tag}: a10 a01 != N(s1)")
    must(mscale(p, I[2]) == madd(mnorm(t2, p), mnorm(s2, p)), f"{tag}: norm sum failed")
    must(mpow(t0, p) == I[0] and mpow(s1, p) == I[1], f"{tag}: order p failed")
    return {"t0": t0, "s1": s1, "t2": t2, "s2": s2}


def build_kp_projectives(p: int) -> tuple[dict, dict, dict]:
    # U(C)
    a10 = [[1] * p]
    a01 = [[1] for _ in range(p)]
    a20 = [[1 if i == j else (-1 if j == p - 1 else 0) for j in range(p)] for i in range(p - 1)]
    a02 = zeros(p, p - 1)
    for j in range(p - 1):
        a02[j][j], a02[j + 1][j] = 1, -1
    mC = {"dims": [(p, 0), (1, 0), (p - 1, 0)], "a": {(0, 1): a01, (1, 0): a10, (0, 2): a02, (2, 0): a20, (1, 2): zeros(1, p - 1), (2, 1): zeros(p - 1, 1)}}

    # U(C(Z/p))
    mCZ = {"dims": [(1, 0), (p, 0), (0, p - 1)], "a": {(0, 1): [[1] * p], (1, 0): [[1] for _ in range(p)], (0, 2): zeros(1, p - 1), (2, 0): zeros(p - 1, 1), (1, 2): a02, (2, 1): a20}}

    # U(C_p)
    n = p - 1
    T = zeros(n, n)
    for j in range(n - 1):
        T[j + 1][j] = 1
    for i in range(n):
        T[i][n - 1] = -1
    In, Zn = eye(n), zeros(n, n)
    ImT = msub(In, T)
    mCp = {
        "dims": [(n, 0), (0, n), (2 * n, 0)],
        "a": {
            (0, 1): Zn,
            (1, 0): Zn,
            (0, 2): [ImT[i] + In[i] for i in range(n)],
            (2, 0): In + Zn,
            (1, 2): [Zn[i] + In[i] for i in range(n)],
            (2, 1): mscale(-1, In) + ImT,
        },
    }
    check_kp(p, mC, f"C_{p}")
    check_kp(p, mCZ, f"CZ_{p}")
    check_kp(p, mCp, f"Cp_{p}")
    return mC, mCZ, mCp


def shift_mod(mod: dict) -> dict:
    dims = [(o, e) for (e, o) in mod["dims"]]

    def pm(e: int, o: int) -> list[list[int]]:
        P = zeros(e + o, e + o)
        for i in range(o):
            P[i][e + i] = 1
        for i in range(e):
            P[o + i][i] = 1
        return P

    P = [pm(*mod["dims"][j]) for j in range(3)]
    Pinv = [pm(o, e) for (e, o) in mod["dims"]]
    return {"dims": dims, "a": {(j, k): mm(mm(P[j], M), Pinv[k]) for (j, k), M in mod["a"].items()}}


def sum_mods(mods: list[dict]) -> dict:
    dims = [(sum(m["dims"][j][0] for m in mods), sum(m["dims"][j][1] for m in mods)) for j in range(3)]
    a = {}
    for j in range(3):
        for k in range(3):
            if j == k:
                continue
            M = zeros(sum(dims[j]), sum(dims[k]))
            er, or_, ec, oc = 0, dims[j][0], 0, dims[k][0]
            for m in mods:
                ej, oj = m["dims"][j]
                ek, ok = m["dims"][k]
                B = m["a"][(j, k)]
                for r in range(ej + oj):
                    tr = (er + r) if r < ej else (or_ + r - ej)
                    for c in range(ek + ok):
                        tc = (ec + c) if c < ek else (oc + c - ek)
                        M[tr][tc] = B[r][c]
                er += ej
                or_ += oj
                ec += ek
                oc += ok
            a[(j, k)] = M
    return {"dims": dims, "a": a}


def rebasis_m1(mod: dict, P: list[list[int]]) -> dict:
    Pinv = mat_inv_z(P)
    a = dict(mod["a"])
    a[(1, 0)] = mm(P, a[(1, 0)])
    a[(1, 2)] = mm(P, a[(1, 2)])
    a[(0, 1)] = mm(a[(0, 1)], Pinv)
    a[(2, 1)] = mm(a[(2, 1)], Pinv)
    return {"dims": mod["dims"], "a": a}


def check_s_k5(mod: dict, S0: list[list[int]], S1: list[list[int]], S2: list[list[int]], tag: str) -> None:
    """Verify the true geometric psi_{-1} action (r = 4 = -1 mod 5, fixing a01, a10, a20, a12) on K_5-module."""
    info = check_kp(5, mod, tag)
    a = mod["a"]
    t0_4 = mpow(info["t0"], 4)
    s1_4 = mpow(info["s1"], 4)
    S = [S0, S1, S2]
    for j in range(3):
        must(mm(S[j], S[j]) == eye(len(S[j])), f"{tag}: S[{j}]^2 != I")
    tgts = {
        (0, 1): a[(0, 1)],
        (1, 0): a[(1, 0)],
        (2, 0): a[(2, 0)],
        (0, 2): mm(mscale(-1, t0_4), a[(0, 2)]),
        (1, 2): a[(1, 2)],
        (2, 1): mm(a[(2, 1)], mscale(-1, s1_4)),
    }
    for (j, k), tgt in tgts.items():
        must(mm(mm(S[j], a[(j, k)]), S[k]) == tgt, f"{tag}: s-action mismatch on a[{j},{k}]")


def verify_part_a_d10() -> None:
    print("[Part A] Independently constructing full exact integral Lambda_{D_10} (D_10 = Z/5 rtimes Z/2)...")
    uC2, uCZ2, uCp2 = build_kp_projectives(2)
    uC5, uCZ5, uCp5 = build_kp_projectives(5)

    # True geometric psi_{-1} involutions on U(C)_5, U(C(Z/5))_5, and U(C_5)_5:
    P_rev5 = [[1, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [0, 1, 0, 0, 0]]
    S2_C5_mat = [[1, -1, 0, 0], [0, -1, 0, 0], [0, -1, 0, 1], [0, -1, 1, 0]]
    S2_CZ5_mat = [[1, 0, 0, 0], [1, 0, 0, -1], [1, 0, -1, 0], [1, -1, 0, 0]]
    S0_C5, S1_C5, S2_C5 = P_rev5, [[1]], S2_C5_mat
    S0_CZ5, S1_CZ5, S2_CZ5 = [[1]], P_rev5, S2_CZ5_mat
    S0_Cp5 = S2_CZ5_mat
    T5 = [[0, 0, 0, -1], [1, 0, 0, -1], [0, 1, 0, -1], [0, 0, 1, -1]]
    S1_Cp5 = mm(mscale(-1, T5), S0_Cp5)  # exact geometric inversion on K_1(C_5)
    S2_Cp5 = bdiag(S0_Cp5, S1_Cp5)
    check_s_k5(uC5, S0_C5, S1_C5, S2_C5, "U(C)_5")
    check_s_k5(uCZ5, S0_CZ5, S1_CZ5, S2_CZ5, "U(CZ5)_5")
    check_s_k5(uCp5, S0_Cp5, S1_Cp5, S2_Cp5, "U(C5)_5")

    # 1. X0 = C(D_10 / P_2): M1 = Z^5, orbits {0}, {1,4}, {2,3}; raw M1 order in dsum([uC2, uCZ2, uCZ2]) is [0, 1,4, 2,3]
    P_X0 = zeros(5, 5)
    for new_i, old_i in enumerate([0, 1, 3, 4, 2]):
        P_X0[new_i][old_i] = 1
    m2_X0 = rebasis_m1(sum_mods([uC2, uCZ2, uCZ2]), P_X0)
    m5_X0, S_X0 = uCZ5, (S0_CZ5, S1_CZ5, S2_CZ5)

    # 2. X1 = C(D_10): M1 = Z^10, basis [1,r,r^2,r^3,r^4, s,rs,r^2s,r^3s,r^4s]; P_2 orbits: (0,5),(1,9),(2,8),(3,7),(4,6)
    P_X1 = zeros(10, 10)
    # raw order: [0,5, 1,9, 2,8, 3,7, 4,6] -> old_i for each new_i in 0..9:
    raw_X1 = [0, 5, 1, 9, 2, 8, 3, 7, 4, 6]
    for old_i, new_i in enumerate(raw_X1):
        P_X1[new_i][old_i] = 1
    m2_X1 = rebasis_m1(sum_mods([uCZ2] * 5), P_X1)
    m5_X1 = sum_mods([uCZ5, uCZ5])
    S_X1 = (swap2(S0_CZ5), swap2(S1_CZ5), swap2(S2_CZ5))

    # 3. X2 = Ind_{P_2}(C_2): M1 = Z^5 (ODD), s: w0->-w0, w1->-w4, w2->-w3; raw basis [w0, w1,-w4, w2,-w3]
    P_X2 = zeros(5, 5)
    P_X2[0][0] = 1
    P_X2[1][1] = 1
    P_X2[4][2] = -1
    P_X2[2][3] = 1
    P_X2[3][4] = -1
    m2_X2 = rebasis_m1(sum_mods([uCp2, shift_mod(uCZ2), shift_mod(uCZ2)]), P_X2)
    m5_X2 = shift_mod(uCZ5)
    S_X2 = (mscale(-1, S0_CZ5), mscale(-1, S1_CZ5), mscale(-1, S2_CZ5))

    # 4. Y0 = C(D_10 / P_5): M1 = Z^2 (even)
    m2_Y0 = uCZ2
    m5_Y0 = sum_mods([uC5, uC5])
    S_Y0 = (swap2(S0_C5), swap2(S1_C5), swap2(S2_C5))

    # 5. Y2 = Ind_{P_5}(C_5): M1 = Z^8 (ODD), raw basis [e_i, S1_Y2(e_i)] for i=0..3
    m5_Y2 = sum_mods([uCp5, uCp5])
    S_Y2 = (swap2(S0_Cp5), swap2(S1_Cp5), swap2(S2_Cp5))
    S1_Y2 = S_Y2[1]
    # Build columns of Q = [e_0, S1(e_0), e_1, S1(e_1), e_2, S1(e_2), e_3, S1(e_3)]
    cols_Y2 = []
    for i in range(4):
        ei = [1 if t == i else 0 for t in range(8)]
        sei = [S1_Y2[t][i] for t in range(8)]
        cols_Y2.extend([ei, sei])
    P_Y2 = [[cols_Y2[c][r] for c in range(8)] for r in range(8)]
    m2_Y2 = rebasis_m1(sum_mods([shift_mod(uCZ2)] * 4), P_Y2)

    objs = [
        ("X0", m2_X0, m5_X0, S_X0),
        ("X1", m2_X1, m5_X1, S_X1),
        ("X2", m2_X2, m5_X2, S_X2),
        ("Y0", m2_Y0, m5_Y0, S_Y0),
        ("Y2", m2_Y2, m5_Y2, S_Y2),
    ]
    for name, m2, m5, (S0, S1, S2) in objs:
        i2 = check_kp(2, m2, f"{name}(K2)")
        check_s_k5(m5, S0, S1, S2, f"{name}(K5)")
        must(m2["dims"][1] == m5["dims"][1], f"{name}: M1 dims mismatch")
        must(i2["s1"] == S1, f"{name}: s1^(2) != S1^(5)")
        r1 = check_kp(5, m5, f"{name}(K5r)")["s1"]
        must(mm(mm(S1, r1), S1) == mpow(r1, 4), f"{name}: D_10 relation s r s = r^4 failed on M1")

    def hom_compat_d10(U_obj: tuple, V_obj: tuple, deg: int) -> tuple[list[list[int]], tuple]:
        _, u2, u5, Su = U_obj
        _, v2, v5, Sv = V_obj
        u_dims = [u2["dims"][0], u2["dims"][1], u2["dims"][2], u5["dims"][0], u5["dims"][2]]
        v_dims = [v2["dims"][0], v2["dims"][1], v2["dims"][2], v5["dims"][0], v5["dims"][2]]
        vidx: dict[tuple[int, int, int], int] = {}
        cur = 0
        for comp in range(5):
            ue, uo = u_dims[comp]
            ve, vo = v_dims[comp]
            for r in range(ve + vo):
                rp = 0 if r < ve else 1
                for c in range(ue + uo):
                    cp = 0 if c < ue else 1
                    if (rp ^ cp) == deg:
                        vidx[(comp, r, c)] = cur
                        cur += 1
        if cur == 0:
            return [], (u_dims, v_dims, vidx)
        eqs: list[list[int]] = []

        def add_eq(co: int, ci: int, Av: list[list[int]], Au: list[list[int]]) -> None:
            rows, cols = len(Av), (len(Au[0]) if Au else 0)
            mu, mv = len(Au), (len(Av[0]) if Av else 0)
            for r in range(rows):
                for c in range(cols):
                    row = [0] * cur
                    nz = False
                    for t in range(mu):
                        if Au[t][c] != 0 and (co, r, t) in vidx:
                            row[vidx[(co, r, t)]] += Au[t][c]
                            nz = True
                    for t in range(mv):
                        if Av[r][t] != 0 and (ci, t, c) in vidx:
                            row[vidx[(ci, t, c)]] -= Av[r][t]
                            nz = True
                    if nz and any(x != 0 for x in row):
                        eqs.append(row)

        for j, k in [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]:
            add_eq(j, k, v2["a"][(j, k)], u2["a"][(j, k)])
        c5 = {0: 3, 1: 1, 2: 4}
        for j, k in [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]:
            add_eq(c5[j], c5[k], v5["a"][(j, k)], u5["a"][(j, k)])
        for j in range(3):
            add_eq(c5[j], c5[j], Sv[j], Su[j])
        return ker_z_via_saturation(eqs, cur), (u_dims, v_dims, vidx)

    def unpack(vec: list[int], meta: tuple) -> list[list[list[int]]]:
        u_dims, v_dims, vidx = meta
        mats = []
        for comp in range(5):
            ue, uo = u_dims[comp]
            ve, vo = v_dims[comp]
            M = zeros(ve + vo, ue + uo)
            for r in range(ve + vo):
                for c in range(ue + uo):
                    if (comp, r, c) in vidx:
                        M[r][c] = vec[vidx[(comp, r, c)]]
            mats.append(M)
        return mats

    # Canonical Yoneda generators 1_U for D_10:
    # X0: comp 0, dims (4,0) [uC2 + uCZ2 + uCZ2], unit = [1,0,0,0]
    # X1: comp 1, dims (10,0), unit = e_0
    # X2: comp 2, dims (4,0) [uCp2 (2,0) + 2*shift(uCZ2) (1,0)+(1,0)], id_{C2} = [0,1,0,0]
    # Y0: comp 3, dims (10,0) [2*uC5 (5,0)], unit = e_0
    # Y2: comp 4, dims (16,0) [2*uCp5 (8,0)], in uCp5 n=4, a02=[1-T,I4], a12=[0,I4], so id_{C5} = e_4 = [0,0,0,0,1,0,0,0, 0..0]
    unit_spec = [
        (0, [1, 0, 0, 0]),
        (1, [1] + [0] * 9),
        (2, [0, 1, 0, 0]),
        (3, [1] + [0] * 9),
        (4, [0, 0, 0, 0, 1, 0, 0, 0] + [0] * 8),
    ]

    hom_bases = {}
    tot_e = tot_o = 0
    yoneda_basis = []
    yoneda_idx: dict[tuple[int, int, int, int], int] = {}
    block_indices: dict[tuple[int, int, int], list[int]] = {}
    for i, U in enumerate(objs):
        slot, uvec = unit_spec[i]
        for j, V in enumerate(objs):
            for deg in (0, 1):
                b_list, meta = hom_compat_d10(U, V, deg)
                hom_bases[(i, j, deg)] = (b_list, meta)
                if deg == 0:
                    tot_e += len(b_list)
                else:
                    tot_o += len(b_list)
                ve, vo = meta[1][slot]
                tgt_len = ve if deg == 0 else vo
                tgt_off = 0 if deg == 0 else ve
                must(len(b_list) == tgt_len, f"D_10 Yoneda rank mismatch ({i},{j},{deg}): {len(b_list)} vs {tgt_len}")
                if tgt_len == 0:
                    block_indices[(i, j, deg)] = []
                    continue
                unpacked = [unpack(b, meta) for b in b_list]
                cols = [
                    [sum(mats[slot][r][c] * uvec[c] for c in range(len(uvec))) for r in range(tgt_off, tgt_off + tgt_len)]
                    for mats in unpacked
                ]
                E = [[cols[c][r] for c in range(tgt_len)] for r in range(tgt_len)]
                must(abs_det_z(E) == 1, f"D_10 Yoneda |det| != 1 on ({i},{j},{deg})")
                Einv = mat_inv_q(E)
                idxs = []
                for k in range(tgt_len):
                    mats_k = []
                    for comp in range(5):
                        ue, uo = meta[0][comp]
                        ve_c, vo_c = meta[1][comp]
                        M = zeros(ve_c + vo_c, ue + uo)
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

    dimL = len(yoneda_basis)
    print(f"  D_10 Yoneda |det| == 1 on ALL 50 blocks! Exact integral rank of Lambda_{{D_10}}: even={tot_e}, odd={tot_o}, total={dimL}")

    # Compute exact structure constants of Lambda_{D_10}
    sc: dict[tuple[int, int], list[tuple[int, int]]] = {}
    for a, (i1, j1, d1, k1, ma) in enumerate(yoneda_basis):
        slot1, _ = unit_spec[i1]
        _, meta_a = hom_bases[(i1, j1, d1)]
        ve1, _ = meta_a[1][slot1]
        mid = (0 if d1 == 0 else ve1) + k1
        for b, (i2, j2, d2, k2, mb) in enumerate(yoneda_basis):
            if j1 != i2:
                continue
            d3 = (d1 + d2) % 2
            _, meta_c = hom_bases[(i1, j2, d3)]
            ve2, vo2 = meta_c[1][slot1]
            tlen = ve2 if d3 == 0 else vo2
            toff = 0 if d3 == 0 else ve2
            M = mb[slot1]
            terms = []
            for k3 in range(tlen):
                val = M[toff + k3][mid]
                if val != 0:
                    terms.append((yoneda_idx[(i1, j2, d3, k3)], val))
            if terms:
                sc[(a, b)] = terms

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
                terms = sc.get((a, b))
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

    def z_el(i: int, j: int, deg: int, vec: list[int]) -> dict:
        idxs = block_indices[(i, j, deg)]
        must(len(vec) == len(idxs), f"z_el mismatch on ({i},{j},{deg})")
        return {idx: Fraction(val) for idx, val in zip(idxs, vec) if val != 0}

    def z_N(x: dict, eid: dict, p: int) -> dict:
        res: dict[int, Fraction] = {}
        cur = eid
        for _ in range(p):
            res = z_add(res, cur)
            cur = z_mul(cur, x)
        return res

    e_obj = [z_el(i, i, 0, unit_spec[i][1]) for i in range(5)]
    one_L: dict[int, Fraction] = {}
    for e in e_obj:
        one_L = z_add(one_L, e)
    p2_id = z_add(z_add(e_obj[0], e_obj[1]), e_obj[2])
    p5_id = z_add(z_add(e_obj[3], e_obj[1]), e_obj[4])

    # Identify exact Kohler K_2 and K_5 rtimes Z/2 generators inside Lambda_{D_10} via their action on units:
    # For K_2: a2_01 maps 1_{X0} (e_0 in M0(X0)) -> M0(X1) = 5*Z (image of C->C(P2) in copy 0 is e_0=[1,0,0,0,0]!)
    a2_01 = z_el(0, 1, 0, [1, 0, 0, 0, 0])
    a2_10 = z_el(1, 0, 0, [1, 0, 0, 0, 0])
    a2_02 = z_el(0, 2, 0, [1])
    a2_20 = z_el(2, 0, 0, [1])
    a2_12 = z_el(1, 2, 1, [1, 0, 0, 0, 0])
    a2_21 = z_el(2, 1, 1, [1, 0, 0, 0, 0])
    t0_2 = z_sub(e_obj[0], z_mul(a2_02, a2_20))
    s1_2 = z_sub(e_obj[1], z_mul(a2_12, a2_21))
    must(z_mul(a2_01, a2_10) == z_N(t0_2, e_obj[0], 2), "D_10 K2 a01 a10 failed")
    must(z_mul(a2_10, a2_01) == z_N(s1_2, e_obj[1], 2), "D_10 K2 a10 a01 failed")

    a5_01 = z_el(3, 1, 0, [1, 0])
    a5_10 = z_el(1, 3, 0, [1, 0])
    a5_02 = z_el(3, 4, 0, [1, 0, 0, 0, 0, 0, 0, 0])
    a5_20 = z_el(4, 3, 0, [1, 0, 0, 0, 0, 0, 0, 0])
    a5_12 = z_el(1, 4, 1, [1, 0, 0, 0, 0, 0, 0, 0])
    a5_21 = z_el(4, 1, 1, [1, 0, 0, 0, 0, 0, 0, 0])
    t0_5 = z_sub(e_obj[3], z_mul(a5_02, a5_20))
    s1_5 = z_sub(e_obj[1], z_mul(a5_12, a5_21))
    t2_5 = z_sub(e_obj[4], z_mul(a5_20, a5_02))
    s2_5 = z_sub(e_obj[4], z_mul(a5_21, a5_12))
    must(z_mul(a5_01, a5_10) == z_N(t0_5, e_obj[3], 5), "D_10 K5 a01 a10 failed")
    must(z_mul(a5_10, a5_01) == z_N(s1_5, e_obj[1], 5), "D_10 K5 a10 a01 failed")
    must(z_scale(5, e_obj[4]) == z_add(z_N(t2_5, e_obj[4], 5), z_N(s2_5, e_obj[4], 5)), "D_10 K5 norm sum failed")

    # s_p5 action on Y0, X1, Y2:
    # On Y0 (M0 = 2*R(P5), dim 10): S0_Y0(e_0) = e_5!
    s_Y0 = z_el(3, 3, 0, [0] * 5 + [1] + [0] * 4)
    # On X1 (M1 = Z^10): s(1) = s = e_5!
    s_X1 = z_el(1, 1, 0, [0] * 5 + [1] + [0] * 4)
    # On Y2 (M2 = 2*M2(uCp5), dim 16): S2_Y2(e_4) = column 4 of swap2(S2_Cp5)!
    col4_S2Y2 = [S_Y2[2][r][4] for r in range(16)]
    s_Y2 = z_el(4, 4, 0, col4_S2Y2)
    s_p5 = z_add(z_add(s_Y0, s_X1), s_Y2)
    must(z_mul(s_p5, s_p5) == p5_id, "D_10 s_p5^2 != p5_id")

    # Compute exact center of Lambda_{D_10} \otimes Q!
    # Check it has dimension 7 (1_triv, 1_sgn, P2, plus two 2-dim Q(sqrt(5)) factors: std and P5)!
    cent_gens = [e_obj[0], e_obj[1], e_obj[2], e_obj[3], e_obj[4], a2_01, a2_10, a2_02, a2_20, a2_12, a2_21, a5_01, a5_10, a5_02, a5_20, a5_12, a5_21, s_p5]
    # Note: a central element must be block-diagonal in objects (commutes with e_obj[i]) and degree 0!
    even_diag = [idx for idx, (i, j, deg, _, _) in enumerate(yoneda_basis) if i == j and deg == 0]
    pos_ed = {idx: p for p, idx in enumerate(even_diag)}
    n_ed = len(even_diag)
    cent_eqs = []
    for g in cent_gens[5:]:
        diffs = [z_sub(z_mul({idx: Fraction(1)}, g), z_mul(g, {idx: Fraction(1)})) for idx in even_diag]
        active = sorted({r for d in diffs for r in d.keys()})
        for r in active:
            cent_eqs.append([diffs[a].get(r, Fraction(0)) for a in range(n_ed)])
    R_c, piv_c = gauss_rref(cent_eqs)
    free_c = [c for c in range(n_ed) if c not in set(piv_c)]
    must(len(free_c) == 7, f"Expected D_10 center dim 7, got {len(free_c)}")
    cent_basis = []
    for fc in free_c:
        el = {even_diag[fc]: Fraction(1)}
        for ri, pc in enumerate(piv_c):
            if R_c[ri][fc] != 0:
                el[even_diag[pc]] = -R_c[ri][fc]
        # Verify central against ALL dimL basis elements!
        for a in range(dimL):
            must(z_mul(el, {a: Fraction(1)}) == z_mul({a: Fraction(1)}, el), "D_10 center element failed commutation")
        cent_basis.append(el)

    # Extract the 5 rational central block idempotents:
    # S1_triv (dim 1), S2_sign (dim 1), S3_std (dim 2: Q(sqrt(5))), S4_P2 (dim 1), S5_P5 (dim 2: Q(sqrt(5)))!
    # Look at the action of cent_basis on the 5 probe elements (on S3_std and S5_P5, the center acts as Q[phi] where phi = z + z^4!):
    # Even simpler: the 3-block 1/5 decomposition has central idempotents e5_B1, e5_B2, e5_B3,
    # and the 2-block 1/2 decomposition has e2_B1, e2_B2!
    # Solve directly for central idempotents by restricting to the 5 rational sectors:
    # A central element z is uniquely determined by its 7 coordinates on:
    #   (1) probe_triv, (2) probe_sign, (3) probe_P2,
    #   (4-5) probe_std * {1, s1_5 + s1_5^4}, (6-7) probe_P5 * {1, t0_5 + t0_5^4}!
    pr_triv = z_mul(z_scale(Fraction(1, 5), z_N(t0_5, e_obj[3], 5)), z_scale(Fraction(1, 2), z_add(e_obj[3], s_Y0)))
    pr_sign = z_mul(z_scale(Fraction(1, 5), z_N(t0_5, e_obj[3], 5)), z_scale(Fraction(1, 2), z_sub(e_obj[3], s_Y0)))
    pr_P2 = z_scale(Fraction(1, 2), z_sub(e_obj[0], t0_2))
    pr_std = z_sub(e_obj[1], z_scale(Fraction(1, 5), z_N(s1_5, e_obj[1], 5)))
    phi_std = z_add(s1_5, z_mul(s1_5, z_mul(s1_5, z_mul(s1_5, s1_5))))  # s1_5 + s1_5^4
    pr_P5 = z_sub(e_obj[3], z_scale(Fraction(1, 5), z_N(t0_5, e_obj[3], 5)))
    phi_P5 = z_add(t0_5, z_mul(t0_5, z_mul(t0_5, z_mul(t0_5, t0_5))))  # t0_5 + t0_5^4
    pr_std_phi = z_mul(pr_std, phi_std)
    pr_P5_phi = z_mul(pr_P5, phi_P5)

    # Express cent_basis[ci] * pr_X in the basis of each sector (dim 1, 1, 1, 2, 2 -> total 7 equations)!
    # Find 7 linear functionals separating the 7-dim center:
    def scalar_ratio(prod: dict, target: dict) -> Fraction:
        k0 = next(iter(target.keys()))
        lam = prod.get(k0, Fraction(0)) / target[k0]
        must(prod == z_scale(lam, target), "Not a scalar multiple")
        return lam

    def pair_coords(prod: dict, b0: dict, b1: dict) -> tuple[Fraction, Fraction]:
        # Solve a*b0 + b*b1 == prod on two independent coordinates
        keys = sorted(set(b0.keys()) | set(b1.keys()))
        for i in range(len(keys)):
            for j in range(i + 1, len(keys)):
                k1, k2 = keys[i], keys[j]
                det = b0.get(k1, Fraction(0)) * b1.get(k2, Fraction(0)) - b0.get(k2, Fraction(0)) * b1.get(k1, Fraction(0))
                if det != 0:
                    p1, p2 = prod.get(k1, Fraction(0)), prod.get(k2, Fraction(0))
                    a = (p1 * b1.get(k2, Fraction(0)) - p2 * b1.get(k1, Fraction(0))) / det
                    b = (b0.get(k1, Fraction(0)) * p2 - b0.get(k2, Fraction(0)) * p1) / det
                    must(z_add(z_scale(a, b0), z_scale(b, b1)) == prod, "Not in 2-dim Q(sqrt(5)) span")
                    return a, b
        raise RuntimeError("Independent coordinates not found")

    M7 = [[Fraction(0)] * 7 for _ in range(7)]
    for ci, cm in enumerate(cent_basis):
        M7[0][ci] = scalar_ratio(z_mul(cm, pr_triv), pr_triv)
        M7[1][ci] = scalar_ratio(z_mul(cm, pr_sign), pr_sign)
        M7[2][ci] = scalar_ratio(z_mul(cm, pr_P2), pr_P2)
        M7[3][ci], M7[4][ci] = pair_coords(z_mul(cm, pr_std), pr_std, pr_std_phi)
        M7[5][ci], M7[6][ci] = pair_coords(z_mul(cm, pr_P5), pr_P5, pr_P5_phi)
    M7_inv = mat_inv_q(M7)

    def central_from_target(tvec: list[int]) -> dict:
        out: dict[int, Fraction] = {}
        for ci in range(7):
            cf = sum(M7_inv[ci][r] * tvec[r] for r in range(7))
            if cf != 0:
                out = z_add(out, z_scale(cf, cent_basis[ci]))
        return out

    e_triv = central_from_target([1, 0, 0, 0, 0, 0, 0])
    e_sign = central_from_target([0, 1, 0, 0, 0, 0, 0])
    e_P2 = central_from_target([0, 0, 1, 0, 0, 0, 0])
    e_std = central_from_target([0, 0, 0, 1, 0, 0, 0])
    e_P5 = central_from_target([0, 0, 0, 0, 0, 1, 0])
    for nm, el in [("triv", e_triv), ("sign", e_sign), ("P2", e_P2), ("std", e_std), ("P5", e_P5)]:
        must(z_mul(el, el) == el, f"D_10 {nm} not idempotent")
    must(z_add(z_add(e_triv, e_sign), z_add(z_add(e_P2, e_std), e_P5)) == one_L, "D_10 central idempotents != 1")

    # Verify the 3-block 1/5 decomposition (denoms purely powers of 5!) and 2-block 1/2 decomposition (powers of 2!)
    e5_B1 = z_add(z_add(e_triv, e_sign), e_P2)
    e5_B2 = e_P5
    e5_B3 = e_std
    e2_B1 = e_P2
    e2_B2 = z_add(z_add(e_triv, e_sign), z_add(e_std, e_P5))
    must(z_denom(e5_B1) == 5 and z_denom(e5_B2) == 5 and z_denom(e5_B3) == 5, f"D_10 1/5 denoms: {z_denom(e5_B1)},{z_denom(e5_B2)},{z_denom(e5_B3)}")
    must(z_denom(e2_B1) == 2 and z_denom(e2_B2) == 2, f"D_10 1/2 denoms: {z_denom(e2_B1)},{z_denom(e2_B2)}")

    # Verify the NON-TRIVIAL RANK-2 DEDEKIND CORNER R_0 = Z[(1+sqrt(5))/2] in Block2_1/5 (e_gal_Y0) and Block3_1/5 (f_B3)!
    # In Block2_1/5 (K=P_5, Case I): Lemma 3.3 gives integral c = -(zeta_5 + zeta_5^2) with Tr_{Z/2}(c) = 1!
    c_P5 = z_scale(-1, z_add(t0_5, z_mul(t0_5, t0_5)))
    e_gal_Y0 = z_mul(z_mul(e5_B2, c_P5), z_add(e_obj[3], s_Y0))
    must(z_mul(e_gal_Y0, e_gal_Y0) == e_gal_Y0, "D_10 Galois idempotent e_gal_Y0 failed idempotence")
    # Check corner e_gal_Y0 * Lambda_{D_10} * e_gal_Y0 has exact dimension 2 (spanned by e_gal_Y0 and phi_P5 * e_gal_Y0)
    # AND satisfies the golden-ratio Dedekind minimal polynomial phi^2 + phi - 1 = 0 (since (z+z^4)^2 + (z+z^4) - 1 = 0)!
    phi_cor_B2 = z_mul(e_gal_Y0, phi_P5)
    must(z_sub(z_add(z_mul(phi_cor_B2, phi_cor_B2), phi_cor_B2), e_gal_Y0) == {}, "Block2_1/5 corner fails golden ratio polynomial")
    # Check every corner element e_gal_Y0 * b_a * e_gal_Y0 lies in Z[1/5]-span of {e_gal_Y0, phi_cor_B2}!
    lcm_b2 = 1
    for a in range(dimL):
        x = z_mul(z_mul(e_gal_Y0, {a: Fraction(1)}), e_gal_Y0)
        if x:
            c0, c1 = pair_coords(x, e_gal_Y0, phi_cor_B2)
            lcm_b2 = math.lcm(lcm_b2, c0.denominator, c1.denominator)
    t_b2 = lcm_b2
    while t_b2 % 5 == 0:
        t_b2 //= 5
    must(t_b2 == 1, f"Block2_1/5 corner has non-5 denom factor {t_b2}")

    # Check Block3_1/5 (K={1}, Case II-free): corner f_B3 = e5_B3 * e_X0 ALSO has rank 2 = Z[(1+sqrt(5))/2, 1/5].
    f_B3 = z_mul(e5_B3, e_obj[0])
    z_phi_std = central_from_target([0, 0, 0, 0, 1, 0, 0])
    phi_cor_B3 = z_mul(f_B3, z_phi_std)
    must(z_sub(z_add(z_mul(phi_cor_B3, phi_cor_B3), phi_cor_B3), f_B3) == {}, "Block3_1/5 corner fails golden ratio polynomial")
    lcm_b3 = 1
    for a in range(dimL):
        x = z_mul(z_mul(f_B3, {a: Fraction(1)}), f_B3)
        if x:
            c0, c1 = pair_coords(x, f_B3, phi_cor_B3)
            lcm_b3 = math.lcm(lcm_b3, c0.denominator, c1.denominator)
    t_b3 = lcm_b3
    while t_b3 % 5 == 0:
        t_b3 //= 5
    must(t_b3 == 1, f"Block3_1/5 corner has non-5 denom factor {t_b3}")

    def check_pure_power(n: int, p: int, label: str) -> None:
        t = n
        while t % p == 0:
            t //= p
        must(t == 1, f"{label}: denominator {n} is not a power of {p}")

    # Full Morita completeness sum u_a v_a = e_B on ALL FIVE blocks of Lambda_{D_10}!
    # 1. Block1_1/5 (corner K_2[1/5]):
    u_Y0, v_Y0 = z_scale(Fraction(1, 5), z_mul(e5_B1, a5_01)), z_mul(a5_10, e5_B1)
    must(z_add(z_mul(e5_B1, p2_id), z_mul(u_Y0, v_Y0)) == e5_B1, "D_10 Block1_1/5 Morita completeness failed")

    # 2. Block2_1/5 (rank-2 Dedekind corner e_gal_Y0 = Z[(1+sqrt(5))/2, 1/5]):
    #    On Y0: Lemma 3.3(3) with q = 5 gives U_j = t0_5^j * (e_Y0 + s_Y0) * e_gal_Y0,
    #    V_j = e_gal_Y0 * (t0_5^{5-j} - e_Y0), sum_{j=1}^4 (1/5) U_j V_j = e5_B2 * e_Y0.
    #    On Y2: conjugate via a5_20 * (1 - t0_5)^{-1} and a5_02, where
    #    (1 - t0_5)^{-1} = (-1/5) * (t0_5 + 2*t0_5^2 + 3*t0_5^3 + 4*t0_5^4) on e5_B2 * e_Y0.
    t0_pows = [e_obj[3]]
    for _ in range(4):
        t0_pows.append(z_mul(t0_pows[-1], t0_5))
    Ns_Y0 = z_mul(e5_B2, z_add(e_obj[3], s_Y0))
    inv_1mt0 = z_scale(
        Fraction(-1, 5),
        z_add(
            z_add(t0_pows[1], z_scale(2, t0_pows[2])),
            z_add(z_scale(3, t0_pows[3]), z_scale(4, t0_pows[4])),
        ),
    )
    pairs_B2: list[tuple[dict, dict]] = []
    for j in range(1, 5):
        uj = z_scale(Fraction(1, 5), z_mul(z_mul(t0_pows[j], Ns_Y0), e_gal_Y0))
        vj = z_mul(e_gal_Y0, z_sub(t0_pows[5 - j], e_obj[3]))
        pairs_B2.append((uj, vj))
        pairs_B2.append((z_mul(z_mul(a5_20, inv_1mt0), uj), z_mul(vj, a5_02)))
    sum_B2: dict[int, Fraction] = {}
    for u, v in pairs_B2:
        must(z_mul(u, e_gal_Y0) == u and z_mul(e_gal_Y0, v) == v, "D_10 Block2_1/5 pair not supported on e_gal_Y0")
        check_pure_power(z_denom(u), 5, "D_10 Block2_1/5 u")
        check_pure_power(z_denom(v), 5, "D_10 Block2_1/5 v")
        sum_B2 = z_add(sum_B2, z_mul(u, v))
    must(sum_B2 == e5_B2, "D_10 Block2_1/5 Morita completeness sum u_a v_a != e5_B2")

    # 3. Block3_1/5 (rank-2 Dedekind corner f_B3 = Z[(1+sqrt(5))/2, 1/5]):
    #    Over the corner field F = Q(phi) (phi^2 + phi - 1 = 0), compute F-dual Morita pairs on X0, X1, X2, Y2.
    def f_add(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] + y[0], x[1] + y[1])

    def f_sub(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] - y[0], x[1] - y[1])

    def f_mul(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        # (a + b*phi)(c + d*phi) = (ac + bd) + (ad + bc - bd)*phi since phi^2 = 1 - phi
        return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

    def f_inv(x: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        norm = x[0] * x[0] - x[0] * x[1] - x[1] * x[1]
        must(norm != 0, "Singular element in Q(sqrt(5))")
        return ((x[0] - x[1]) / norm, -x[1] / norm)

    def f_mat_inv(M: list[list[tuple[Fraction, Fraction]]]) -> list[list[tuple[Fraction, Fraction]]]:
        n = len(M)
        z0 = (Fraction(0), Fraction(0))
        z1 = (Fraction(1), Fraction(0))
        aug = [list(M[i]) + [z1 if i == j else z0 for j in range(n)] for i in range(n)]
        for col in range(n):
            piv = next((r for r in range(col, n) if aug[r][col] != z0), -1)
            must(piv != -1, "Singular Gram matrix over Q(sqrt(5)) in Block3_1/5")
            aug[col], aug[piv] = aug[piv], aug[col]
            inv_p = f_inv(aug[col][col])
            aug[col] = [f_mul(inv_p, x) for x in aug[col]]
            for r in range(n):
                if r != col and aug[r][col] != z0:
                    fac = aug[r][col]
                    aug[r] = [f_sub(aug[r][j], f_mul(fac, aug[col][j])) for j in range(2 * n)]
        return [row[n:] for row in aug]

    def to_vL(el: dict) -> list[Fraction]:
        return [el.get(k, Fraction(0)) for k in range(dimL)]

    pairs_B3: list[tuple[dict, dict]] = [(f_B3, f_B3)]
    for j_obj, deg in [(1, 0), (2, 1), (4, 1)]:
        # Build F-basis Us of e5_B3 * Hom(X0, j_obj, deg) * f_B3
        Us: list[dict] = []
        Uv: list[list[Fraction]] = []
        for idx in block_indices[(j_obj, 0, deg)]:
            m = z_mul(z_mul(e5_B3, {idx: Fraction(1)}), f_B3)
            if not m:
                continue
            vm = to_vL(m)
            _, pivs = gauss_rref(Uv + [vm])
            if len(pivs) > len(Uv):
                Us.append(m)
                Uv.append(vm)
                Uv.append(to_vL(z_mul(m, phi_cor_B3)))
        # Build F-basis Vs of f_B3 * Hom(j_obj, X0, deg) * e5_B3
        Vs: list[dict] = []
        Vv: list[list[Fraction]] = []
        for idx in block_indices[(0, j_obj, deg)]:
            m = z_mul(z_mul(f_B3, {idx: Fraction(1)}), e5_B3)
            if not m:
                continue
            vm = to_vL(m)
            _, pivs = gauss_rref(Vv + [vm])
            if len(pivs) > len(Vv):
                Vs.append(m)
                Vv.append(vm)
                Vv.append(to_vL(z_mul(phi_cor_B3, m)))
        r_f = len(Us)
        must(r_f == len(Vs) and r_f >= 1, f"D_10 Block3_1/5 F-rank mismatch at obj {j_obj}")
        G_f = [[pair_coords(z_mul(Vs[a], Us[b]), f_B3, phi_cor_B3) for b in range(r_f)] for a in range(r_f)]
        G_inv = f_mat_inv(G_f)
        for b in range(r_f):
            vd: dict[int, Fraction] = {}
            for a in range(r_f):
                c0, c1 = G_inv[b][a]
                if c0 != 0:
                    vd = z_add(vd, z_scale(c0, Vs[a]))
                if c1 != 0:
                    vd = z_add(vd, z_scale(c1, z_mul(phi_cor_B3, Vs[a])))
            pairs_B3.append((Us[b], vd))
    sum_B3: dict[int, Fraction] = {}
    for u, v in pairs_B3:
        must(z_mul(u, f_B3) == u and z_mul(f_B3, v) == v, "D_10 Block3_1/5 pair not supported on f_B3")
        check_pure_power(z_denom(u), 5, "D_10 Block3_1/5 u")
        check_pure_power(z_denom(v), 5, "D_10 Block3_1/5 v")
        sum_B3 = z_add(sum_B3, z_mul(u, v))
    must(sum_B3 == e5_B3, "D_10 Block3_1/5 Morita completeness sum u_a v_a != e5_B3")

    # 4 & 5. At 1/2: Block 2' (K_5 rtimes Z/2) and Block 1' (Z[1/2]):
    u_X0, v_X0 = z_scale(Fraction(1, 2), z_mul(e2_B2, a2_01)), z_mul(a2_10, e2_B2)
    u_X2, v_X2 = z_scale(Fraction(1, 2), z_mul(e2_B2, a2_21)), z_mul(a2_12, e2_B2)
    must(z_add(z_add(z_mul(e2_B2, p5_id), z_mul(u_X0, v_X0)), z_mul(u_X2, v_X2)) == e2_B2, "D_10 Block2'_1/2 Morita completeness failed")
    f_B1p = z_mul(e2_B1, e_obj[0])
    must(z_add(f_B1p, z_mul(z_scale(Fraction(1, 2), z_mul(e2_B1, a2_20)), z_mul(a2_02, e2_B1))) == e2_B1, "D_10 Block1'_1/2 Morita failed")
    print(
        f"  PASS Part A: Lambda_{{D_10}} ({dimL}-dim, center dim 7, 1/5 & 1/2 block denoms 5 & 2, "
        f"all 5 Morita blocks complete including rank-2 Dedekind corners Z[(1+sqrt(5))/2] lcm_denoms=({lcm_b2},{lcm_b3})) verified."
    )


# ==============================================================================
# PART B: Live 4-step Case I Dedekind Descent + Coset Averaging on R(Z/7) rtimes Z/6
#         with Z/1372Z-torsion (2^2 * 7^3) + sharp negative controls
# ==============================================================================

def verify_part_b_dedekind_coset_descent() -> None:
    print("[Part B] Running live 4-step Case I Dedekind descent + coset averaging on R(Z/7) rtimes Z/6 (Z/1372Z torsion)...")
    # Group action: K = Z/7 (generator z, z^7 = 1), W = Z/6 = <g> acting by g z g^{-1} = z^3!
    # Sylow 3-subgroup P = <g^2> = {1, g^2, g^4} (z -> z^2 -> z^4 -> z), index [W : P] = 2 (coset reps {1, g})!
    # Algebra A = R(Z/7) rtimes Z/6 has rank 7 * 6 = 42 over Z! Basis: (k, a) = z^k * g^a (k in 0..6, a in 0..5).
    g_pows = [pow(3, a, 7) for a in range(6)]
    dimA = 42

    def idxA(k: int, a: int) -> int:
        return (k % 7) * 6 + (a % 6)

    def mulA(x: list[int], y: list[int], mod: int | None = None) -> list[int]:
        out = [0] * dimA
        for i1, v1 in enumerate(x):
            if v1 == 0:
                continue
            k1, a1 = divmod(i1, 6)
            gp = g_pows[a1]
            for i2, v2 in enumerate(y):
                if v2 == 0:
                    continue
                k2, a2 = divmod(i2, 6)
                idx = idxA(k1 + gp * k2, a1 + a2)
                out[idx] += v1 * v2
        if mod is not None:
            return [v % mod for v in out]
        return out

    def basisA(k: int, a: int) -> list[int]:
        v = [0] * dimA
        v[idxA(k, a)] = 1
        return v

    def addA(x: list[int], y: list[int], mod: int | None = None) -> list[int]:
        return [(a + b) % mod for a, b in zip(x, y)] if mod else [a + b for a, b in zip(x, y)]

    def subA(x: list[int], y: list[int], mod: int | None = None) -> list[int]:
        return [(a - b) % mod for a, b in zip(x, y)] if mod else [a - b for a, b in zip(x, y)]

    def scaleA(s: int, x: list[int], mod: int | None = None) -> list[int]:
        return [(s * a) % mod for a in x] if mod else [s * a for a in x]

    # Step 1: Integral projector D = 7 * p_{7,7} = 7 - (1 + z + ... + z^6) in R(Z/7) <= A!
    Phi7 = [0] * dimA
    for k in range(7):
        Phi7[idxA(k, 0)] = 1
    D_el = subA(scaleA(7, basisA(0, 0)), Phi7)
    # Check Phi7 * D == 0 identically in A AND D is central in A!
    must(mulA(Phi7, D_el) == [0] * dimA, "Phi7 * D != 0 in A")
    for gen in [basisA(1, 0), basisA(0, 1)]:
        must(mulA(D_el, gen) == mulA(gen, D_el), "D not central in A")

    # Step 2: Integral Galois descent elements in R(Z/7) rtimes P (P = {0, 2, 4}):
    # Orbit reps of P on {1..6}: {1, 3} (orbits {1,2,4} and {3,6,5}), so c = -(z + z^3)!
    c_el = scaleA(-1, addA(basisA(1, 0), basisA(3, 0)))
    N_P = addA(addA(basisA(0, 0), basisA(0, 2)), basisA(0, 4))
    e_el = mulA(c_el, N_P)
    # Verify e^2 == e modulo Phi7 (i.e. on D * A, e^2 * D == e * D identically in A!)
    must(mulA(mulA(e_el, e_el), D_el) == mulA(e_el, D_el), "e^2 D != e D")

    # Integral U_j = z^j * N_P, V_j = e * (z^{-j} - 1) for j=1..6!
    U_list = [mulA(basisA(j, 0), N_P) for j in range(1, 7)]
    V_list = [mulA(e_el, subA(basisA(-j, 0), basisA(0, 0))) for j in range(1, 7)]
    sum_UV = [0] * dimA
    for Uj, Vj in zip(U_list, V_list):
        sum_UV = addA(sum_UV, mulA(Uj, Vj))
    must(mulA(sum_UV, D_el) == scaleA(7, D_el), "sum U_j V_j D != 7 D")

    # Build a LIVE torsion extension 0 -> N -> E -> M -> 0 of A-modules:
    # M = A (free rank 42 over Z), N = A / 1372A (has 2^2 * 7^3 torsion!), twisted by a random Z-linear H!
    MOD = 1372  # 4 * 343 (tests BOTH 2^2 coset torsion AND 7^3 Galois-descent torsion!)
    rng = random.Random(2026)
    H = [[rng.randrange(MOD) for _ in range(dimA)] for _ in range(dimA)]

    def mat_left(r_vec: list[int], mod: int | None = None) -> list[list[int]]:
        cols = [mulA(r_vec, basisA(*divmod(c, 6)), mod) for c in range(dimA)]
        return [[cols[c][r] for c in range(dimA)] for r in range(dimA)]

    def mm_mod(X: list[list[int]], Y: list[list[int]]) -> list[list[int]]:
        return [[sum(X[i][t] * Y[t][j] for t in range(dimA)) % MOD for j in range(dimA)] for i in range(dimA)]

    def add_m(X: list[list[int]], Y: list[list[int]]) -> list[list[int]]:
        return [[(X[i][j] + Y[i][j]) % MOD for j in range(dimA)] for i in range(dimA)]

    def scale_m(s: int, X: list[list[int]]) -> list[list[int]]:
        return [[(s * x) % MOD for x in row] for row in X]

    # Action on sections (C_m, G_n) of E -> M:
    def act_sec(r_vec: list[int], sec: tuple[list[list[int]], list[list[int]]]) -> tuple[list[list[int]], list[list[int]]]:
        C_m, G_n = sec
        Mr = mat_left(r_vec, None)
        Nr = [[x % MOD for x in row] for row in Mr]
        new_C = mm(Mr, C_m)
        t1 = mm_mod(Nr, G_n)
        NrH = mm_mod(Nr, H)
        HMr = mm_mod(H, Nr)
        diff = [[(NrH[i][j] - HMr[i][j]) % MOD for j in range(dimA)] for i in range(dimA)]
        return (new_C, add_m(t1, mm_mod(diff, C_m)))

    def comp_r(sec: tuple[list[list[int]], list[list[int]]], r_vec: list[int]) -> tuple[list[list[int]], list[list[int]]]:
        Mr = mat_left(r_vec, None)
        Nr = [[x % MOD for x in row] for row in Mr]
        return (mm(sec[0], Mr), mm_mod(sec[1], Nr))

    def add_s(s1: tuple, s2: tuple) -> tuple:
        return (madd(s1[0], s2[0]), add_m(s1[1], s2[1]))

    def scale_s(k: int, s1: tuple) -> tuple:
        return (mscale(k, s1[0]), scale_m(k, s1[1]))

    # Construct an intentionally corrupted R_0^{int}-linear section gamma_0 on E_2' = e*D*E -> M_2' = e*D*M.
    # R_0^{int} = Z[eta_0] where eta_0 = z + z^2 + z^4 (satisfies eta_0^2 + eta_0 + 2 = 0 mod Phi_7).
    # Let pi_0 project sum x_{k,a} z^k g^a onto the a = 0 component sum_k x_{k,0} z^k.
    # Since eta_0 and D have g-exponent 0, pi_0 commutes with left multiplication by eta_0 and D,
    # so pert_R0 = e * pi_0 maps e*D*M into e*D*N, is strictly R_0^{int}-linear, and fails P- and g-linearity.
    eta0 = addA(addA(basisA(1, 0), basisA(2, 0)), basisA(4, 0))
    pi0_mat = zeros(dimA, dimA)
    for k in range(7):
        pi0_mat[idxA(k, 0)][idxA(k, 0)] = 1
    e_mat = [[x % MOD for x in row] for row in mat_left(e_el, None)]
    eD_mat = [[x % MOD for x in row] for row in mat_left(mulA(e_el, D_el), None)]
    pert_R0 = mm_mod(e_mat, pi0_mat)
    must(mm_mod(pert_R0, eD_mat) != zeros(dimA, dimA), "pert_R0 vanished on e*D*M")
    Phi7_mat = [[x % MOD for x in row] for row in mat_left(Phi7, None)]
    must(mm_mod(Phi7_mat, mm_mod(pert_R0, eD_mat)) == zeros(dimA, dimA), "pert_R0(e*D*M) not killed by Phi7")

    # Section gamma_0 = (I, -H + pert_R0) on M_2' = e*D*M -> E_2' = e*D*E!
    sec_0 = (eye(dimA), add_m(scale_m(-1, H), pert_R0))
    # Verify gamma_0 is strictly R_0^{int}-linear on e*D*M (commutes with eta0 on e*D*M) AND lands in e*D*E!
    eD_el = mulA(e_el, D_el)
    must(act_sec(eta0, comp_r(sec_0, eD_el)) == comp_r(sec_0, mulA(eta0, eD_el)), "gamma_0 not R_0-linear on e*D*M")
    # Verify gamma_0 is NOT A-linear (fails on z or g^2 or g on D*M)!
    must(
        act_sec(basisA(0, 2), comp_r(sec_0, D_el)) != comp_r(sec_0, mulA(basisA(0, 2), D_el)),
        "gamma_0 accidentally P-linear on D*M",
    )

    # Step 3: Cleared-denominator Morita transfer on D*M:
    #   gamma_P(y) = 7 * sum_{j=1}^6 U_j * gamma_0(V_j * D * y)
    acc_P = (zeros(dimA, dimA), zeros(dimA, dimA))
    for Uj, Vj in zip(U_list, V_list):
        acc_P = add_s(acc_P, act_sec(Uj, comp_r(sec_0, Vj)))
    gamma_P = comp_r(scale_s(7, acc_P), D_el)

    # NEGATIVE CONTROL 1: Replacing R_0^{int}-linear gamma_0 with a purely Z-linear section (NOT commuting with eta0!)
    # MUST FAIL (R(Z/7) rtimes P)-linearity, proving Lemma 3.2 (Dedekind R_0-projectivity, not mere Z-freeness) is essential!
    bad_R = [[rng.randrange(MOD) for _ in range(dimA)] for _ in range(dimA)]
    sec_0_not_R0 = (eye(dimA), add_m(scale_m(-1, H), mm_mod(e_mat, bad_R)))
    acc_bad = (zeros(dimA, dimA), zeros(dimA, dimA))
    for Uj, Vj in zip(U_list, V_list):
        acc_bad = add_s(acc_bad, act_sec(Uj, comp_r(sec_0_not_R0, Vj)))
    gamma_P_bad = comp_r(scale_s(7, acc_bad), D_el)
    bad_ok = (
        act_sec(basisA(1, 0), gamma_P_bad) == comp_r(gamma_P_bad, basisA(1, 0))
        and act_sec(basisA(0, 2), gamma_P_bad) == comp_r(gamma_P_bad, basisA(0, 2))
    )
    must(not bad_ok, "Negative control 1 failed: non-R_0-linear section unexpectedly yielded P-linear transfer!")

    # Positive check for Step 3: WITH R_0^{int}-linear gamma_0, gamma_P IS strictly (R(Z/7) rtimes P)-linear on D*M!
    must(act_sec(basisA(1, 0), gamma_P) == comp_r(gamma_P, basisA(1, 0)), "gamma_P failed z-linearity")
    must(act_sec(basisA(0, 2), gamma_P) == comp_r(gamma_P, basisA(0, 2)), "gamma_P failed P-linearity")
    # NEGATIVE CONTROL 2: gamma_P is STILL NOT g-linear before Step 4 coset averaging!
    must(act_sec(basisA(0, 1), gamma_P) != comp_r(gamma_P, basisA(0, 1)), "gamma_P accidentally g-linear before averaging")

    # Step 4: Coset averaging over W / P = {1, g} WITHOUT dividing by 2.
    g_el, ginv_el = basisA(0, 1), basisA(0, 5)
    gamma_W = add_s(gamma_P, act_sec(g_el, comp_r(gamma_P, ginv_el)))
    # Verify strict (R(Z/7) rtimes Z/6)-linearity on D*M -> D*E under full Z/1372Z torsion.
    must(act_sec(basisA(1, 0), gamma_W) == comp_r(gamma_W, basisA(1, 0)), "gamma_W failed z-linearity")
    must(act_sec(basisA(0, 1), gamma_W) == comp_r(gamma_W, basisA(0, 1)), "gamma_W failed g-linearity")
    # Verify beta(gamma_W(y)) = 2 * 7^2 * D * y = 98 * D * y (coprime to p = 3).
    must(gamma_W[0] == mscale(98, mat_left(D_el, None)), "gamma_W beta-factor != 98*D")

    # NEGATIVE CONTROL 3: Dynamic kernel vs. image on 0 -> Z(1+z+z^2) -> Z[z]/(z^3-1) -> Z[zeta_3] -> 0.
    # Build the exact 3x3 multiplication matrix of Phi_3(z) = 1 + z + z^2 on Z[z]/(z^3-1) (basis 1, z, z^2)
    # and the exact 2x3 quotient matrix Q_beta: Z[z]/(z^3-1) ->> Z[zeta_3] (basis 1, zeta_3).
    M_Phi3 = [[1, 1, 1], [1, 1, 1], [1, 1, 1]]
    Q_beta = [[1, 0, -1], [0, 1, -1]]
    ker_Phi3 = ker_z_via_saturation(M_Phi3, 3)
    must(len(ker_Phi3) == 2, f"Expected rank 2 for ker_Z(Phi_3), got {len(ker_Phi3)}")
    ker_cols = [[ker_Phi3[c][r] for c in range(2)] for r in range(3)]
    beta_ker = mm(Q_beta, ker_cols)
    must(abs_det_z(beta_ker) == 3, "Negative control 3: expected index 3 for beta(ker_Z(Phi_3))")
    # Meanwhile D = 3 - Phi_3 satisfies M_Phi3 * D_mat = 0 AND Q_beta * D_mat = 3 * Q_beta (surjects onto 3*Z[zeta_3] = D*M).
    D3_mat = [[3 * (1 if i == j else 0) - M_Phi3[i][j] for j in range(3)] for i in range(3)]
    must(mm(M_Phi3, D3_mat) == zeros(3, 3), "D3_mat not annihilated by Phi_3")
    must(mm(Q_beta, D3_mat) == mscale(3, Q_beta), "Q_beta * D3_mat != 3 * Q_beta")
    print(
        f"  PASS Part B: 4-step Dedekind descent (R_0 = Z[(1+sqrt(-7))/2]) + coset averaging (index 2) "
        f"verified on Z/{MOD}Z torsion (beta-factor 98, gcd(98,3)=1), plus all 3 negative controls."
    )


def main() -> None:
    verify_part_a_d10()
    verify_part_b_dedekind_coset_descent()
    print("\nALL INDEPENDENT VERIFICATION SUITES PASSED WITH ZERO ERRORS.")


if __name__ == "__main__":
    main()
