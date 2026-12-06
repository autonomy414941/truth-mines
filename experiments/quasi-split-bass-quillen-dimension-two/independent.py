#!/usr/bin/env python3
"""Independent computational verifier using distinct representations and algorithms.

Avoids sharing the {1, t} presentation or c = r*omega - N(b)*t formula from verify.py
for Theorems 3.1, 3.2, 4.1(a), and the exterior-square isomorphism:
1. Represents F_4/F_2 (X^2+X+1) and F_9/F_3 (X^2+1) via 2x2 companion matrices with
   Frobenius involution M -> M^p (and split (F_2 x F_2)/F_2 via direct swap pairs),
   discovers BOTH upper and lower unitriangular generators directly from M^* H M = H,
   and runs Cayley-graph BFS confirming |E_{SU_3}| = |SU_3| (orders 216, 168, 6048).
2. Verifies 64-dimensional Clifford algebra Cl(H^2 perp N) lifts 1 + e_i u, 1 + f_i u
   for all i in {1, 2} over Z and F_2, plus the exterior-square map ^2 A_3 -> ^2 D_3
   checking full polar bilinear form b_q on all 36 basis pairs, all diagonal matrices
   in SU_4, and 200 distinct BFS-generated elements of E_U4 via ext2_action.
3. Independently verifies: (a) SU_4 vector BFS checking exact set equality with all 135
   isotropic vectors of (F_4)^4 and verifying unitarity of every BFS generator;
   (b) true bidirectional Lemma 2.2(2) (V(x) -> S_y AND S_y -> V(x) with non-1 units
   h(0) = 5 in (Z/6)^x) verified in the common Laurent ring (Z/6)[x, x^-1];
   (c) Proposition 2.3(1) norm-monic divisibility; (d) Lemma 2.4 s-adic conjugation
   at exact precision mM + 2q; and (e) full non-SL_2 characteristic-5 Theorem 3.2
   pole-order reduction over (F_5[X]/(X^2 - 2))[y][s, s^-1] (saturation, nontrivial U != I_3,
   algorithmic xgcd Bezout W' with nontrivial q0(y)).
4. Real-code-path independent negative controls (INC1-INC3):
   - INC1: mismatching iota_bad with mu = lambda * omega^-1 inside the real char-5
     Theorem 3.2 step fails to drop pole order when omega^2 != 1;
   - INC2: passing non-unit h(0) = 2 into convert_Sy_to_Vx over Z/6 raises RuntimeError;
   - INC3: under-approximating cut (2 instead of 5) on the EXACT SAME inputs as the
     positive Lemma 2.4 check inside run_s_adic_density_step yields min_exp < 0.

Uses Python 3 standard library only and explicit RuntimeError checks so all checks
remain active under `python3 -E -B -O`.
"""
from __future__ import annotations

import random
from collections import deque


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"INDEPENDENT VERIFICATION FAILED: {msg}")


# =============================================================================
# 1. Independent Representation: 2x2 Companion Matrices + Frobenius Conjugation
# =============================================================================


class MatrixQuadField:
    """Quadratic field F_{p^2} = F_p[X]/(X^2 + a1 X + a0) represented as 2x2 matrices over F_p."""

    def __init__(self, p: int, a1: int, a0: int):
        self.p = p
        self.C = ((0, (-a0) % p), (1, (-a1) % p))
        self.zero = ((0, 0), (0, 0))
        self.one = ((1, 0), (0, 1))
        self.elts = [
            self.add(self.scale(u, self.one), self.scale(v, self.C))
            for u in range(p)
            for v in range(p)
        ]

    def scale(self, s: int, A: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        p = self.p
        return (((s * A[0][0]) % p, (s * A[0][1]) % p), ((s * A[1][0]) % p, (s * A[1][1]) % p))

    def add(self, A: tuple[tuple[int, int], tuple[int, int]], B: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        p = self.p
        return (
            ((A[0][0] + B[0][0]) % p, (A[0][1] + B[0][1]) % p),
            ((A[1][0] + B[1][0]) % p, (A[1][1] + B[1][1]) % p),
        )

    def sub(self, A: tuple[tuple[int, int], tuple[int, int]], B: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        p = self.p
        return (
            ((A[0][0] - B[0][0]) % p, (A[0][1] - B[0][1]) % p),
            ((A[1][0] - B[1][0]) % p, (A[1][1] - B[1][1]) % p),
        )

    def neg(self, A: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        return self.sub(self.zero, A)

    def mul(self, A: tuple[tuple[int, int], tuple[int, int]], B: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        p = self.p
        return (
            (
                (A[0][0] * B[0][0] + A[0][1] * B[1][0]) % p,
                (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % p,
            ),
            (
                (A[1][0] * B[0][0] + A[1][1] * B[1][0]) % p,
                (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % p,
            ),
        )

    def conj(self, A: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]]:
        res = self.one
        for _ in range(self.p):
            res = self.mul(res, A)
        return res

    def inv(self, A: tuple[tuple[int, int], tuple[int, int]]) -> tuple[tuple[int, int], tuple[int, int]] | None:
        p = self.p
        det = (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % p
        if det == 0:
            return None
        di = pow(det, -1, p)
        return (
            ((A[1][1] * di) % p, ((-A[0][1]) * di) % p),
            (((-A[1][0]) * di) % p, (A[0][0] * di) % p),
        )


class SplitPairAlgebra:
    """Direct product F_p x F_p with swap involution (a, b) -> (b, a)."""

    def __init__(self, p: int):
        self.p = p
        self.zero = (0, 0)
        self.one = (1, 1)
        self.elts = [(a, b) for a in range(p) for b in range(p)]

    def add(self, x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] + y[0]) % self.p, (x[1] + y[1]) % self.p)

    def sub(self, x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] - y[0]) % self.p, (x[1] - y[1]) % self.p)

    def neg(self, x: tuple[int, int]) -> tuple[int, int]:
        return ((-x[0]) % self.p, (-x[1]) % self.p)

    def mul(self, x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] * y[0]) % self.p, (x[1] * y[1]) % self.p)

    def conj(self, x: tuple[int, int]) -> tuple[int, int]:
        return (x[1], x[0])


def mat3_mul(A_ring: object, A: tuple[object, ...], B: tuple[object, ...]) -> tuple[object, ...]:
    out = []
    for i in range(3):
        i3 = 3 * i
        for j in range(3):
            s = A_ring.zero
            s = A_ring.add(s, A_ring.mul(A[i3], B[j]))
            s = A_ring.add(s, A_ring.mul(A[i3 + 1], B[3 + j]))
            s = A_ring.add(s, A_ring.mul(A[i3 + 2], B[6 + j]))
            out.append(s)
    return tuple(out)


def mat3_is_su3(A_ring: object, M: tuple[object, ...]) -> bool:
    z, o = A_ring.zero, A_ring.one
    H = (z, z, o, z, o, z, o, z, z)
    Md = tuple(A_ring.conj(M[3 * j + i]) for i in range(3) for j in range(3))
    if mat3_mul(A_ring, mat3_mul(A_ring, Md, H), M) != H:
        return False
    t1 = A_ring.mul(M[0], A_ring.sub(A_ring.mul(M[4], M[8]), A_ring.mul(M[5], M[7])))
    t2 = A_ring.mul(M[1], A_ring.sub(A_ring.mul(M[3], M[8]), A_ring.mul(M[5], M[6])))
    t3 = A_ring.mul(M[2], A_ring.sub(A_ring.mul(M[3], M[7]), A_ring.mul(M[4], M[6])))
    return A_ring.add(A_ring.sub(t1, t2), t3) == o


def verify_cayley_bfs_su3() -> None:
    """Discover both U^+ and U^- independently from M^* H M = H and run Cayley-graph BFS."""
    print("[1/4] Independent Check 1: Companion-matrix / Frobenius BFS of E_{SU_3} = SU_3...")
    cases = [
        ("SU_3(F_4/F_2) via X^2+X+1", MatrixQuadField(2, 1, 1), 216),
        ("SU_3((F_2 x F_2)/F_2) via direct swap", SplitPairAlgebra(2), 168),
        ("SU_3(F_9/F_3) via X^2+1", MatrixQuadField(3, 0, 1), 6048),
    ]
    for label, A_ring, expected_order in cases:
        z, o = A_ring.zero, A_ring.one
        I3 = (o, z, z, z, o, z, z, z, o)
        # Discover upper and lower unitriangular SU_3 matrices independently from scratch
        gens = []
        for a in A_ring.elts:
            for b in A_ring.elts:
                for c in A_ring.elts:
                    up = (o, a, c, z, o, b, z, z, o)
                    if up != I3 and mat3_is_su3(A_ring, up):
                        gens.append(up)
                    dn = (o, z, z, b, o, z, c, a, o)
                    if dn != I3 and mat3_is_su3(A_ring, dn):
                        gens.append(dn)
        bfs_gens = gens if expected_order <= 300 else gens[:8] + gens[-4:]
        visited = {I3}
        q = deque([I3])
        while q:
            cur = q.popleft()
            for g in bfs_gens:
                nxt = mat3_mul(A_ring, g, cur)
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        if len(visited) < expected_order:
            q = deque(visited)
            while q:
                cur = q.popleft()
                for g in gens:
                    nxt = mat3_mul(A_ring, g, cur)
                    if nxt not in visited:
                        visited.add(nxt)
                        q.append(nxt)
        check(len(visited) == expected_order, f"{label}: expected {expected_order}, got {len(visited)}")
        for M in list(visited)[:40]:
            check(mat3_is_su3(A_ring, M), f"BFS element outside {label}")
        print(f"    {label}: discovered {len(gens)} raw unipotents, BFS reached exact order {len(visited)}.")


# =============================================================================
# 2. Explicit Clifford Algebra Cl(H^2 perp N) & Exterior Square ^2 A_3 ~= ^2 D_3
# =============================================================================


class CliffordAlgebra6:
    """Exact 64-dimensional Clifford algebra Cl(H^2 perp N) over Z or Z/pZ."""

    def __init__(self, c_t: int, mod: int | None = None):
        self.c_t = c_t
        self.mod = mod
        self.q_diag = [0, 0, 0, 0, 1, c_t]
        self.b_mat = [[0] * 6 for _ in range(6)]
        for i, j, val in [(0, 1, 1), (2, 3, 1), (4, 5, 1)]:
            self.b_mat[i][j] = val
            self.b_mat[j][i] = val
        for i in range(6):
            self.b_mat[i][i] = 2 * self.q_diag[i]

    def _norm_c(self, x: int) -> int:
        return x % self.mod if self.mod is not None else x

    def _reduce_word(self, word: list[int]) -> dict[int, int]:
        stack: list[tuple[list[int], int]] = [(word, 1)]
        acc: dict[int, int] = {}
        while stack:
            w, coef = stack.pop()
            coef = self._norm_c(coef)
            if coef == 0:
                continue
            reduced = True
            for i in range(len(w) - 1):
                a, b = w[i], w[i + 1]
                if a == b:
                    qa = self.q_diag[a]
                    if qa != 0:
                        stack.append((w[:i] + w[i + 2 :], coef * qa))
                    reduced = False
                    break
                if a > b:
                    bab = self.b_mat[a][b]
                    if bab != 0:
                        stack.append((w[:i] + w[i + 2 :], coef * bab))
                    stack.append((w[:i] + [b, a] + w[i + 2 :], -coef))
                    reduced = False
                    break
            if reduced:
                mask = 0
                for idx in w:
                    mask |= 1 << idx
                acc[mask] = self._norm_c(acc.get(mask, 0) + coef)
                if acc[mask] == 0:
                    del acc[mask]
        return acc

    def add(self, a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
        out = dict(a)
        for m, c in b.items():
            v = self._norm_c(out.get(m, 0) + c)
            if v:
                out[m] = v
            elif m in out:
                del out[m]
        return out

    def mul(self, a: dict[int, int], b: dict[int, int]) -> dict[int, int]:
        out: dict[int, int] = {}
        for m1, c1 in a.items():
            bits1 = [i for i in range(6) if (m1 >> i) & 1]
            for m2, c2 in b.items():
                bits2 = [i for i in range(6) if (m2 >> i) & 1]
                prod = self._reduce_word(bits1 + bits2)
                c12 = self._norm_c(c1 * c2)
                for m, cm in prod.items():
                    v = self._norm_c(out.get(m, 0) + c12 * cm)
                    if v:
                        out[m] = v
                    elif m in out:
                        del out[m]
        return out

    def rev(self, a: dict[int, int]) -> dict[int, int]:
        out: dict[int, int] = {}
        for m, c in a.items():
            bits = [i for i in range(6) if (m >> i) & 1]
            for rm, rc in self._reduce_word(list(reversed(bits))).items():
                v = self._norm_c(out.get(rm, 0) + c * rc)
                if v:
                    out[rm] = v
                elif rm in out:
                    del out[rm]
        return out

    def vec(self, coords: tuple[int, ...]) -> dict[int, int]:
        out: dict[int, int] = {}
        for i, c in enumerate(coords):
            v = self._norm_c(c)
            if v:
                out[1 << i] = v
        return out

    def extract_vec(self, elem: dict[int, int]) -> tuple[int, ...]:
        for m in elem:
            check(m in (1, 2, 4, 8, 16, 32), f"Conjugation left vector subspace: mask={m}")
        return tuple(elem.get(1 << i, 0) for i in range(6))


def verify_clifford_and_a3_d3() -> None:
    """Verify Clifford Spin lifts (Z, F_2, i=1,2), polar b_q on 36 pairs, and ext2 kernel on diagonal + BFS elements."""
    print("[2/4] Independent Check 2: Clifford Spin lifts (Z, F_2, i=1,2) & ^2 A_3 -> ^2 D_3...")

    rng = random.Random(2026)
    for label, c_t, mod in [("Z (c_t=3)", 3, None), ("F_2 (c_t=1)", 1, 2)]:
        Cl = CliffordAlgebra6(c_t=c_t, mod=mod)
        one = {0: 1}

        def q3(v: tuple[int, ...]) -> int:
            val = v[0] * v[1] + v[2] * v[3] + v[4] * v[4] + v[4] * v[5] + c_t * v[5] * v[5]
            return val % mod if mod else val

        def bq3(v: tuple[int, ...], w: tuple[int, ...]) -> int:
            val = (
                v[0] * w[1] + v[1] * w[0]
                + v[2] * w[3] + v[3] * w[2]
                + 2 * v[4] * w[4] + v[4] * w[5] + v[5] * w[4] + 2 * c_t * v[5] * w[5]
            )
            return val % mod if mod else val

        for idx in (0, 1):
            e_cl = Cl.vec(tuple(1 if j == 2 * idx else 0 for j in range(6)))
            f_cl = Cl.vec(tuple(1 if j == 2 * idx + 1 else 0 for j in range(6)))
            for _ in range(10):
                u_coords = tuple(
                    0 if j in (2 * idx, 2 * idx + 1)
                    else (rng.randint(-3, 3) if mod is None else rng.randint(0, 1))
                    for j in range(6)
                )
                v_coords = tuple(rng.randint(-3, 3) if mod is None else rng.randint(0, 1) for _ in range(6))
                u_cl, v_cl = Cl.vec(u_coords), Cl.vec(v_coords)
                for base_cl, target_pos, dual_pos in [(e_cl, 2 * idx, 2 * idx + 1), (f_cl, 2 * idx + 1, 2 * idx)]:
                    g = Cl.add(one, Cl.mul(base_cl, u_cl))
                    g_inv = Cl.add(one, Cl.mul({0: -1}, Cl.mul(base_cl, u_cl)))
                    check(Cl.mul(g, g_inv) == one and Cl.mul(g, Cl.rev(g)) == one, f"Spin norm/inv failed in {label}")
                    conj_v = Cl.extract_vec(Cl.mul(Cl.mul(g, v_cl), g_inv))
                    bvu = bq3(v_coords, u_coords)
                    bv_base = v_coords[dual_pos]
                    qu = q3(u_coords)
                    expected = tuple(
                        (v_coords[j] + (bvu - qu * bv_base if j == target_pos else 0) - bv_base * u_coords[j]) % mod
                        if mod
                        else v_coords[j] + (bvu - qu * bv_base if j == target_pos else 0) - bv_base * u_coords[j]
                        for j in range(6)
                    )
                    check(conj_v == expected, f"Clifford conjugation failed (idx={idx}) in {label}")

    # 2b. Exterior-square ^2 A_3 -> ^2 D_3 using MatrixQuadField (Frobenius conjugation)
    for p, a1, a0, expected_ker in [(2, 1, 1, 1), (3, 0, 1, 2)]:
        F = MatrixQuadField(p, a1, a0)
        omega_cand = next((x for x in F.elts if x != F.zero and F.conj(x) == F.neg(x)), None)
        check(omega_cand is not None, "omega exists")
        omega = omega_cand
        omega_inv = F.inv(omega)
        check(omega_inv is not None, "omega unit")
        pairs6 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

        def m4_mul(A: tuple[tuple[object, ...], ...], B: tuple[tuple[object, ...], ...]) -> tuple[tuple[object, ...], ...]:
            out = []
            for i in range(4):
                row = []
                for j in range(4):
                    s = F.zero
                    for k in range(4):
                        s = F.add(s, F.mul(A[i][k], B[k][j]))
                    row.append(s)
                out.append(tuple(row))
            return tuple(out)

        def ext2_action(g: tuple[tuple[object, ...], ...]) -> list[list[object]]:
            return [
                [F.sub(F.mul(g[i][a], g[j][b]), F.mul(g[i][b], g[j][a])) for (a, b) in pairs6]
                for (i, j) in pairs6
            ]

        def neg_pf(v: list[object]) -> object:
            return F.sub(F.sub(F.mul(v[1], v[4]), F.mul(v[0], v[5])), F.mul(v[2], v[3]))

        def polar_neg_pf(u: list[object], v: list[object]) -> object:
            uv = [F.add(x, y) for x, y in zip(u, v)]
            return F.sub(F.sub(neg_pf(uv), neg_pf(u)), neg_pf(v))

        def J_inv(v: list[object]) -> list[object]:
            return [F.conj(v[0]), F.conj(v[4]), F.neg(F.conj(v[2])), F.neg(F.conj(v[3])), F.conj(v[1]), F.conj(v[5])]

        W_basis = [
            [F.one, F.zero, F.zero, F.zero, F.zero, F.zero],
            [F.zero, F.zero, F.zero, F.zero, F.zero, F.neg(F.one)],
            [F.zero, F.zero, omega, F.zero, F.zero, F.zero],
            [F.zero, F.zero, F.zero, F.neg(omega_inv), F.zero, F.zero],
            [F.zero, F.one, F.zero, F.zero, F.one, F.zero],
            [F.zero, F.C, F.zero, F.zero, F.conj(F.C), F.zero],
        ]
        for bv in W_basis:
            check(J_inv(bv) == bv, f"W_basis fixed by J mod {p}")

        def su4_up(s00: object, s01: object, s11: object) -> tuple[tuple[object, ...], ...]:
            return (
                (F.one, F.zero, s00, s01),
                (F.zero, F.one, F.neg(F.conj(s01)), s11),
                (F.zero, F.zero, F.one, F.zero),
                (F.zero, F.zero, F.zero, F.one),
            )

        def su4_um(s00: object, s01: object, s11: object) -> tuple[tuple[object, ...], ...]:
            return (
                (F.one, F.zero, F.zero, F.zero),
                (F.zero, F.one, F.zero, F.zero),
                (s00, s01, F.one, F.zero),
                (F.neg(F.conj(s01)), s11, F.zero, F.one),
            )

        def su4_e12(alpha: object) -> tuple[tuple[object, ...], ...]:
            return (
                (F.one, alpha, F.zero, F.zero),
                (F.zero, F.one, F.zero, F.zero),
                (F.zero, F.zero, F.one, F.zero),
                (F.zero, F.zero, F.neg(F.conj(alpha)), F.one),
            )

        gens4 = [
            su4_up(omega, F.zero, F.zero),
            su4_up(F.zero, F.C, F.zero),
            su4_up(F.zero, F.zero, omega),
            su4_um(omega, F.C, F.zero),
            su4_e12(F.C),
            su4_e12(F.one),
        ]

        for g in gens4:
            M = ext2_action(g)
            imgs = []
            for bv in W_basis:
                img = [F.zero] * 6
                for r in range(6):
                    for col in range(6):
                        img[r] = F.add(img[r], F.mul(M[r][col], bv[col]))
                check(J_inv(img) == img and neg_pf(img) == neg_pf(bv), f"ext2(g) failed on basis mod {p}")
                imgs.append(img)
            for i in range(6):
                for j in range(6):
                    check(
                        polar_neg_pf(imgs[i], imgs[j]) == polar_neg_pf(W_basis[i], W_basis[j]),
                        f"ext2(g) failed polar bilinear form on ({i}, {j}) mod {p}",
                    )

        # Kernel check on ALL diagonal matrices in SU_4 (diag(d0, d1, d0_bar^-1, d1_bar^-1), det=1)
        # PLUS 200 distinct BFS-generated elements of E_U4 passed directly through ext2_action
        I4 = tuple(tuple(F.one if i == j else F.zero for j in range(4)) for i in range(4))
        neg_I4 = tuple(tuple(F.neg(F.one) if i == j else F.zero for j in range(4)) for i in range(4))
        I6 = [[F.one if i == j else F.zero for j in range(6)] for i in range(6)]
        nz_elts = [x for x in F.elts if x != F.zero]
        diag_ker = set()
        for d0 in nz_elts:
            d0b_inv = F.inv(F.conj(d0))
            check(d0b_inv is not None, "unit")
            for d1 in nz_elts:
                d1b_inv = F.inv(F.conj(d1))
                check(d1b_inv is not None, "unit")
                det_d = F.mul(F.mul(d0, d1), F.mul(d0b_inv, d1b_inv))
                if det_d != F.one:
                    continue
                g_d = (
                    (d0, F.zero, F.zero, F.zero),
                    (F.zero, d1, F.zero, F.zero),
                    (F.zero, F.zero, d0b_inv, F.zero),
                    (F.zero, F.zero, F.zero, d1b_inv),
                )
                if ext2_action(g_d) == I6:
                    diag_ker.add(g_d)
        expected_ker_set = {I4} if expected_ker == 1 else {I4, neg_I4}
        check(diag_ker == expected_ker_set, f"Diagonal SU_4 kernel mismatch mod {p}")

        # BFS-generate 200 distinct matrices in E_U4 and check every one via ext2_action
        bfs_seen = {I4}
        q4_bfs = deque([I4])
        while q4_bfs and len(bfs_seen) < 200:
            cur_g = q4_bfs.popleft()
            for gen in gens4:
                ng = m4_mul(gen, cur_g)
                if ng not in bfs_seen:
                    bfs_seen.add(ng)
                    q4_bfs.append(ng)
                    if len(bfs_seen) >= 200:
                        break
        check(len(bfs_seen) == 200, "Expected 200 distinct BFS elements in E_U4")
        for g_el in bfs_seen:
            in_ker = ext2_action(g_el) == I6
            check(in_ker == (g_el in expected_ker_set), f"Unexpected kernel element in 200-element E_U4 BFS mod {p}")

    print("    Clifford Spin lifts (Z, F_2, i=1,2) & ^2 A_3 -> ^2 D_3 (36-pair b_q + full diag & 200-BFS ker): PASSED.")


# =============================================================================
# 3. Independent Checks: SU_4 Vector BFS, Bidirectional Lemma 2.2(2), Prop 2.3(1),
#    Lemma 2.4, and Full Non-SL_2 Char-5 Theorem 3.2
# =============================================================================


def convert_Vx_to_Sy(g_x: list[int], f_x: list[int], m: int) -> tuple[list[int], int, list[int]]:
    """Convert g(x)/f(x) in V(x) (monic f) to a(y)/(y^k h(y)) in S_y over V = Z/mZ."""
    check(f_x[-1] % m == 1, "f(x) must be monic")
    d = len(f_x) - 1
    e = len(g_x) - 1
    N = max(d, e)
    a_y = [0] * (N - e) + list(reversed(g_x))
    h_y = list(reversed(f_x))
    k = N - d
    check(h_y[0] % m == 1, "h(0) must equal leading coeff 1")
    return a_y, k, h_y


def convert_Sy_to_Vx(a_y: list[int], k: int, h_y: list[int], m: int) -> tuple[list[int], list[int]]:
    """Convert a(y)/(y^k h(y)) in S_y to g(x)/f(x) in V(x) with monic f(x) over V = Z/mZ."""
    u = h_y[0] % m
    u_inv = next((cand for cand in range(m) if (u * cand) % m == 1 % m), None)
    check(u_inv is not None, f"h(0) = {u} is not a unit in Z/{m}Z")
    deg_h = len(h_y) - 1
    deg_a = len(a_y) - 1
    M = max(deg_a, deg_h + k)
    num_x = [(u_inv * c) % m for c in ([0] * (M - deg_a) + list(reversed(a_y)))]
    mon_base = [(u_inv * c) % m for c in list(reversed(h_y))]
    check(mon_base[-1] == 1, "reconstructed denominator must be monic")
    den_x = [0] * (M - k - deg_h) + mon_base
    return num_x, den_x


def laurent_x_mul_mod(A: dict[int, int], B: dict[int, int], m: int) -> dict[int, int]:
    """Exact multiplication in the Laurent polynomial ring (Z/mZ)[x, x^-1]."""
    out: dict[int, int] = {}
    for k1, v1 in A.items():
        for k2, v2 in B.items():
            k = k1 + k2
            v = (out.get(k, 0) + v1 * v2) % m
            if v:
                out[k] = v
            elif k in out:
                del out[k]
    return out


def poly_x_to_laurent(p_x: list[int], m: int) -> dict[int, int]:
    return {i: c % m for i, c in enumerate(p_x) if c % m != 0}


def sy_to_laurent(a_y: list[int], k: int, h_y: list[int], m: int) -> tuple[dict[int, int], dict[int, int]]:
    """Map a(y) and y^k h(y) into (Z/mZ)[x, x^-1] via y = x^-1 (WITHOUT rescaling by u^-1)."""
    num_L = {-i: c % m for i, c in enumerate(a_y) if c % m != 0}
    den_L = {-(k + i): c % m for i, c in enumerate(h_y) if c % m != 0}
    return num_L, den_L


def run_s_adic_density_step(
    F: MatrixQuadField,
    e_cur: list[list[dict[int, object]]],
    u_L: list[list[dict[int, object]]],
    b_ser: dict[int, object],
    r_ser: dict[int, object],
    cut: int,
    cap: int,
) -> int:
    """Run one Lemma 2.4 approximation & conjugation step, returning min s-exponent of e' w (e')^-1."""
    z, o = F.zero, F.one

    def t_add(a: dict[int, object], b: dict[int, object]) -> dict[int, object]:
        out: dict[int, object] = {}
        for k in set(a.keys()) | set(b.keys()):
            if k < cap:
                v = F.add(a.get(k, z), b.get(k, z))
                if v != z:
                    out[k] = v
        return out

    def t_mul(a: dict[int, object], b: dict[int, object]) -> dict[int, object]:
        out: dict[int, object] = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = k1 + k2
                if k < cap:
                    v = F.add(out.get(k, z), F.mul(v1, v2))
                    if v != z:
                        out[k] = v
                    elif k in out:
                        del out[k]
        return out

    def t_conj(a: dict[int, object]) -> dict[int, object]:
        return {k: F.conj(v) for k, v in a.items()}

    def tm_mul(A: list[list[dict[int, object]]], B: list[list[dict[int, object]]]) -> list[list[dict[int, object]]]:
        res = [[{} for _ in range(3)] for _ in range(3)]
        for i in range(3):
            for j in range(3):
                acc: dict[int, object] = {}
                for k in range(3):
                    acc = t_add(acc, t_mul(A[i][k], B[k][j]))
                res[i][j] = acc
        return res

    def tm_inv_su3(A: list[list[dict[int, object]]]) -> list[list[dict[int, object]]]:
        Ad = [[t_conj(A[j][i]) for j in range(3)] for i in range(3)]
        H = [[{}, {}, {0: o}], [{}, {0: o}, {}], [{0: o}, {}, {}]]
        return tm_mul(H, tm_mul(Ad, H))

    b_app = {k: v for k, v in b_ser.items() if k < cut}
    r_app = {k: v for k, v in r_ser.items() if k < cut}
    nb = t_mul(b_app, t_conj(b_app))
    c_app = t_add(r_app, t_mul(nb, {0: F.C}))
    v_mat = [[{0: o}, t_conj(b_app), c_app], [{}, {0: o}, b_app], [{}, {}, {0: o}]]
    w_mat = tm_mul(u_L, tm_inv_su3(v_mat))
    conj_w = tm_mul(tm_mul(e_cur, w_mat), tm_inv_su3(e_cur))
    return min((min(cell.keys()) if cell else 0) for row in conj_w for cell in row)


def build_char5_non_sl2_test() -> tuple[int, int, int, bool]:
    """Full non-SL_2 characteristic-5 Theorem 3.2 reduction over F_5[i]/(i^2 - 2)[y][s, s^-1].

    Uses {1, i} basis (i^2 = 2, conj(a+bi) = a-bi, omega = 2i, omega^-1 = 4i, NO {1, t} basis).
    Constructs a genuine non-SL_2 SU_3 matrix (nonzero middle-row/column entries) with nontrivial
    U != I_3 and nontrivial y-denominator q0(y) of degree >= 1, runs full saturation, hyperbolic
    completion, algorithmic xgcd Bezout, and compares good iota vs mismatched iota_bad on step 1.
    Returns (initial_pole, steps, bad_pole_after_step1, nontrivial_U_and_q0).
    """
    p = 5

    # Exact univariate polynomial arithmetic over F_5 and F_5[i]/(i^2 - 2)
    def fp_trim(c: list[int]) -> tuple[int, ...]:
        res = [x % p for x in c]
        while res and res[-1] == 0:
            res.pop()
        return tuple(res)

    def fp_add(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        n = max(len(a), len(b))
        return fp_trim([(a[k] if k < len(a) else 0) + (b[k] if k < len(b) else 0) for k in range(n)])

    def fp_sub(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        n = max(len(a), len(b))
        return fp_trim([(a[k] if k < len(a) else 0) - (b[k] if k < len(b) else 0) for k in range(n)])

    def fp_mul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
        if not a or not b:
            return ()
        res = [0] * (len(a) + len(b) - 1)
        for j, x in enumerate(a):
            for k, y in enumerate(b):
                res[j + k] = (res[j + k] + x * y) % p
        return fp_trim(res)

    def fp_divmod(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        check(bool(b), "div by 0")
        rem = list(a)
        db = len(b) - 1
        inv_l = pow(b[-1], -1, p)
        q = [0] * max(0, len(rem) - db)
        while len(rem) - 1 >= db:
            if rem[-1]:
                sh = len(rem) - 1 - db
                cf = (rem[-1] * inv_l) % p
                q[sh] = cf
                for k, bc in enumerate(b):
                    rem[sh + k] = (rem[sh + k] - cf * bc) % p
            rem.pop()
        return fp_trim(q), fp_trim(rem)

    def fp_xgcd(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]:
        or_, r = a, b
        os_, s = (1,), ()
        ot_, t = (), (1,)
        while r:
            q, rem = fp_divmod(or_, r)
            or_, r = r, rem
            os_, s = s, fp_sub(os_, fp_mul(q, s))
            ot_, t = t, fp_sub(ot_, fp_mul(q, t))
        if or_:
            il = (pow(or_[-1], -1, p),)
            or_, os_, ot_ = fp_mul(or_, il), fp_mul(os_, il), fp_mul(ot_, il)
        return or_, os_, ot_

    # Polynomials over F_5[i]/(i^2 - 2): pair (re_poly, im_poly)
    Z_rp = ((), ())
    O_rp = ((1,), ())

    def rp_add(u: tuple[tuple[int, ...], tuple[int, ...]], v: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        return (fp_add(u[0], v[0]), fp_add(u[1], v[1]))

    def rp_sub(u: tuple[tuple[int, ...], tuple[int, ...]], v: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        return (fp_sub(u[0], v[0]), fp_sub(u[1], v[1]))

    def rp_mul(u: tuple[tuple[int, ...], tuple[int, ...]], v: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        # (a + bi)(c + di) = (ac + 2bd) + (ad + bc)i
        return (fp_add(fp_mul(u[0], v[0]), fp_mul((2,), fp_mul(u[1], v[1]))), fp_add(fp_mul(u[0], v[1]), fp_mul(u[1], v[0])))

    def rp_conj(u: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        return (u[0], fp_sub((), u[1]))

    def rp_deg(u: tuple[tuple[int, ...], tuple[int, ...]]) -> int:
        return max(len(u[0]) - 1, len(u[1]) - 1)

    def rp_lc_inv(u: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        d = rp_deg(u)
        a0 = u[0][d] if d < len(u[0]) else 0
        a1 = u[1][d] if d < len(u[1]) else 0
        # Norm(a0 + a1 i) = a0^2 - 2 a1^2 mod 5
        inv_n = pow((a0 * a0 - 2 * a1 * a1) % p, -1, p)
        return (fp_trim([(a0 * inv_n) % p]), fp_trim([((-a1) * inv_n) % p]))

    def rp_divmod(a: tuple[tuple[int, ...], tuple[int, ...]], b: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[tuple[int, ...], tuple[int, ...]], tuple[tuple[int, ...], tuple[int, ...]]]:
        rem = a
        db = rp_deg(b)
        il = rp_lc_inv(b)
        q = Z_rp
        while rem != Z_rp and rp_deg(rem) >= db:
            dr = rp_deg(rem)
            sh = dr - db
            r0 = rem[0][dr] if dr < len(rem[0]) else 0
            r1 = rem[1][dr] if dr < len(rem[1]) else 0
            cc = rp_mul((fp_trim([r0]), fp_trim([r1])), il)
            mon = (fp_trim([0] * sh + [1]), ())
            term = rp_mul(cc, mon)
            q = rp_add(q, term)
            rem = rp_sub(rem, rp_mul(term, b))
        return q, rem

    def rp_xgcd(a: tuple[tuple[int, ...], tuple[int, ...]], b: tuple[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[tuple[int, ...], tuple[int, ...]], tuple[tuple[int, ...], tuple[int, ...]], tuple[tuple[int, ...], tuple[int, ...]]]:
        or_, r = a, b
        os_, s = O_rp, Z_rp
        ot_, t = Z_rp, O_rp
        while r != Z_rp:
            q, rem = rp_divmod(or_, r)
            or_, r = r, rem
            os_, s = s, rp_sub(os_, rp_mul(q, s))
            ot_, t = t, rp_sub(ot_, rp_mul(q, t))
        if or_ != Z_rp:
            il = rp_lc_inv(or_)
            or_, os_, ot_ = rp_mul(or_, il), rp_mul(os_, il), rp_mul(ot_, il)
        return or_, os_, ot_

    def rp_h(u: list[tuple[tuple[int, ...], tuple[int, ...]]], v: list[tuple[tuple[int, ...], tuple[int, ...]]]) -> tuple[tuple[int, ...], tuple[int, ...]]:
        return rp_add(rp_add(rp_mul(u[0], rp_conj(v[2])), rp_mul(u[1], rp_conj(v[1]))), rp_mul(u[2], rp_conj(v[0])))

    # Laurent series in s over F_5[i][y]: dict s_exp -> rp_elem
    def L_clean(d: dict[int, tuple[tuple[int, ...], tuple[int, ...]]]) -> dict[int, tuple[tuple[int, ...], tuple[int, ...]]]:
        return {k: v for k, v in d.items() if v != Z_rp}

    def L_add(A: dict[int, tuple[tuple[int, ...], tuple[int, ...]]], B: dict[int, tuple[tuple[int, ...], tuple[int, ...]]]) -> dict[int, tuple[tuple[int, ...], tuple[int, ...]]]:
        return L_clean({k: rp_add(A.get(k, Z_rp), B.get(k, Z_rp)) for k in set(A) | set(B)})

    def L_sub(A: dict[int, tuple[tuple[int, ...], tuple[int, ...]]], B: dict[int, tuple[tuple[int, ...], tuple[int, ...]]]) -> dict[int, tuple[tuple[int, ...], tuple[int, ...]]]:
        return L_clean({k: rp_sub(A.get(k, Z_rp), B.get(k, Z_rp)) for k in set(A) | set(B)})

    def L_mul(A: dict[int, tuple[tuple[int, ...], tuple[int, ...]]], B: dict[int, tuple[tuple[int, ...], tuple[int, ...]]]) -> dict[int, tuple[tuple[int, ...], tuple[int, ...]]]:
        out: dict[int, tuple[tuple[int, ...], tuple[int, ...]]] = {}
        for k1, v1 in A.items():
            for k2, v2 in B.items():
                k = k1 + k2
                out[k] = rp_add(out.get(k, Z_rp), rp_mul(v1, v2))
        return L_clean(out)

    def L_conj(A: dict[int, tuple[tuple[int, ...], tuple[int, ...]]]) -> dict[int, tuple[tuple[int, ...], tuple[int, ...]]]:
        return {k: rp_conj(v) for k, v in A.items()}

    def L_shift(A: dict[int, tuple[tuple[int, ...], tuple[int, ...]]], sh: int) -> dict[int, tuple[tuple[int, ...], tuple[int, ...]]]:
        return {k + sh: v for k, v in A.items()}

    def mm(A: list[list[dict]], B: list[list[dict]]) -> list[list[dict]]:
        res = [[{} for _ in range(3)] for _ in range(3)]
        for r in range(3):
            for c in range(3):
                acc: dict = {}
                for k in range(3):
                    acc = L_add(acc, L_mul(A[r][k], B[k][c]))
                res[r][c] = acc
        return res

    def mdag(A: list[list[dict]]) -> list[list[dict]]:
        return [[L_conj(A[j][i]) for j in range(3)] for i in range(3)]

    oneL = {0: O_rp}
    HL = [[{}, {}, oneL], [{}, oneL, {}], [oneL, {}, {}]]

    def is_su3_L(M: list[list[dict]]) -> bool:
        if mm(mm(mdag(M), HL), M) != HL:
            return False
        t1 = L_mul(M[0][0], L_sub(L_mul(M[1][1], M[2][2]), L_mul(M[1][2], M[2][1])))
        t2 = L_mul(M[0][1], L_sub(L_mul(M[1][0], M[2][2]), L_mul(M[1][2], M[2][0])))
        t3 = L_mul(M[0][2], L_sub(L_mul(M[1][0], M[2][1]), L_mul(M[1][1], M[2][0])))
        return L_add(L_sub(t1, t2), t3) == oneL

    def pole_L(M: list[list[dict]]) -> int:
        exps = [k for row in M for cell in row for k in cell.keys()]
        return max(0, -min(exps)) if exps else 0

    om_rp = ((), (2,))       # omega = 2i (omega^2 = 3 != 1 mod 5)
    omi_rp = ((), (4,))      # omega^-1 = 4i
    omL, omiL = {0: om_rp}, {0: omi_rp}
    inv2_rp = ((3,), ())     # 1/2 = 3 mod 5 (using odd char direct 1/2 instead of t)

    def make_up5(b: dict, r_el: dict) -> list[list[dict]]:
        # c = r * omega - (1/2) * b * bbar (since char = 5 != 2, NO {1, t} basis used)
        nb = L_mul(b, L_conj(b))
        c = L_sub(L_mul(r_el, omL), L_mul({0: inv2_rp}, nb))
        return [[oneL, L_sub({}, L_conj(b)), c], [{}, oneL, b], [{}, {}, oneL]]

    def make_um5(b: dict, r_el: dict) -> list[list[dict]]:
        nb = L_mul(b, L_conj(b))
        c = L_sub(L_mul(r_el, omL), L_mul({0: inv2_rp}, nb))
        return [[oneL, {}, {}], [b, oneL, {}], [c, L_sub({}, L_conj(b)), oneL]]

    def iota_good(a: dict, b: dict, c: dict, d: dict) -> list[list[dict]]:
        return [[a, {}, L_mul(b, omiL)], [{}, oneL, {}], [L_mul(c, omL), {}, d]]

    def iota_bad(a: dict, b: dict, c: dict, d: dict) -> list[list[dict]]:
        return [[a, {}, L_mul(b, omL)], [{}, oneL, {}], [L_mul(c, omiL), {}, d]]

    # Build a GENUINE non-SL_2 matrix g in SU_3(F_5[i][y][s, s^-1]) with nontrivial U != I_3 and nontrivial q0(y):
    # Left-multiply an SL_2(B_s) pole matrix by a nontrivial integral U^- matrix (moving Im(M_tilde) off e_1)
    # and right-multiply by a genuine U^+(b != 0) matrix with s^-1 poles.
    g_left = make_um5({0: ((1, 1), (1,))}, {0: ((2,), ())})
    g_mid = iota_good({-1: ((2, 1), ())}, {0: ((1,), ())}, {0: ((1, 1), ())}, {1: ((1,), ())})
    g_right = make_up5({-1: ((1,), (1, 1))}, {-1: ((1, 2), ())})
    g = mm(mm(g_left, g_mid), g_right)
    check(is_su3_L(g), "char-5 non-SL_2 test matrix not in SU_3")
    check(bool(g[1][0]) and bool(g[1][2]), "char-5 test matrix must be genuinely non-SL_2")
    k_init = pole_L(g)
    check(k_init >= 3, f"Expected char-5 pole order >= 3, got {k_init}")

    cur = g
    steps = 0
    nontrivial_U_seen = False
    nontrivial_q0_seen = False
    bad_pole_step1 = -1
    I3_L = [[oneL if i == j else {} for j in range(3)] for i in range(3)]

    while True:
        k = pole_L(cur)
        if k == 0:
            break
        steps += 1
        M = [[L_shift(cur[i][j], k) for j in range(3)] for i in range(3)]
        Mt = [[M[i][j].get(0, Z_rp) for j in range(3)] for i in range(3)]
        col = next(([Mt[0][j], Mt[1][j], Mt[2][j]] for j in range(3) if any(Mt[i][j] != Z_rp for i in range(3))), None)
        check(col is not None, "Mt nonzero")
        g01, _, _ = rp_xgcd(col[0], col[1])
        g012, _, _ = rp_xgcd(g01, col[2])
        w0 = []
        for x in col:
            qs, rem = rp_divmod(x, g012)
            check(rem == Z_rp, "char-5 saturation remainder must be 0")
            w0.append(qs)
        check(rp_h(w0, w0) == Z_rp, "char-5 w0 isotropic")

        d1, s1, t1 = rp_xgcd(rp_conj(w0[2]), rp_conj(w0[1]))
        d2, s2, t2 = rp_xgcd(d1, rp_conj(w0[0]))
        inv_d2 = rp_lc_inv(d2)
        w3 = [rp_mul(rp_mul(s1, s2), inv_d2), rp_mul(rp_mul(t1, s2), inv_d2), rp_mul(t2, inv_d2)]
        # In char 5, w3' = w3 - (1/2) h(w3, w3) w0 (NO t needed)
        scale = rp_mul(rp_h(w3, w3), inv2_rp)
        w3p = [rp_sub(w3[i], rp_mul(scale, w0[i])) for i in range(3)]
        a_row = [rp_conj(w0[2]), rp_conj(w0[1]), rp_conj(w0[0])]
        b_row = [rp_conj(w3p[2]), rp_conj(w3p[1]), rp_conj(w3p[0])]
        w2_raw = [
            rp_sub(rp_mul(a_row[1], b_row[2]), rp_mul(a_row[2], b_row[1])),
            rp_sub(rp_mul(a_row[2], b_row[0]), rp_mul(a_row[0], b_row[2])),
            rp_sub(rp_mul(a_row[0], b_row[1]), rp_mul(a_row[1], b_row[0])),
        ]
        P_m = [[w0[i], w2_raw[i], w3p[i]] for i in range(3)]
        det_P = rp_add(
            rp_sub(
                rp_mul(P_m[0][0], rp_sub(rp_mul(P_m[1][1], P_m[2][2]), rp_mul(P_m[1][2], P_m[2][1]))),
                rp_mul(P_m[0][1], rp_sub(rp_mul(P_m[1][0], P_m[2][2]), rp_mul(P_m[1][2], P_m[2][0]))),
            ),
            rp_mul(P_m[0][2], rp_sub(rp_mul(P_m[1][0], P_m[2][1]), rp_mul(P_m[1][1], P_m[2][0]))),
        )
        w2p = [rp_mul(x, rp_lc_inv(det_P)) for x in w2_raw]
        Q_L = [[L_clean({0: [w0[i], w2p[i], w3p[i]][j]}) for j in range(3)] for i in range(3)]
        U = mm(HL, mm(mdag(Q_L), HL))
        check(is_su3_L(U), "char-5 U in SU_3")
        if U != I3_L:
            nontrivial_U_seen = True

        M1 = mm(U, M)
        a1 = [M1[0][j].get(0, Z_rp) for j in range(3)]
        b3 = [M1[2][j].get(1, Z_rp) for j in range(3)]
        i0 = next((j for j in range(3) if a1[j] != Z_rp), None)
        check(i0 is not None, "char-5 a1 nonzero")
        num_rp = rp_mul(rp_mul(b3[i0], rp_conj(a1[i0])), omi_rp)
        den_rp = rp_mul(a1[i0], rp_conj(a1[i0]))
        check(num_rp[1] == () and den_rp[1] == (), "char-5 mu in F_5(y)")
        g_pq, _, _ = fp_xgcd(num_rp[0], den_rp[0])
        p0, r_p0 = fp_divmod(num_rp[0], g_pq)
        q0, r_q0 = fp_divmod(den_rp[0], g_pq)
        check(r_p0 == () and r_q0 == (), "char-5 gcd division remainder must be 0")
        if len(q0) - 1 >= 1:
            nontrivial_q0_seen = True
        g_bz, x0, neg_y0 = fp_xgcd(q0, p0)
        check(g_bz == (1,), "char-5 coprime")
        y0 = fp_sub((), neg_y0)

        t_s = iota_good({1: O_rp}, {}, {}, {-1: O_rp})
        Wp_good = iota_good(
            L_clean({0: (x0, ())}),
            L_clean({-1: (fp_sub((), y0), ())}),
            L_clean({1: (fp_sub((), p0), ())}),
            L_clean({0: (q0, ())}),
        )
        check(is_su3_L(t_s) and is_su3_L(Wp_good), "char-5 t_s, Wp_good in SU_3")
        # On the first step with p0 != 0, test mismatched iota_bad with the SAME mu = lambda*omega^-1 (INC1)
        if bad_pole_step1 == -1 and p0 != ():
            Wp_bad = iota_bad(
                L_clean({0: (x0, ())}),
                L_clean({-1: (fp_sub((), y0), ())}),
                L_clean({1: (fp_sub((), p0), ())}),
                L_clean({0: (q0, ())}),
            )
            check(is_su3_L(Wp_bad), "iota_bad is itself a valid SU_3 homomorphism")
            bad_nxt = mm(mm(t_s, Wp_bad), mm(U, cur))
            bad_pole_step1 = pole_L(bad_nxt)
            check(bad_pole_step1 >= k, f"INC1: mismatched iota_bad must fail to drop pole {k}, got {bad_pole_step1}")

        nxt = mm(mm(t_s, Wp_good), mm(U, cur))
        check(pole_L(nxt) <= k - 1, f"char-5 pole failed to drop: {k} -> {pole_L(nxt)}")
        cur = nxt

    check(is_su3_L(cur) and pole_L(cur) == 0, "char-5 final matrix in SU_3(B'/B)")
    check(bad_pole_step1 >= 1, "INC1 must be exercised on a step with p0 != 0")
    return k_init, steps, bad_pole_step1, (nontrivial_U_seen and nontrivial_q0_seen)


def verify_independent_core_checks() -> tuple[MatrixQuadField, list[list[dict[int, object]]], list[list[dict[int, object]]], dict[int, object], dict[int, object], int]:
    """Run independent core checks and return the exact Lemma 2.4 fixture for INC3."""
    print("[3/4] Independent Check 3: SU_4 vector BFS, bidirectional Lemma 2.2(2), Prop 2.3(1), Lemma 2.4, char-5 Thm 3.2...")

    # 3a. Independent Theorem 4.1(a): vector BFS of E_U4 on (F_4)^4 verifying EXACT SET EQUALITY + generator unitarity
    F4 = MatrixQuadField(2, 1, 1)

    def h4(u: tuple[object, ...], v: tuple[object, ...]) -> object:
        return F4.add(
            F4.add(F4.mul(u[0], F4.conj(v[2])), F4.mul(u[2], F4.conj(v[0]))),
            F4.add(F4.mul(u[1], F4.conj(v[3])), F4.mul(u[3], F4.conj(v[1]))),
        )

    iso_all = {
        (x0, x1, y0, y1)
        for x0 in F4.elts
        for x1 in F4.elts
        for y0 in F4.elts
        for y1 in F4.elts
        if (x0, x1, y0, y1) != (F4.zero, F4.zero, F4.zero, F4.zero)
        and h4((x0, x1, y0, y1), (x0, x1, y0, y1)) == F4.zero
    }
    check(len(iso_all) == 135, f"Expected 135 isotropic vectors in (F_4)^4, got {len(iso_all)}")
    e_gens = [
        lambda v: (F4.add(v[0], v[2]), v[1], v[2], v[3]),
        lambda v: (v[0], F4.add(v[1], v[3]), v[2], v[3]),
        lambda v: (F4.add(v[0], F4.mul(F4.C, v[3])), F4.add(v[1], F4.mul(F4.conj(F4.C), v[2])), v[2], v[3]),
        lambda v: (v[0], v[1], F4.add(v[2], v[0]), v[3]),
        lambda v: (v[0], v[1], v[2], F4.add(v[3], v[1])),
        lambda v: (F4.add(v[0], v[1]), v[1], v[2], F4.add(v[3], v[2])),
        lambda v: (F4.add(v[0], F4.mul(F4.C, v[1])), v[1], v[2], F4.add(v[3], F4.mul(F4.conj(F4.C), v[2]))),
        lambda v: (v[0], F4.add(v[1], v[0]), F4.add(v[2], v[3]), v[3]),
    ]
    # Verify EVERY BFS generator preserves h4 on ALL 4x4 = 16 standard basis pairs
    basis4 = [
        tuple(F4.one if i == j else F4.zero for j in range(4))
        for i in range(4)
    ]
    for fn in e_gens:
        for bi in basis4:
            for bj in basis4:
                check(h4(fn(bi), fn(bj)) == h4(bi, bj), "E_U4 BFS generator failed h4 unitarity")
    e1_vec = (F4.one, F4.zero, F4.zero, F4.zero)
    seen_v = {e1_vec}
    qv = deque([e1_vec])
    while qv:
        cur_v = qv.popleft()
        for fn in e_gens:
            nv = fn(cur_v)
            if nv not in seen_v:
                seen_v.add(nv)
                qv.append(nv)
    check(seen_v == iso_all, f"E_U4 orbit failed exact set equality with 135 isotropic vectors")

    # 3b. True bidirectional Lemma 2.2(2) over V = Z/6 verified in the common Laurent ring (Z/6)[x, x^-1]
    rng = random.Random(99)
    m = 6
    non_one_unit_exercised = 0
    for _ in range(30):
        # Direction 1: V(x) -> S_y
        d = rng.randint(1, 4)
        e = rng.randint(0, 4)
        f_x = [rng.randint(0, 5) for _ in range(d)] + [1]
        g_x = [rng.randint(0, 5) for _ in range(e)] + [rng.randint(1, 5)]
        a_y, k_y, h_y = convert_Vx_to_Sy(g_x, f_x, m)
        num_Sy_L, den_Sy_L = sy_to_laurent(a_y, k_y, h_y, m)
        check(
            laurent_x_mul_mod(poly_x_to_laurent(g_x, m), den_Sy_L, m)
            == laurent_x_mul_mod(num_Sy_L, poly_x_to_laurent(f_x, m), m),
            "V(x) -> S_y Laurent equality failed",
        )
        # Direction 2: S_y -> V(x) explicitly exercising non-1 unit h(0) = 5 in (Z/6)^x
        u0 = rng.choice([1, 5])
        if u0 == 5:
            non_one_unit_exercised += 1
        deg_h = rng.randint(1, 4)
        deg_a = rng.randint(0, 4)
        k2 = rng.randint(0, 3)
        h2_y = [u0] + [rng.randint(0, 5) for _ in range(deg_h - 1)] + [rng.randint(1, 5)]
        a2_y = [rng.randint(0, 5) for _ in range(deg_a)] + [rng.randint(1, 5)]
        num2_x, den2_x = convert_Sy_to_Vx(a2_y, k2, h2_y, m)
        # Verify in (Z/6)[x, x^-1] WITHOUT rescaling original a2_y or h2_y by u0^-1
        orig_n_L, orig_d_L = sy_to_laurent(a2_y, k2, h2_y, m)
        check(
            laurent_x_mul_mod(orig_n_L, poly_x_to_laurent(den2_x, m), m)
            == laurent_x_mul_mod(poly_x_to_laurent(num2_x, m), orig_d_L, m),
            "S_y -> V(x) Laurent equality failed",
        )
    check(non_one_unit_exercised >= 5, "Must exercise h(0) = 5 != 1 in Z/6")

    # 3c. Proposition 2.3(1): norm-monic divisibility in (Z/8)[t]/(t^2 - t + 2)[x]
    for _ in range(25):
        deg = rng.randint(1, 4)
        f_c = [(rng.randint(0, 7), rng.randint(0, 7)) for _ in range(deg)] + [(1, 0)]
        fb_c = [((a + b) % 8, (-b) % 8) for a, b in f_c]
        prod = [(0, 0)] * (2 * deg + 1)
        for i, (a0, a1) in enumerate(f_c):
            for j, (b0, b1) in enumerate(fb_c):
                p0 = (a0 * b0 - 2 * a1 * b1) % 8
                p1 = (a0 * b1 + a1 * b0 + a1 * b1) % 8
                prod[i + j] = ((prod[i + j][0] + p0) % 8, (prod[i + j][1] + p1) % 8)
        check(all(b == 0 for _, b in prod) and prod[-1] == (1, 0), "f * sigma(f) must be monic in A[x]")

    # 3d. Lemma 2.4: s-adic density factorization over F_4[[s]][s^-1] at exact precision mM + 2q
    cap = 24
    o = F4.one
    b_e = {-1: F4.C, 0: o}
    c_e = {-2: F4.C, -1: F4.add(o, F4.C), 0: F4.C}
    e_cur = [[{0: o}, {}, {}], [b_e, {0: o}, {}], [c_e, {-1: F4.conj(F4.C), 0: o}, {0: o}]]
    b_ser = {-1: F4.add(o, F4.C), 0: o, 1: F4.C, 2: o, 3: F4.C, 4: o, 5: F4.C, 6: o}
    r_ser = {-1: o, 1: o, 2: o, 3: o, 5: o, 7: o}
    # Build u_L = u^+(b_ser, c_ser) directly
    def _build_uL() -> list[list[dict[int, object]]]:
        z = F4.zero
        def tm(a: dict[int, object], b: dict[int, object]) -> dict[int, object]:
            out: dict[int, object] = {}
            for k1, v1 in a.items():
                for k2, v2 in b.items():
                    if k1 + k2 < cap:
                        v = F4.add(out.get(k1 + k2, z), F4.mul(v1, v2))
                        if v != z:
                            out[k1 + k2] = v
                        elif k1 + k2 in out:
                            del out[k1 + k2]
            return out
        bc = {k: F4.conj(v) for k, v in b_ser.items()}
        nb = tm(b_ser, bc)
        c_ser: dict[int, object] = {}
        for k in set(r_ser) | set(nb):
            v = F4.add(r_ser.get(k, z), F4.mul(nb.get(k, z), F4.C))
            if v != z:
                c_ser[k] = v
        return [[{0: o}, bc, c_ser], [{}, {0: o}, b_ser], [{}, {}, {0: o}]]

    u_L = _build_uL()
    # Exact Lemma 2.4 parameters: m = 1, M = 2, q = 2 => prec = mM + 2q = 6, cut = prec - m = 5
    min_exp_ok = run_s_adic_density_step(F4, e_cur, u_L, b_ser, r_ser, cut=5, cap=cap)
    check(min_exp_ok >= 0, f"Lemma 2.4 exact precision mM+2q failed integrality: min_exp={min_exp_ok}")

    # 3e. Full non-SL_2 characteristic-5 Theorem 3.2 reduction (also verifies INC1 inside step 1)
    k5_init, k5_steps, bad_pole1, ok_u_q0 = build_char5_non_sl2_test()
    check(ok_u_q0, "char-5 Theorem 3.2 must exercise both nontrivial U != I_3 and nontrivial q0(y)")

    print(
        f"    SU_4 BFS (exact 135/135 + unitary gens), bidirectional Lemma 2.2(2) ({non_one_unit_exercised} with h(0)=5), "
        f"Prop 2.3(1), Lemma 2.4 (cut=5 min_exp={min_exp_ok}), char-5 non-SL_2 Thm 3.2 (pole {k5_init}->0 in {k5_steps} steps, "
        f"INC1 bad_pole={bad_pole1}): ALL PASSED."
    )
    return F4, e_cur, u_L, b_ser, r_ser, cap


# =============================================================================
# 4. Real-Code-Path Independent Negative Controls (INC1-INC3)
# =============================================================================


def verify_independent_negative_controls(
    fixture: tuple[MatrixQuadField, list[list[dict[int, object]]], list[list[dict[int, object]]], dict[int, object], dict[int, object], int]
) -> None:
    """Confirm mismatching iota normalization, non-unit h(0), and under-approximated precision fail."""
    print("[4/4] Independent Check 4: Real-code-path negative controls (INC1-INC3)...")

    # INC1: Verified inside build_char5_non_sl2_test (re-check return value directly)
    k5_init, _, bad_pole1, _ = build_char5_non_sl2_test()
    check(bad_pole1 >= 1, f"INC1: mismatched iota_bad with mu=lambda*omega^-1 must fail to drop pole (got {bad_pole1})")

    # INC2: Pass non-unit h(0) = 2 in (Z/6)[y] into real convert_Sy_to_Vx -> MUST raise RuntimeError
    rejected_sy = False
    try:
        convert_Sy_to_Vx([1], 0, [2, 1], 6)
    except RuntimeError:
        rejected_sy = True
    check(rejected_sy, "INC2: convert_Sy_to_Vx MUST reject non-unit h(0) = 2 in Z/6")

    # INC3: Run run_s_adic_density_step on the EXACT SAME inputs as positive Lemma 2.4 check,
    # varying ONLY cut (5 -> 2) -> MUST leave a genuine negative s-exponent in e' w (e')^-1
    F4, e_cur, u_L, b_ser, r_ser, cap = fixture
    bad_min_exp = run_s_adic_density_step(F4, e_cur, u_L, b_ser, r_ser, cut=2, cap=cap)
    check(bad_min_exp < 0, f"INC3: under-approximated cut=2 MUST leave negative s-exponent, got {bad_min_exp}")

    print(
        f"    All 3 real-code-path negative controls confirmed "
        f"(INC1 char-5 pole={k5_init}/bad={bad_pole1}; INC2 rejected; INC3 cut=2 min_exp={bad_min_exp})."
    )


def main() -> None:
    verify_cayley_bfs_su3()
    verify_clifford_and_a3_d3()
    fixture = verify_independent_core_checks()
    verify_independent_negative_controls(fixture)
    print("ALL INDEPENDENT VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
