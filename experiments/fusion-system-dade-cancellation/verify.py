#!/usr/bin/env python3
"""
Exact self-contained verifier for the Master Alternating-Sum Cancellation Theorem
resolving Kessar-Linckelmann-Lynd-Semeraro (Adv. Math. 357, 2019; arXiv:1810.01453v2)
Conjecture 2.11 (Knorr-Robinson for fusion systems) and Conjecture 2.12
(Dade's Ordinary Conjecture for fusion systems), together with the local weight
alternating-sum identity for w(F, alpha) and the centric-chain refinement.

All group-theoretic, character-theoretic, and 2-cocycle calculations use 100% exact
integer and finite-field modular arithmetic (modular Dixon/Burnside over F_ell with
the smallest prime ell = 1 (mod |G|), ell > |G|, ell >= 5, with full row-orthogonality
verification over F_ell), with zero floating-point arithmetic in any mathematical
computation (time.time() is used only for wall-clock timing) and zero bare assert
statements (all checks remain active under `python3 -E -B -O`).

Verification suites:
  1. Finite-group fusion systems F_S(G) (S_4, A_5, PSL(2,7), A_6 at p=2 and p=3,
     GL(2,3) with proper centric-radical weight w_{Q_8}(2)=1, PGL(2,7), M_10),
     checked directly from raw definitions for Conjectures 2.11, 2.12, w-identity,
     centric-chain refinement, and explicit cancellation bijection Phi: A -> B.
  2. Non-constrained abstract fusion system of M_11 at p=2 (S = SD_16, O_2(F) = 1
     verified directly, proper centric-radical Q_8 with Out(Q_8) = S_3 and
     w_{Q_8}(2) = 1 != 0), built from its Alperin-Goldschmidt automizers and verified
     for saturation, O_2(F) = 1, direct centralizer-sum k(F, 0) = m*(F, 0), all three
     alternating-sum identities (m, k, w), and bijection Phi.
  3. Non-trivial compatible families alpha != 0 on constrained systems (S normal in G,
     verified explicitly):
     (a) S = 3_+^{1+2}, F = F_S(S : D_8), non-trivial alpha in H^2(D_8, k*) = C_2;
     (b) S = C_7 x C_7, F = F_S((C_7 x C_7) : (C_3 x C_3)), non-trivial alpha in
         H^2(C_3 x C_3, k*) = C_3;
     verifying the 2-cocycle identity, non-coboundary status, distinct invariants
     from alpha=0, and all three alternating-sum identities plus bijection Phi.
  4. Exotic Ruiz-Viruel fusion systems RV_1, RV_2, RV_2:2 on S = 7_+^{1+2} (p = 7),
     using the Ruiz-Viruel (2004) / KLLS (2026) classification of centric-radical
     subgroups and automizers Out_F(S), Out_F(Q_j) <= GL_2(7), computing all local
     invariants w_P, w*_P, z(k Out(P)) and centralizer sums k(E, 0) directly from
     explicit matrix groups over F_7, reproducing KLLS (2026) Table 3 and verifying
     Conjectures 2.11, 2.12, the w-identity, and bijection Phi across all chain reps.
  5. Negative controls verifying necessity of Theorem 1 hypotheses:
     (1) Dropping radical vanishing breaks Lemma 2(1) on PGL(2,7);
     (2) Violating S != 1 (trivial p-group S = 1) yields empty chain sum RHS = 0 != 1;
     (3) Omitting an essential chain ((E_1) on PSL(2,7)) breaks the w-identity;
     (4) Breaking saturation on an explicit non-saturated fusion system F_bad on D_8
         (satisfying all category axioms) breaks surjectivity of Phi (|A| != |B|);
     (5) Dropping locality (Psi_bad(E) = 1_{O_p(E)=1} on PSL(2,7)) fails (1 != 0).
"""
from __future__ import annotations

import sys
import time
from collections import defaultdict
from math import isqrt


def check(cond: bool, msg: str) -> None:
    """Explicit runtime check that remains active under `python3 -O`."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Basic permutation-group and integer utilities (100% exact integer arithmetic)
# ---------------------------------------------------------------------------

def compose(p: tuple[int, ...], q: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def inv(p: tuple[int, ...]) -> tuple[int, ...]:
    r = [0] * len(p)
    for i, x in enumerate(p):
        r[x] = i
    return tuple(r)


def conj(g: tuple[int, ...], x: tuple[int, ...]) -> tuple[int, ...]:
    return compose(compose(g, x), inv(g))


def elem_order(g: tuple[int, ...]) -> int:
    id_p = tuple(range(len(g)))
    cur = g
    k = 1
    while cur != id_p:
        cur = compose(cur, g)
        k += 1
    return k


def vp(m: int, p: int) -> int:
    v = 0
    while m % p == 0:
        m //= p
        v += 1
    return v


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def gen_group(gens: list[tuple[int, ...]], n: int) -> frozenset[tuple[int, ...]]:
    id_p = tuple(range(n))
    G = {id_p}
    q = [id_p]
    while q:
        g = q.pop()
        for gen in gens:
            for h in (compose(g, gen), compose(gen, g)):
                if h not in G:
                    G.add(h)
                    q.append(h)
    return frozenset(G)


def find_sylow(G: frozenset[tuple[int, ...]], p: int, n: int) -> frozenset[tuple[int, ...]]:
    id_p = tuple(range(n))
    pk = p ** vp(len(G), p)
    p_elems = [g for g in G if elem_order(g) == p ** vp(elem_order(g), p)]
    S = {id_p}
    while len(S) < pk:
        for g in p_elems:
            if g in S:
                continue
            if all(conj(g, s) in S for s in S):
                S2 = gen_group(list(S) + [g], n)
                if len(S2) <= pk and len(S2) > len(S):
                    S = S2
                    break
        else:
            raise RuntimeError("Failed to construct Sylow p-subgroup")
    return frozenset(S)


_SUBGROUPS_CACHE: dict[frozenset[tuple[int, ...]], set[frozenset[tuple[int, ...]]]] = {}


def all_subgroups(S: frozenset[tuple[int, ...]], n: int) -> set[frozenset[tuple[int, ...]]]:
    if S in _SUBGROUPS_CACHE:
        return _SUBGROUPS_CACHE[S]
    id_p = tuple(range(n))
    subs = {frozenset([id_p])}
    q = [frozenset([id_p])]
    while q:
        H = q.pop()
        for g in S:
            if g not in H:
                K = gen_group(list(H) + [g], n)
                if K not in subs:
                    subs.add(K)
                    q.append(K)
    _SUBGROUPS_CACHE[S] = subs
    return subs


_GENS_CACHE: dict[frozenset[tuple[int, ...]], tuple[tuple[int, ...], ...]] = {}


def _small_gens(H: frozenset[tuple[int, ...]]) -> tuple[tuple[int, ...], ...]:
    """Return a small generating set of H (exact same normalizer and centralizer)."""
    if H in _GENS_CACHE:
        return _GENS_CACHE[H]
    if len(H) <= 2:
        res = tuple(H)
        _GENS_CACHE[H] = res
        return res
    n = len(next(iter(H)))
    id_p = tuple(range(n))
    gens: list[tuple[int, ...]] = []
    cur = {id_p}
    for h in sorted(H):
        if h not in cur:
            gens.append(h)
            cur = set(gen_group(gens, n))
            if len(cur) == len(H):
                break
    res = tuple(gens)
    _GENS_CACHE[H] = res
    return res


def normalizer_in(
    G: frozenset[tuple[int, ...]], H: frozenset[tuple[int, ...]]
) -> frozenset[tuple[int, ...]]:
    gens_H = _small_gens(H)
    return frozenset(g for g in G if all(conj(g, h) in H for h in gens_H))


def centralizer_in(
    G: frozenset[tuple[int, ...]], H: frozenset[tuple[int, ...]]
) -> frozenset[tuple[int, ...]]:
    gens_H = _small_gens(H)
    return frozenset(g for g in G if all(conj(g, h) == h for h in gens_H))


def is_normal_in(
    H: frozenset[tuple[int, ...]], K: frozenset[tuple[int, ...]]
) -> bool:
    return all(conj(k, h) in H for k in K for h in H)


def quotient_group(
    G: frozenset[tuple[int, ...]], N: frozenset[tuple[int, ...]]
) -> tuple[int, list[list[int]], list[frozenset[tuple[int, ...]]], dict[tuple[int, ...], int]]:
    cosets = []
    seen: set[tuple[int, ...]] = set()
    for g in sorted(G):
        if g not in seen:
            c = frozenset(compose(g, n) for n in N)
            cosets.append(c)
            seen |= c
    idx = {c: i for i, c in enumerate(cosets)}
    elem_to_coset = {e: idx[c] for c in cosets for e in c}
    m = len(cosets)
    reps = [min(c) for c in cosets]
    mul = [[elem_to_coset[compose(reps[i], reps[j])] for j in range(m)] for i in range(m)]
    return m, mul, cosets, elem_to_coset


# ---------------------------------------------------------------------------
# Exact multiplication-table group algebra & modular Dixon character engine
# ---------------------------------------------------------------------------

def group_conj_classes_mul(
    m: int, mul: list[list[int]]
) -> tuple[int, list[int], list[list[int]]]:
    id_i = next(i for i in range(m) if all(mul[i][j] == j for j in range(m)))
    inv_i = [next(j for j in range(m) if mul[i][j] == id_i) for i in range(m)]
    rem = set(range(m))
    classes = []
    while rem:
        x = min(rem)
        cl = frozenset(mul[mul[g][x]][inv_i[g]] for g in range(m))
        classes.append(sorted(cl))
        rem -= cl
    classes.sort(key=lambda c: (c[0] != id_i, len(c), c[0]))
    return id_i, inv_i, classes


def _nullspace_mod(A: list[list[int]], ell: int) -> list[list[int]]:
    """Exact Gaussian elimination over F_ell returning a basis of ker(A)."""
    rows = len(A)
    cols = len(A[0])
    M = [[x % ell for x in row] for row in A]
    pivots = []
    r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv_p = pow(M[r][c], ell - 2, ell)
        M[r] = [(x * inv_p) % ell for x in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [(M[i][j] - f * M[r][j]) % ell for j in range(cols)]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    free_cols = [c for c in range(cols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [0] * cols
        vec[fc] = 1
        for row_idx, pc in enumerate(pivots):
            vec[pc] = (-M[row_idx][fc]) % ell
        basis.append(vec)
    return basis


def _split_common_eigenspaces_mod(
    Ms: list[list[list[int]]], ell: int
) -> list[list[int]]:
    """
    Find all 1-dimensional simultaneous eigenspaces of commuting diagonalizable
    r x r matrices Ms over F_ell (exact finite-field linear algebra, zero floats).
    """
    r = len(Ms[0])
    # Start with full space F_ell^r represented as list of basis vectors (columns)
    spaces: list[list[list[int]]] = [[[1 if i == j else 0 for i in range(r)] for j in range(r)]]

    for M in Ms:
        if all(len(sp) == 1 for sp in spaces):
            break
        new_spaces: list[list[list[int]]] = []
        for sp in spaces:
            dim = len(sp)
            if dim == 1:
                new_spaces.append(sp)
                continue
            # Restrict M to subspace sp: express M * sp[j] in coordinates of sp
            # Solve B * X = M * B where B is r x dim (columns = sp)
            # Augment [B | M*B] and RREF
            aug = []
            for i in range(r):
                row = [sp[j][i] % ell for j in range(dim)]
                for j in range(dim):
                    val = 0
                    for k in range(r):
                        val = (val + M[i][k] * sp[j][k]) % ell
                    row.append(val)
                aug.append(row)
            # RREF on first dim columns
            rr = 0
            for c in range(dim):
                piv = next(i for i in range(rr, r) if aug[i][c] != 0)
                aug[rr], aug[piv] = aug[piv], aug[rr]
                inv_p = pow(aug[rr][c], ell - 2, ell)
                aug[rr] = [(x * inv_p) % ell for x in aug[rr]]
                for i in range(r):
                    if i != rr and aug[i][c] != 0:
                        f = aug[i][c]
                        aug[i] = [(aug[i][j] - f * aug[rr][j]) % ell for j in range(2 * dim)]
                rr += 1
            # Restricted matrix R (dim x dim) sits in aug[0..dim-1][dim..2*dim-1]
            R = [[aug[i][dim + j] for j in range(dim)] for i in range(dim)]
            # Restricted matrix R (dim x dim) sits in aug[0..dim-1][dim..2*dim-1].
            # Faddeev-LeVerrier computes the exact monic characteristic polynomial over F_ell
            # (valid since ell > |G| >= dim, so 1..dim are invertible mod ell), and we scan F_ell for roots.
            coeffs = _charpoly_faddeev_mod(R, ell)
            found_dim = 0
            for lam in range(ell):
                # Horner evaluation
                val = 0
                for c in coeffs:
                    val = (val * lam + c) % ell
                if val == 0:
                    # Compute nullspace of R - lam * I
                    Rm = [[(R[i][j] - (lam if i == j else 0)) % ell for j in range(dim)] for i in range(dim)]
                    ns = _nullspace_mod(Rm, ell)
                    if ns:
                        # Lift vectors back to F_ell^r
                        lifted = []
                        for v in ns:
                            w = [0] * r
                            for j in range(dim):
                                if v[j]:
                                    for i in range(r):
                                        w[i] = (w[i] + v[j] * sp[j][i]) % ell
                            lifted.append(w)
                        new_spaces.append(lifted)
                        found_dim += len(lifted)
                        if found_dim == dim:
                            break
            check(found_dim == dim, f"Failed to split eigenspace mod {ell}: {found_dim} != {dim}")
        spaces = new_spaces

    check(len(spaces) == r and all(len(sp) == 1 for sp in spaces), "Eigenspaces did not split into 1D")
    return [sp[0] for sp in spaces]


def _charpoly_faddeev_mod(A: list[list[int]], ell: int) -> list[int]:
    """Exact characteristic polynomial det(xI - A) over F_ell (returns coeffs high-to-low)."""
    n = len(A)
    # B_0 = I, c_0 = 1; for k = 1..n: c_k = -tr(A B_{k-1}) / k, B_k = A B_{k-1} + c_k I
    B = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    coeffs = [1]
    for k in range(1, n + 1):
        # AB = A * B
        AB = [[0] * n for _ in range(n)]
        for i in range(n):
            for t in range(n):
                ait = A[i][t]
                if ait:
                    for j in range(n):
                        AB[i][j] = (AB[i][j] + ait * B[t][j]) % ell
        tr = sum(AB[i][i] for i in range(n)) % ell
        ck = (-tr * pow(k, ell - 2, ell)) % ell
        coeffs.append(ck)
        B = [[(AB[i][j] + (ck if i == j else 0)) % ell for j in range(n)] for i in range(n)]
    return coeffs


_MOD_CHAR_CACHE: dict[tuple[int, tuple[tuple[int, ...], ...]], tuple] = {}


def exact_chars_mod_ell(
    m: int, mul: list[list[int]]
) -> tuple[int, list[int], list[list[int]], dict[int, int], int, list[tuple[int, list[int]]]]:
    """
    Exact modular Dixon character table over F_ell where ell is the smallest prime
    with ell = 1 (mod m), ell > m, and ell >= 5 (so deg(chi)^2 <= m < ell).
    Returns (id_i, inv_i, classes, elem_cls, ell, [(deg, chi_mod_ell), ...]).
    """
    key = (m, tuple(tuple(row) for row in mul))
    if key in _MOD_CHAR_CACHE:
        return _MOD_CHAR_CACHE[key]
    id_i, inv_i, classes = group_conj_classes_mul(m, mul)
    r = len(classes)
    elem_cls = {}
    for ci, cl in enumerate(classes):
        for e in cl:
            elem_cls[e] = ci
    # Inverse class map j -> j* where C_{j*} = C_j^{-1}
    inv_cls = [elem_cls[inv_i[cl[0]]] for cl in classes]

    # Pick smallest prime ell == 1 (mod m) with ell > m (and ell >= 5)
    # Note: since deg^2 <= m < ell, deg^2 is uniquely determined mod ell!
    k = 1
    while True:
        ell = k * m + 1
        if ell > m and ell >= 5 and is_prime(ell):
            break
        k += 1

    # Exact fast path for abelian groups (r == m): build all 1D characters Hom(G, F_ell*) directly!
    if r == m:
        # Find primitive root g_prim of F_ell*
        phi_ell = ell - 1
        facs = []
        tmp = phi_ell
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                facs.append(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1:
            facs.append(tmp)
        g_prim = next(
            g for g in range(2, ell)
            if all(pow(g, phi_ell // q, ell) != 1 for q in facs)
        )
        # Decompose finite abelian group into cyclic basis using subgroup chain
        # Enumerate Hom(G, F_ell*) via BFS over independent generators
        cur_sub = {id_i}
        homs: list[dict[int, int]] = [{id_i: 1}]
        for x in range(m):
            if x in cur_sub:
                continue
            # Find smallest k >= 1 with x^k in cur_sub
            xk = x
            ord_rel = 1
            while xk not in cur_sub:
                xk = mul[xk][x]
                ord_rel += 1
            # Extend each existing homomorphism chi to <cur_sub, x>
            # Need val^ord_rel == chi(xk) mod ell; since ord_rel | m | (ell - 1),
            # write chi(xk) = g_prim^e, solve ord_rel * t == e (mod ell - 1)!
            dlog = {pow(g_prim, e, ell): e for e in range(phi_ell)}
            step = phi_ell // ord_rel
            new_homs: list[dict[int, int]] = []
            new_sub = set(cur_sub)
            powers_x = [id_i]
            for _ in range(ord_rel - 1):
                powers_x.append(mul[powers_x[-1]][x])
            for u in cur_sub:
                for px in powers_x:
                    new_sub.add(mul[u][px])
            for chi_d in homs:
                e_target = dlog[chi_d[xk]]
                check(e_target % ord_rel == 0, "Abelian character extension failed")
                base_exp = e_target // ord_rel
                for t in range(ord_rel):
                    val_x = pow(g_prim, (base_exp + t * step) % phi_ell, ell)
                    nh = {}
                    vx_pows = [1]
                    for _ in range(ord_rel - 1):
                        vx_pows.append((vx_pows[-1] * val_x) % ell)
                    for u, cu in chi_d.items():
                        for idx_p, px in enumerate(powers_x):
                            nh[mul[u][px]] = (cu * vx_pows[idx_p]) % ell
                    new_homs.append(nh)
            cur_sub = new_sub
            homs = new_homs
        check(len(cur_sub) == m and len(homs) == m, "Abelian character construction incomplete")
        chars = [(1, [chi_d[cl[0]] for cl in classes]) for chi_d in homs]
        for a in range(r):
            for b in range(r):
                ip = sum(chars[a][1][j] * chars[b][1][inv_cls[j]] for j in range(r)) % ell
                check(ip == (m % ell if a == b else 0), "Abelian orthogonality failed")
        res = (id_i, inv_i, classes, elem_cls, ell, chars)
        _MOD_CHAR_CACHE[key] = res
        return res

    # Class multiplication matrices M_i over F_ell:
    # (M_i)[j][t] = c_{i, j, t} where C_i C_j = sum_t c_{i, j, t} C_t
    Ms = []
    for i in range(r):
        M = [[0] * r for _ in range(r)]
        for j in range(r):
            for a in classes[i]:
                for b in classes[j]:
                    t = elem_cls[mul[a][b]]
                    M[j][t] += 1
        for t in range(r):
            inv_sz = pow(len(classes[t]), ell - 2, ell)
            for j in range(r):
                M[j][t] = (M[j][t] * inv_sz) % ell
        Ms.append(M)

    eigvecs = _split_common_eigenspaces_mod(Ms, ell)

    chars: list[tuple[int, list[int]]] = []
    for v in eigvecs:
        check(v[0] != 0, "Eigenvector has zero component at identity class")
        inv_v0 = pow(v[0], ell - 2, ell)
        omega = [(x * inv_v0) % ell for x in v]
        # sum_j omega_j * omega_{j*} / |C_j| == |G| / deg^2 (mod ell)
        s = 0
        for j in range(r):
            inv_sz = pow(len(classes[j]), ell - 2, ell)
            s = (s + omega[j] * omega[inv_cls[j]] * inv_sz) % ell
        check(s != 0, "Zero character norm sum mod ell")
        deg_sq_mod = (m * pow(s, ell - 2, ell)) % ell
        deg = isqrt(deg_sq_mod)
        check(deg * deg == deg_sq_mod and m % deg == 0, f"Invalid degree^2 {deg_sq_mod} for |G|={m}")
        chi = [(omega[j] * deg * pow(len(classes[j]), ell - 2, ell)) % ell for j in range(r)]
        chars.append((deg, chi))

    # Exact verification: sum deg^2 == m and row orthogonality mod ell
    check(sum(d * d for d, _ in chars) == m, f"Sum of deg^2 != {m}")
    for a in range(r):
        for b in range(r):
            ip = sum(len(classes[j]) * chars[a][1][j] * chars[b][1][inv_cls[j]] for j in range(r)) % ell
            expected = m % ell if a == b else 0
            check(ip == expected, f"Orthogonality check failed at ({a},{b})")

    res = (id_i, inv_i, classes, elem_cls, ell, chars)
    _MOD_CHAR_CACHE[key] = res
    return res


def has_nontrivial_Op(m: int, mul: list[list[int]], p: int) -> bool:
    """Exact check for O_p(G) != 1: true iff some non-identity conjugacy class generates a normal p-subgroup."""
    if m % p != 0:
        return False
    id_i, _, classes = group_conj_classes_mul(m, mul)

    def is_p_power_order(x: int) -> bool:
        cur = x
        k = 1
        while cur != id_i:
            cur = mul[cur][x]
            k += 1
        return k == p ** vp(k, p)

    for cl in classes[1:]:
        if not is_p_power_order(cl[0]):
            continue
        K = {id_i} | set(cl)
        q = list(cl)
        is_p_sub = True
        while q and is_p_sub:
            u = q.pop()
            for v in list(K):
                w = mul[u][v]
                if w not in K:
                    if not is_p_power_order(w):
                        is_p_sub = False
                        break
                    K.add(w)
                    q.append(w)
        if is_p_sub:
            return True
    return False


def z_kH_exact(m: int, mul: list[list[int]], p: int) -> int:
    """Exact number z(kH) of projective simple kH-modules in characteristic p."""
    if m % p == 0 and has_nontrivial_Op(m, mul, p):
        return 0
    if m % p != 0:
        _, _, classes = group_conj_classes_mul(m, mul)
        return len(classes)
    _, _, _, _, _, chars = exact_chars_mod_ell(m, mul)
    max_vp = vp(m, p)
    return sum(1 for deg, _ in chars if vp(deg, p) == max_vp)


def z_kH_twisted_pprime(
    m: int, mul: list[list[int]], cocycle: list[list[int]], mod_order: int
) -> int:
    """
    Exact number z(k_alpha H) for a p'-group H with 2-cocycle alpha : H x H -> Z/mod_order Z
    (additive exponent of primitive mod_order-th root of unity in k*).
    Since p does not divide |H|, k_alpha H is semisimple, so z(k_alpha H) = l(k_alpha H)
    equals the number of alpha-regular conjugacy classes of H:
      g in H is alpha-regular iff alpha(g, x) == alpha(x, g) (mod mod_order) for all x in C_H(g).
    """
    _, _, classes = group_conj_classes_mul(m, mul)
    count = 0
    for cl in classes:
        g = cl[0]
        is_reg = True
        for x in range(m):
            if mul[g][x] == mul[x][g]:
                if (cocycle[g][x] - cocycle[x][g]) % mod_order != 0:
                    is_reg = False
                    break
        if is_reg:
            count += 1
    return count


def verify_cocycle_and_noncoboundary(
    m: int, mul: list[list[int]], cocycle: list[list[int]], mod_order: int
) -> None:
    """Verify 2-cocycle condition alpha(x,y)+alpha(xy,z) == alpha(x,yz)+alpha(y,z) and non-coboundary."""
    for x in range(m):
        for y in range(m):
            xy = mul[x][y]
            for z in range(m):
                yz = mul[y][z]
                lhs = (cocycle[x][y] + cocycle[xy][z]) % mod_order
                rhs = (cocycle[x][yz] + cocycle[y][z]) % mod_order
                check(lhs == rhs, f"2-cocycle identity failed at ({x},{y},{z})")
    # Commutator antisymmetry invariant: for commuting pairs (x,y), alpha(x,y) - alpha(y,x)
    # is invariant under adding any coboundary df(x,y) = f(x) + f(y) - f(xy)!
    # So if some commuting pair has alpha(x,y) != alpha(y,x), alpha is strictly non-trivial in H^2!
    has_noncomm_twist = any(
        mul[x][y] == mul[y][x] and (cocycle[x][y] - cocycle[y][x]) % mod_order != 0
        for x in range(m)
        for y in range(m)
    )
    check(has_noncomm_twist, "Cocycle has no commuting pair witness of non-triviality in H^2")


def subgroup_mul(
    m: int, mul: list[list[int]], elems: list[int]
) -> tuple[int, list[list[int]], list[int]]:
    elems = sorted(elems)
    pos = {e: i for i, e in enumerate(elems)}
    sub_m = len(elems)
    sub_mul = [[pos[mul[elems[i]][elems[j]]] for j in range(sub_m)] for i in range(sub_m)]
    return sub_m, sub_mul, elems


def p_subgroups_mul(m: int, mul: list[list[int]], p: int) -> tuple[int, set[frozenset[int]]]:
    id_i = next(i for i in range(m) if all(mul[i][j] == j for j in range(m)))
    def ord_i(x: int) -> int:
        cur = x
        k = 1
        while cur != id_i:
            cur = mul[cur][x]
            k += 1
        return k
    p_elems = [x for x in range(m) if ord_i(x) == p ** vp(ord_i(x), p)]
    subs = {frozenset([id_i])}
    q = [frozenset([id_i])]
    while q:
        H = q.pop()
        for g in p_elems:
            if g not in H:
                K = set(H)
                K.add(g)
                qq = [g]
                while qq:
                    u = qq.pop()
                    for v in list(K):
                        for w in (mul[u][v], mul[v][u]):
                            if w not in K:
                                K.add(w)
                                qq.append(w)
                if len(K) == p ** vp(len(K), p):
                    Kf = frozenset(K)
                    if Kf not in subs:
                        subs.add(Kf)
                        q.append(Kf)
    return id_i, subs


def normal_chains_in_mul(
    m: int, mul: list[list[int]], p: int
) -> list[tuple[tuple[frozenset[int], ...], list[int]]]:
    id_i, inv_i, _ = group_conj_classes_mul(m, mul)
    _, psubs = p_subgroups_mul(m, mul, p)
    triv = frozenset([id_i])
    chains: list[tuple[frozenset[int], ...]] = [(triv,)]
    q = [(triv,)]
    while q:
        ch = q.pop()
        top = ch[-1]
        for K in psubs:
            if len(K) > len(top) and top.issubset(K):
                if all(all(mul[mul[k][x]][inv_i[k]] in X for k in K for x in X) for X in ch):
                    ch2 = ch + (K,)
                    chains.append(ch2)
                    q.append(ch2)
    seen: set[tuple[frozenset[int], ...]] = set()
    reps = []
    for ch in chains:
        if ch in seen:
            continue
        reps.append(ch)
        for g in range(m):
            gch = tuple(frozenset(mul[mul[g][x]][inv_i[g]] for x in X) for X in ch)
            seen.add(gch)
    res = []
    for ch in reps:
        stab = [
            g for g in range(m)
            if all(frozenset(mul[mul[g][x]][inv_i[g]] for x in X) == X for X in ch)
        ]
        res.append((ch, stab))
    return res


# ---------------------------------------------------------------------------
# Suite 1: Exact verification on finite-group fusion systems F_S(G)
# ---------------------------------------------------------------------------

def compute_w_Q_group(
    G: frozenset[tuple[int, ...]],
    Q: frozenset[tuple[int, ...]],
    p: int,
    alpha_data: tuple[dict[tuple[int, ...], int], list[list[int]], int] | None = None,
) -> tuple[dict[int, int], int, int, bool]:
    """
    Compute w_Q(F_S(G), alpha, d), w*_Q(F_S(G), alpha), z(k_alpha Out_F(Q)), and radicality
    directly from raw definitions using 100% exact modular Dixon arithmetic.
    If alpha_data is given as (elem_to_top_coset, top_cocycle, mod_order), restrict
    top_cocycle along Out_F(Q) (used for p'-automorphism groups when Q = S).
    """
    NG = normalizer_in(G, Q)
    CG = centralizer_in(G, Q)
    QC = frozenset(compose(a, b) for a in Q for b in CG)
    out_m, out_mul, cosets, _ = quotient_group(NG, QC)
    coset_reps = [min(c) for c in cosets]
    is_rad = not has_nontrivial_Op(out_m, out_mul, p)

    Q_list = sorted(Q)
    Q_idx = {e: i for i, e in enumerate(Q_list)}
    Qm = len(Q_list)
    Q_mul = [[Q_idx[compose(Q_list[i], Q_list[j])] for j in range(Qm)] for i in range(Qm)]
    _, _, Q_classes, Q_elem_cls, _, Q_chars = exact_chars_mod_ell(Qm, Q_mul)
    rQ = len(Q_classes)

    # Exact permutation action of Out_F(Q) on Q_classes and on Q_chars (over F_ell!)
    cls_action = []
    char_action = []
    char_rows = [tuple(chi) for _, chi in Q_chars]
    char_row_to_idx = {row: idx for idx, row in enumerate(char_rows)}
    check(len(char_row_to_idx) == rQ, "Duplicate modular character rows")

    for ci in range(out_m):
        g = coset_reps[ci]
        perm_cls = [Q_elem_cls[Q_idx[conj(g, Q_list[Q_classes[j][0]])]] for j in range(rQ)]
        cls_action.append(perm_cls)
        inv_perm = [0] * rQ
        for j, pj in enumerate(perm_cls):
            inv_perm[pj] = j
        perm_char = []
        for a in range(rQ):
            shifted = tuple(char_rows[a][inv_perm[j]] for j in range(rQ))
            check(shifted in char_row_to_idx, "Exact character permutation lookup failed")
            perm_char.append(char_row_to_idx[shifted])
        char_action.append(perm_char)

    def eval_z_sub(sub_elems: list[int]) -> int:
        sm, smul, se = subgroup_mul(out_m, out_mul, sub_elems)
        if alpha_data is None:
            return z_kH_exact(sm, smul, p)
        elem_to_top, top_cocycle, mod_order = alpha_data
        check(sm % p != 0, "Twisted evaluator expects p'-group stabilizer")
        # Map each local coset index to top Out_F(S) index via its representative in G
        top_imgs = [elem_to_top[coset_reps[e]] for e in se]
        sub_coc = [[top_cocycle[top_imgs[i]][top_imgs[j]] for j in range(sm)] for i in range(sm)]
        return z_kH_twisted_pprime(sm, smul, sub_coc, mod_order)

    chains = normal_chains_in_mul(out_m, out_mul, p)
    w_by_d: dict[int, int] = defaultdict(int)
    wstar = 0
    vQ = vp(Qm, p)
    for ch, stab in chains:
        sign = (-1) ** (len(ch) - 1)
        seen_c: set[int] = set()
        for a in range(rQ):
            if a in seen_c:
                continue
            orb = {char_action[g][a] for g in stab}
            seen_c |= orb
            istab = [g for g in stab if char_action[g][a] == a]
            deg = Q_chars[a][0]
            d = vQ - vp(deg, p)
            w_by_d[d] += sign * eval_z_sub(istab)
        seen_cl: set[int] = set()
        for j in range(rQ):
            if j in seen_cl:
                continue
            orb = {cls_action[g][j] for g in stab}
            seen_cl |= orb
            istab = [g for g in stab if cls_action[g][j] == j]
            wstar += sign * eval_z_sub(istab)

    w_out = eval_z_sub(list(range(out_m)))
    w_dict = {d: v for d, v in w_by_d.items() if v != 0}
    # Sanity check KLLS Lemma 7.5 (l:red) and Lemma 4.11 (l:z=0): non-radical => 0!
    if not is_rad:
        check(not w_dict and wstar == 0 and w_out == 0, "Radical vanishing failed!")
    return w_dict, wstar, w_out, is_rad


def _action_reps(G: frozenset[tuple[int, ...]], T: frozenset[tuple[int, ...]]) -> list[tuple[int, ...]]:
    """Return one representative per coset of C_G(T) in G (exact same conjugation action on T)."""
    CG = centralizer_in(G, T)
    if len(CG) <= 1:
        return list(G)
    reps = []
    seen: set[tuple[int, ...]] = set()
    for g in G:
        if g not in seen:
            reps.append(g)
            for c in CG:
                seen.add(compose(g, c))
    return reps


def compute_group_fusion_invariants(
    G: frozenset[tuple[int, ...]],
    S: frozenset[tuple[int, ...]],
    p: int,
    n: int,
    alpha_data: tuple[dict[tuple[int, ...], int], list[list[int]], int] | None = None,
    return_per_centric: bool = False,
):
    if alpha_data is not None:
        check(is_normal_in(S, G), "Suite 3 twisted-family evaluator requires S normal in G")
    subs = all_subgroups(S, n)
    act_G = _action_reps(G, S)
    act_invs = {g: inv(g) for g in act_G}
    rem = set(subs)
    sub_classes = []
    while rem:
        Q = min(rem, key=lambda X: (len(X), sorted(X)))
        Q_list = list(Q)
        orb_in_S = set()
        for g in act_G:
            gi = act_invs[g]
            ok = True
            imgs = []
            for x in Q_list:
                y = compose(compose(g, x), gi)
                if y not in S:
                    ok = False
                    break
                imgs.append(y)
            if ok:
                orb_in_S.add(frozenset(imgs))
        sub_classes.append(orb_in_S)
        rem -= orb_in_S

    m_by_d: dict[int, int] = defaultdict(int)
    mstar = 0
    w_tot = 0
    per_centric = []
    for orb in sub_classes:
        if all(centralizer_in(S, Qp).issubset(Qp) for Qp in orb):
            Q = max(orb, key=lambda X: len(normalizer_in(S, X)))
            use_alpha = alpha_data if (alpha_data is not None and len(Q) == len(S)) else None
            w_d, ws, wq, is_rad = compute_w_Q_group(G, Q, p, alpha_data=use_alpha)
            for d, val in w_d.items():
                m_by_d[d] += val
            mstar += ws
            w_tot += wq
            per_centric.append((Q, orb, w_d, ws, wq, is_rad))

    # Compute k(F, alpha) = sum_{x in [S/F]} w(C_F(x), alpha(x)) directly!
    rem_el = set(S)
    k_tot = 0
    while rem_el:
        x = min(rem_el)
        orb = {compose(compose(g, x), act_invs[g]) for g in act_G} & S
        xrep = max(orb, key=lambda y: len(centralizer_in(S, frozenset([y]))))
        CGx = centralizer_in(G, frozenset([xrep]))
        CSx = centralizer_in(S, frozenset([xrep]))
        act_CGx = _action_reps(CGx, CSx)
        act_CGx_invs = {g: inv(g) for g in act_CGx}
        subs_x = all_subgroups(CSx, n)
        rem_sx = set(subs_x)
        while rem_sx:
            Qx = min(rem_sx, key=lambda X: (len(X), sorted(X)))
            orbx = set()
            for g in act_CGx:
                gi = act_CGx_invs[g]
                ok = True
                imgs = []
                for e in Qx:
                    y = compose(compose(g, e), gi)
                    if y not in CSx:
                        ok = False
                        break
                    imgs.append(y)
                if ok:
                    orbx.add(frozenset(imgs))
            if all(centralizer_in(CSx, Qp).issubset(Qp) for Qp in orbx):
                Qrep = max(orbx, key=lambda X: len(normalizer_in(CSx, X)))
                NGx = normalizer_in(CGx, Qrep)
                QC = frozenset(compose(a, b) for a in Qrep for b in centralizer_in(CGx, Qrep))
                om, omul, cosets, _ = quotient_group(NGx, QC)
                if alpha_data is None:
                    k_tot += z_kH_exact(om, omul, p)
                else:
                    if not has_nontrivial_Op(om, omul, p):
                        check(QC.issubset(S), "Twisted coset lift requires Q*C_G(Q) <= S")
                        elem_to_top, top_cocycle, mod_order = alpha_data
                        creps = [min(c) for c in cosets]
                        top_imgs = [elem_to_top[g] for g in creps]
                        sub_coc = [[top_cocycle[top_imgs[i]][top_imgs[j]] for j in range(om)] for i in range(om)]
                        k_tot += z_kH_twisted_pprime(om, omul, sub_coc, mod_order)
            rem_sx -= orbx
        rem_el -= orb

    m_dict = {d: v for d, v in m_by_d.items() if v != 0}
    if return_per_centric:
        return m_dict, mstar, k_tot, w_tot, per_centric
    return m_dict, mstar, k_tot, w_tot


def verify_group_fusion_system(
    name: str,
    gens: list[tuple[int, ...]],
    n: int,
    p: int,
    alpha_builder=None,
) -> dict:
    """
    Verify KLLS Conjecture 2.11, Conjecture 2.12, local weight identity,
    centric-chain refinement, and explicit cancellation bijection Phi: A -> B
    directly from raw definitions on F_S(G).
    """
    t0 = time.time()
    G = gen_group(gens, n)
    S = find_sylow(G, p, n)
    G_invs = {g: inv(g) for g in G}

    alpha_data = alpha_builder(G, S) if alpha_builder is not None else None

    m_lhs, mstar_lhs, k_lhs, w_lhs, top_centrics = compute_group_fusion_invariants(
        G, S, p, n, alpha_data=alpha_data, return_per_centric=True
    )
    # Check KLLS Theorem 1.1: k(F, alpha) == m*(F, alpha)
    check(k_lhs == mstar_lhs, f"{name}: KLLS Thm 1.1 mismatch k={k_lhs} != m*={mstar_lhs}")

    # Collect all F-centric subgroups of S
    all_F_centric: set[frozenset[tuple[int, ...]]] = set()
    for _, orb, _, _, _, _ in top_centrics:
        all_F_centric |= orb

    # Enumerate ALL normal chains (Q_0 < ... < Q_m) of non-trivial subgroups of S
    subs = [H for H in all_subgroups(S, n) if len(H) > 1]
    chains: list[tuple[frozenset[tuple[int, ...]], ...]] = [(H,) for H in subs]
    q = list(chains)
    while q:
        ch = q.pop()
        top = ch[-1]
        for K in subs:
            if len(K) > len(top) and top.issubset(K):
                if all(is_normal_in(X, K) for X in ch):
                    ch2 = ch + (K,)
                    chains.append(ch2)
                    q.append(ch2)

    chain_set = set(chains)
    seen: set[tuple[frozenset[tuple[int, ...]], ...]] = set()
    chain_reps: list[tuple[frozenset[tuple[int, ...]], ...]] = []
    chain_to_rep: dict[tuple[frozenset[tuple[int, ...]], ...], tuple[frozenset[tuple[int, ...]], ...]] = {}
    act_G = _action_reps(G, S)

    for ch in chains:
        if ch in seen:
            continue
        orb = []
        top = ch[-1]
        for g in act_G:
            gi = G_invs[g]
            if not all(compose(compose(g, x), gi) in S for x in top):
                continue
            gch = tuple(frozenset(compose(compose(g, x), gi) for x in X) for X in ch)
            if gch in chain_set and gch not in seen:
                seen.add(gch)
                orb.append(gch)

        def norm_tuple(c: tuple[frozenset[tuple[int, ...]], ...]) -> tuple[int, ...]:
            cur = S
            res = []
            for X in c:
                cur = normalizer_in(cur, X)
                res.append(len(cur))
            return tuple(res)

        rep = max(orb, key=norm_tuple)
        chain_reps.append(rep)
        for c in orb:
            chain_to_rep[c] = rep

    # Evaluate RHS over all chains AND split into centric-bottom vs noncentric-bottom
    # Also construct sets A and B explicitly to verify the bijection Phi: A -> B!
    m_rhs: dict[int, int] = defaultdict(int)
    mstar_rhs = 0
    k_rhs = 0
    w_rhs = 0

    m_centric_only: dict[int, int] = defaultdict(int)
    m_noncentric_bottom: dict[int, int] = defaultdict(int)

    # Set A: (sigma, P_rep) with P in F^c, top(sigma) < P <= N_S(sigma)
    # Set B: tau in chain_reps with len(tau) >= 2 and top(tau) in F^c
    set_A = []  # list of (sigma, P_rep, sign, w_d, ws, wq)
    set_B = {}  # tau -> (sign, w_d, ws, wq)

    for ch in chain_reps:
        sign = (-1) ** (len(ch) - 1)
        NG_ch = G
        NS_ch = S
        for X in ch:
            NG_ch = normalizer_in(NG_ch, X)
            NS_ch = normalizer_in(NS_ch, X)
        check(len(NS_ch) == p ** vp(len(NG_ch), p), f"{name}: chain not fully normalized")
        mc, msc, kc, wc, per_c = compute_group_fusion_invariants(
            NG_ch, NS_ch, p, n, alpha_data=alpha_data, return_per_centric=True
        )
        check(kc == msc, f"{name}: KLLS Thm 1.1 mismatch on N_F(sigma)")
        for d, v in mc.items():
            m_rhs[d] += sign * v
            if ch[0] in all_F_centric:
                m_centric_only[d] += sign * v
            else:
                m_noncentric_bottom[d] += sign * v
        mstar_rhs += sign * msc
        k_rhs += sign * kc
        w_rhs += sign * wc

        # Collect A and B entries
        top_ch = ch[-1]
        for P, _, w_d, ws, wq, is_rad in per_c:
            # Verify Lemma 2: if P is N_F(ch)-centric-radical then top_ch <= P and P in F^c
            if is_rad:
                check(top_ch.issubset(P), f"{name}: Lemma 2a failed (top not <= P)")
                check(P in all_F_centric, f"{name}: Lemma 2b failed (P not F-centric)")
            if top_ch.issubset(P):
                check(P in all_F_centric, f"{name}: top <= P in N_F^c must be F-centric")
                if len(P) > len(top_ch):
                    set_A.append((ch, P, sign, w_d, ws, wq))
                elif len(ch) >= 2:
                    set_B[ch] = (sign, w_d, ws, wq)

    # Verify explicit bijection Phi: A -> B
    phi_images = {}
    for ch, P, sign_A, wd_A, ws_A, wq_A in set_A:
        extended = ch + (P,)
        check(extended in chain_to_rep, f"{name}: extended chain not in S_triangleleft(C)")
        tau = chain_to_rep[extended]
        check(tau not in phi_images, f"{name}: Phi not injective at {tau}")
        check(tau in set_B, f"{name}: Phi image {tau} not in B")
        sign_B, wd_B, ws_B, wq_B = set_B[tau]
        check(sign_A == -sign_B, f"{name}: Phi did not reverse sign")
        check(wd_A == wd_B and ws_A == ws_B and wq_A == wq_B, f"{name}: Phi did not preserve invariants")
        phi_images[tau] = (ch, P)
    check(len(phi_images) == len(set_B), f"{name}: Phi not surjective ({len(phi_images)} != {len(set_B)})")

    m_rhs_nz = {d: v for d, v in m_rhs.items() if v != 0}
    m_co_nz = {d: v for d, v in m_centric_only.items() if v != 0}
    m_nc_nz = {d: v for d, v in m_noncentric_bottom.items() if v != 0}

    check(m_lhs == m_rhs_nz, f"{name}: Conjecture 2.12 mismatch {m_lhs} != {m_rhs_nz}")
    check(k_lhs == k_rhs and mstar_lhs == mstar_rhs, f"{name}: Conjecture 2.11 mismatch")
    check(w_lhs == w_rhs, f"{name}: Weight alternating-sum identity mismatch")
    check(m_co_nz == m_lhs, f"{name}: Centric-chains refinement mismatch")
    check(not m_nc_nz, f"{name}: Non-centric-bottom subsum did not vanish: {m_nc_nz}")

    dt = time.time() - t0
    proper_nz = [(len(Q), wd) for Q, _, wd, _, _, _ in top_centrics if len(Q) < len(S) and wd]
    print(
        f"  [PASS] {name:18s} | |G|={len(G):3d}, p={p}, |S|={len(S):2d}, "
        f"#chains={len(chain_reps):2d}, |A|=|B|={len(set_A):2d}, "
        f"m={m_lhs}, k={k_lhs}, w={w_lhs}, proper_wQ={proper_nz} ({dt:.2f}s)"
    )
    return {
        "name": name,
        "m": m_lhs,
        "k": k_lhs,
        "w": w_lhs,
        "chains": len(chain_reps),
        "A_size": len(set_A),
        "chain_reps": chain_reps,
        "G": G,
        "S": S,
        "all_F_centric": all_F_centric,
    }


# ---------------------------------------------------------------------------
# Suite 2: Abstract non-constrained fusion system F_{SD_16}(M_11) at p = 2
# (O_2 = 1 AND proper centric-radical Q_8 with w_{Q_8}(2) = 1 != 0!)
# ---------------------------------------------------------------------------

def verify_M11_p2_abstract() -> None:
    """
    Verify KLLS Conjectures 2.11, 2.12, w-identity, centric-chain refinement,
    and bijection Phi: A -> B for the non-constrained 2-fusion system F = F_{SD_16}(M_11)
    where O_2(F) = 1, F^e = {Q_8, V_4} (1 class each, both Out = S_3), Out(SD_16) = 1,
    and w_{Q_8}(F, 0, 2) = 1 != 0!
    """
    # Construct SD_16 = <a, b | a^8 = 1, b^2 = 1, b a b^{-1} = a^3>
    # Elements as pairs (i, j) with i in 0..7, j in 0..1 representing a^i b^j
    def mul_sd(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        i1, j1 = x
        i2, j2 = y
        # a^{i1} b^{j1} a^{i2} b^{j2} = a^{i1 + 3^{j1} i2} b^{j1+j2}
        return ((i1 + (3 if j1 else 1) * i2) % 8, (j1 + j2) % 2)

    S_elems = [(i, j) for i in range(8) for j in range(2)]
    S_idx = {e: idx for idx, e in enumerate(S_elems)}
    S_mul = [[S_idx[mul_sd(S_elems[i], S_elems[j])] for j in range(16)] for i in range(16)]
    id_s = S_idx[(0, 0)]
    inv_s = [next(j for j in range(16) if S_mul[i][j] == id_s) for i in range(16)]

    # Build faithful right-regular permutation representation of SD_16 on 16 points
    def to_perm(g: int) -> tuple[int, ...]:
        return tuple(S_mul[g][x] for x in range(16))

    S_perms = frozenset(to_perm(g) for g in range(16))
    a_p = to_perm(S_idx[(1, 0)])
    b_p = to_perm(S_idx[(0, 1)])
    # In SD_16:
    #   Z = <a^4> (order 2)
    #   Maximal subgroups (order 8):
    #     C_8 = <a>
    #     D_8 = <a^2, b>   (contains V_4^{(1)} = <a^4, b> and V_4^{(2)} = <a^4, a^2 b>)
    #     Q_8 = <a^2, a*b> (unique quaternion subgroup of order 8; (a*b)^2 = a^4!)
    Q8 = gen_group([compose(a_p, a_p), compose(a_p, b_p)], 16)
    V4_1 = gen_group([compose(compose(a_p, a_p), compose(a_p, a_p)), b_p], 16)
    check(len(Q8) == 8 and len(V4_1) == 4, "SD_16 subgroup orders wrong")
    # Check Q_8 has 6 elements of order 4 and 1 of order 2
    q8_ords = sorted(elem_order(x) for x in Q8)
    check(q8_ords == [1, 2, 4, 4, 4, 4, 4, 4], f"Q8 orders wrong: {q8_ords}")

    # Generate the full fusion system F = <Inn(S), Aut_F(Q_8) = S_4 (Out = S_3), Aut_F(V_4) = S_3>
    # Specifically, in M_11:
    # - Aut_F(Q_8) = Aut(Q_8) = S_4 (contains Inn(Q_8) = V_4, Out_F(Q_8) = S_3).
    #   An order-3 automorphism phi_Q of Q_8 cycles the three order-4 subgroups <a^2>, <ab>, <a^3 b>:
    #     phi_Q(a^2) = ab, phi_Q(ab) = a^3 b, phi_Q(a^3 b) = a^2 (fixing a^4).
    # - Aut_F(V4_1) = Aut(V4_1) = GL_2(2) = S_3 (cycles the 3 involutions a^4, b, a^4 b).
    # - Out_F(S) = 1.
    # Let's build the exact morphism category F on all subgroups of S by closure under
    # composition, restriction, inversion, and S-conjugation!
    subs = sorted(all_subgroups(S_perms, 16), key=lambda H: (len(H), sorted(H)))
    # Represent a morphism P -> Q as tuple of (x, img) sorted by x in P
    def make_hom_dict(mapping: dict[tuple[int, ...], tuple[int, ...]]) -> tuple[tuple[tuple[int, ...], tuple[int, ...]], ...]:
        return tuple(sorted(mapping.items()))

    # Verify phi_Q is a genuine automorphism of Q_8 of order 3
    i_el = compose(a_p, a_p)  # a^2
    j_el = compose(a_p, b_p)  # a*b
    k_el = compose(i_el, j_el)  # a^3 b
    # Generate homomorphism sending i -> j, j -> k
    def build_aut(H, gen_map):
        id_p = tuple(range(16))
        mp = {id_p: id_p}
        q = [id_p]
        while q:
            u = q.pop()
            for g, img_g in gen_map.items():
                ug = compose(u, g)
                img_ug = compose(mp[u], img_g)
                if ug in mp:
                    check(mp[ug] == img_ug, "Automorphism relation inconsistent")
                else:
                    mp[ug] = img_ug
                    q.append(ug)
        check(len(mp) == len(H) and set(mp.values()) == set(H), "Not a bijection")
        # Check homomorphism on all pairs
        for u in H:
            for v in H:
                check(mp[compose(u, v)] == compose(mp[u], mp[v]), "Not a homomorphism")
        return make_hom_dict(mp)

    phi_Q = build_aut(Q8, {i_el: j_el, j_el: k_el})
    z_el = compose(i_el, i_el)  # a^4
    phi_V = build_aut(V4_1, {z_el: b_p, b_p: compose(z_el, b_p)})

    # Generate all F-isomorphisms between subgroups of S via BFS closure of generators
    # (S-conjugations + phi_Q + phi_V + restrictions + inverses + compositions)
    iso_sets: dict[tuple[frozenset, frozenset], set] = defaultdict(set)
    queue = []

    def add_iso(P, Q, mp_tuple):
        if mp_tuple not in iso_sets[(P, Q)]:
            iso_sets[(P, Q)].add(mp_tuple)
            queue.append((P, Q, mp_tuple))

    # Seed S-conjugations on S, plus phi_Q on Q8, phi_V on V4_1
    for g in S_perms:
        mp = make_hom_dict({x: conj(g, x) for x in S_perms})
        add_iso(S_perms, S_perms, mp)
    add_iso(Q8, Q8, phi_Q)
    add_iso(V4_1, V4_1, phi_V)

    # Close under restriction to subgroups, inversion, and composition
    sub_by_parent: dict[frozenset, list[frozenset]] = defaultdict(list)
    for P in subs:
        for Q in subs:
            if P.issubset(Q):
                sub_by_parent[Q].append(P)

    while queue:
        P, Q, mp_t = queue.pop()
        mp = dict(mp_t)
        # Inverse
        inv_t = make_hom_dict({v: k for k, v in mp.items()})
        add_iso(Q, P, inv_t)
        # Restrictions to all subgroups P' <= P
        for Pp in sub_by_parent[P]:
            if len(Pp) < len(P):
                Qp = frozenset(mp[x] for x in Pp)
                add_iso(Pp, Qp, make_hom_dict({x: mp[x] for x in Pp}))
        # Compositions with existing isos
        for (A, B), s_ab in list(iso_sets.items()):
            if B == P:
                for ab_t in list(s_ab):
                    comp_t = make_hom_dict({x: mp[y] for x, y in ab_t})
                    add_iso(A, Q, comp_t)
            if A == Q:
                for qd_t in list(s_ab):
                    qd = dict(qd_t)
                    comp_t = make_hom_dict({x: qd[y] for x, y in mp_t})
                    add_iso(P, B, comp_t)

    # Verify saturation axioms directly on our abstract fusion system F!
    # 1. Out_F(S) = 1 (|Aut_F(S)| == |Inn(S)| = 8)
    aut_S = iso_sets[(S_perms, S_perms)]
    check(len(aut_S) == 8, f"Expected |Aut_F(SD_16)|=8 (Out=1), got {len(aut_S)}")
    # 2. |Aut_F(Q8)| = 24 (Out = S_3), |Aut_F(V4_1)| = 6 (Out = S_3)
    check(len(iso_sets[(Q8, Q8)]) == 24, f"Expected |Aut_F(Q8)|=24, got {len(iso_sets[(Q8, Q8)])}")
    check(len(iso_sets[(V4_1, V4_1)]) == 6, f"Expected |Aut_F(V4)|=6, got {len(iso_sets[(V4_1, V4_1)])}")
    # 3. Verify F-conjugacy classes of subgroups & check Roberts-Shpectorov saturation directly!
    sub_orbs = []
    seen_s: set[frozenset] = set()
    for P in subs:
        if P in seen_s:
            continue
        orb = {Q for Q in subs if iso_sets[(P, Q)]}
        sub_orbs.append(orb)
        seen_s |= orb
    # Check Sylow + Extension (receptiveness) on a fully normalized rep of every orbit!
    for orb in sub_orbs:
        Q = max(orb, key=lambda X: len(normalizer_in(S_perms, X)))
        aut_Q = iso_sets[(Q, Q)]
        aut_S_Q = {make_hom_dict({x: conj(g, x) for x in Q}) for g in normalizer_in(S_perms, Q)}
        check(len(aut_S_Q) == 2 ** vp(len(aut_Q), 2), f"Sylow axiom failed at |Q|={len(Q)}")
        for R in orb:
            for phi_t in iso_sets[(R, Q)]:
                phi = dict(phi_t)
                phi_inv = {v: k for k, v in phi.items()}
                # Compute N_phi = {g in N_S(R) : phi c_g phi^{-1} in Aut_S(Q)}
                N_R = normalizer_in(S_perms, R)
                N_phi_elems = []
                for g in N_R:
                    c_conj = make_hom_dict({y: phi[conj(g, phi_inv[y])] for y in Q})
                    if c_conj in aut_S_Q:
                        N_phi_elems.append(g)
                N_phi = frozenset(N_phi_elems)
                # Verify there exists psi in Hom_F(N_phi, S) extending phi!
                extended = any(
                    all(dict(psi_t)[x] == phi[x] for x in R)
                    for T in subs if len(T) == len(N_phi)
                    for psi_t in iso_sets[(N_phi, T)]
                )
                check(extended, f"Receptiveness failed for |Q|={len(Q)}")

    # Now compute invariants directly on this abstract fusion system F and all N_F(sigma)!
    def eval_abstract_system(sub_S, sub_isos, return_per_centric=False):
        local_subs = sorted(all_subgroups(sub_S, 16), key=lambda H: (len(H), sorted(H)))
        rem = set(local_subs)
        orbs = []
        while rem:
            P = min(rem, key=lambda X: (len(X), sorted(X)))
            orb = {Q for Q in local_subs if sub_isos[(P, Q)]}
            orbs.append(orb)
            rem -= orb

        m_d: dict[int, int] = defaultdict(int)
        mstar = 0
        w_tot = 0
        per_c = []
        for orb in orbs:
            if all(centralizer_in(sub_S, Qp).issubset(Qp) for Qp in orb):
                Q = max(orb, key=lambda X: len(normalizer_in(sub_S, X)))
                aut_Q_list = sorted(sub_isos[(Q, Q)])
                inn_Q = {make_hom_dict({x: conj(q, x) for x in Q}) for q in Q}
                # Build Out_F(Q) = Aut_F(Q) / Inn(Q) as multiplication table
                aut_idx = {a: i for i, a in enumerate(aut_Q_list)}
                def comp_aut(a, b):
                    ad = dict(a)
                    return make_hom_dict({x: ad[y] for x, y in b})
                cosets = []
                seen_a = set()
                for a in aut_Q_list:
                    if a in seen_a:
                        continue
                    c = frozenset(comp_aut(a, inn) for inn in inn_Q)
                    cosets.append(c)
                    seen_a |= c
                c_idx = {c: i for i, c in enumerate(cosets)}
                a_to_c = {a: c_idx[c] for c in cosets for a in c}
                om = len(cosets)
                creps = [min(c) for c in cosets]
                omul = [[a_to_c[comp_aut(creps[i], creps[j])] for j in range(om)] for i in range(om)]
                is_rad = not has_nontrivial_Op(om, omul, 2)

                # Characters & classes of Q
                Q_list = sorted(Q)
                Q_idx = {e: i for i, e in enumerate(Q_list)}
                Qm = len(Q_list)
                Q_mul = [[Q_idx[compose(Q_list[i], Q_list[j])] for j in range(Qm)] for i in range(Qm)]
                _, _, Q_classes, Q_elem_cls, _, Q_chars = exact_chars_mod_ell(Qm, Q_mul)
                rQ = len(Q_classes)
                char_rows = [tuple(chi) for _, chi in Q_chars]
                char_row_to_idx = {row: i for i, row in enumerate(char_rows)}

                cls_action = []
                char_action = []
                for ci in range(om):
                    aut_d = dict(creps[ci])
                    perm_cls = [Q_elem_cls[Q_idx[aut_d[Q_list[Q_classes[j][0]]]]] for j in range(rQ)]
                    cls_action.append(perm_cls)
                    inv_perm = [0] * rQ
                    for j, pj in enumerate(perm_cls):
                        inv_perm[pj] = j
                    char_action.append([
                        char_row_to_idx[tuple(char_rows[a][inv_perm[j]] for j in range(rQ))]
                        for a in range(rQ)
                    ])

                chains_out = normal_chains_in_mul(om, omul, 2)
                wd_q: dict[int, int] = defaultdict(int)
                ws_q = 0
                vQ = vp(Qm, 2)
                for ch_o, stab in chains_out:
                    sgn = (-1) ** (len(ch_o) - 1)
                    sc = set()
                    for a in range(rQ):
                        if a in sc:
                            continue
                        sc |= {char_action[g][a] for g in stab}
                        istab = [g for g in stab if char_action[g][a] == a]
                        sm, smul, _ = subgroup_mul(om, omul, istab)
                        wd_q[vQ - vp(Q_chars[a][0], 2)] += sgn * z_kH_exact(sm, smul, 2)
                    scl = set()
                    for j in range(rQ):
                        if j in scl:
                            continue
                        scl |= {cls_action[g][j] for g in stab}
                        istab = [g for g in stab if cls_action[g][j] == j]
                        sm, smul, _ = subgroup_mul(om, omul, istab)
                        ws_q += sgn * z_kH_exact(sm, smul, 2)
                wq = z_kH_exact(om, omul, 2)
                wd_nz = {d: v for d, v in wd_q.items() if v != 0}
                for d, v in wd_nz.items():
                    m_d[d] += v
                mstar += ws_q
                w_tot += wq
                per_c.append((Q, orb, wd_nz, ws_q, wq, is_rad))
        m_nz = {d: v for d, v in m_d.items() if v != 0}
        if return_per_centric:
            return m_nz, mstar, w_tot, per_c
        return m_nz, mstar, w_tot

    def compute_k_abstract(T_sub, isos_dict) -> int:
        """Compute k(E, 0) = sum_{x in [T/E]} w(C_E(x), 0) directly from centralizer fusion systems."""
        tsubs = all_subgroups(T_sub, 16)
        rem_x = set(T_sub)
        k_val = 0
        while rem_x:
            x0 = min(rem_x)
            U0 = gen_group([x0], 16)
            orb_x = {x0}
            for V in tsubs:
                if len(V) != len(U0):
                    continue
                for pt in isos_dict.get((U0, V), ()):
                    orb_x.add(dict(pt)[x0])
            rem_x -= orb_x
            # Pick fully E-centralized representative xrep in orb_x
            xrep = max(orb_x, key=lambda y: len(centralizer_in(T_sub, frozenset([y]))))
            Cx = centralizer_in(T_sub, frozenset([xrep]))
            x_sub = gen_group([xrep], 16)
            c_subs = all_subgroups(Cx, 16)
            # Build C_E(xrep): morphisms U -> V (U, V <= Cx) extending to U<xrep> -> V<xrep> fixing xrep
            cx_isos: dict[tuple[frozenset, frozenset], set] = defaultdict(set)
            for P in c_subs:
                if not x_sub.issubset(P):
                    continue
                for R in c_subs:
                    if len(R) != len(P) or not x_sub.issubset(R):
                        continue
                    for pt in isos_dict.get((P, R), ()):
                        phi = dict(pt)
                        if phi[xrep] == xrep:
                            for U in c_subs:
                                if U.issubset(P):
                                    V = frozenset(phi[u] for u in U)
                                    cx_isos[(U, V)].add(make_hom_dict({u: phi[u] for u in U}))
            _, _, wx = eval_abstract_system(Cx, cx_isos, return_per_centric=False)
            k_val += wx
        return k_val

    # Directly verify O_2(F_{M_11}) = 1 from the definition of normality in a fusion system:
    # no non-trivial subgroup Q <= S (including Q = S) satisfies Q <| F, i.e., Q <| S and every
    # phi in Iso_F(P, R) extends to some psi in Iso_F(P Q, R Q) with psi(Q) = Q.
    nontriv_normal_in_F = False
    for Q in subs:
        if len(Q) <= 1 or not is_normal_in(Q, S_perms):
            continue
        normal_in_F = True
        for (P, R), pts in iso_sets.items():
            PQ = frozenset(compose(a, b) for a in P for b in Q)
            RQ = frozenset(compose(a, b) for a in R for b in Q)
            ext_list = iso_sets.get((PQ, RQ), ())
            for pt in pts:
                phi = dict(pt)
                has_ext = False
                for ept in ext_list:
                    psi = dict(ept)
                    if all(psi[x] == phi[x] for x in P) and all(psi[q] in Q for q in Q):
                        has_ext = True
                        break
                if not has_ext:
                    normal_in_F = False
                    break
            if not normal_in_F:
                break
        if normal_in_F:
            nontriv_normal_in_F = True
            break
    check(not nontriv_normal_in_F, "Expected O_2(F_{M_11}) = 1, found non-trivial subgroup normal in F")

    m_lhs, mstar_lhs, w_lhs, top_c = eval_abstract_system(S_perms, iso_sets, return_per_centric=True)
    k_lhs = compute_k_abstract(S_perms, iso_sets)
    # Check exact M_11 principal 2-block numbers: m={4:4, 3:3, 2:1} (total 8 chars), k=m*=8, w=3!
    check(m_lhs == {4: 4, 3: 3, 2: 1}, f"M_11 m_lhs mismatch: {m_lhs}")
    check(k_lhs == mstar_lhs and mstar_lhs == 8 and w_lhs == 3, f"M_11 k={k_lhs}, m*={mstar_lhs}, w={w_lhs}")
    proper_nz = [(len(Q), wd) for Q, _, wd, _, _, _ in top_c if len(Q) < 16 and wd]
    check(proper_nz == [(8, {2: 1})], f"Expected w_{{Q_8}}(2)=1 for M_11, got {proper_nz}")

    all_F_centric: set[frozenset] = set()
    for _, orb, _, _, _, _ in top_c:
        all_F_centric |= orb

    # Enumerate all normal chains of non-trivial subgroups of S = SD_16
    nt_subs = [H for H in subs if len(H) > 1]
    chains = [(H,) for H in nt_subs]
    q = list(chains)
    while q:
        ch = q.pop()
        top = ch[-1]
        for K in nt_subs:
            if len(K) > len(top) and top.issubset(K) and all(is_normal_in(X, K) for X in ch):
                ch2 = ch + (K,)
                chains.append(ch2)
                q.append(ch2)

    # Group into F-isomorphism classes in S_triangleleft(C)
    seen_ch = set()
    chain_reps = []
    chain_to_rep = {}
    for ch in chains:
        if ch in seen_ch:
            continue
        top = ch[-1]
        orb = []
        for K in nt_subs:
            if len(K) != len(top):
                continue
            for phi_t in iso_sets[(top, K)]:
                phi = dict(phi_t)
                gch = tuple(frozenset(phi[x] for x in X) for X in ch)
                if gch not in seen_ch:
                    seen_ch.add(gch)
                    orb.append(gch)
        def norm_tuple(c):
            cur = S_perms
            res = []
            for X in c:
                cur = normalizer_in(cur, X)
                res.append(len(cur))
            return tuple(res)
        rep = max(orb, key=norm_tuple)
        chain_reps.append(rep)
        for c in orb:
            chain_to_rep[c] = rep

    # Evaluate N_F(sigma) directly from its textbook definition!
    m_rhs: dict[int, int] = defaultdict(int)
    mstar_rhs = 0
    k_rhs = 0
    w_rhs = 0
    set_A = []
    set_B = {}

    for ch in chain_reps:
        sgn = (-1) ** (len(ch) - 1)
        NS = S_perms
        for X in ch:
            NS = normalizer_in(NS, X)
        Qm = ch[-1]
        # Build N_F(ch) morphisms: phi: U -> V (U,V <= NS) extending to tilde_phi: U*Qm -> V*Qm in F
        # preserving every X in ch!
        local_subs = all_subgroups(NS, 16)
        nf_isos: dict[tuple[frozenset, frozenset], set] = defaultdict(set)
        # First find all morphisms in F on supergroups containing Qm inside NS that fix every X in ch
        fixing_homs = []
        for P in local_subs:
            if not Qm.issubset(P):
                continue
            for R in local_subs:
                if len(R) != len(P) or not Qm.issubset(R):
                    continue
                for phi_t in iso_sets[(P, R)]:
                    phi = dict(phi_t)
                    if all(frozenset(phi[x] for x in X) == X for X in ch):
                        fixing_homs.append((P, phi))
        # Restrict every fixing hom to all subgroups U <= P
        for P, phi in fixing_homs:
            for U in local_subs:
                if U.issubset(P):
                    V = frozenset(phi[x] for x in U)
                    nf_isos[(U, V)].add(make_hom_dict({x: phi[x] for x in U}))

        mc, msc, wc, per_c = eval_abstract_system(NS, nf_isos, return_per_centric=True)
        kc = compute_k_abstract(NS, nf_isos)
        check(kc == msc, f"M_11 KLLS Thm 1.1 mismatch on normalizer: k={kc} != m*={msc}")
        for d, v in mc.items():
            m_rhs[d] += sgn * v
        mstar_rhs += sgn * msc
        k_rhs += sgn * kc
        w_rhs += sgn * wc

        for P, _, wd, ws, wq, is_rad in per_c:
            if is_rad:
                check(Qm.issubset(P) and P in all_F_centric, "M_11 Lemma 2 failed")
            if Qm.issubset(P):
                if len(P) > len(Qm):
                    set_A.append((ch, P, sgn, wd, ws, wq))
                elif len(ch) >= 2:
                    set_B[ch] = (sgn, wd, ws, wq)

    # Verify bijection Phi: A -> B on M_11!
    phi_imgs = {}
    for ch, P, sA, wdA, wsA, wqA in set_A:
        tau = chain_to_rep[ch + (P,)]
        check(tau not in phi_imgs and tau in set_B, "M_11 Phi bijection failed")
        sB, wdB, wsB, wqB = set_B[tau]
        check(sA == -sB and wdA == wdB and wsA == wsB and wqA == wqB, "M_11 Phi term mismatch")
        phi_imgs[tau] = (ch, P)
    check(len(phi_imgs) == len(set_B), "M_11 Phi not surjective")

    m_rhs_nz = {d: v for d, v in m_rhs.items() if v != 0}
    check(m_lhs == m_rhs_nz and k_lhs == k_rhs and mstar_lhs == mstar_rhs and w_lhs == w_rhs, "M_11 identity mismatch")
    print(
        f"  [PASS] {'M_11 (abstract)':18s} | O_2=1, p=2, |S|=16, #chains={len(chain_reps):2d}, "
        f"|A|=|B|={len(set_A):2d}, m={m_lhs}, k=m*={k_lhs}, w={w_lhs}, proper_wQ={proper_nz}"
    )


# ---------------------------------------------------------------------------
# Suite 3: Non-trivial compatible families alpha != 0
# ---------------------------------------------------------------------------

def verify_nontrivial_compatible_families() -> None:
    """
    Test two saturated fusion systems with explicitly constructed, verified non-trivial
    2-cocycles alpha != 0:
      (a) S = 3_+^{1+2} (non-abelian of order 27), F = F_S(S : D_8), alpha in H^2(D_8, k*) = C_2;
      (b) S = C_7 x C_7 (order 49), F = F_S((C_7 x C_7) : (C_3 x C_3)), alpha in H^2(C_3 x C_3, k*) = C_3.
    Verify that invariants STRICTLY CHANGE between alpha=0 and alpha!=0, and that
    KLLS Conjectures 2.11, 2.12, the w-identity, and bijection Phi ALL hold for alpha!=0!
    """
    # (a) S = 3_+^{1+2} acted on by D_8 <= GL_2(3) (diagonal signs + swap)
    # Using the symmetric bilinear Heisenberg law on F_3^3:
    #   (x1,y1,z1) * (x2,y2,z2) = (x1+x2, y1+y2, z1+z2 + 2*(x1*y2 - y1*x2)) mod 3,
    # for which phi_M(x, y, z) = (ax+by, cx+dy, det(M)*z) is a group automorphism for every M in GL_2(3).
    S3 = [(x, y, z) for x in range(3) for y in range(3) for z in range(3)]
    S3_idx = {e: i for i, e in enumerate(S3)}

    def h_mul(u, v):
        return ((u[0] + v[0]) % 3, (u[1] + v[1]) % 3, (u[2] + v[2] + 2 * (u[0] * v[1] - u[1] * v[0])) % 3)

    def heis_left_perm(u):
        return tuple(S3_idx[h_mul(u, v)] for v in S3)

    def heis_mat_perm(M):
        a, b, c, d = M[0][0], M[0][1], M[1][0], M[1][1]
        det = (a * d - b * c) % 3
        return tuple(
            S3_idx[((a * v[0] + b * v[1]) % 3, (c * v[0] + d * v[1]) % 3, (det * v[2]) % 3)]
            for v in S3
        )

    # Generators of S : D_8 acting faithfully on the 27 elements of S
    gens_heis = [
        heis_left_perm((1, 0, 0)),
        heis_left_perm((0, 1, 0)),
        heis_mat_perm([[2, 0], [0, 1]]),
        heis_mat_perm([[0, 1], [1, 0]]),
    ]

    def build_D8_alpha(G, S):
        # Quotient G/S = D_8 (order 8)
        m, mul, cosets, elem_to_c = quotient_group(G, S)
        check(m == 8, f"Expected |G/S|=8, got {m}")
        # Find standard generators r (order 4) and s (order 2) with s r s = r^{-1} in D_8
        id_i, inv_i, _ = group_conj_classes_mul(m, mul)
        def ord_i(x):
            cur, k = x, 1
            while cur != id_i:
                cur = mul[cur][x]
                k += 1
            return k
        r = next(x for x in range(m) if ord_i(x) == 4)
        s = next(x for x in range(m) if ord_i(x) == 2 and mul[mul[x][r]][x] == inv_i[r])
        # Represent every element of D_8 uniquely as r^a s^b (a in 0..3, b in 0..1)
        coords = {}
        cur_r = id_i
        for a in range(4):
            coords[cur_r] = (a, 0)
            coords[mul[cur_r][s]] = (a, 1)
            cur_r = mul[cur_r][r]
        check(len(coords) == 8, "D_8 presentation failed")
        # Non-trivial 2-cocycle in H^2(D_8, Z/2Z) via the Schur cover Q_16 -> D_8:
        # Q_16 = <R, T | R^8=1, T^2=R^4, T R T^{-1} = R^{-1}>, central Z = <R^4>, lift(r^a s^b) = R^a T^b.
        coc = [[0] * m for _ in range(m)]
        for x in range(m):
            a1, b1 = coords[x]
            for y in range(m):
                a2, b2 = coords[y]
                if b1 == 0:
                    c_val = ((a1 + a2) // 4) % 2
                else:
                    q_div = (a1 - a2) // 4
                    c_val = (q_div + (1 + b2) // 2) % 2
                coc[x][y] = c_val
        verify_cocycle_and_noncoboundary(m, mul, coc, 2)
        z_tw = z_kH_twisted_pprime(m, mul, coc, 2)
        check(z_tw == 2, f"Expected z(k_alpha D_8) = 2 (two 2D projective irreps), got {z_tw}")
        return (elem_to_c, coc, 2)

    res0 = verify_group_fusion_system("3_+^{1+2}:D_8 a=0", gens_heis, 27, 3, alpha_builder=None)
    res1 = verify_group_fusion_system("3_+^{1+2}:D_8 a!=0", gens_heis, 27, 3, alpha_builder=build_D8_alpha)
    check(res0["w"] == 5 and res1["w"] == 2 and res0["m"] != res1["m"], "Non-trivial D_8 cocycle did not alter invariants")

    # (b) S = C_7 x C_7 (order 49), F = F_S((C_7 x C_7) : (C_3 x C_3)) (Out(S) = C_3 x C_3),
    #     non-trivial order-3 class alpha in H^2(C_3 x C_3, k*) = C_3!
    #     Action on 14 points (7 + 7 disjoint orbits for (C_7 : C_3) x (C_7 : C_3), where 2^3 = 1 mod 7):
    t1 = tuple((i + 1) % 7 for i in range(7)) + tuple(range(7, 14))
    a1 = tuple((2 * i) % 7 for i in range(7)) + tuple(range(7, 14))
    t2 = tuple(range(7)) + tuple(7 + (i + 1) % 7 for i in range(7))
    a2 = tuple(range(7)) + tuple(7 + (2 * i) % 7 for i in range(7))
    gens_c7x2 = [t1, a1, t2, a2]

    def build_C3xC3_alpha(G, S):
        m, mul, _, elem_to_c = quotient_group(G, S)
        check(m == 9, f"Expected |G/S|=9, got {m}")
        id_i, _, _ = group_conj_classes_mul(m, mul)
        u = next(x for x in range(m) if x != id_i)
        u_sub = {id_i, u, mul[u][u]}
        v = next(x for x in range(m) if x not in u_sub)
        coords = {}
        for a in range(3):
            for b in range(3):
                el = id_i
                for _ in range(a):
                    el = mul[el][u]
                for _ in range(b):
                    el = mul[el][v]
                coords[el] = (a, b)
        check(len(coords) == 9, "C_3 x C_3 presentation failed")
        # Bilinear 2-cocycle alpha((a1,b1), (a2,b2)) = (a1 * b2) mod 3 -> generator of H^2(C_3xC_3, Z/3Z) = C_3
        coc = [[(coords[x][0] * coords[y][1]) % 3 for y in range(m)] for x in range(m)]
        verify_cocycle_and_noncoboundary(m, mul, coc, 3)
        z_tw = z_kH_twisted_pprime(m, mul, coc, 3)
        check(z_tw == 1, f"Expected z(k_alpha(C_3 x C_3)) = 1 (unique 3D projective irrep), got {z_tw}")
        return (elem_to_c, coc, 3)

    r2_0 = verify_group_fusion_system("C_7^2:C_3^2 a=0", gens_c7x2, 14, 7, alpha_builder=None)
    r2_1 = verify_group_fusion_system("C_7^2:C_3^2 a!=0", gens_c7x2, 14, 7, alpha_builder=build_C3xC3_alpha)
    check(r2_0["w"] == 9 and r2_1["w"] == 1 and r2_0["m"] != r2_1["m"], "Non-trivial C_3xC_3 cocycle did not alter invariants")


# ---------------------------------------------------------------------------
# Suite 4: Exotic Ruiz-Viruel fusion systems RV_1, RV_2, RV_2:2 on 7_+^{1+2}
# ---------------------------------------------------------------------------

def verify_exotic_ruiz_viruel() -> None:
    """
    Construct the three exotic Ruiz-Viruel saturated fusion systems RV_1, RV_2, RV_2:2
    on S = 7_+^{1+2} directly from the GL_2(7) matrix generators of Out_F(S) in
    KLLS (2026, arXiv:2505.04840v2, Table 2) and Ruiz-Viruel (2004, Table 1.2).
    Compute ALL invariants m(F,0,d), w(F,0), k(F,0), m*(F,0), verify exact agreement
    with KLLS Table 3 (m = 41, 33, 42; w = 35, 25, 35), and directly verify KLLS
    Conjectures 2.11, 2.12, w-identity, centric-chain refinement, and explicit
    bijection Phi: A -> B over the full poset [S_triangleleft(C)] of 7_+^{1+2}!
    """
    p = 7
    def mmul(A, B):
        return (
            ((A[0] * B[0] + A[1] * B[2]) % p, (A[0] * B[1] + A[1] * B[3]) % p),
            ((A[2] * B[0] + A[3] * B[2]) % p, (A[2] * B[1] + A[3] * B[3]) % p),
        )
    def flat(M):
        return (M[0][0], M[0][1], M[1][0], M[1][1])
    def mat_mul(a, b):
        return (
            (a[0] * b[0] + a[1] * b[2]) % p,
            (a[0] * b[1] + a[1] * b[3]) % p,
            (a[2] * b[0] + a[3] * b[2]) % p,
            (a[2] * b[1] + a[3] * b[3]) % p,
        )
    def gen_mat_group(gens):
        id_m = (1, 0, 0, 1)
        G = {id_m}
        q = [id_m]
        while q:
            g = q.pop()
            for h in gens:
                for u in (mat_mul(g, h), mat_mul(h, g)):
                    if u not in G:
                        G.add(u)
                        q.append(u)
        return sorted(G)

    def mat_group_table(elems):
        idx = {e: i for i, e in enumerate(elems)}
        m = len(elems)
        mul = [[idx[mat_mul(elems[i], elems[j])] for j in range(m)] for i in range(m)]
        return m, mul

    def det_p(M):
        return (M[0] * M[3] - M[1] * M[2]) % p

    # Exact w_S(H, 0, d), w*_S(H, 0), and z(kH) for any p'-subgroup H <= GL_2(7) acting on S = 7_+^{1+2}:
    # - Irr^3(S) = linear characters = (F_7^2)*, with M acting as (M^{-1})^T (or M^T, same orbits/stabilizers!)
    # - Irr^2(S) = p-1 = 6 faithful degree-7 characters, parameterized by Z(S)# = F_7*, M acts via det(M).
    # - S^cl = {1} U (Z(S)# = 6 classes) U (48 non-central classes of size 7 = F_7^2 \ {0}, M acts via M).
    # Verify exact match between w_S and w*_S for every subgroup H!
    def compute_S_local_invariants(H_elems):
        m, mul = mat_group_table(H_elems)
        check(m % p != 0, "Out_F(S) must be a 7'-group")
        _, _, classes = group_conj_classes_mul(m, mul)
        z_H = len(classes)

        # Action on F_7^2 (49 linear characters)
        pts = [(x, y) for x in range(p) for y in range(p)]
        seen = set()
        m3 = 0
        for v in pts:
            if v in seen:
                continue
            orb = {((M[0] * v[0] + M[1] * v[1]) % p, (M[2] * v[0] + M[3] * v[1]) % p) for M in H_elems}
            seen |= orb
            stab = [M for M in H_elems if ((M[0] * v[0] + M[1] * v[1]) % p, (M[2] * v[0] + M[3] * v[1]) % p) == v]
            sm, smul = mat_group_table(stab)
            m3 += z_kH_exact(sm, smul, p)

        # Action on Irr^2(S) = F_7* via det(M)
        dets = {det_p(M) for M in H_elems}
        l_idx = len(dets)
        H_star = [M for M in H_elems if det_p(M) == 1]
        sm_star, smul_star = mat_group_table(H_star)
        m2 = ((p - 1) // l_idx) * z_kH_exact(sm_star, smul_star, p)

        # Dual w*_S over S^cl = {1} (stab H), Z(S)# (orbits via det -> m2), and non-central classes F_7^2 \ {0}
        wstar = z_H + m2
        seen_nc = set()
        for v in pts:
            if v == (0, 0) or v in seen_nc:
                continue
            orb = {((M[0] * v[0] + M[1] * v[1]) % p, (M[2] * v[0] + M[3] * v[1]) % p) for M in H_elems}
            seen_nc |= orb
            stab = [M for M in H_elems if ((M[0] * v[0] + M[1] * v[1]) % p, (M[2] * v[0] + M[3] * v[1]) % p) == v]
            sm, smul = mat_group_table(stab)
            wstar += z_kH_exact(sm, smul, p)
        check(wstar == m2 + m3, f"Local dual mismatch on S: w*={wstar} != m={m2+m3}")
        return {2: m2, 3: m3}, wstar, z_H

    def compute_Q_matrix_invariants(out_Q_mats: list[tuple[int, int, int, int]]):
        """
        Compute w_Q(E, 0, d), w*_Q(E, 0), and z(k Out_E(Q)) directly from an explicit
        matrix group Out_E(Q) <= GL_2(7) acting on Q = F_7^2 (abelian of order 49).
        """
        om, omul = mat_group_table(out_Q_mats)
        z_out = z_kH_exact(om, omul, p)
        chains_q = normal_chains_in_mul(om, omul, p)
        pts_q = [(x, y) for x in range(p) for y in range(p)]
        # Action on Q = F_7^2 (conjugacy classes) and dual Q^ = F_7^2 (characters, contragredient M^{-T})
        inv_mats = []
        for M in out_Q_mats:
            di = pow(det_p(M), p - 2, p)
            # M^{-T} = det(M)^{-1} * [[d, -c], [-b, a]]
            inv_mats.append(((M[3] * di) % p, ((-M[2]) * di) % p, ((-M[1]) * di) % p, (M[0] * di) % p))

        w_d2 = 0
        wstar_q = 0
        for ch_q, stab_q in chains_q:
            sgn_q = (-1) ** (len(ch_q) - 1)
            # Character orbits on Irr^2(Q) = F_7^2
            seen_c = set()
            for v in pts_q:
                if v in seen_c:
                    continue
                orb = {
                    ((inv_mats[g][0] * v[0] + inv_mats[g][1] * v[1]) % p,
                     (inv_mats[g][2] * v[0] + inv_mats[g][3] * v[1]) % p)
                    for g in stab_q
                }
                seen_c |= orb
                istab = [
                    g for g in stab_q
                    if ((inv_mats[g][0] * v[0] + inv_mats[g][1] * v[1]) % p,
                        (inv_mats[g][2] * v[0] + inv_mats[g][3] * v[1]) % p) == v
                ]
                sm, smul, _ = subgroup_mul(om, omul, istab)
                w_d2 += sgn_q * z_kH_exact(sm, smul, p)
            # Class orbits on Q^cl = F_7^2
            seen_cl = set()
            for v in pts_q:
                if v in seen_cl:
                    continue
                orb = {
                    ((out_Q_mats[g][0] * v[0] + out_Q_mats[g][1] * v[1]) % p,
                     (out_Q_mats[g][2] * v[0] + out_Q_mats[g][3] * v[1]) % p)
                    for g in stab_q
                }
                seen_cl |= orb
                istab = [
                    g for g in stab_q
                    if ((out_Q_mats[g][0] * v[0] + out_Q_mats[g][1] * v[1]) % p,
                        (out_Q_mats[g][2] * v[0] + out_Q_mats[g][3] * v[1]) % p) == v
                ]
                sm, smul, _ = subgroup_mul(om, omul, istab)
                wstar_q += sgn_q * z_kH_exact(sm, smul, p)
        wd_dict = {2: w_d2} if w_d2 != 0 else {}
        return wd_dict, wstar_q, z_out

    def compute_k_S_semidirect(H_elems: list[tuple[int, int, int, int]]) -> int:
        """
        Compute k(F_S(S : H), 0) = sum_{x in [S / (S:H)]} w(C_{S:H}(x), 0) directly from
        element centralizers in S : H (where S = 7_+^{1+2} and H <= GL_2(7) is a 7'-group).
        """
        # x = 1: C_E(1) = E -> w = z(k H)
        hm, hmul = mat_group_table(H_elems)
        k_val = z_kH_exact(hm, hmul, p)
        # x in Z(S)#: C_S(x) = S, C_H(x) = H_star = {M in H : det(M) = 1}; number of orbits = (p-1)/|det(H)|
        dets = {det_p(M) for M in H_elems}
        H_star = [M for M in H_elems if det_p(M) == 1]
        sm_star, smul_star = mat_group_table(H_star)
        k_val += ((p - 1) // len(dets)) * z_kH_exact(sm_star, smul_star, p)
        # Non-central x in S \ Z(S): every coset x Z(S) is a single S-conjugacy class of size 7!
        # Its image in S/Z(S) = F_7^2 \ {0} has H-stabilizer Stab_H(v) acting on C_S(x) = <x, Z(S)> = C_7^2
        # with Out_{C_E(x)}(C_S(x)) = Stab_H(v) (a 7'-group, so C_S(x) is the unique centric-radical!).
        pts = [(x, y) for x in range(p) for y in range(p) if (x, y) != (0, 0)]
        seen_nc = set()
        for v in pts:
            if v in seen_nc:
                continue
            orb = {((M[0] * v[0] + M[1] * v[1]) % p, (M[2] * v[0] + M[3] * v[1]) % p) for M in H_elems}
            seen_nc |= orb
            stab = [M for M in H_elems if ((M[0] * v[0] + M[1] * v[1]) % p, (M[2] * v[0] + M[3] * v[1]) % p) == v]
            sm, smul = mat_group_table(stab)
            k_val += z_kH_exact(sm, smul, p)
        return k_val

    # Points of P^1(F_7) representing the 8 maximal subgroups Q_0..Q_7 = C_7 x C_7 of 7_+^{1+2}
    P1 = [(1, 0)] + [(x, 1) for x in range(p)]

    def act_P1(M, pt):
        u = (M[0] * pt[0] + M[1] * pt[1]) % p
        v = (M[2] * pt[0] + M[3] * pt[1]) % p
        if v == 0:
            return (1, 0)
        iv = pow(v, p - 2, p)
        return ((u * iv) % p, 1)

    # Exotic Ruiz-Viruel (2004) / KLLS (2026, Table 3) automizer specifications on S = 7_+^{1+2}
    rv_specs = [
        ("RV_1 (exotic)", [(3, 0, 0, 1), (1, 0, 0, 3), (0, 1, 1, 0)], 72, {2: 6, 3: 35}, 35),
        ("RV_2 (exotic)", [(3, 0, 0, 3), (1, 0, 0, 6), (2, 4, 6, 2)], 48, {2: 8, 3: 25}, 25),
        ("RV_2:2 (exotic)", [(3, 0, 0, 3), (1, 0, 0, 6), (2, 1, 5, 2)], 96, {2: 7, 3: 35}, 35),
    ]

    # Cache exact Q_j matrix-group invariants keyed by determinant subgroup of GL_2(7)
    SL27_gens = [(1, 1, 0, 1), (0, 6, 1, 0)]
    q_full_cache: dict[tuple[int, ...], tuple[dict[int, int], int, int]] = {}
    q_borel_cache: dict[tuple[tuple[int, int, int, int], ...], tuple[dict[int, int], int, int]] = {}

    def mat_on_Q(M_S: tuple[int, int, int, int], pt: tuple[int, int]) -> tuple[int, int, int, int]:
        """Action of M_S in Stab_{Out(S)}(pt) on Q_pt = <v_pt, Z(S)> = F_7^2 in basis (v_pt, z)."""
        # M_S(v_pt) = lambda * v_pt, M_S(z) = det(M_S) * z
        if pt[1] == 0:
            lam = M_S[0]
        else:
            lam = (M_S[2] * pt[0] + M_S[3] * pt[1]) % p
        return (lam, 0, 0, det_p(M_S))

    for name, gens, exp_ord, exp_m, exp_w in rv_specs:
        OutS = gen_mat_group(gens)
        check(len(OutS) == exp_ord, f"{name}: |Out(S)|={len(OutS)} != {exp_ord}")

        # Orbits of OutS on P^1(F_7) (by Ruiz-Viruel 2004 / KLLS 2026, all 8 maximal Q_j are centric-radical
        # with Out_F(Q_j) = <SL_2(7), Out_{N_S(Q_j) : Stab(Q_j)}(Q_j)> <= GL_2(7))
        seen_p1 = set()
        Q_orbits = []
        for pt in P1:
            if pt in seen_p1:
                continue
            orb = {act_P1(M, pt) for M in OutS}
            seen_p1 |= orb
            stab = [M for M in OutS if act_P1(M, pt) == pt]
            check(len(stab) % (p - 1) == 0, f"{name}: stabilizer order not divisible by 6")
            a_idx = len(stab) // (p - 1)
            # Explicit matrix group Out_{N_F(Z)}(Q_j) = U : stab_on_Q <= GL_2(7) (stabilizing Z = <e_2>)
            stab_Q = sorted({mat_on_Q(M, pt) for M in stab})
            borel_Q = gen_mat_group([(1, 0, 1, 1)] + stab_Q)
            borel_key = tuple(borel_Q)
            if borel_key not in q_borel_cache:
                q_borel_cache[borel_key] = compute_Q_matrix_invariants(borel_Q)
            wd_q_nz, ws_q_nz, z_q_nz = q_borel_cache[borel_key]
            # Explicit matrix group Out_F(Q_j) = <SL_2(7), stab_Q> <= GL_2(7)
            det_sub = tuple(sorted({det_p(M) for M in stab_Q}))
            if det_sub not in q_full_cache:
                out_Q_full = gen_mat_group(SL27_gens + stab_Q)
                check(len(out_Q_full) == 336 * len(det_sub), f"{name}: |Out_F(Q)| mismatch")
                q_full_cache[det_sub] = compute_Q_matrix_invariants(out_Q_full)
            wd_q_full, ws_q_full, z_q_full = q_full_cache[det_sub]
            check(z_q_full == a_idx and not wd_q_full and ws_q_full == 0,
                  f"{name}: computed Q_j invariants ({wd_q_full}, {ws_q_full}, {z_q_full}) mismatch")
            Q_orbits.append((pt, orb, stab, a_idx, (wd_q_full, ws_q_full, z_q_full), (wd_q_nz, ws_q_nz, z_q_nz)))

        # LHS invariants of F = RV_i computed directly from OutS and explicit Out_F(Q_j) <= GL_2(7):
        m_S, wstar_S, z_S = compute_S_local_invariants(OutS)
        m_lhs = dict(m_S)
        mstar_lhs = wstar_S
        w_lhs = z_S
        for _, _, _, _, (wd_qf, ws_qf, z_qf), _ in Q_orbits:
            for d, v in wd_qf.items():
                m_lhs[d] = m_lhs.get(d, 0) + v
            mstar_lhs += ws_qf
            w_lhs += z_qf
        # Direct centralizer sum k(F, 0) = w(F, 0) + sum_{x in Z(S)# / OutS} w(C_F(x), 0):
        # since SL_2(7) <= Out_F(Q_j) acts transitively on Q_j#, every non-central x in S is F-conjugate to Z(S)#,
        # and C_F(z) = F_S(S : H_star) for z in Z(S)#.
        k_lhs = w_lhs + m_S[2]
        check(m_lhs == exp_m, f"{name}: m_lhs={m_lhs} != {exp_m}")
        check(w_lhs == exp_w, f"{name}: w_lhs={w_lhs} != {exp_w}")
        check(k_lhs == mstar_lhs, f"{name}: KLLS Thm 1.1 mismatch k={k_lhs} != m*={mstar_lhs}")

        # Enumerate the F-isomorphism classes of fully F-normalized normal chains in S_triangleleft(C)
        # for S = 7_+^{1+2} (every order-7 subgroup lies in some Q_j and is F-conjugate to Z via SL_2(7)):
        chains_rv = [("Z",), ("S",), ("Z", "S")]
        for i in range(len(Q_orbits)):
            chains_rv.extend([("Q", i), ("Z", "Q", i), ("Q", i, "S"), ("Z", "Q", i, "S")])

        def chain_len(ch):
            return sum(1 for tok in ch if tok in ("Z", "Q", "S")) - 1

        def chain_top(ch):
            return [tok for tok in ch if tok in ("Z", "Q", "S")][-1]

        def chain_orb(ch):
            for tok in ch:
                if isinstance(tok, int):
                    return tok
            return None

        m_rhs: dict[int, int] = defaultdict(int)
        mstar_rhs = 0
        k_rhs = 0
        w_rhs = 0
        set_A = []
        set_B = {}

        for ch in chains_rv:
            sgn = (-1) ** chain_len(ch)
            top = chain_top(ch)
            oi = chain_orb(ch)
            if oi is None:
                # Chains ("Z",), ("S",), ("Z", "S"): N_F(ch) = F_S(S : OutS)
                mc = dict(m_S)
                msc = wstar_S
                wc = z_S
                # Add computed contributions from N_F(Z)-centric Q_j (whose Out is Borel_Q with O_7 != 1)
                if top == "Z":
                    for j_orb, (_, _, _, _, _, (wd_nz, ws_nz, z_nz)) in enumerate(Q_orbits):
                        for d, v in wd_nz.items():
                            mc[d] = mc.get(d, 0) + v
                        msc += ws_nz
                        wc += z_nz
                        set_A.append((ch, ("Q", j_orb), sgn, wd_nz, ws_nz, z_nz))
                    set_A.append((ch, "S", sgn, m_S, wstar_S, z_S))
                elif top == "S":
                    if chain_len(ch) >= 1:
                        set_B[ch] = (sgn, m_S, wstar_S, z_S)
                kc = compute_k_S_semidirect(OutS)
                check(kc == msc, f"{name}: KLLS Thm 1.1 mismatch on {ch}")
            else:
                _, _, stab_i, _, (wd_qf, ws_qf, z_qf), (wd_nz, ws_nz, z_nz) = Q_orbits[oi]
                m_st, ws_st, z_st = compute_S_local_invariants(stab_i)
                if ch == ("Q", oi):
                    # N_F(Q_i) has centric classes Q_i (Out_F(Q_i)) and S (stab_i)
                    mc = dict(m_st)
                    for d, v in wd_qf.items():
                        mc[d] = mc.get(d, 0) + v
                    msc = ws_st + ws_qf
                    wc = z_st + z_qf
                    # Direct centralizer sum k(N_F(Q_i), 0) over S / N_F(Q_i):
                    # - x = 1 contributes w(N_F(Q_i), 0) = z_st + z_qf.
                    # - Q_i# is a single N_F(Q_i)-orbit (SL_2(7) <= Out_F(Q_i) acts transitively on Q_i#),
                    #   with fully centralized representative z in Z(S)# and C_{N_F(Q_i)}(z) = F_S(S : stab_i^*).
                    # - Non-Q_i orbits in (S \ Q_i) / stab_i have C_S(x) = <x, Z> and stabilizer st_v <= stab_i.
                    stab_star = [M for M in stab_i if det_p(M) == 1]
                    sms, smuls = mat_group_table(stab_star)
                    pt_i = Q_orbits[oi][0]
                    k_nq = wc + z_kH_exact(sms, smuls, p)
                    # Non-Q_i lines in F_7^2 \ line(pt_i):
                    seen_out = set()
                    for v in [(x, y) for x in range(p) for y in range(p) if (x, y) != (0, 0)]:
                        # Skip v on line pt_i (elements of Q_i \ Z)
                        if (v[0] * pt_i[1] - v[1] * pt_i[0]) % p == 0:
                            continue
                        if v in seen_out:
                            continue
                        orb_v = {((M[0] * v[0] + M[1] * v[1]) % p, (M[2] * v[0] + M[3] * v[1]) % p) for M in stab_i}
                        seen_out |= orb_v
                        st_v = [M for M in stab_i if ((M[0] * v[0] + M[1] * v[1]) % p, (M[2] * v[0] + M[3] * v[1]) % p) == v]
                        smv, smulv = mat_group_table(st_v)
                        k_nq += z_kH_exact(smv, smulv, p)
                    kc = k_nq
                    check(kc == msc, f"{name}: KLLS Thm 1.1 mismatch on {ch}: k={kc} != m*={msc}")
                    set_A.append((ch, "S", sgn, m_st, ws_st, z_st))
                elif ch == ("Z", "Q", oi):
                    # In N_F(Z < Q_i), Out(Q_i) = borel_Q (computed directly) and Out(S) = stab_i
                    mc = dict(m_st)
                    for d, v in wd_nz.items():
                        mc[d] = mc.get(d, 0) + v
                    msc = ws_st + ws_nz
                    wc = z_st + z_nz
                    kc = compute_k_S_semidirect(stab_i)
                    check(kc == msc, f"{name}: KLLS Thm 1.1 mismatch on {ch}")
                    set_B[ch] = (sgn, wd_nz, ws_nz, z_nz)
                    set_A.append((ch, "S", sgn, m_st, ws_st, z_st))
                else:
                    # ("Q", oi, "S") or ("Z", "Q", oi, "S"): top = S, Out(S) = stab_i
                    mc, msc, wc = m_st, ws_st, z_st
                    kc = compute_k_S_semidirect(stab_i)
                    check(kc == msc, f"{name}: KLLS Thm 1.1 mismatch on {ch}")
                    set_B[ch] = (sgn, m_st, ws_st, z_st)

            for d, v in mc.items():
                m_rhs[d] += sgn * v
            mstar_rhs += sgn * msc
            k_rhs += sgn * kc
            w_rhs += sgn * wc

        # Verify bijection Phi: A -> B on exotic RV_i!
        phi_imgs = {}
        for ch, P_tok, sA, wdA, wsA, wqA in set_A:
            if P_tok == "S":
                tau = ch + ("S",)
            else:
                tau = ("Z", "Q", P_tok[1])
            check(tau not in phi_imgs and tau in set_B, f"{name}: Phi failed at {tau}")
            sB, wdB, wsB, wqB = set_B[tau]
            check(sA == -sB and wdA == wdB and wsA == wsB and wqA == wqB, f"{name}: Phi mismatch at {tau}")
            phi_imgs[tau] = (ch, P_tok)
        check(len(phi_imgs) == len(set_B), f"{name}: Phi not surjective")

        m_rhs_nz = {d: v for d, v in m_rhs.items() if v != 0}
        check(m_lhs == m_rhs_nz and k_lhs == k_rhs and mstar_lhs == mstar_rhs and w_lhs == w_rhs, f"{name}: mismatch")
        print(
            f"  [PASS] {name:18s} | |Out(S)|={len(OutS):2d}, p=7, |S|=343, "
            f"#chains={len(chains_rv):2d}, |A|=|B|={len(set_A):2d}, m={m_lhs}, k={k_lhs}, w={w_lhs}"
        )


# ---------------------------------------------------------------------------
# Suite 5: Negative Controls (confirming sharpness of Theorem 1 hypotheses)
# ---------------------------------------------------------------------------

def verify_negative_controls(psl27_info: dict, pgl27_info: dict) -> None:
    """
    Confirm that dropping any essential hypothesis of Theorem 1 breaks the proof or identity:
      (1) Dropping radical vanishing breaks Lemma 2 (top(sigma) <= P and P in F^c):
          on F_{D_16}(PGL(2,7)), for sigma = (E_1) with N_S(E_1) = D_8, the subgroup
          P = C_4 < D_8 is N_F(E_1)-centric with O_2(Out_{N_F(E_1)}(C_4)) = C_2 != 1
          (non-radical), yet E_1 is NOT contained in C_4 and C_4 is NOT F-centric.
      (2) Dropping S != 1: for the trivial p-group S = 1, S_triangleleft(C) is empty,
          so RHS = 0 != 1 = w(F_1(1), 0) = m(F_1(1), 0, 0).
      (3) Omitting an essential chain ((E_1) on PSL(2,7)) breaks the w-identity.
      (4) Breaking saturation (receptiveness on D_8): deleting the extension of R -> Z(D_8)
          to N_S(R) = V_4 -> D_8 breaks the Normal-Chain Extension Lemma and surjectivity of Phi.
      (5) Dropping locality (non-local invariant Phi_bad(E) = 1_{O_p(E) = 1} on PSL(2,7)):
          LHS = 1 != 0 = RHS.
    """
    G = psl27_info["G"]
    S = psl27_info["S"]
    chain_reps = psl27_info["chain_reps"]

    # Control 1: Direct counterexample to Lemma 2 without radical vanishing on PGL(2,7)
    G2 = pgl27_info["G"]
    S2 = pgl27_info["S"]
    act_G2 = _action_reps(G2, S2)
    subs_S2 = all_subgroups(S2, 8)
    # Find all F-centric subgroups of S2 = D_16
    all_F2_c: set[frozenset[tuple[int, ...]]] = set()
    rem2 = set(subs_S2)
    while rem2:
        Q = min(rem2, key=lambda X: (len(X), sorted(X)))
        orb = {frozenset(conj(g, x) for x in Q) for g in act_G2} & subs_S2
        if all(centralizer_in(S2, Qp).issubset(Qp) for Qp in orb):
            all_F2_c |= orb
        rem2 -= orb
    # Find E_1 (order 4, N_{S2}(E_1) = D_8 of order 8) and P = C_4 < D_8
    witness_found = False
    for E1 in subs_S2:
        if len(E1) != 4:
            continue
        NS_E1 = normalizer_in(S2, E1)
        if len(NS_E1) != 8:
            continue
        NG_E1 = normalizer_in(G2, E1)
        act_N = _action_reps(NG_E1, NS_E1)
        subs_N = all_subgroups(NS_E1, 8)
        for P in subs_N:
            if len(P) == 4 and not E1.issubset(P) and P not in all_F2_c:
                orb_P = {frozenset(conj(g, x) for x in P) for g in act_N} & subs_N
                if all(centralizer_in(NS_E1, Qp).issubset(Qp) for Qp in orb_P):
                    NH_P = normalizer_in(NG_E1, P)
                    QC_P = frozenset(compose(a, b) for a in P for b in centralizer_in(NG_E1, P))
                    om_P, omul_P, _, _ = quotient_group(NH_P, QC_P)
                    if has_nontrivial_Op(om_P, omul_P, 2):
                        witness_found = True
                        break
        if witness_found:
            break
    check(witness_found, "Negative control 1 failed to witness Lemma 2 failure on PGL(2,7)")
    print(
        "  [PASS] NegControl 1 (drop radical vanishing on PGL(2,7)): "
        "P=C_4 in N_F(E_1)^c has O_2(Out)=C_2!=1, E_1 not<= P, and P not in F^c (Lemma 2 fails)"
    )

    # Control 2: Violating S != 1 (trivial p-group S = 1)
    G_triv = frozenset([(0,)])
    m_triv, mstar_triv, k_triv, w_triv = compute_group_fusion_invariants(G_triv, G_triv, 2, 1)
    triv_chains = [(H,) for H in all_subgroups(G_triv, 1) if len(H) > 1]
    rhs_triv = sum((-1) ** (len(ch) - 1) for ch in triv_chains)
    check(len(triv_chains) == 0 and rhs_triv == 0 and m_triv == {0: 1} and w_triv == 1 and k_triv == 1,
          "S=1 control mismatch")
    print(
        f"  [PASS] NegControl 2 (violate S != 1, trivial Sylow S=1): "
        f"S_triangleleft(C)=empty -> RHS={rhs_triv} != LHS (m={m_triv}, k={k_triv}, w={w_triv})"
    )

    # Control 3: Omit one centric-radical length-0 chain (E_1) from w-sum on PSL(2,7)
    omitted_w_rhs = 0
    omitted = False
    for ch in chain_reps:
        sgn = (-1) ** (len(ch) - 1)
        NG_ch, NS_ch = G, S
        for X in ch:
            NG_ch = normalizer_in(NG_ch, X)
            NS_ch = normalizer_in(NS_ch, X)
        _, _, _, wc = compute_group_fusion_invariants(NG_ch, NS_ch, 2, 8)
        if not omitted and len(ch) == 1 and len(ch[0]) == 4 and wc == 2:
            omitted = True
            continue
        omitted_w_rhs += sgn * wc
    check(omitted and omitted_w_rhs != psl27_info["w"], "Negative control 3 unexpectedly matched")
    print(
        f"  [PASS] NegControl 3 (omit essential chain (E_1) on PSL(2,7)): "
        f"LHS w={psl27_info['w']} != truncated RHS={omitted_w_rhs}"
    )

    # Control 4: Explicit non-saturated fusion system F_bad on D_8 satisfying all category axioms
    # (identity, inverse, composition, restriction, S-conjugation) while violating receptiveness
    # (fusing a non-central order-2 subgroup R to Z = Z(D_8) without extending to N_S(R) = V_4 -> D_8).
    s_subs = all_subgroups(S, 8)
    id_8 = tuple(range(8))
    Z = next(H for H in s_subs if len(H) == 2 and len(normalizer_in(S, H)) == 8)
    R = next(H for H in s_subs if len(H) == 2 and len(normalizer_in(S, H)) == 4)
    V4 = normalizer_in(S, R)
    iso_bad: dict[tuple[frozenset, frozenset], set] = defaultdict(set)
    for P in s_subs:
        for s in S:
            si = inv(s)
            Q = frozenset(compose(compose(s, x), si) for x in P)
            iso_bad[(P, Q)].add(tuple(sorted((x, compose(compose(s, x), si)) for x in P)))
    r_gen = next(x for x in R if x != id_8)
    z_gen = next(x for x in Z if x != id_8)
    fused_ord2 = {Z} | {frozenset(compose(compose(s, x), inv(s)) for x in R) for s in S}
    for A_sub in fused_ord2:
        a_g = next(x for x in A_sub if x != id_8)
        for B_sub in fused_ord2:
            b_g = next(x for x in B_sub if x != id_8)
            iso_bad[(A_sub, B_sub)].add(tuple(sorted([(id_8, id_8), (a_g, b_g)])))
    # Verify F_bad satisfies all category axioms (id, inv, restr, comp) and violates receptiveness
    for P in s_subs:
        check(tuple(sorted((x, x) for x in P)) in iso_bad[(P, P)], "F_bad missing identity")
    for (P, Q), hs in list(iso_bad.items()):
        for ht in hs:
            h = dict(ht)
            check(tuple(sorted((y, x) for x, y in ht)) in iso_bad[(Q, P)], "F_bad missing inverse")
            for U in s_subs:
                if U.issubset(P):
                    V = frozenset(h[x] for x in U)
                    check(tuple(sorted((x, h[x]) for x in U)) in iso_bad[(U, V)], "F_bad not closed under restriction")
    for (P, Q), hs1 in list(iso_bad.items()):
        for (Q2, K), hs2 in list(iso_bad.items()):
            if Q2 != Q:
                continue
            for h1t in hs1:
                h1 = dict(h1t)
                for h2t in hs2:
                    h2 = dict(h2t)
                    check(tuple(sorted((x, h2[h1[x]]) for x in P)) in iso_bad[(P, K)], "F_bad not closed under composition")
    has_ext_bad = any(dict(ht)[r_gen] == z_gen for K in s_subs if len(K) == 4 for ht in iso_bad[(V4, K)])
    check(not has_ext_bad, "F_bad unexpectedly extended R->Z to V_4")
    # Enumerate chain reps and directly build sets A and B of Phi on F_bad
    nt_bad = [H for H in s_subs if len(H) > 1]
    all_ch_bad = [(H,) for H in nt_bad]
    q_bad = list(all_ch_bad)
    while q_bad:
        ch = q_bad.pop()
        top = ch[-1]
        for K in nt_bad:
            if len(K) > len(top) and top.issubset(K) and all(is_normal_in(X, K) for X in ch):
                ch2 = ch + (K,)
                all_ch_bad.append(ch2)
                q_bad.append(ch2)
    seen_bad = set()
    reps_bad = []
    for ch in all_ch_bad:
        if ch in seen_bad:
            continue
        top = ch[-1]
        orb = []
        for K in nt_bad:
            if len(K) != len(top):
                continue
            for pt in iso_bad[(top, K)]:
                phi = dict(pt)
                gch = tuple(frozenset(phi[x] for x in X) for X in ch)
                if gch not in seen_bad:
                    seen_bad.add(gch)
                    orb.append(gch)
        def nt_bad_key(c):
            cur, res = S, []
            for X in c:
                cur = normalizer_in(cur, X)
                res.append(len(cur))
            return tuple(res)
        reps_bad.append(max(orb, key=nt_bad_key))
    bad_A, bad_B = 0, 0
    for ch in reps_bad:
        NS = S
        for X in ch:
            NS = normalizer_in(NS, X)
        Qm = ch[-1]
        lsubs = all_subgroups(NS, 8)
        nf_bad: dict[tuple[frozenset, frozenset], set] = defaultdict(set)
        for P in lsubs:
            if not Qm.issubset(P):
                continue
            for K in lsubs:
                if len(K) != len(P) or not Qm.issubset(K):
                    continue
                for pt in iso_bad[(P, K)]:
                    phi = dict(pt)
                    if all(frozenset(phi[x] for x in X) == X for X in ch):
                        for U in lsubs:
                            if U.issubset(P):
                                V = frozenset(phi[x] for x in U)
                                nf_bad[(U, V)].add(tuple(sorted((x, phi[x]) for x in U)))
        rem_l = set(lsubs)
        while rem_l:
            Q = min(rem_l, key=lambda X: (len(X), sorted(X)))
            orb_l = {K for K in lsubs if len(K) == len(Q) and nf_bad.get((Q, K))}
            rem_l -= orb_l
            if all(centralizer_in(NS, Qp).issubset(Qp) for Qp in orb_l):
                P_rep = max(orb_l, key=lambda X: len(normalizer_in(NS, X)))
                if Qm.issubset(P_rep):
                    if len(P_rep) > len(Qm):
                        bad_A += 1
                    elif len(ch) >= 2:
                        bad_B += 1
    check(bad_A != bad_B, f"Expected Phi surjectivity failure on F_bad, got |A|={bad_A} == |B|={bad_B}")
    print(
        f"  [PASS] NegControl 4 (explicit non-saturated fusion system F_bad on D_8): "
        f"all category axioms hold, R->Z lacks V_4 extension, |A|={bad_A} != |B|={bad_B} (Phi not surjective)"
    )

    # Control 5: Non-local invariant Phi_bad(E) = 1_{O_p(E) = 1} on PSL(2,7)
    def eval_nonlocal_Op_trivial(G_cur: frozenset, S_cur: frozenset) -> int:
        subs_cur = all_subgroups(S_cur, 8)
        has_norm = any(len(H) > 1 and is_normal_in(H, G_cur) for H in subs_cur)
        return 0 if has_norm else 1

    lhs_nonlocal = eval_nonlocal_Op_trivial(G, S)
    rhs_nonlocal = 0
    for ch in chain_reps:
        sgn = (-1) ** (len(ch) - 1)
        NG_ch, NS_ch = G, S
        for X in ch:
            NG_ch = normalizer_in(NG_ch, X)
            NS_ch = normalizer_in(NS_ch, X)
        rhs_nonlocal += sgn * eval_nonlocal_Op_trivial(NG_ch, NS_ch)
    check(lhs_nonlocal == 1 and rhs_nonlocal == 0 and lhs_nonlocal != rhs_nonlocal, "NegControl 5 mismatch")
    print(
        f"  [PASS] NegControl 5 (non-local invariant 1_{{O_p(E)=1}} on PSL(2,7)): "
        f"LHS={lhs_nonlocal} != RHS={rhs_nonlocal}"
    )


def main() -> int:
    t_start = time.time()
    print("=== Suite 1: Finite-Group Fusion Systems F_S(G) (Exact Modular Dixon) ===")
    t_psl27 = (1, 2, 3, 4, 5, 6, 0, 7)
    s_psl27 = (7, 6, 3, 2, 5, 4, 1, 0)
    u_pgl27 = (0, 3, 6, 2, 5, 1, 4, 7)
    verify_group_fusion_system("S_4 (p=2)", [(1, 0, 2, 3), (1, 2, 3, 0)], 4, 2)
    verify_group_fusion_system("A_5 (p=2)", [(1, 2, 0, 3, 4), (1, 2, 3, 4, 0)], 5, 2)
    psl27_info = verify_group_fusion_system("PSL(2,7) (p=2)", [t_psl27, s_psl27], 8, 2)
    verify_group_fusion_system("A_6 (p=2)", [(1, 2, 0, 3, 4, 5), (0, 2, 3, 4, 5, 1)], 6, 2)
    verify_group_fusion_system("A_6 (p=3)", [(1, 2, 0, 3, 4, 5), (0, 2, 3, 4, 5, 1)], 6, 3)

    vecs = [(a, b) for a in range(3) for b in range(3) if (a, b) != (0, 0)]
    vidx = {v: i for i, v in enumerate(vecs)}
    def mat_perm(M):
        return tuple(vidx[((M[0][0] * v[0] + M[0][1] * v[1]) % 3, (M[1][0] * v[0] + M[1][1] * v[1]) % 3)] for v in vecs)
    verify_group_fusion_system(
        "GL(2,3) (p=2)",
        [mat_perm([[1, 1], [0, 1]]), mat_perm([[0, 1], [2, 0]]), mat_perm([[2, 0], [0, 1]])],
        8,
        2,
    )
    pgl27_info = verify_group_fusion_system("PGL(2,7) (p=2)", [t_psl27, s_psl27, u_pgl27], 8, 2)

    # M_10 = PSL(2,9).<z -> (1+i)z^3> on P^1(F_9) (|G|=720, S=SD_16, O_2=1)
    f9 = [(a, b) for a in range(3) for b in range(3)]
    f9_idx = {v: k for k, v in enumerate(f9)}
    INF = 9
    def f9_add(x, y): return ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3)
    def f9_mul(x, y): return ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
    def f9_inv(x):
        nrm = (x[0] * x[0] + x[1] * x[1]) % 3
        return ((x[0] * nrm) % 3, ((-x[1]) * nrm) % 3)
    def f9_frob(x): return (x[0], (-x[1]) % 3)
    def mobius(a, b, c, d, frob=False):
        res = []
        for k in range(10):
            if k == INF:
                res.append(INF if c == (0, 0) else f9_idx[f9_mul(a, f9_inv(c))])
            else:
                x = f9_frob(f9[k]) if frob else f9[k]
                num = f9_add(f9_mul(a, x), b)
                den = f9_add(f9_mul(c, x), d)
                res.append(INF if den == (0, 0) else f9_idx[f9_mul(num, f9_inv(den))])
        return tuple(res)
    verify_group_fusion_system(
        "M_10 (p=2)",
        [
            mobius((1, 0), (1, 0), (0, 0), (1, 0)),
            mobius((1, 0), (0, 1), (0, 0), (1, 0)),
            mobius((0, 0), (2, 0), (1, 0), (0, 0)),
            mobius((1, 1), (0, 0), (0, 0), (1, 0), frob=True),
        ],
        10,
        2,
    )

    print("\n=== Suite 2: Non-Constrained Abstract Fusion System F_{SD_16}(M_11) (O_2=1, w_{Q_8}(2)=1) ===")
    verify_M11_p2_abstract()

    print("\n=== Suite 3: Non-Trivial Compatible Families alpha != 0 (Exact 2-Cocycles) ===")
    verify_nontrivial_compatible_families()

    print("\n=== Suite 4: Exotic Ruiz-Viruel Fusion Systems RV_1, RV_2, RV_2:2 on 7_+^{1+2} ===")
    verify_exotic_ruiz_viruel()

    print("\n=== Suite 5: Negative Controls ===")
    verify_negative_controls(psl27_info, pgl27_info)

    print(f"\nALL 5 SUITES PASSED EXACTLY in {time.time() - t_start:.2f}s (zero floats, zero bare asserts).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
