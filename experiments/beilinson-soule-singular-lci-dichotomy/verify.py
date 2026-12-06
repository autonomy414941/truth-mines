#!/usr/bin/env python3
"""Exact stdlib-only algebraic and homological verifier for Theorems A-D.

Verifies:
1. Characteristic-zero cyclic homology / Eulerian idempotents (with explicit
   idempotence/orthogonality for n <= 5, matrix idempotence E^2 == E and
   rank == trace on all tested weights, and Hochschild-boundary commutativity
   b o E_w = E_{w-1} o b for 1 <= p <= w), Witt generating function, exact
   small-(d,n) tables and closed formulas D_2(d), D_3(d) for A_d = Q + V.
2. Exact monomial-graded Koszul complex and Hilbert-Burch syzygy identities for
   the twisted cubic cone Q[x,y,z,w]/(xz-y^2, yw-z^2, xw-yz), contrasted with
   the LCI elliptic curve cone hypersurface negative control (H_1=0, H_0=3D).
3. Characteristic-p simplicial LSym^2(F_2[k]) via Dold-Kan normalization,
   exhaustive partition check of Lemma C.1 for 2 <= W <= 35, Arone-Brantner
   Lyndon-basis dimensions (Euler characteristic, (2p-1) connectivity bound,
   full degree-by-degree dicts, and k=1 Cartier vanishing at W=18), symbolic
   dF/p Cartier lift on Omega^0..Omega^3(2p) (d^2=0, skew-symmetry, exact
   pre-quotient phi_2, explicit primitive, im(d) + negative control), and
   Cartan magic formula across Omega^0, Omega^1, Omega^2 (+ p | w_0 control).
4. Fat-point semi-free derived truncated de Rham complex Omega^{<j}_{B/Q} for
   B = Q[t, u] (d_int(u) = t^e), and an explicit finite Adams-graded cdga model
   of B(Q, A^*, Q)^{(2)} with contractible degree-0 piece in A^1, explicit shift
   and bar sign checks, and nontrivial Leibniz-compatible product mu.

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
# Exact linear algebra over Q (Fraction) and F_p (int mod p)
# ---------------------------------------------------------------------------

def rank_q(rows: list[list[Fraction]]) -> int:
    """Exact rank of a dense matrix over Q via Gaussian elimination."""
    if not rows:
        return 0
    ncols = len(rows[0])
    mat = [row[:] for row in rows]
    r = 0
    for c in range(ncols):
        pivot = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        mat[r], mat[pivot] = mat[pivot], mat[r]
        pv = mat[r][c]
        mat[r] = [x / pv for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                mat[i] = [mat[i][j] - factor * mat[r][j] for j in range(ncols)]
        r += 1
        if r == len(mat):
            break
    return r


def rank_mod_p(rows: list[list[int]], p: int) -> int:
    """Exact rank of a dense matrix over F_p via Gaussian elimination."""
    if not rows:
        return 0
    ncols = len(rows[0])
    mat = [[x % p for x in row] for row in rows]
    r = 0
    for c in range(ncols):
        pivot = None
        for i in range(r, len(mat)):
            if mat[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        mat[r], mat[pivot] = mat[pivot], mat[r]
        inv = pow(mat[r][c], p - 2, p)
        mat[r] = [(x * inv) % p for x in mat[r]]
        for i in range(len(mat)):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                mat[i] = [(mat[i][j] - factor * mat[r][j]) % p for j in range(ncols)]
        r += 1
        if r == len(mat):
            break
    return r


def sparse_rank_q(nrows: int, ncols: int, entries: list[dict[int, Fraction]]) -> int:
    """Exact rank of a sparse matrix over Q given as a list of row dicts."""
    pivots: dict[int, dict[int, Fraction]] = {}
    for row in entries:
        cur = {c: v for c, v in row.items() if v != 0}
        while cur:
            col = min(cur)
            if col not in pivots:
                inv = Fraction(1, 1) / cur[col]
                pivots[col] = {c: v * inv for c, v in cur.items()}
                break
            prow = pivots[col]
            factor = cur[col]
            for c, pv in prow.items():
                nv = cur.get(c, Fraction(0)) - factor * pv
                if nv == 0:
                    cur.pop(c, None)
                else:
                    cur[c] = nv
    return len(pivots)


def sparse_rank_mod_p(entries: list[dict[int, int]], p: int) -> int:
    """Exact rank of a sparse matrix over F_p given as a list of row dicts."""
    pivots: dict[int, dict[int, int]] = {}
    for row in entries:
        cur = {c: v % p for c, v in row.items() if v % p != 0}
        while cur:
            col = min(cur)
            if col not in pivots:
                inv = pow(cur[col], p - 2, p)
                pivots[col] = {c: (v * inv) % p for c, v in cur.items()}
                break
            prow = pivots[col]
            factor = cur[col]
            for c, pv in prow.items():
                nv = (cur.get(c, 0) - factor * pv) % p
                if nv == 0:
                    cur.pop(c, None)
                else:
                    cur[c] = nv
    return len(pivots)


# ---------------------------------------------------------------------------
# Module 1: Characteristic-zero square-zero cyclic homology & Witt deviations
# ---------------------------------------------------------------------------

def mobius(n: int) -> int:
    """Classical Mobius function mu(n)."""
    p = 2
    factors = 0
    m = n
    while p * p <= m:
        if m % p == 0:
            m //= p
            factors += 1
            if m % p == 0:
                return 0
        p += 1
    if m > 1:
        factors += 1
    return -1 if (factors % 2 == 1) else 1


def witt_deviation(m: int, d: int) -> int:
    """Exact graded Witt deviation eps_m(d) via Mobius inversion."""
    total = 0
    for k in range(1, m + 1):
        if m % k == 0:
            sign = -1 if ((m - k) % 2 == 1) else 1
            total += sign * mobius(m // k) * (d ** k)
    require(total % m == 0, f"Divisibility failed for m={m}, d={d}")
    return total // m


def eulerian_idempotent_coeffs(n: int) -> dict[int, dict[tuple[int, ...], Fraction]]:
    """Exact rational Eulerian idempotents e_n^{(p)} in Q[S_n] (Loday Sec. 4.5).

    Computed from the generating identity
        sum_{p=1}^n x^p e_n^{(p)} = sum_{sigma in S_n} binom(x + n - 1 - desc(sigma), n) sigma
    where desc(sigma) = #{i in {0..n-2} : sigma[i] > sigma[i+1]}.
    """
    perms = list(itertools.permutations(range(n)))

    def falling_poly(a: int) -> list[Fraction]:
        poly = [Fraction(1)]
        for j in range(n):
            c = Fraction(a - j)
            nxt = [Fraction(0)] * (len(poly) + 1)
            for deg, val in enumerate(poly):
                nxt[deg] += val * c
                nxt[deg + 1] += val
            poly = nxt
        fact = Fraction(math.factorial(n))
        return [v / fact for v in poly]

    res: dict[int, dict[tuple[int, ...], Fraction]] = {p: {} for p in range(1, n + 1)}
    poly_cache: dict[int, list[Fraction]] = {}
    for perm in perms:
        desc = sum(1 for i in range(n - 1) if perm[i] > perm[i + 1])
        a = n - 1 - desc
        if a not in poly_cache:
            poly_cache[a] = falling_poly(a)
        coeffs = poly_cache[a]
        require(coeffs[0] == 0, "Constant term of Eulerian polynomial must vanish")
        for p in range(1, n + 1):
            if coeffs[p] != 0:
                res[p][perm] = coeffs[p]
    return res


def compose_perm(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    """Group product a o b in S_n."""
    return tuple(a[b[i]] for i in range(len(a)))


def verify_eulerian_idempotents(n: int, idems: dict[int, dict[tuple[int, ...], Fraction]]) -> None:
    """Verify sum_p e_n^{(p)} = id and e^{(p)} e^{(q)} = delta_{p,q} e^{(p)}."""
    ident = tuple(range(n))
    total: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for p in range(1, n + 1):
        for perm, c in idems[p].items():
            total[perm] += c
    require(
        total.get(ident, Fraction(0)) == Fraction(1),
        f"Eulerian sum missing identity coefficient 1 at n={n}: got {total.get(ident, Fraction(0))}",
    )
    for perm, c in total.items():
        if perm != ident:
            require(c == Fraction(0), f"Eulerian sum nonzero off-identity at n={n}, perm={perm}: {c}")
    for p in range(1, n + 1):
        for q in range(1, n + 1):
            prod: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
            for p1, c1 in idems[p].items():
                for p2, c2 in idems[q].items():
                    prod[compose_perm(p1, p2)] += c1 * c2
            target = idems[p] if p == q else {}
            keys = set(prod.keys()) | set(target.keys())
            for k in keys:
                require(
                    prod.get(k, Fraction(0)) == target.get(k, Fraction(0)),
                    f"Eulerian orthogonality failed at n={n}, p={p}, q={q}",
                )


def perm_sign(perm: tuple[int, ...]) -> int:
    inv = 0
    for i in range(len(perm)):
        for j in range(i + 1, len(perm)):
            if perm[i] > perm[j]:
                inv += 1
    return -1 if (inv % 2 == 1) else 1


def apply_signed_eulerian_tail(
    word: tuple[int, ...],
    ep: dict[tuple[int, ...], Fraction],
) -> dict[tuple[int, ...], Fraction]:
    """Apply signed Eulerian idempotent e_{w-1}^{(p)} to positions 1..w-1 of word."""
    head = word[0]
    tail = word[1:]
    n = len(tail)
    out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for perm, pc in ep.items():
        new_tail = [0] * n
        for j in range(n):
            new_tail[perm[j]] = tail[j]
        out[(head, *new_tail)] += pc * perm_sign(perm)
    return {k: v for k, v in out.items() if v != 0}


def apply_signed_eulerian_all(
    word: tuple[int, ...],
    ep: dict[tuple[int, ...], Fraction],
) -> dict[tuple[int, ...], Fraction]:
    """Apply signed Eulerian idempotent e_w^{(p)} to all w positions of 1 tensor word."""
    w = len(word)
    out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for perm, pc in ep.items():
        new_word = [0] * w
        for j in range(w):
            new_word[perm[j]] = word[j]
        out[tuple(new_word)] += pc * perm_sign(perm)
    return {k: v for k, v in out.items() if v != 0}


def verify_hochschild_eulerian_commutativity(d: int, w: int) -> None:
    """Verify b o E_w^{(p)} == E_{w-1}^{(p)} o b on every basis word of C_w(A_d)_w."""
    idems_w = eulerian_idempotent_coeffs(w)
    idems_wm1 = eulerian_idempotent_coeffs(w - 1)
    cyc_sign = Fraction(1) if (w % 2 == 0) else Fraction(-1)
    words = list(itertools.product(range(d), repeat=w))

    def apply_b_dict(vec: dict[tuple[int, ...], Fraction]) -> dict[tuple[int, ...], Fraction]:
        out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
        for wd, coeff in vec.items():
            out[wd] += coeff
            rot = (wd[-1],) + wd[:-1]
            out[rot] += cyc_sign * coeff
        return {k: v for k, v in out.items() if v != 0}

    # Explicitly verify apply_b_dict is nontrivial on a concrete word before checking commutativity
    probe_w = (0,) + (1,) * (w - 1)
    probe_rot = (1, 0) + (1,) * (w - 2)
    require(
        apply_b_dict({probe_w: Fraction(1)}) == {probe_w: Fraction(1), probe_rot: cyc_sign},
        f"Hochschild boundary apply_b_dict trivial/wrong at w={w}",
    )

    nonzero_lhs_count = 0
    for p in range(1, w + 1):
        ep_w = idems_w[p]
        ep_wm1 = idems_wm1.get(p, {})
        for wd in words:
            lhs = apply_b_dict(apply_signed_eulerian_all(wd, ep_w))
            if lhs:
                nonzero_lhs_count += 1
            b_wd = apply_b_dict({wd: Fraction(1)})
            rhs: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
            for bw, bc in b_wd.items():
                for out_w, oc in apply_signed_eulerian_tail(bw, ep_wm1).items():
                    rhs[out_w] += bc * oc
            rhs_clean = {k: v for k, v in rhs.items() if v != 0}
            require(
                lhs == rhs_clean,
                f"Hochschild-Eulerian commutativity b o E_w = E_{{w-1}} o b failed at w={w}, p={p}, word={wd}",
            )
    require(nonzero_lhs_count > 0, f"All commutativity evaluations were identically zero at d={d}, w={w}")


def compute_reduced_hc_weight_piece(d: int, w: int, p: int) -> int:
    """Compute dim_Q HC_{w-1}^{(p)}(A_d / Q)_w for A_d = Q + V (w >= 2, dim V = d).

    In weight w >= 2, the normalized Hochschild chain complex of A_d has only
    two nonzero degrees: C_{w-1} = V^{otimes w} and C_w = 1 tensor V^{otimes w},
    with b = 1 - t_{w-1} and Connes B = N = sum_{r=0}^{w-1} t_{w-1}^r.
    Hence HC_{w-1}^{(p)}(A_d)_w = im(e_{w-1}^{(p)}) / im(e_{w-1}^{(p)} o b).
    """
    require(w >= 2, f"Expected internal weight w >= 2, got w={w}")
    n = w - 1
    if p < 1 or p > n:
        return 0
    words = list(itertools.product(range(d), repeat=w))
    idx = {word: i for i, word in enumerate(words)}
    dim = len(words)

    idems = eulerian_idempotent_coeffs(n)
    ep = idems[p]

    def apply_ep(vec: dict[int, Fraction]) -> dict[int, Fraction]:
        out: dict[int, Fraction] = defaultdict(Fraction)
        for wi, coeff in vec.items():
            for nword, pc in apply_signed_eulerian_tail(words[wi], ep).items():
                out[idx[nword]] += coeff * pc
        return {k: v for k, v in out.items() if v != 0}

    ep_rows: list[dict[int, Fraction]] = []
    epb_rows: list[dict[int, Fraction]] = []
    cyc_sign = Fraction(1) if (w % 2 == 0) else Fraction(-1)
    trace_ep = Fraction(0)
    for wi, word in enumerate(words):
        col_ep = apply_ep({wi: Fraction(1)})
        trace_ep += col_ep.get(wi, Fraction(0))
        ep_rows.append(col_ep)
        rot = (word[-1],) + word[:-1]
        b_vec: dict[int, Fraction] = {wi: Fraction(1)}
        ri = idx[rot]
        b_vec[ri] = b_vec.get(ri, Fraction(0)) + cyc_sign
        epb_rows.append(apply_ep(b_vec))

    # Verify matrix idempotence E^2 == E on the actual Hochschild basis (covers all n, including n=6,7)
    for wi, row in enumerate(ep_rows):
        sq: dict[int, Fraction] = defaultdict(Fraction)
        for mid, v1 in row.items():
            for col, v2 in ep_rows[mid].items():
                sq[col] += v1 * v2
        sq_clean = {k: v for k, v in sq.items() if v != 0}
        require(sq_clean == row, f"Eulerian matrix idempotence E^2 != E at d={d}, w={w}, p={p}, idx={wi}")

    require(trace_ep.denominator == 1, f"Non-integer trace of Eulerian idempotent: {trace_ep}")
    dim_im_ep = int(trace_ep)
    rk_ep = sparse_rank_q(dim, dim, ep_rows)
    require(rk_ep == dim_im_ep, f"Projector rank {rk_ep} != trace {dim_im_ep}")
    rk_epb = sparse_rank_q(dim, dim, epb_rows)
    return dim_im_ep - rk_epb


def run_module_1() -> None:
    print("[Module 1] Characteristic-zero square-zero cyclic homology & Witt deviations...")
    # 1a. Verify Eulerian idempotent axioms for n <= 5 and commutativity with b at d=2, w=4,5
    for n_ax in range(1, 6):
        verify_eulerian_idempotents(n_ax, eulerian_idempotent_coeffs(n_ax))
    verify_hochschild_eulerian_commutativity(d=2, w=4)
    verify_hochschild_eulerian_commutativity(d=2, w=5)

    # 1b. Check generating function prod (1 - (-z)^m)^{(-1)^{m-1} eps_m(d)} == 1/(1 - d*z) mod z^15
    M = 14
    for d in (1, 2, 3, 4):
        eps = {m: witt_deviation(m, d) for m in range(1, M + 1)}
        series = [Fraction(0)] * (M + 1)
        series[0] = Fraction(1)
        for m in range(1, M + 1):
            exp = ((-1) ** (m - 1)) * eps[m]
            sign_m = -((-1) ** m)
            factor = [Fraction(0)] * (M + 1)
            c = Fraction(1)
            k = 0
            while k * m <= M:
                factor[k * m] = c * (sign_m ** k)
                k += 1
                c = c * (exp - (k - 1)) / k
            nxt = [Fraction(0)] * (M + 1)
            for i in range(M + 1):
                if series[i] == 0:
                    continue
                for j in range(0, M + 1 - i, m):
                    nxt[i + j] += series[i] * factor[j]
            series = nxt
        for k in range(M + 1):
            require(
                series[k] == Fraction(d ** k),
                f"Witt product mismatch at d={d}, z^{k}: got {series[k]}, expected {d**k}",
            )

    # 1c. Verify exact d=2 sequence (eps_1..eps_13), D_n(A_2) for n=2..11,
    #     exact small-(d,n) values for d=3 (n=2..5) and d=4 (n=2..3), and closed formulas for D_2(d), D_3(d).
    eps2 = [witt_deviation(m, 2) for m in range(1, 14)]
    require(
        eps2 == [2, 3, 2, 3, 6, 11, 18, 30, 56, 105, 186, 335, 630],
        f"Unexpected eps(2): {eps2}",
    )
    dn2 = [2 * witt_deviation(n + 1, 2) - witt_deviation(n + 2, 2) for n in range(2, 12)]
    require(
        dn2 == [1, 0, 1, 4, 6, 4, 7, 24, 37, 40],
        f"Unexpected D_n(A_2) dimensions: {dn2}",
    )
    dn3 = [3 * witt_deviation(n + 1, 3) - witt_deviation(n + 2, 3) for n in range(2, 6)]
    require(dn3 == [6, 6, 20, 60], f"Unexpected D_n(A_3) dimensions (n=2..5): {dn3}")
    dn4 = [4 * witt_deviation(n + 1, 4) - witt_deviation(n + 2, 4) for n in range(2, 4)]
    require(dn4 == [20, 36], f"Unexpected D_n(A_4) dimensions (n=2..3): {dn4}")
    for d_cf in (2, 3, 4, 5, 6):
        val_n2 = d_cf * witt_deviation(3, d_cf) - witt_deviation(4, d_cf)
        val_n3 = d_cf * witt_deviation(4, d_cf) - witt_deviation(5, d_cf)
        require(
            val_n2 == (d_cf * d_cf * (d_cf * d_cf - 1)) // 12,
            f"Closed formula D_2(d) failed at d={d_cf}: {val_n2}",
        )
        require(
            val_n3 == (d_cf * (d_cf * d_cf - 1) * (d_cf * d_cf - 4)) // 20,
            f"Closed formula D_3(d) failed at d={d_cf}: {val_n3}",
        )

    # 1d. Verify Mobius sharp lower bound and coarse sufficient condition d^{(n+1)/2} > 4(n+2)
    for d in (2, 3, 4, 5):
        for n in range(2, 35):
            val = d * witt_deviation(n + 1, d) - witt_deviation(n + 2, d)
            if d == 2 and n == 3:
                require(val == 0, "Expected exact gap at d=2, n=3")
            else:
                require(val > 0, f"Expected strict positivity at d={d}, n={n}, got {val}")
            lb = (
                Fraction(d ** (n + 2), (n + 1) * (n + 2))
                - Fraction(2 * (d ** ((n + 1) // 2 + 1)), n + 1)
                - Fraction(2 * (d ** ((n + 2) // 2)), n + 2)
            )
            require(Fraction(val) >= lb, f"Analytic lower bound violated at d={d}, n={n}")
            # Coarse sufficient condition d^{n+1} > 16*(n+2)^2 in its true valid ranges:
            if (d == 2 and n >= 11) or (d == 3 and n >= 6) or (d >= 4 and n >= 4):
                require(
                    d ** (n + 1) > 16 * ((n + 2) ** 2),
                    f"Coarse sufficient condition failed at d={d}, n={n}",
                )
                require(lb > 0, f"Sharp lower bound not positive at d={d}, n={n}: {lb}")

    # 1e. Direct Eulerian idempotent computation of HC_{w-1}^{(j-1)}(A_d)_w with w = 2j - i
    # d = 1 (LCI): explicit (j, i) list with negative controls at i = 1
    for j in (2, 3):
        neg_ctrl = compute_reduced_hc_weight_piece(d=1, w=2 * j - 1, p=j - 1)
        require(
            neg_ctrl == 1,
            f"Negative control d=1, j={j}, i=1 failed: got {neg_ctrl}, expected 1",
        )
        for i in (0, -1, -2):
            got = compute_reduced_hc_weight_piece(d=1, w=2 * j - i, p=j - 1)
            require(got == 0, f"LCI d=1 nonvanishing at j={j}, i={i}: {got}")

    # d = 2, weight j = 2 (p = 1), n = 2, 3, 4, 5 (w = 4, 5, 6, 7)
    got_d2 = [compute_reduced_hc_weight_piece(d=2, w=n + 2, p=1) for n in (2, 3, 4, 5)]
    require(got_d2 == [1, 0, 1, 4], f"d=2 Eulerian HC^(1) mismatch: {got_d2}")

    # d = 3, weight j = 2 (p = 1), n = 2, 3 (w = 4, 5)
    got_d3 = [compute_reduced_hc_weight_piece(d=3, w=n + 2, p=1) for n in (2, 3)]
    require(got_d3 == [6, 6], f"d=3 Eulerian HC^(1) mismatch: {got_d3}")

    print("  OK: Eulerian axioms (n<=5) + b-commutativity, Witt, d=1 LCI (+i=1 ctrl), d=2 [1,0,1,4], d=3 [6,6].")


# ---------------------------------------------------------------------------
# Module 2: Twisted cubic cone Koszul homology vs. LCI elliptic cone control
# ---------------------------------------------------------------------------

def monomials_of_degree(nvars: int, deg: int) -> list[tuple[int, ...]]:
    """All exponent tuples of length nvars summing to deg."""
    if deg < 0:
        return []
    if nvars == 1:
        return [(deg,)]
    out: list[tuple[int, ...]] = []
    for a in range(deg + 1):
        for rest in monomials_of_degree(nvars - 1, deg - a):
            out.append((a,) + rest)
    return out


def poly_mul(p1: dict[tuple[int, ...], Fraction], p2: dict[tuple[int, ...], Fraction]) -> dict[tuple[int, ...], Fraction]:
    out: dict[tuple[int, ...], Fraction] = defaultdict(Fraction)
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            out[m] += c1 * c2
    return {k: v for k, v in out.items() if v != 0}


def poly_add(
    p1: dict[tuple[int, ...], Fraction],
    p2: dict[tuple[int, ...], Fraction],
    scale: Fraction = Fraction(1),
) -> dict[tuple[int, ...], Fraction]:
    out = dict(p1)
    for m, c in p2.items():
        nv = out.get(m, Fraction(0)) + scale * c
        if nv == 0:
            out.pop(m, None)
        else:
            out[m] = nv
    return out


def run_module_2() -> None:
    print("[Module 2] Twisted cubic cone Koszul homology & Hilbert-Burch vs. LCI elliptic cone...")
    f1 = {(1, 0, 1, 0): Fraction(1), (0, 2, 0, 0): Fraction(-1)}
    f2 = {(0, 1, 0, 1): Fraction(1), (0, 0, 2, 0): Fraction(-1)}
    f3 = {(1, 0, 0, 1): Fraction(1), (0, 1, 1, 0): Fraction(-1)}
    fs = [f1, f2, f3]
    x = {(1, 0, 0, 0): Fraction(1)}
    y = {(0, 1, 0, 0): Fraction(1)}
    z = {(0, 0, 1, 0): Fraction(1)}
    w = {(0, 0, 0, 1): Fraction(1)}

    # 2a. Verify Hilbert-Burch syzygies z1 = z T1 + x T2 - y T3, z2 = w T1 + y T2 - z T3
    z1 = [z, x, {k: -v for k, v in y.items()}]
    z2 = [w, y, {k: -v for k, v in z.items()}]

    def koszul_d1(vec: list[dict[tuple[int, ...], Fraction]]) -> dict[tuple[int, ...], Fraction]:
        res: dict[tuple[int, ...], Fraction] = {}
        for coeff, fi in zip(vec, fs):
            res = poly_add(res, poly_mul(coeff, fi))
        return res

    require(len(koszul_d1(z1)) == 0, "z1 is not a Koszul 1-cycle")
    require(len(koszul_d1(z2)) == 0, "z2 is not a Koszul 1-cycle")

    def combine_1(a: dict[tuple[int, ...], Fraction], v1, b: dict[tuple[int, ...], Fraction], v2):
        return [poly_add(poly_mul(a, c1), poly_mul(b, c2)) for c1, c2 in zip(v1, v2)]

    d_t12 = [{k: -v for k, v in f2.items()}, f1, {}]
    d_t13 = [{k: -v for k, v in f3.items()}, {}, f1]
    d_t23 = [{}, {k: -v for k, v in f3.items()}, f2]

    lhs_12 = combine_1(z, z1, {k: -v for k, v in y.items()}, z2)
    lhs_13 = combine_1(y, z1, {k: -v for k, v in x.items()}, z2)
    lhs_23 = combine_1(w, z1, {k: -v for k, v in z.items()}, z2)
    neg_d_t23 = [{k: -v for k, v in p.items()} for p in d_t23]

    require(lhs_12 == d_t12, "Relation z*z1 - y*z2 = d(T1 T2) failed")
    require(lhs_13 == d_t13, "Relation y*z1 - x*z2 = d(T1 T3) failed")
    require(lhs_23 == neg_d_t23, "Relation w*z1 - z*z2 = -d(T2 T3) failed")

    # Koszul exterior product z1 ^ z2 = -f3 T1T2 + f2 T1T3 - f1 T2T3 = -d(T1 T2 T3)
    w12 = poly_add(poly_mul(z1[0], z2[1]), poly_mul(z1[1], z2[0]), Fraction(-1))
    w13 = poly_add(poly_mul(z1[0], z2[2]), poly_mul(z1[2], z2[0]), Fraction(-1))
    w23 = poly_add(poly_mul(z1[1], z2[2]), poly_mul(z1[2], z2[1]), Fraction(-1))
    neg_f3 = {k: -v for k, v in f3.items()}
    neg_f1 = {k: -v for k, v in f1.items()}
    require(w12 == neg_f3 and w13 == f2 and w23 == neg_f1, "z1 ^ z2 = -d(T1 T2 T3) failed")

    # 2b. Exact Koszul homology dimensions in degrees D = 0..8
    for D in range(9):
        b0 = monomials_of_degree(4, D)
        b1_m = monomials_of_degree(4, D - 2)
        b2_m = monomials_of_degree(4, D - 4)
        b3_m = monomials_of_degree(4, D - 6)
        idx0 = {m: i for i, m in enumerate(b0)}
        idx1 = {m: i for i, m in enumerate(b1_m)}
        idx2 = {m: i for i, m in enumerate(b2_m)}
        dim0 = len(b0)
        dim1 = 3 * len(b1_m)
        dim2 = 3 * len(b2_m)
        dim3 = len(b3_m)

        rows_d1: list[dict[int, Fraction]] = []
        for r in range(3):
            for m in b1_m:
                row: dict[int, Fraction] = {}
                for fm, fc in fs[r].items():
                    t = tuple(a + b for a, b in zip(m, fm))
                    row[idx0[t]] = row.get(idx0[t], Fraction(0)) + fc
                rows_d1.append(row)

        pairs = [(0, 1), (0, 2), (1, 2)]
        rows_d2: list[dict[int, Fraction]] = []
        for a, b in pairs:
            for m in b2_m:
                row = {}
                for fm, fc in fs[a].items():
                    t = tuple(u + v for u, v in zip(m, fm))
                    col = b * len(b1_m) + idx1[t]
                    row[col] = row.get(col, Fraction(0)) + fc
                for fm, fc in fs[b].items():
                    t = tuple(u + v for u, v in zip(m, fm))
                    col = a * len(b1_m) + idx1[t]
                    row[col] = row.get(col, Fraction(0)) - fc
                rows_d2.append(row)

        rows_d3: list[dict[int, Fraction]] = []
        for m in b3_m:
            row = {}
            for pair_idx, f_idx, sgn in [(2, 0, 1), (1, 1, -1), (0, 2, 1)]:
                for fm, fc in fs[f_idx].items():
                    t = tuple(u + v for u, v in zip(m, fm))
                    col = pair_idx * len(b2_m) + idx2[t]
                    row[col] = row.get(col, Fraction(0)) + sgn * fc
            rows_d3.append(row)

        for r2 in rows_d2:
            acc: dict[int, Fraction] = defaultdict(Fraction)
            for c1, v1 in r2.items():
                for c0, v0 in rows_d1[c1].items():
                    acc[c0] += v1 * v0
            require(all(v == 0 for v in acc.values()), f"d1 o d2 != 0 at D={D}")
        for r3 in rows_d3:
            acc = defaultdict(Fraction)
            for c2, v2 in r3.items():
                for c1, v1 in rows_d2[c2].items():
                    acc[c1] += v2 * v1
            require(all(v == 0 for v in acc.values()), f"d2 o d3 != 0 at D={D}")

        rk1 = sparse_rank_q(dim1, dim0, rows_d1)
        rk2 = sparse_rank_q(dim2, dim1, rows_d2)
        rk3 = sparse_rank_q(dim3, dim2, rows_d3)

        h0 = dim0 - rk1
        h1 = (dim1 - rk1) - rk2
        h2 = (dim2 - rk2) - rk3
        h3 = dim3 - rk3

        require(h0 == 3 * D + 1, f"H0({D}) = {h0} != {3*D+1}")
        expected_h1 = 0 if D < 3 else (3 * D - 7)
        require(h1 == expected_h1, f"H1({D}) = {h1} != {expected_h1}")
        require(h2 == 0, f"H2({D}) = {h2} != 0")
        require(h3 == 0, f"H3({D}) = {h3} != 0")

    # 2c. Negative control: LCI elliptic curve cone Q[x,y,z]/(y^2 z - x^3 - x z^2 - z^3)
    g = {
        (0, 2, 1): Fraction(1),
        (3, 0, 0): Fraction(-1),
        (1, 0, 2): Fraction(-1),
        (0, 0, 3): Fraction(-1),
    }
    for D in range(9):
        b0 = monomials_of_degree(3, D)
        b1 = monomials_of_degree(3, D - 3)
        idx0 = {m: i for i, m in enumerate(b0)}
        rows_g: list[dict[int, Fraction]] = []
        for m in b1:
            row = {}
            for gm, gc in g.items():
                t = tuple(a + b for a, b in zip(m, gm))
                row[idx0[t]] = row.get(idx0[t], Fraction(0)) + gc
            rows_g.append(row)
        rk_g = sparse_rank_q(len(b1), len(b0), rows_g)
        require(rk_g == len(b1), f"Elliptic cone hypersurface has nonzero H_1 at D={D}")
        expected_h0_g = (len(b0) - len(b1)) if D < 3 else (3 * D)
        require(len(b0) - rk_g == expected_h0_g, f"Elliptic cone H_0({D}) mismatch")

    print("  OK: Twisted cubic H0=3D+1, H1=3D-7, H2=H3=0, z1^z2=-d(T1T2T3); elliptic cone H1=0.")


# ---------------------------------------------------------------------------
# Module 3: Characteristic-p simplicial LSym^2, connectivity, Arone-Brantner,
#           programmatic exterior-algebra Cartier lift, and full Cartan formula
# ---------------------------------------------------------------------------

def surjections(q: int, k: int) -> list[tuple[int, ...]]:
    """All order-preserving surjections [q] -> [k]."""
    if q < k:
        return []
    out: list[tuple[int, ...]] = []

    def backtrack(pos: int, cur_val: int, seq: list[int]) -> None:
        if pos == q + 1:
            if cur_val == k:
                out.append(tuple(seq))
            return
        rem = q - pos
        if rem >= k - cur_val:
            seq.append(cur_val)
            backtrack(pos + 1, cur_val, seq)
            seq.pop()
        if cur_val < k:
            seq.append(cur_val + 1)
            backtrack(pos + 1, cur_val + 1, seq)
            seq.pop()

    backtrack(1, 0, [0])
    return out


def face_of_surj(surj: tuple[int, ...], i: int, k: int) -> tuple[int, ...] | None:
    """Apply simplicial face d_i to a basis element of K(F_2, k)_q."""
    reduced = surj[:i] + surj[i + 1 :]
    if len(set(reduced)) == k + 1:
        return reduced
    return None


def is_degenerate_pair(u: tuple[int, ...], v: tuple[int, ...]) -> bool:
    """True iff the unordered pair {u, v} in Sym^2(K(F_2, k)_q) lies in im(s_j)."""
    q = len(u) - 1
    for j in range(q):
        if u[j] == u[j + 1] and v[j] == v[j + 1]:
            return True
    return False


def compute_lsym2_f2_homology(k: int, max_deg: int) -> dict[int, int]:
    """Compute H_q(LSym^2(F_2[k])) via the normalized chain complex over F_2."""
    bases: dict[int, list[tuple[tuple[int, ...], tuple[int, ...]]]] = {}
    idx_map: dict[int, dict[tuple[tuple[int, ...], tuple[int, ...]], int]] = {}
    for q in range(max_deg + 2):
        surjs = surjections(q, k)
        pairs_q: list[tuple[tuple[int, ...], tuple[int, ...]]] = []
        for a in range(len(surjs)):
            for b in range(a, len(surjs)):
                u, v = surjs[a], surjs[b]
                if not is_degenerate_pair(u, v):
                    pairs_q.append((u, v))
        bases[q] = pairs_q
        idx_map[q] = {pair: i for i, pair in enumerate(pairs_q)}

    ranks: dict[int, int] = {0: 0}
    mats: dict[int, list[list[int]]] = {}
    for q in range(1, max_deg + 2):
        nqm1 = len(bases[q - 1])
        rows: list[list[int]] = []
        for u, v in bases[q]:
            row = [0] * nqm1
            for i in range(q + 1):
                du = face_of_surj(u, i, k)
                dv = face_of_surj(v, i, k)
                if du is not None and dv is not None:
                    pair = (du, dv) if du <= dv else (dv, du)
                    if not is_degenerate_pair(pair[0], pair[1]):
                        row[idx_map[q - 1][pair]] ^= 1
            rows.append(row)
        mats[q] = rows
        ranks[q] = rank_mod_p(rows, 2)

    for q in range(2, max_deg + 2):
        for r in mats[q]:
            acc = [0] * len(bases[q - 2])
            for j, bit in enumerate(r):
                if bit:
                    for c, val in enumerate(mats[q - 1][j]):
                        acc[c] ^= val
            require(all(v == 0 for v in acc), f"d^2 != 0 in LSym^2(F_2[{k}]) at deg {q}")

    return {q: (len(bases[q]) - ranks[q]) - ranks[q + 1] for q in range(max_deg + 1)}


def check_lemma_c1_partitions(max_w: int) -> None:
    """Exhaustively verify the inductive partition inequality in Lemma C.1 for 2 <= W <= max_w."""
    phi = {w: w.bit_length() for w in range(1, max_w + 1)}

    def gen_partitions(rem: int, max_part: int) -> list[list[int]]:
        if rem == 0:
            return [[]]
        out = []
        for part_val in range(min(rem, max_part), 0, -1):
            for tail in gen_partitions(rem - part_val, part_val):
                out.append([part_val] + tail)
        return out

    for W in range(2, max_w + 1):
        require(W >= phi[W], f"Bar connectivity W < phi(W) at W={W}")
        for part in gen_partitions(W, W - 1):
            if len(part) < 2:
                continue
            counts: dict[int, int] = defaultdict(int)
            for elem in part:
                counts[elem] += 1
            conn = 0
            for wi, mi in counts.items():
                if wi == 1:
                    conn += mi
                else:
                    conn += phi[wi] + 2 * mi - 2
            require(
                conn >= phi[W] - 1,
                f"Partition bound failed at W={W}, part={part}: conn={conn} < {phi[W]-1}",
            )


def num_lyndon_words(d: int, n: int) -> int:
    """Exact count of Lyndon words of length n on an alphabet of size d."""
    s = sum(mobius(n // k) * (d ** k) for k in range(1, n + 1) if n % k == 0)
    require(s % n == 0, "Lyndon count divisibility failed")
    return s // n


def arone_brantner_all_dims(p: int, d: int, target_w: int) -> dict[int, int]:
    """Exact graded homology dimensions {deg: dim H_deg(E(target_w))} via Arone-Brantner Thm. 8.18."""
    dims: dict[int, int] = defaultdict(int)
    mod_step = 2 * (p - 1)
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
            lyndon_cnt = num_lyndon_words(d, n)
            if lyndon_cnt == 0:
                continue
            base_deg = (1 + e) * abs_w + e + a
            if a == 0:
                dims[base_deg] += lyndon_cnt
                continue
            upper_ia = (p - 1) * (1 + e) * abs_w + eps_flag

            # Enumerate sequences (i_a, ..., i_1) satisfying (1), (2), (3)
            def enum_seqs(pos: int, next_val: int | None, cur_sum: int) -> None:
                if pos == 0:
                    dims[base_deg + cur_sum] += lyndon_cnt
                    return
                hi = upper_ia if pos == a else (p * next_val - 1)  # type: ignore[operator]
                for val in range(2, hi + 1):
                    if val % mod_step in (0, 1):
                        enum_seqs(pos - 1, val, cur_sum + val)

            enum_seqs(a, None, 0)
        a += 1
    return {k: v for k, v in dims.items() if v != 0}


def check_euler_contraction_and_neg_control() -> None:
    """Verify d_1 o d_0 = 0 and Cartan formula across all degrees Omega^0, Omega^1, Omega^2."""
    for p in (2, 3, 5):
        for w0 in (p, p + 1, p + 2):
            b0 = [(a, w0 - a) for a in range(w0 + 1)]
            b1 = [(a, w0 - 1 - a, k) for k in (0, 1) for a in range(w0)]
            b2 = [(a, w0 - 2 - a) for a in range(max(0, w0 - 1))]
            i0 = {t: i for i, t in enumerate(b0)}
            i1 = {t: i for i, t in enumerate(b1)}
            i2 = {t: i for i, t in enumerate(b2)}

            d0 = [[0] * len(b1) for _ in range(len(b0))]
            for r, (a, b) in enumerate(b0):
                if a > 0:
                    d0[r][i1[(a - 1, b, 0)]] = a % p
                if b > 0:
                    d0[r][i1[(a, b - 1, 1)]] = b % p

            d1 = [[0] * len(b2) for _ in range(len(b1))]
            for r, (a, b, k) in enumerate(b1):
                if k == 0 and b > 0:
                    d1[r][i2[(a, b - 1)]] = (-b) % p
                elif k == 1 and a > 0:
                    d1[r][i2[(a - 1, b)]] = a % p

            # Verify d1 o d0 == 0
            for r in range(len(b0)):
                for c in range(len(b2)):
                    val = sum(d0[r][m] * d1[m][c] for m in range(len(b1))) % p
                    require(val == 0, f"d1 o d0 != 0 at p={p}, w0={w0}")

            # Build explicit contraction matrices iota1: Omega^1 -> Omega^0, iota2: Omega^2 -> Omega^1
            iota1 = [[0] * len(b0) for _ in range(len(b1))]
            for r, (a, b, k) in enumerate(b1):
                target0 = i0[(a + 1, b)] if k == 0 else i0[(a, b + 1)]
                iota1[r][target0] = 1 % p

            iota2 = [[0] * len(b1) for _ in range(len(b2))]
            for r, (a, b) in enumerate(b2):
                iota2[r][i1[(a + 1, b, 1)]] = 1 % p
                iota2[r][i1[(a, b + 1, 0)]] = (-1) % p

            # Cartan on Omega^0: iota1 o d0 == w0 * id
            for r in range(len(b0)):
                for c in range(len(b0)):
                    val = sum(d0[r][m] * iota1[m][c] for m in range(len(b1))) % p
                    expected = (w0 % p) if r == c else 0
                    require(val == expected, f"Cartan on Omega^0 failed at p={p}, w0={w0}")

            # Cartan on Omega^1: d0 o iota1 + iota2 o d1 == w0 * id
            for r in range(len(b1)):
                for c in range(len(b1)):
                    v1 = sum(iota1[r][m] * d0[m][c] for m in range(len(b0)))
                    v2 = sum(d1[r][m] * iota2[m][c] for m in range(len(b2)))
                    val = (v1 + v2) % p
                    expected = (w0 % p) if r == c else 0
                    require(val == expected, f"Cartan on Omega^1 failed at p={p}, w0={w0}")

            # Cartan on Omega^2: d1 o iota2 == w0 * id
            for r in range(len(b2)):
                for c in range(len(b2)):
                    val = sum(iota2[r][m] * d1[m][c] for m in range(len(b1))) % p
                    expected = (w0 % p) if r == c else 0
                    require(val == expected, f"Cartan on Omega^2 failed at p={p}, w0={w0}")

            rk0 = rank_mod_p(d0, p)
            rk1 = rank_mod_p(d1, p)
            h0 = len(b0) - rk0
            h1 = (len(b1) - rk1) - rk0
            h2 = len(b2) - rk1
            if w0 % p != 0:
                require(h0 == 0 and h1 == 0 and h2 == 0, f"Euler contraction failed at p={p}, w0={w0}")
            else:
                require(h1 > 0, f"Negative control failed: expected H^1_dR != 0 at p={p}, w0={w0}")


def check_delta_ring_cartier_lift() -> None:
    """Programmatically verify phi_1 = dF/p, d^2=0, skew-symmetry, pre-quotient phi_2, and im(d).

    Variables 0:x (wt 1), 1:y (wt 1), 2:u=delta(x) (wt p), 3:v=delta(y) (wt p).
    Derives phi_1(dx), phi_1(dy) symbolically from integer lifts F(x) = x^p + p*u and
    F(y) = y^p + p*v via exact division dF/p over Z, builds Omega^0..Omega^3(2p)
    verifying d_1 o d_0 == 0, d_2 o d_1 == 0, and skew-symmetry of wedge_1_1, checks
    the exact pre-quotient 2-form coefficients of phi_2(dx^dy) and its explicit
    1-form primitive, and tests membership of phi_2 - C^{-1} in im(d) by exact rank
    mod p (with C^{-1}(dx^dy) not in im(d) as negative control).
    """
    for p in (2, 3, 5):
        wts = (1, 1, p, p)
        W = 2 * p

        def weighted_monoms(target_w: int) -> list[tuple[int, int, int, int]]:
            out: list[tuple[int, int, int, int]] = []
            for e2 in range(target_w // p + 1):
                for e3 in range((target_w - p * e2) // p + 1):
                    rem = target_w - p * (e2 + e3)
                    for e0 in range(rem + 1):
                        e1 = rem - e0
                        out.append((e0, e1, e2, e3))
            return out

        # Basis of Omega^0(W), Omega^1(W), Omega^2(W), Omega^3(W)
        b0 = weighted_monoms(W)
        b1: list[tuple[tuple[int, int, int, int], int]] = []
        for var_i in range(4):
            if W >= wts[var_i]:
                for m in weighted_monoms(W - wts[var_i]):
                    b1.append((m, var_i))
        i1 = {item: idx for idx, item in enumerate(b1)}

        b2: list[tuple[tuple[int, int, int, int], tuple[int, int]]] = []
        for a in range(4):
            for b in range(a + 1, 4):
                rem_w = W - wts[a] - wts[b]
                if rem_w >= 0:
                    for m in weighted_monoms(rem_w):
                        b2.append((m, (a, b)))
        i2 = {item: idx for idx, item in enumerate(b2)}

        b3: list[tuple[tuple[int, int, int, int], tuple[int, int, int]]] = []
        for a in range(4):
            for b in range(a + 1, 4):
                for c in range(b + 1, 4):
                    rem_w = W - wts[a] - wts[b] - wts[c]
                    if rem_w >= 0:
                        for m in weighted_monoms(rem_w):
                            b3.append((m, (a, b, c)))
        i3 = {item: idx for idx, item in enumerate(b3)}

        # Exterior product of two 1-forms represented as dict[(monom, var_idx)] -> coeff mod p
        def wedge_1_1(
            f_a: dict[tuple[tuple[int, int, int, int], int], int],
            f_b: dict[tuple[tuple[int, int, int, int], int], int],
        ) -> dict[int, int]:
            out: dict[int, int] = defaultdict(int)
            for (m1, v1), c1 in f_a.items():
                for (m2, v2), c2 in f_b.items():
                    if v1 == v2:
                        continue
                    m = (m1[0] + m2[0], m1[1] + m2[1], m1[2] + m2[2], m1[3] + m2[3])
                    if v1 < v2:
                        col = i2[(m, (v1, v2))]
                        out[col] = (out[col] + c1 * c2) % p
                    else:
                        col = i2[(m, (v2, v1))]
                        out[col] = (out[col] - c1 * c2) % p
            return {k: v for k, v in out.items() if v % p != 0}

        # Verify alternating property (alpha ^ alpha == 0) and skew-symmetry (alpha ^ beta == -(beta ^ alpha))
        zmon = (0, 0, 0, 0)
        for v1 in range(4):
            for v2 in range(4):
                if wts[v1] + wts[v2] > W:
                    continue
                pad = (W - wts[v1] - wts[v2], 0, 0, 0)
                w_ab = wedge_1_1({(pad, v1): 1}, {(zmon, v2): 1})
                if v1 == v2:
                    require(len(w_ab) == 0, f"Wedge diagonal nonzero at p={p}, var={v1}: {w_ab}")
                else:
                    w_ba = wedge_1_1({(zmon, v2): 1}, {(pad, v1): 1})
                    neg_ba = {k: (-v) % p for k, v in w_ba.items() if (-v) % p != 0}
                    require(len(w_ab) == 1 and w_ab == neg_ba, f"Wedge skew-symmetry failed at p={p}, vars={(v1, v2)}")

        # Build d0: Omega^0 -> Omega^1, d1: Omega^1 -> Omega^2, d2: Omega^2 -> Omega^3
        d0_rows: list[dict[int, int]] = []
        for m in b0:
            row: dict[int, int] = defaultdict(int)
            for k in range(4):
                if m[k] % p != 0:
                    dm = list(m)
                    dm[k] -= 1
                    col = i1[((dm[0], dm[1], dm[2], dm[3]), k)]
                    row[col] = (row[col] + m[k]) % p
            d0_rows.append({c: val for c, val in row.items() if val % p != 0})

        d_rows: list[dict[int, int]] = []
        for m, v_idx in b1:
            row = defaultdict(int)
            for k in range(4):
                if m[k] == 0 or k == v_idx:
                    continue
                coeff = m[k] % p
                if coeff == 0:
                    continue
                dm = list(m)
                dm[k] -= 1
                dm_t = (dm[0], dm[1], dm[2], dm[3])
                # d(m d(v_idx)) = sum_k m[k] dm d(k) ^ d(v_idx)
                if k < v_idx:
                    col = i2[(dm_t, (k, v_idx))]
                    row[col] = (row[col] + coeff) % p
                else:
                    col = i2[(dm_t, (v_idx, k))]
                    row[col] = (row[col] - coeff) % p
            d_rows.append({c: val for c, val in row.items() if val % p != 0})

        d2_rows: list[dict[int, int]] = []
        for m, (va, vb) in b2:
            row = defaultdict(int)
            for k in range(4):
                if m[k] == 0 or k == va or k == vb:
                    continue
                coeff = m[k] % p
                if coeff == 0:
                    continue
                dm = list(m)
                dm[k] -= 1
                dm_t = (dm[0], dm[1], dm[2], dm[3])
                if k < va:
                    triple, sgn = (k, va, vb), 1
                elif k < vb:
                    triple, sgn = (va, k, vb), -1
                else:
                    triple, sgn = (va, vb, k), 1
                col = i3[(dm_t, triple)]
                row[col] = (row[col] + sgn * coeff) % p
            d2_rows.append({c: val for c, val in row.items() if val % p != 0})

        # Verify d0 and d2 are nontrivial (positive rank) and d1 o d0 == 0, d2 o d1 == 0 on all basis forms
        require(sparse_rank_mod_p(d0_rows, p) > 0, f"4-var d0 has zero rank at p={p}")
        require(sparse_rank_mod_p(d2_rows, p) > 0, f"4-var d2 has zero rank at p={p}")
        for r0 in d0_rows:
            acc: dict[int, int] = defaultdict(int)
            for c1, v1 in r0.items():
                for c2, v2 in d_rows[c1].items():
                    acc[c2] = (acc[c2] + v1 * v2) % p
            require(all(val == 0 for val in acc.values()), f"4-var d1 o d0 != 0 at p={p}")
        for r1 in d_rows:
            acc = defaultdict(int)
            for c2, v2 in r1.items():
                for c3, v3 in d2_rows[c2].items():
                    acc[c3] = (acc[c3] + v2 * v3) % p
            require(all(val == 0 for val in acc.values()), f"4-var d2 o d1 != 0 at p={p}")

        # Derive phi_1(dx) and phi_1(dy) symbolically from Z-lifts F(x) = x^p + p*u, F(y) = y^p + p*v
        def derive_phi1_from_lift(lift_poly_z: dict[tuple[int, int, int, int], int]) -> dict[tuple[tuple[int, int, int, int], int], int]:
            out: dict[tuple[tuple[int, int, int, int], int], int] = defaultdict(int)
            for m, c_z in lift_poly_z.items():
                for k in range(4):
                    if m[k] == 0:
                        continue
                    deriv_coeff = c_z * m[k]
                    require(deriv_coeff % p == 0, f"dF not divisible by p at p={p}, mon={m}")
                    dm = list(m)
                    dm[k] -= 1
                    key = ((dm[0], dm[1], dm[2], dm[3]), k)
                    out[key] = (out[key] + (deriv_coeff // p)) % p
            return {k: v for k, v in out.items() if v % p != 0}

        fx_lift = {(p, 0, 0, 0): 1, (0, 0, 1, 0): p}  # F(x) = x^p + p u
        fy_lift = {(0, p, 0, 0): 1, (0, 0, 0, 1): p}  # F(y) = y^p + p v
        phi1_dx = derive_phi1_from_lift(fx_lift)
        phi1_dy = derive_phi1_from_lift(fy_lift)
        require(
            phi1_dx == {((p - 1, 0, 0, 0), 0): 1, ((0, 0, 0, 0), 2): 1},
            f"Derived phi_1(dx) sign/coeff mismatch at p={p}: {phi1_dx}",
        )
        require(
            phi1_dy == {((0, p - 1, 0, 0), 1): 1, ((0, 0, 0, 0), 3): 1},
            f"Derived phi_1(dy) sign/coeff mismatch at p={p}: {phi1_dy}",
        )
        phi2_dxdy = wedge_1_1(phi1_dx, phi1_dy)
        cinv_dxdy = {i2[((p - 1, p - 1, 0, 0), (0, 1))]: 1}

        # Explicitly verify apply_d2 is nontrivial on x^{p-1} dy ^ du -> (p-1) x^{p-2} dx ^ dy ^ du
        # and verify closedness (d_2 == 0) of both C^{-1}(dx ^ dy) and phi_2(dx ^ dy)
        def apply_d2(vec2: dict[int, int]) -> dict[int, int]:
            out3: dict[int, int] = defaultdict(int)
            for c2, v2 in vec2.items():
                for c3, v3 in d2_rows[c2].items():
                    out3[c3] = (out3[c3] + v2 * v3) % p
            return {k: v for k, v in out3.items() if v % p != 0}

        probe_nonclosed = {i2[((p - 1, 0, 0, 0), (1, 2))]: 1}
        expected_d2_probe = {i3[((p - 2, 0, 0, 0), (0, 1, 2))]: (p - 1) % p}
        require(
            apply_d2(probe_nonclosed) == expected_d2_probe,
            f"apply_d2 helper trivial/wrong on x^{{p-1}} dy^du at p={p}",
        )
        require(len(apply_d2(cinv_dxdy)) == 0, f"C^{{-1}}(dx^dy) is not closed (d_2 != 0) at p={p}")
        require(len(apply_d2(phi2_dxdy)) == 0, f"phi_2(dx^dy) is not closed (d_2 != 0) at p={p}")

        # Verify exact pre-quotient 2-form coefficients of phi_2(dx ^ dy)
        expected_phi2 = {
            i2[((p - 1, p - 1, 0, 0), (0, 1))]: 1,
            i2[((p - 1, 0, 0, 0), (0, 3))]: 1,
            i2[((0, p - 1, 0, 0), (1, 2))]: (-1) % p,  # y^{p-1} du ^ dy = -y^{p-1} dy ^ du
            i2[((0, 0, 0, 0), (2, 3))]: 1,
        }
        require(phi2_dxdy == expected_phi2, f"Pre-quotient phi_2(dx^dy) mismatch at p={p}: {phi2_dxdy}")

        diff = dict(phi2_dxdy)
        for col, val in cinv_dxdy.items():
            nv = (diff.get(col, 0) - val) % p
            if nv == 0:
                diff.pop(col, None)
            else:
                diff[col] = nv

        # Verify explicit 1-form primitive: d(-v x^{p-1} dx + u y^{p-1} dy + u dv) == phi_2 - C^{-1}
        prim_vec = {
            i1[((p - 1, 0, 0, 1), 0)]: (-1) % p,
            i1[((0, p - 1, 1, 0), 1)]: 1,
            i1[((0, 0, 1, 0), 3)]: 1,
        }
        d_prim: dict[int, int] = defaultdict(int)
        for row_idx, coeff in prim_vec.items():
            for col, val in d_rows[row_idx].items():
                d_prim[col] = (d_prim[col] + coeff * val) % p
        d_prim_clean = {k: v for k, v in d_prim.items() if v % p != 0}
        require(d_prim_clean == diff, f"Explicit primitive check failed at p={p}")

        rk_d = sparse_rank_mod_p(d_rows, p)
        rk_with_diff = sparse_rank_mod_p(d_rows + [diff], p)
        rk_with_cinv = sparse_rank_mod_p(d_rows + [cinv_dxdy], p)
        require(rk_with_diff == rk_d, f"phi_2(dx^dy) - C^{{-1}}(dx^dy) not in im(d) at p={p}")
        require(rk_with_cinv == rk_d + 1, f"Negative control failed: C^{{-1}}(dx^dy) in im(d) at p={p}")


def run_module_3() -> None:
    print("[Module 3] Characteristic-p simplicial LSym^2, connectivity, Arone-Brantner & Cartier...")
    # 3a. Simplicial Dold-Kan check of LSym^2(F_2[k]) for k = 1, 2, 3
    require(compute_lsym2_f2_homology(1, 3) == {0: 0, 1: 0, 2: 0, 3: 0}, "LSym^2(F_2[1]) mismatch")
    require(compute_lsym2_f2_homology(2, 5) == {0: 0, 1: 0, 2: 0, 3: 0, 4: 1, 5: 0}, "LSym^2(F_2[2]) mismatch")
    require(
        compute_lsym2_f2_homology(3, 6) == {0: 0, 1: 0, 2: 0, 3: 0, 4: 0, 5: 1, 6: 1},
        "LSym^2(F_2[3]) mismatch (expected H_5=H_6=F_2)",
    )

    # 3b. Exhaustive verification of Lemma C.1 inductive partition inequality for 2 <= W <= 35
    check_lemma_c1_partitions(35)

    # 3c. Arone-Brantner Lyndon-basis checks: Euler characteristic, sharper (2p-1) lower bound,
    #     full degree-by-degree dictionaries (catching degree-shift mutations), and k=1 Cartier kernel
    for p in (2, 3, 5):
        for d in (2, 3):
            for W in range(1, 17):
                dims_w = arone_brantner_all_dims(p, d, W)
                chi = sum((1 if (deg % 2 == 0) else -1) * cnt for deg, cnt in dims_w.items())
                expected_chi = (1 if ((W - 1) % 2 == 0) else -1) * witt_deviation(W, d)
                require(
                    chi == expected_chi,
                    f"AB Euler characteristic mismatch at p={p}, d={d}, W={W}: got {chi}, exp {expected_chi}",
                )
                k_vp = 0
                w0_rem = W
                while w0_rem % p == 0:
                    w0_rem //= p
                    k_vp += 1
                ab_lb = min((p ** (k_vp - a)) * w0_rem - 1 + (2 * p - 1) * a for a in range(k_vp + 1))
                require(
                    ab_lb >= (2 * p - 1) * k_vp - (p + 1),
                    f"AB linear bound violated at p={p}, W={W}: {ab_lb}",
                )
                if dims_w:
                    require(
                        min(dims_w) >= ab_lb,
                        f"AB connectivity violated at p={p}, d={d}, W={W}: min={min(dims_w)} < {ab_lb}",
                    )

    # Full degree-by-degree reference dictionaries (admissibility boundaries, odd primes, and k=1 kernel)
    require(
        arone_brantner_all_dims(2, 2, 12) == {8: 11, 9: 11, 10: 9, 11: 344},
        "AB full dict mismatch at (2, 2, 12)",
    )
    require(arone_brantner_all_dims(3, 2, 6) == {5: 11}, "AB full dict mismatch at (3, 2, 6)")
    require(arone_brantner_all_dims(5, 2, 10) == {9: 105}, "AB full dict mismatch at (5, 2, 10)")
    require(arone_brantner_all_dims(3, 2, 9) == {7: 2, 8: 58}, "AB full dict mismatch at (3, 2, 9)")
    require(
        arone_brantner_all_dims(5, 2, 15) == {11: 2, 12: 2, 14: 2182},
        "AB full dict mismatch at (5, 2, 15)",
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
        dims_hi = arone_brantner_all_dims(p_hi, 2, w_hi)
        chi_hi = sum((1 if (deg % 2 == 0) else -1) * cnt for deg, cnt in dims_hi.items())
        exp_chi_hi = (1 if ((w_hi - 1) % 2 == 0) else -1) * witt_deviation(w_hi, 2)
        require(chi_hi == exp_chi_hi, f"AB Euler char mismatch at odd-prime a>=2 ({p_hi}, 2, {w_hi})")
        require(dims_hi == exp_dict, f"AB full dict mismatch at odd-prime a>=2 ({p_hi}, 2, {w_hi})")

    e8 = arone_brantner_all_dims(2, 2, 8)
    e9 = arone_brantner_all_dims(2, 2, 9)
    e17 = arone_brantner_all_dims(2, 2, 17)
    e18 = arone_brantner_all_dims(2, 2, 18)
    require(e8 == {6: 3, 7: 33}, f"E(8) at p=2 mismatch: {e8}")
    require(e9 == {8: 56}, f"E(9) at p=2 mismatch: {e9}")
    require(
        e18 == {11: 56, 12: 56, 13: 56, 14: 56, 15: 56, 16: 56, 17: 14588},
        f"E(18) at p=2 mismatch: {e18}",
    )
    require(e17.get(6, 0) == 0 and e17.get(7, 0) == 0, f"E(17) nonvanishing in deg 6..7: {e17}")

    # 3d. Programmatic delta-ring Cartier lift and full Cartan formula across Omega^0, Omega^1, Omega^2
    check_delta_ring_cartier_lift()
    check_euler_contraction_and_neg_control()

    print("  OK: H_5(LSym^2(F_2[3]))=1, Lemma C.1, AB Euler+boundaries+W=18, Cartier im(d), Cartan Omega^0..2.")


# ---------------------------------------------------------------------------
# Module 4: Fat-point semi-free resolution Omega^{<j}_{B/Q} & weight-2 bar
# ---------------------------------------------------------------------------

def verify_fat_point_omega(e: int, j: int, max_w: int) -> None:
    """Compute cohomology of Omega^{<j}_{B/Q} in each weight 0 <= W <= max_w.

    B = Q[t, u] with |t|=0 (wt 1), |u|=-1 (wt e), internal differential d_int(u) = t^e.
    Total differential on Omega^{<j}_{B/Q}:
      D(t) = dt, D(u) = t^e - du, D(du) = e t^{e-1} dt, D(dt) = 0.
    """
    for W in range(max_w + 1):
        bm1 = [(W - e * (k + 1), k) for k in range(j) if W - e * (k + 1) >= 0]
        b0_a = [("A", W - e * k, k) for k in range(j) if W - e * k >= 0]
        b0_b = [("B", W - 1 - e * (k + 1), k) for k in range(j - 1) if W - 1 - e * (k + 1) >= 0]
        b0 = b0_a + b0_b
        bp1 = [(W - 1 - e * k, k) for k in range(j - 1) if W - 1 - e * k >= 0]

        i0 = {item: idx for idx, item in enumerate(b0)}
        ip1 = {item: idx for idx, item in enumerate(bp1)}

        # In total grading: |t|=0, |u|=-1 (odd), |dt|=+1 (odd), |du|=0 (even), dt * u = -u * dt.
        mat_m1 = [[Fraction(0)] * len(b0) for _ in range(len(bm1))]
        for r, (a, k) in enumerate(bm1):
            mat_m1[r][i0[("A", a + e, k)]] += Fraction(1)
            if k + 1 < j:
                mat_m1[r][i0[("A", a, k + 1)]] -= Fraction(1)
            if a > 0 and k < j - 1:
                mat_m1[r][i0[("B", a - 1, k)]] -= Fraction(a)
            if k > 0:
                mat_m1[r][i0[("B", a + e - 1, k - 1)]] -= Fraction(k * e)

        mat_0 = [[Fraction(0)] * len(bp1) for _ in range(len(b0))]
        for r, item in enumerate(b0):
            kind, a, k = item
            if kind == "A":
                if a > 0 and k < j - 1:
                    mat_0[r][ip1[(a - 1, k)]] += Fraction(a)
                if k > 0:
                    mat_0[r][ip1[(a + e - 1, k - 1)]] += Fraction(k * e)
            else:
                mat_0[r][ip1[(a + e, k)]] += Fraction(1)
                if k + 1 < j - 1:
                    mat_0[r][ip1[(a, k + 1)]] -= Fraction(1)

        for r in range(len(bm1)):
            for c in range(len(bp1)):
                val = sum(mat_m1[r][m] * mat_0[m][c] for m in range(len(b0)))
                require(val == 0, f"D^2 != 0 in Omega^{{<{j}}} for e={e}, W={W}")

        rk_m1 = rank_q(mat_m1)
        rk_0 = rank_q(mat_0)
        hm1 = len(bm1) - rk_m1
        h0 = (len(b0) - rk_0) - rk_m1
        hp1 = len(bp1) - rk_0

        require(hm1 == 0, f"H^-1 != 0 for e={e}, j={j}, W={W}: {hm1}")
        require(hp1 == 0, f"H^+1 != 0 for e={e}, j={j}, W={W}: {hp1}")
        expected_h0 = 1 if (W == 0 or (e * (j - 1) + 1 <= W <= e * j - 1)) else 0
        require(h0 == expected_h0, f"H^0 mismatch for e={e}, j={j}, W={W}: got {h0}, exp {expected_h0}")


def verify_weight2_bar_model() -> None:
    """Explicit finite Adams-graded cdga check of B(Q, A^*, Q)^{(2)}.

    A^1 has a contractible degree-0 summand:
      deg 0: Q e_0
      deg 1: Q f_0 + Q f_1 + Q f_2,  with d(e_0) = f_0  (so H^0(A^1)=0, H^1(A^1)=Q^2).
    A^2 has degrees -2..2:
      deg -2: Q a_{-2}
      deg -1: Q a_{-1}
      deg  0: Q a_{0,0} + Q a_{0,1}
      deg  1: Q a_1
      deg  2: Q a_{2,0} + Q a_{2,1}
      with d(a_{-1}) = a_{0,0}, d(a_1) = a_{2,0} (so H^* = (1, 0, 1, 0, 1)).
    Product mu : A^1 x A^1 -> A^2:
      mu(e_0, f_1) = mu(f_1, e_0) = a_1        (deg 0+1=1, symmetric)
      mu(f_0, f_1) = -mu(f_1, f_0) = a_{2,0}   (deg 1+1=2, skew-symmetric; d(mu(e_0,f_1)) = mu(f_0,f_1))
      mu(f_1, f_2) = -mu(f_2, f_1) = a_{2,1}   (nontrivial cup product on H^1(A^1)^{otimes 2} -> H^2(A^2))
    Because (A^1)^0 != 0, (A^1[1])^{otimes 2} reaches coh degrees -2, -1, 0,
    overlapping negative degrees of A^2[1]; mixed terms in d_tot^2 = 0 couple
    the shift, tensor Koszul, and bar signs on the mu-active degrees, while
    explicit entry checks enforce d_{A^2[1]} = -d_{A^2} on all degrees.
    """
    a1_dims = {0: 1, 1: 3}
    # d_A1 : (A^1)^0 -> (A^1)^1 sends e_0 -> f_0
    a1_d = {0: [[Fraction(1), Fraction(0), Fraction(0)]]}

    a2_dims = {-2: 1, -1: 1, 0: 2, 1: 1, 2: 2}
    a2_d = {
        -2: [[Fraction(0)]],
        -1: [[Fraction(1), Fraction(0)]],
        0: [[Fraction(0)], [Fraction(0)]],
        1: [[Fraction(1), Fraction(0)]],
    }

    # Verify d^2 == 0 on A^2 explicitly
    for deg in (-2, -1, 0):
        m1, m2 = a2_d[deg], a2_d[deg + 1]
        for r in range(len(m1)):
            for c in range(len(m2[0])):
                val = sum(m1[r][k] * m2[k][c] for k in range(len(m2)))
                require(val == 0, f"A^2 d^2 != 0 at deg {deg}")

    a2_rk = {deg: rank_q(a2_d[deg]) for deg in (-2, -1, 0, 1)}
    a2_h = {
        -2: a2_dims[-2] - a2_rk[-2],
        -1: (a2_dims[-1] - a2_rk[-1]) - a2_rk[-2],
        0: (a2_dims[0] - a2_rk[0]) - a2_rk[-1],
        1: (a2_dims[1] - a2_rk[1]) - a2_rk[0],
        2: a2_dims[2] - a2_rk[1],
    }
    require(a2_h == {-2: 1, -1: 0, 0: 1, 1: 0, 2: 1}, f"A^2 cohomology mismatch: {a2_h}")

    def mu_a1(p: int, i: int, q: int, j: int) -> dict[int, Fraction]:
        if (p, i, q, j) in ((0, 0, 1, 1), (1, 1, 0, 0)):
            return {0: Fraction(1)}  # a_1 in deg 1
        if (p, i, q, j) == (1, 0, 1, 1):
            return {0: Fraction(1)}  # a_{2,0} in deg 2
        if (p, i, q, j) == (1, 1, 1, 0):
            return {0: Fraction(-1)}
        if (p, i, q, j) == (1, 1, 1, 2):
            return {1: Fraction(1)}  # a_{2,1} in deg 2
        if (p, i, q, j) == (1, 2, 1, 1):
            return {1: Fraction(-1)}
        return {}

    # Explicitly verify graded commutativity and Leibniz rule d(mu(a, b)) = mu(da, b) + (-1)^|a| mu(a, db)
    for p in (0, 1):
        for i in range(a1_dims[p]):
            for q in (0, 1):
                for j in range(a1_dims[q]):
                    ab = mu_a1(p, i, q, j)
                    ba = mu_a1(q, j, p, i)
                    sgn = Fraction(-1) if ((p * q) % 2 == 1) else Fraction(1)
                    for k in set(ab) | set(ba):
                        require(
                            ab.get(k, Fraction(0)) == sgn * ba.get(k, Fraction(0)),
                            f"Graded commutativity failed at {(p, i, q, j)}",
                        )
                    # LHS: d_{A^2}(mu(a, b)) in deg p+q+1
                    lhs: dict[int, Fraction] = defaultdict(Fraction)
                    if (p + q) in a2_d:
                        for k, coeff in ab.items():
                            for c_out, dval in enumerate(a2_d[p + q][k]):
                                if dval != 0:
                                    lhs[c_out] += coeff * dval
                    # RHS: mu(da, b) + (-1)^p mu(a, db)
                    rhs: dict[int, Fraction] = defaultdict(Fraction)
                    if p in a1_d:
                        for c_i, dval in enumerate(a1_d[p][i]):
                            if dval != 0:
                                for k, coeff in mu_a1(p + 1, c_i, q, j).items():
                                    rhs[k] += dval * coeff
                    if q in a1_d:
                        psgn = Fraction(-1) if (p % 2 == 1) else Fraction(1)
                        for c_j, dval in enumerate(a1_d[q][j]):
                            if dval != 0:
                                for k, coeff in mu_a1(p, i, q + 1, c_j).items():
                                    rhs[k] += psgn * dval * coeff
                    for k in set(lhs) | set(rhs):
                        require(
                            lhs.get(k, Fraction(0)) == rhs.get(k, Fraction(0)),
                            f"Leibniz rule failed at {(p, i, q, j)}",
                        )

    # Build total complex B^{(2)} = A^2[1] (+) (A^1[1] tensor A^1[1]) in degrees m in {-3..+1}
    # Shift convention: (X[1])^m = X^{m+1}, d_{X[1]} = -d_X.
    # On bar length 2: |s a| = |a| - 1, d_int(s a | s b) = (-s da | s b) + (-1)^{|a|-1} (s a | -s db),
    # and d_bar(s a | s b) = (-1)^{|a|} s(mu(a, b)) (check: d_{A^2[1]}(d_bar(sa|sb)) + d_bar(d_int(sa|sb)) = 0).
    bar_bases: dict[int, list[tuple]] = {}
    bar_idx: dict[int, dict[tuple, int]] = {}
    for m in range(-3, 2):
        items: list[tuple] = []
        if (m + 1) in a2_dims:
            for r in range(a2_dims[m + 1]):
                items.append(("A2", m + 1, r))
        for p in (0, 1):
            q = (m + 2) - p
            if q in a1_dims:
                for i in range(a1_dims[p]):
                    for j in range(a1_dims[q]):
                        items.append(("BAR", p, i, q, j))
        bar_bases[m] = items
        bar_idx[m] = {it: idx for idx, it in enumerate(items)}

    bar_mats: dict[int, list[list[Fraction]]] = {}
    for m in range(-3, 1):
        rows = [[Fraction(0)] * len(bar_bases[m + 1]) for _ in range(len(bar_bases[m]))]
        for r, item in enumerate(bar_bases[m]):
            if item[0] == "A2":
                _, deg_a2, idx_a2 = item
                if deg_a2 in a2_d:
                    for c_a2, val in enumerate(a2_d[deg_a2][idx_a2]):
                        if val != 0:
                            rows[r][bar_idx[m + 1][("A2", deg_a2 + 1, c_a2)]] -= val
            else:
                _, p, i, q, j = item
                if p in a1_d:
                    for c_i, val in enumerate(a1_d[p][i]):
                        if val != 0:
                            rows[r][bar_idx[m + 1][("BAR", p + 1, c_i, q, j)]] -= val
                if q in a1_d:
                    sgn = Fraction(-1) if ((p - 1) % 2 == 1) else Fraction(1)
                    for c_j, val in enumerate(a1_d[q][j]):
                        if val != 0:
                            rows[r][bar_idx[m + 1][("BAR", p, i, q + 1, c_j)]] -= sgn * val
                sgn_mu = Fraction(-1) if (p % 2 == 1) else Fraction(1)
                for c_a2, val in mu_a1(p, i, q, j).items():
                    rows[r][bar_idx[m + 1][("A2", p + q, c_a2)]] += sgn_mu * val
        bar_mats[m] = rows

    # Verify fixed shift & bar-differential sign conventions explicitly:
    # d_{A^2[1]} = -d_{A^2} on every nonzero differential of A^2 (including uncoupled deg -1 -> 0)
    for deg_a2, mat_a2 in a2_d.items():
        m_sh = deg_a2 - 1
        for idx_r, row_a2 in enumerate(mat_a2):
            for idx_c, val_a2 in enumerate(row_a2):
                if val_a2 != 0:
                    require(
                        bar_mats[m_sh][bar_idx[m_sh][("A2", deg_a2, idx_r)]][bar_idx[m_sh + 1][("A2", deg_a2 + 1, idx_c)]]
                        == -val_a2,
                        f"Shift sign d_{{A^2[1]}} = -d_{{A^2}} violated at deg {deg_a2}",
                    )
    require(
        bar_mats[-1][bar_idx[-1][("BAR", 0, 0, 1, 1)]][bar_idx[0][("A2", 1, 0)]] == Fraction(1),
        "Fixed bar sign d_bar(s e_0 | s f_1) != +s(a_1)",
    )
    require(
        bar_mats[0][bar_idx[0][("BAR", 1, 0, 1, 1)]][bar_idx[1][("A2", 2, 0)]] == Fraction(-1),
        "Fixed bar sign d_bar(s f_0 | s f_1) != -s(a_{2,0})",
    )

    # Verify d_tot^2 == 0 across all degrees -3..0 (checks compatibility of coupled shift, tensor, and bar signs)
    for m in range(-3, 0):
        for r in range(len(bar_bases[m])):
            for c in range(len(bar_bases[m + 2])):
                val = sum(bar_mats[m][r][k] * bar_mats[m + 1][k][c] for k in range(len(bar_bases[m + 1])))
                require(val == 0, f"Bar total d^2 != 0 at deg {m}")

    bar_rk = {m: rank_q(bar_mats[m]) for m in range(-3, 1)}
    bar_rk[-4] = 0
    bar_rk[1] = 0
    bar_h = {m: (len(bar_bases[m]) - bar_rk[m]) - bar_rk[m - 1] for m in range(-3, 2)}

    # Check H^{i-1}(B^{(2)}) == H^i(A^2) for i in {-2, -1, 0} AND check that the inclusion A^2[1] -> B^{(2)}
    # induces an isomorphism on both H^{-3}(B^{(2)}) (via a_{-2}) and H^{-1}(B^{(2)}) (via a_{0,1}):
    for i in (-2, -1, 0):
        m = i - 1
        require(bar_h[m] == a2_h[i], f"Bar cohomology mismatch at i={i}: {bar_h[m]} != {a2_h[i]}")

    # Explicitly verify that a_{-2} (m=-3) is a nonzero cocycle (and degree -4 is empty, so non-coboundary)
    # and that a_{0,1} (m=-1) is a cocycle outside im(d_tot : B^{-2} -> B^{-1}):
    row_am2 = bar_mats[-3][bar_idx[-3][("A2", -2, 0)]]
    require(all(v == 0 for v in row_am2), "a_{-2} failed to be a cocycle in B^{-3}")
    row_a01 = bar_mats[-1][bar_idx[-1][("A2", 0, 1)]]
    require(all(v == 0 for v in row_a01), "a_{0,1} failed to be a cocycle in B^{-1}")
    vec_a01 = [Fraction(0)] * len(bar_bases[-1])
    vec_a01[bar_idx[-1][("A2", 0, 1)]] = Fraction(1)
    require(
        rank_q(bar_mats[-2] + [vec_a01]) == bar_rk[-2] + 1,
        "Length-1 inclusion failed to be injective on H^{-1}(B^{(2)})",
    )

    # Check mu-dependent cohomology in degrees 0 and 1:
    # H^1(A^1)^{otimes 2} has dim 4 (span of f_1|f_1, f_1|f_2, f_2|f_1, f_2|f_2),
    # mu_* maps onto H^2(A^2) = Q[a_{2,1}] with rank 1 => H^0(B^{(2)}) = 3, H^1(B^{(2)}) = 0
    # (mutating mu -> 0 would give H^0 = 4, H^1 = 1 and fail).
    require(bar_h[0] == 3 and bar_h[1] == 0, f"Expected mu-dependent H^0=3, H^1=0, got {bar_h}")


def run_module_4() -> None:
    print("[Module 4] Fat-point semi-free Omega^{<j} & weight-2 bar cohomology...")
    for e in (2, 3, 4):
        for j in (1, 2, 3):
            verify_fat_point_omega(e, j, max_w=e * j + 3)
    verify_weight2_bar_model()
    print("  OK: Omega^{<j}_{B/Q} cohomology matches for e in {2,3,4}, j in {1,2,3}; bar weight-2.")


def main() -> None:
    run_module_1()
    run_module_2()
    run_module_3()
    run_module_4()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
