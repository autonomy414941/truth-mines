#!/usr/bin/env python3
"""Exact finite-model verifier for Krajicek Lemma 4.4 query-retention and Lemma 5.1 error bounds.

Verifies on small exact models (without bare `assert` statements so `python3 -O` runs all checks):
1. Conditional matched-fiber double-counting identity on `PhpRestriction n m` and tightness of the
   labeling-universal actual Lemma 5.1 error lower bound
   `((n - m) / n) * (1 - m * (m + 1) / (n * (n - 1)))` on `readOnceColumnTree`.
2. All-characteristic 4-hole `selectiveDegreeTwoPhpDesign` (`p in {2, 3, 5}`) vanishing on `V(n, 2)^rho`
   while witnessing `(phpHoleSum h0, phpHoleSum h1)` as a genuine conflict pair (even in char 2 where
   the symmetric design cancels `C(5, 2) = 10 = 0 mod 2`), plus tight `n - 3 <= q^{e'}` unprunability.
3. Literal unpadded Lemma 4.4 binary-search tree `lemmaFourHoleSumTree` (depth `2k + 1`) and
   single-query shifted bisection tree `compressedLemmaFourHoleSumTree` (depth `k + 1`, within an
   additive constant of `n - 3 <= q^e` at `q = 2`):
   - degree-<= 2 queries, 100% Lemma 4.4 conflict-to-live-variable correctness, and exact leaf
     equivalence on pure and affine-mixture designs (`v_1 != 0`);
   - exhaustive transcript enumeration of actual restricted query polynomials `(g_t)^rho` and path
     equations `(g_t)^rho - P_t` on nontrivial scalar-collapse instances at `(n = 6, m = 4, d = 2)`
     (including witness `rho(0) = 0, rho(1) = 1` where both holes `0, 1` are matched), confirming
     syntactic scalar collapse and a unique (`== 1`) consistent path in each tree;
   - exact `GF(p)` RREF evaluation of `1 not in Span(V(n, d)^rho union A(P)^rho)` (`krajicekChiEvent`)
     across all restrictions at `(n = 5, m = 4, d = 2)`, `(n = 6, m = 4, d = 2)` (`p in {2, 3}`),
     and the sub-unit global Equation (3) regime `(n = 5, m = 2, d = 1)` (`p = 2`, where
     `1 / 2^(k + 1) + 2m / n = 69 / 80 < 1`).
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import itertools
import json
import sys


def enumerate_php_restrictions(n: int, m: int) -> list[tuple[int | None, ...]]:
    k = n - m
    out: list[tuple[int | None, ...]] = []
    for dom in itertools.combinations(range(n + 1), k):
        for holes in itertools.permutations(range(n), k):
            arr: list[int | None] = [None] * (n + 1)
            for p_idx, h_idx in zip(dom, holes):
                arr[p_idx] = h_idx
            out.append(tuple(arr))
    return out


def live_pigeons(n: int, rho: tuple[int | None, ...]) -> set[int]:
    return {i for i in range(n + 1) if rho[i] is None}


def live_holes(n: int, rho: tuple[int | None, ...]) -> set[int]:
    used = {h for h in rho if h is not None}
    return {j for j in range(n) if j not in used}


def eval_selective_design_monomial(
    d_set: set[int],
    i0: int,
    i1: int,
    h0: int,
    h1: int,
    h2: int,
    h3: int,
    mon: tuple[tuple[int, int], ...],
    p: int,
    use_symmetric_three_hole: bool = False,
) -> int:
    """Evaluates `selectiveDegreeTwoPhpDesign` (or symmetric 3-hole control) on a live monomial."""
    if len(mon) == 0:
        return 1 % p
    if len(mon) == 1:
        i, j = mon[0]
        return 1 % p if (i in d_set and j == h0) else 0
    if len(mon) == 2:
        (a1, b1), (a2, b2) = mon
        if (a1, b1) == (a2, b2):
            return 1 % p if (a1 in d_set and b1 == h0) else 0
        if a1 == a2:
            return 0
        if a1 > a2:
            a1, b1, a2, b2 = a2, b2, a1, b1
        if not (a1 in d_set and a2 in d_set):
            return 0
        if use_symmetric_three_hole:
            ha, hb, hc = h0, h1, h2
        else:
            ha, hb, hc = (h0, h1, h2) if (a1 == i0 and a2 == i1) else (h0, h2, h3)
        val = 0
        if b1 == ha and b2 == hc:
            val += 1
        if b1 == hb and b2 == ha:
            val += 1
        if b1 == hb and b2 == hc:
            val -= 1
        return val % p
    raise RuntimeError(f"unexpected degree {len(mon)}")


def verify_matched_fiber_and_labeling_universal_error(
    adversarial_drop_conditional_factor: bool = False,
) -> dict[str, object]:
    """Verifies exact matched-fiber double counting and tight labeling-universal error lower bound."""
    checked_configs = 0
    for n, m in [(4, 2), (4, 3), (5, 2), (5, 3)]:
        restrictions = enumerate_php_restrictions(n, m)
        total_r = len(restrictions)
        if total_r == 0:
            raise RuntimeError("expected nonempty restrictions")

        for i_star in range(n + 1):
            for j0 in range(n):
                fiber = [rho for rho in restrictions if rho[i_star] == j0]
                if len(fiber) * (n + 1) * n != total_r * (n - m):
                    raise RuntimeError("matched fiber size mismatch")
                for p_star in range(n + 1):
                    for h_star in range(n):
                        hits = sum(
                            1
                            for rho in fiber
                            if p_star in live_pigeons(n, rho) and h_star in live_holes(n, rho)
                        )
                        if p_star == i_star or h_star == j0:
                            if hits != 0:
                                raise RuntimeError("expected 0 hits on matched pigeon or hole")
                        else:
                            if hits * n * (n - 1) != len(fiber) * m * (m + 1):
                                raise RuntimeError("conditional matched-fiber identity failed")

        j0 = 0

        def optimal_lab(transcript: tuple[int, ...]) -> tuple[int, int]:
            ones = [idx for idx, v in enumerate(transcript) if v == 1]
            i_star = ones[0] if len(ones) == 1 else 0
            p_choice = 1 if i_star == 0 else 0
            h_choice = 1
            return (p_choice, h_choice)

        dead_errors = 0
        for rho in restrictions:
            if j0 not in live_holes(n, rho):
                transcript = tuple(1 if rho[i] == j0 else 0 for i in range(n + 1))
                p_out, h_out = optimal_lab(transcript)
                if not (p_out in live_pigeons(n, rho) and h_out in live_holes(n, rho)):
                    dead_errors += 1

        actual_dead_err_frac = Fraction(dead_errors, total_r)
        claimed_bound = (
            Fraction(n - m, n)
            if adversarial_drop_conditional_factor
            else Fraction(n - m, n) * (1 - Fraction(m * (m + 1), n * (n - 1)))
        )
        if actual_dead_err_frac < claimed_bound:
            raise RuntimeError(
                f"actual error {actual_dead_err_frac} < claimed bound {claimed_bound} at (n={n}, m={m})"
            )
        if not adversarial_drop_conditional_factor and actual_dead_err_frac != claimed_bound:
            raise RuntimeError("expected tight equality on dead-hole contribution under optimal_lab")
        checked_configs += 1

    return {"checked_configs": checked_configs, "tight_equality_on_dead_hole": True}


def verify_selective_design_and_unprunability(
    adversarial_use_symmetric_design_in_char_two: bool = False,
    adversarial_underprune_leaves: bool = False,
) -> dict[str, object]:
    """Verifies 4-hole `selectiveDegreeTwoPhpDesign` PC vanishing, conflict-pair witness, and `n - 3 <= q^e`."""
    checked_designs = 0
    for p in [2, 3, 5]:
        for n in [4, 5]:
            restrictions = enumerate_php_restrictions(n, 4)
            for rho in restrictions[:12]:
                d_set = live_pigeons(n, rho)
                r_list = sorted(live_holes(n, rho))
                if len(r_list) != 4 or len(d_set) != 5:
                    raise RuntimeError("invalid Res(n, 2) cardinalities")
                h0, h1, h2, h3 = r_list
                d_list = sorted(d_set)
                i0, i1 = d_list[0], d_list[1]
                use_sym = adversarial_use_symmetric_design_in_char_two and (p == 2)

                def L(mon: tuple[tuple[int, int], ...]) -> int:
                    return eval_selective_design_monomial(
                        d_set, i0, i1, h0, h1, h2, h3, mon, p, use_symmetric_three_hole=use_sym
                    )

                if L(()) != 1:
                    raise RuntimeError("L(1) != 1")
                for i in d_list:
                    for j in r_list:
                        if (L(((i, j), (i, j))) - L(((i, j),))) % p != 0:
                            raise RuntimeError("Boolean axiom failed")
                for a_idx, a in enumerate(d_list):
                    for b in d_list[a_idx + 1 :]:
                        for j in r_list:
                            if L(((a, j), (b, j))) != 0:
                                raise RuntimeError("pigeon collision failed")
                for i in d_list:
                    for a_idx, ja in enumerate(r_list):
                        for jb in r_list[a_idx + 1 :]:
                            if L(((i, ja), (i, jb))) != 0:
                                raise RuntimeError("hole collision failed")
                for i in d_list:
                    tot = (L(()) - sum(L(((i, j),)) for j in r_list)) % p
                    if tot != 0:
                        raise RuntimeError("totality failed")
                    for ip in d_list:
                        for jp in r_list:
                            xtot = (
                                L(((ip, jp),))
                                - sum(L(((ip, jp), (i, j))) for j in r_list)
                            ) % p
                            if xtot != 0:
                                raise RuntimeError("degree-2 multiplied totality failed")

                lg0 = sum(L(((i, h0),)) for i in d_list) % p
                lg1 = sum(L(((i, h1),)) for i in d_list) % p
                lg01 = sum(L(((a, h0), (b, h1))) for a in d_list for b in d_list) % p
                if (lg0 * lg1) % p == lg01:
                    raise RuntimeError(
                        f"failed to witness conflict pair at p={p}, n={n}: lg0*lg1={(lg0*lg1)%p}, lg01={lg01}"
                    )
                checked_designs += 1

    for n in [4, 5, 6]:
        min_needed = (n - 4) if adversarial_underprune_leaves else (n - 3)
        if min_needed < 0:
            min_needed = 0
        chosen_pigeons = set(range(min_needed))
        for five_set in itertools.combinations(range(n + 1), 5):
            if chosen_pigeons.isdisjoint(five_set):
                raise RuntimeError(f"leaf pigeon set of size {min_needed} missed 5-subset {five_set}")

    return {"checked_designs": checked_designs, "unprunable_leaf_lower_bound_verified": True}


class CanonicalRestrictedPcQuotient:
    """Exact GF(p) RREF quotient modulo `V(n, d)^rho` on `(m + 1) * m` live variables.

    Includes all degree-<=2 monomials (including squares `X_u^2`) so syntactic degree-<=2 queries
    are represented faithfully; for `d >= 2`, `V(n, d)^rho` contains `X_u^2 - X_u`, collisions, and
    degree-<=2 multiplied pigeon-totality generators, while for `d = 1`, `V(n, 1)^rho` is spanned
    solely by the degree-1 pigeon-totality polynomials `1 - sum_{j in R^rho} X_{i, j}`.
    """

    def __init__(self, m: int, d: int, p: int) -> None:
        if d not in (1, 2):
            raise RuntimeError(f"unsupported PC degree d={d}")
        self.m = m
        self.d = d
        self.p = p
        self.num_vars = (m + 1) * m
        self.pair_idx: dict[tuple[int, int], int] = {}
        nxt = 1 + self.num_vars
        for u in range(self.num_vars):
            for v in range(u, self.num_vars):
                self.pair_idx[(u, v)] = nxt
                nxt += 1
        self.num_cols = nxt

        rows: list[list[int]] = []
        # Degree-1 pigeon totality: 1 - sum_{j in 0..m-1} X_{i, j}
        for i in range(m + 1):
            r = [0] * self.num_cols
            r[0] = 1
            for j in range(m):
                c = self.mon_col(i * m + j)
                r[c] = (r[c] - 1) % p
            rows.append(r)

        if d >= 2:
            # Boolean axioms: X_u^2 - X_u
            for u in range(self.num_vars):
                r = [0] * self.num_cols
                r[self.mon_col(u, u)] = 1
                r[self.mon_col(u)] = (-1) % p
                rows.append(r)
            # Pigeon collisions: X_{i1, j} * X_{i2, j}
            for i1 in range(m + 1):
                for i2 in range(i1 + 1, m + 1):
                    for j in range(m):
                        r = [0] * self.num_cols
                        r[self.mon_col(i1 * m + j, i2 * m + j)] = 1
                        rows.append(r)
            # Hole collisions: X_{i, j1} * X_{i, j2}
            for i in range(m + 1):
                for j1 in range(m):
                    for j2 in range(j1 + 1, m):
                        r = [0] * self.num_cols
                        r[self.mon_col(i * m + j1, i * m + j2)] = 1
                        rows.append(r)
            # Multiplied pigeon totality: X_u * (1 - sum_j X_{i, j})
            for i in range(m + 1):
                for u in range(self.num_vars):
                    r = [0] * self.num_cols
                    r[self.mon_col(u)] = (r[self.mon_col(u)] + 1) % p
                    for j in range(m):
                        c = self.mon_col(u, i * m + j)
                        r[c] = (r[c] - 1) % p
                    rows.append(r)

        pivots: dict[int, list[int]] = {}
        for r in rows:
            for col in range(self.num_cols - 1, -1, -1):
                val = r[col] % p
                if val != 0:
                    if col in pivots:
                        piv = pivots[col]
                        for c in range(col, -1, -1):
                            if piv[c]:
                                r[c] = (r[c] - val * piv[c]) % p
                    else:
                        inv = 1 if val == 1 else pow(val, -1, p)
                        for c in range(col, -1, -1):
                            r[c] = (r[c] * inv) % p
                        pivots[col] = r
                        break

        if 0 in pivots:
            raise RuntimeError(f"1 unexpectedly lies in V(n, {d})^rho for m={m}, p={p}")

        for col in sorted(pivots.keys()):
            piv = pivots[col]
            for hi_col, hi_row in pivots.items():
                if hi_col > col and hi_row[col] != 0:
                    factor = hi_row[col]
                    for c in range(col, -1, -1):
                        if piv[c]:
                            hi_row[c] = (hi_row[c] - factor * piv[c]) % p

        self.free_cols = [c for c in range(self.num_cols) if c not in pivots]
        if not self.free_cols or self.free_cols[0] != 0:
            raise RuntimeError("expected constant column 0 to be free_cols[0]")
        self.num_free = len(self.free_cols)
        free_pos = {fc: idx for idx, fc in enumerate(self.free_cols)}

        self.col_to_free: list[tuple[int, ...]] = []
        for col in range(self.num_cols):
            vec = [0] * self.num_free
            if col in pivots:
                piv = pivots[col]
                for idx, fc in enumerate(self.free_cols):
                    if fc < col and piv[fc]:
                        vec[idx] = (-piv[fc]) % p
            else:
                vec[free_pos[col]] = 1
            self.col_to_free.append(tuple(vec))

    def mon_col(self, u: int, v: int | None = None) -> int:
        if v is None:
            return 1 + u
        if u > v:
            u, v = v, u
        return self.pair_idx[(u, v)]

    def project_sparse_poly(self, poly_dict: dict[int, int]) -> list[int]:
        p = self.p
        out = [0] * self.num_free
        for col, coeff in poly_dict.items():
            c = coeff % p
            if c:
                proj = self.col_to_free[col]
                for idx, pv in enumerate(proj):
                    if pv:
                        out[idx] = (out[idx] + c * pv) % p
        return out

    def add_equation(
        self,
        ext_pivs: dict[int, tuple[int, ...]],
        q_proj: list[int],
        ans: int,
    ) -> dict[int, tuple[int, ...]] | None:
        """Adds `q_proj - ans * 1 = 0`; returns `None` iff `1 in Span(V(n, d)^rho union A)`."""
        p = self.p
        r = list(q_proj)
        r[0] = (r[0] - ans) % p
        for col in range(self.num_free - 1, -1, -1):
            val = r[col] % p
            if val != 0:
                if col == 0:
                    return None
                if col in ext_pivs:
                    piv = ext_pivs[col]
                    for c in range(col, -1, -1):
                        if piv[c]:
                            r[c] = (r[c] - val * piv[c]) % p
                else:
                    inv = 1 if val == 1 else pow(val, -1, p)
                    for c in range(col, -1, -1):
                        r[c] = (r[c] * inv) % p
                    new_pivs = dict(ext_pivs)
                    new_pivs[col] = tuple(r)
                    return new_pivs
        return ext_pivs


def restrict_linear_sum(
    rho: tuple[int | None, ...],
    d_map: dict[int, int],
    r_map: dict[int, int],
    m: int,
    vars_list: list[tuple[int, int]],
    p: int,
) -> dict[int, int]:
    """Computes syntactic restriction `(sum_{(i, j)} x_{i, j})^rho` over live indeterminates."""
    poly: dict[int, int] = {}
    for i, j in vars_list:
        if rho[i] == j:
            poly[0] = (poly.get(0, 0) + 1) % p
        elif i in d_map and j in r_map:
            u = d_map[i] * m + r_map[j]
            poly[1 + u] = (poly.get(1 + u, 0) + 1) % p
    return {col: coeff for col, coeff in poly.items() if coeff != 0}


def mul_syntactic_linear_polys(
    quot: CanonicalRestrictedPcQuotient,
    p1: dict[int, int],
    p2: dict[int, int],
) -> dict[int, int]:
    """Syntactic polynomial multiplication `(p1 * p2)` without collapsing `X_u^2`."""
    p = quot.p
    out: dict[int, int] = {}
    for c1, v1 in p1.items():
        for c2, v2 in p2.items():
            prod = (v1 * v2) % p
            if not prod:
                continue
            if c1 == 0:
                col = c2
            elif c2 == 0:
                col = c1
            else:
                col = quot.mon_col(c1 - 1, c2 - 1)
            out[col] = (out.get(col, 0) + prod) % p
    return {col: coeff for col, coeff in out.items() if coeff != 0}


def is_syntactic_scalar_poly(poly: dict[int, int]) -> bool:
    return all(col == 0 for col in poly.keys())


def evaluate_transcript_queries_and_survival(
    quot: CanonicalRestrictedPcQuotient,
    n: int,
    rho: tuple[int | None, ...],
    j0: int,
    j1: int,
    k: int,
    transcript: tuple[int, ...],
    compressed: bool,
) -> tuple[tuple[int, int], bool, bool, bool]:
    """Evaluates actual restricted path queries and path equations along one explicit transcript `P`.

    Returns `(leaf_label, all_queries_syntactic_scalar, scalar_equations_zero, survives_pc_span)`.
    """
    p = quot.p
    m = quot.m
    d_set = sorted(live_pigeons(n, rho))
    r_set = sorted(live_holes(n, rho))
    d_map = {i: idx for idx, i in enumerate(d_set)}
    r_map = {j: idx for idx, j in enumerate(r_set)}

    s1_poly = restrict_linear_sum(rho, d_map, r_map, m, [(i, j1) for i in range(n + 1)], p)
    queries: list[tuple[dict[int, int], int]] = []
    v1 = transcript[0]
    queries.append((s1_poly, v1))

    lo, hi = 0, n + 1
    if compressed:
        if len(transcript) != k + 1:
            raise RuntimeError("invalid compressed transcript length")
        for r_idx in range(k):
            mid = (lo + hi) // 2
            u_poly = restrict_linear_sum(rho, d_map, r_map, m, [(i, j0) for i in range(lo, mid)], p)
            s1_shift = dict(s1_poly)
            s1_shift[0] = (s1_shift.get(0, 0) - v1) % p
            if s1_shift[0] == 0:
                del s1_shift[0]
            q_poly = mul_syntactic_linear_polys(quot, u_poly, s1_shift)
            a_diff = transcript[1 + r_idx]
            queries.append((q_poly, a_diff))
            if a_diff % p != 0 and lo < mid:
                hi = mid
            else:
                lo = mid
    else:
        if len(transcript) != 2 * k + 1:
            raise RuntimeError("invalid uncompressed transcript length")
        for r_idx in range(k):
            mid = (lo + hi) // 2
            u_poly = restrict_linear_sum(rho, d_map, r_map, m, [(i, j0) for i in range(lo, mid)], p)
            prod_poly = mul_syntactic_linear_polys(quot, u_poly, s1_poly)
            a_u = transcript[1 + 2 * r_idx]
            a_prod = transcript[2 + 2 * r_idx]
            queries.append((u_poly, a_u))
            queries.append((prod_poly, a_prod))
            if (a_prod - a_u * v1) % p != 0 and lo < mid:
                hi = mid
            else:
                lo = mid

    all_scalar = all(is_syntactic_scalar_poly(q_poly) for q_poly, _ in queries)
    scalar_eqs_zero = all(
        is_syntactic_scalar_poly(q_poly) and (q_poly.get(0, 0) - ans) % p == 0
        for q_poly, ans in queries
    )

    ext_pivs: dict[int, tuple[int, ...]] | None = {}
    for q_poly, ans in queries:
        if ext_pivs is not None:
            q_proj = quot.project_sparse_poly(q_poly)
            ext_pivs = quot.add_equation(ext_pivs, q_proj, ans)
    survives_pc_span = ext_pivs is not None

    return (lo, j0), all_scalar, scalar_eqs_zero, survives_pc_span


def count_surviving_paths_exact_dfs(
    quot: CanonicalRestrictedPcQuotient,
    n: int,
    rho: tuple[int | None, ...],
    j0: int,
    j1: int,
    k: int,
    compressed: bool,
    adversarial_count_all_paths_surviving: bool = False,
) -> tuple[int, int, bool]:
    """Counts exact surviving transcripts and `chi(P, rho) = 1` transcripts via `V(n, d)^rho` RREF."""
    p = quot.p
    m = quot.m
    depth = (k + 1) if compressed else (2 * k + 1)
    d_set = sorted(live_pigeons(n, rho))
    r_set = sorted(live_holes(n, rho))
    d_map = {i: idx for idx, i in enumerate(d_set)}
    r_map = {j: idx for idx, j in enumerate(r_set)}

    if adversarial_count_all_paths_surviving:
        # Adversarial mode counting every transcript as surviving regardless of path equations.
        err_count = 0
        for tr in itertools.product(range(p), repeat=depth):
            (leaf_i, leaf_j), _, _, _ = evaluate_transcript_queries_and_survival(
                quot, n, rho, j0, j1, k, tr, compressed
            )
            if not (leaf_i in d_map and leaf_j in r_map):
                err_count += 1
        return p**depth, err_count, True

    s1_poly = restrict_linear_sum(rho, d_map, r_map, m, [(i, j1) for i in range(n + 1)], p)
    surviving_all = 0
    surviving_chi = 0
    all_queries_scalar = is_syntactic_scalar_poly(s1_poly)

    def bisect_dfs(step: int, lo: int, hi: int, v1: int, ext_pivs: dict[int, tuple[int, ...]]) -> None:
        nonlocal surviving_all, surviving_chi, all_queries_scalar
        if step == 0:
            surviving_all += 1
            if not (lo in d_map and j0 in r_map):
                surviving_chi += 1
            return
        mid = (lo + hi) // 2
        u_poly = restrict_linear_sum(rho, d_map, r_map, m, [(i, j0) for i in range(lo, mid)], p)
        if compressed:
            s1_shift = dict(s1_poly)
            s1_shift[0] = (s1_shift.get(0, 0) - v1) % p
            if s1_shift[0] == 0:
                del s1_shift[0]
            q_poly = mul_syntactic_linear_polys(quot, u_poly, s1_shift)
            if not is_syntactic_scalar_poly(q_poly):
                all_queries_scalar = False
            q_proj = quot.project_sparse_poly(q_poly)
            for a_diff in range(p):
                nxt_pivs = quot.add_equation(ext_pivs, q_proj, a_diff)
                if nxt_pivs is not None:
                    if a_diff != 0 and lo < mid:
                        bisect_dfs(step - 1, lo, mid, v1, nxt_pivs)
                    else:
                        bisect_dfs(step - 1, mid, hi, v1, nxt_pivs)
        else:
            if not is_syntactic_scalar_poly(u_poly):
                all_queries_scalar = False
            u_proj = quot.project_sparse_poly(u_poly)
            prod_poly = mul_syntactic_linear_polys(quot, u_poly, s1_poly)
            if not is_syntactic_scalar_poly(prod_poly):
                all_queries_scalar = False
            prod_proj = quot.project_sparse_poly(prod_poly)
            for a_u in range(p):
                pivs1 = quot.add_equation(ext_pivs, u_proj, a_u)
                if pivs1 is None:
                    continue
                for a_prod in range(p):
                    pivs2 = quot.add_equation(pivs1, prod_proj, a_prod)
                    if pivs2 is None:
                        continue
                    if (a_prod - a_u * v1) % p != 0 and lo < mid:
                        bisect_dfs(step - 1, lo, mid, v1, pivs2)
                    else:
                        bisect_dfs(step - 1, mid, hi, v1, pivs2)

    s1_proj = quot.project_sparse_poly(s1_poly)
    for v1 in range(p):
        pivs0 = quot.add_equation({}, s1_proj, v1)
        if pivs0 is not None:
            bisect_dfs(k, 0, n + 1, v1, pivs0)

    return surviving_all, surviving_chi, all_queries_scalar


def run_lemma_four_binary_search(
    n: int,
    k: int,
    p: int,
    eval_prefix_fn,
) -> tuple[int, int]:
    """Simulates `lemmaFourHoleSumTree` on an oracle `eval_prefix_fn(lo, hi, mul_g1)`."""
    v1 = eval_prefix_fn(None, None, True)
    lo, hi = 0, n + 1
    for _ in range(k):
        mid = (lo + hi) // 2
        a_u = eval_prefix_fn(lo, mid, False)
        a_prod = eval_prefix_fn(lo, mid, True)
        if (a_prod - a_u * v1) % p != 0 and lo < mid:
            hi = mid
        else:
            lo = mid
    return (lo, 0)


def run_compressed_lemma_four_binary_search(
    n: int,
    b: int,
    p: int,
    eval_shifted_fn,
) -> tuple[int, int]:
    """Simulates `compressedLemmaFourHoleSumTree` (depth `b + 1`) querying `U * (S_1 - v_1)`."""
    v1 = eval_shifted_fn(None, None, 0)
    lo, hi = 0, n + 1
    for _ in range(b):
        mid = (lo + hi) // 2
        a_diff = eval_shifted_fn(lo, mid, v1)
        if a_diff % p != 0 and lo < mid:
            hi = mid
        else:
            lo = mid
    return (lo, 0)


def verify_lemma_four_binary_search_tree(
    adversarial_compressed_drop_v1_shift: bool = False,
    adversarial_count_all_paths_surviving: bool = False,
    adversarial_inject_second_surviving_path: bool = False,
) -> dict[str, object]:
    """Verifies `lemmaFourHoleSumTree` and `compressedLemmaFourHoleSumTree` via actual path equations."""
    k = 3  # covers n in {5, 6} since n + 1 <= 7 <= 2^3 = 8
    j0, j1 = 0, 1
    depth = 2 * k + 1
    comp_depth = k + 1

    # 1. Explicit exhaustive transcript enumeration on nontrivial scalar-collapse witness (n=6, m=4)
    #    where pigeons 0 and 1 map to holes 0 and 1 (`rho_witness = (0, 1, None, None, None, None, None)`).
    rho_witness: tuple[int | None, ...] = (0, 1, None, None, None, None, None)
    witness_enumerated_transcripts = 0
    for p in [2, 3]:
        quot_m4_d2 = CanonicalRestrictedPcQuotient(m=4, d=2, p=p)
        for compressed, t_depth, expected_unique in [
            (False, depth, (1, 1, 1, 0, 0, 0, 0)),
            (True, comp_depth, (1, 0, 0, 0)),
        ]:
            surviving_by_eqs: list[tuple[int, ...]] = []
            surviving_by_span: list[tuple[int, ...]] = []
            for idx_tr, tr in enumerate(itertools.product(range(p), repeat=t_depth)):
                witness_enumerated_transcripts += 1
                _, all_scalar, scalar_zero, survives_span = evaluate_transcript_queries_and_survival(
                    quot_m4_d2, 6, rho_witness, j0, j1, k, tr, compressed=compressed
                )
                if not all_scalar:
                    raise RuntimeError(
                        f"expected all queries on rho_witness to restrict to scalars (p={p}, compressed={compressed})"
                    )
                if scalar_zero != survives_span:
                    raise RuntimeError("scalar equation zero check disagreed with V(6, 2)^rho span check")
                if adversarial_count_all_paths_surviving or (
                    adversarial_inject_second_surviving_path and idx_tr == 0
                ):
                    survives_span = True
                    scalar_zero = True
                if scalar_zero:
                    surviving_by_eqs.append(tr)
                if survives_span:
                    surviving_by_span.append(tr)

            if len(surviving_by_eqs) != 1 or len(surviving_by_span) != 1:
                raise RuntimeError(
                    f"expected unique surviving transcript on n=6, m=4 scalar-collapse witness, "
                    f"got {len(surviving_by_span)} (p={p}, compressed={compressed})"
                )
            if surviving_by_span[0] != expected_unique:
                raise RuntimeError(
                    f"unexpected unique surviving transcript {surviving_by_span[0]} != {expected_unique}"
                )

    # 2. Full-space exact RREF `krajicekChiEvent` & Lemma 4.4 / leaf-equivalence checks across
    #    (n=5, m=4, d=2) and (n=6, m=4, d=2) for p in {2, 3} (where n=6, m=4 has 42 restrictions
    #    matching both holes 0 and 1, every one of which must collapse to 1 surviving path).
    exact_chi_counts: dict[str, dict[str, int]] = {}
    scalar_collapse_restrictions_checked = 0

    for p in [2, 3]:
        quot_m4_d2 = CanonicalRestrictedPcQuotient(m=4, d=2, p=p)
        for n in [5, 6]:
            m = 4
            restrictions = enumerate_php_restrictions(n, m)
            total_r = len(restrictions)
            conflict_trials = 0
            leaf_equivalence_trials = 0
            dead_j0_errors = 0
            chi_total_pairs = 0
            chi_compressed_pairs = 0
            both_dead_count = 0

            for rho in restrictions:
                d_set = live_pigeons(n, rho)
                r_set = live_holes(n, rho)

                # Conflict-pair & leaf-equivalence checks (sample first 20 live-(j0,j1) restrictions at n=6)
                if j0 in r_set and j1 in r_set and conflict_trials < 400:
                    rem = sorted(r_set - {j0, j1})
                    h2, h3 = rem[0], rem[1]
                    d_list = sorted(d_set)
                    for a_idx, i0 in enumerate(d_list):
                        for i1 in d_list[a_idx + 1 :]:
                            design_modes = ["pure"]
                            if p == 3:
                                design_modes.append("affine_f3_nonzero_v1")
                            elif p == 2:
                                design_modes.append("affine_f2_nonzero_v1")
                            for mode in design_modes:
                                def eval_mode_mon(
                                    mon: tuple[tuple[int, int], ...],
                                    _d=d_set,
                                    _i0=i0,
                                    _i1=i1,
                                    _h2=h2,
                                    _h3=h3,
                                    _mode=mode,
                                ) -> int:
                                    la = eval_selective_design_monomial(
                                        _d, _i0, _i1, j0, j1, _h2, _h3, mon, p
                                    )
                                    if _mode == "pure":
                                        return la
                                    lb = eval_selective_design_monomial(
                                        _d, _i0, _i1, j1, _h2, _h3, j0, mon, p
                                    )
                                    if _mode == "affine_f3_nonzero_v1":
                                        return (2 * la + 2 * lb) % p
                                    lc = eval_selective_design_monomial(
                                        _d, _i0, _i1, _h2, _h3, j0, j1, mon, p
                                    )
                                    return (la + lb + lc) % p

                                def oracle(lo, hi, mul_g1, _d=d_set, _em=eval_mode_mon):
                                    if lo is None:
                                        return sum(_em(((i, j1),)) for i in _d) % p
                                    live_in = [i for i in _d if lo <= i < hi]
                                    if not mul_g1:
                                        return sum(_em(((i, j0),)) for i in live_in) % p
                                    return sum(
                                        _em(((a, j0), (b, j1))) for a in live_in for b in _d
                                    ) % p

                                def compressed_oracle(
                                    lo,
                                    hi,
                                    v1_shift,
                                    _oracle=oracle,
                                ):
                                    if lo is None:
                                        return _oracle(None, None, True)
                                    eff_shift = 0 if adversarial_compressed_drop_v1_shift else v1_shift
                                    return (
                                        _oracle(lo, hi, True)
                                        - eff_shift * _oracle(lo, hi, False)
                                    ) % p

                                out_i, out_j = run_lemma_four_binary_search(n, k, p, oracle)
                                comp_i, comp_j = run_compressed_lemma_four_binary_search(
                                    n, k, p, compressed_oracle
                                )
                                if (comp_i, comp_j) != (out_i, out_j):
                                    raise RuntimeError(
                                        f"compressedLemmaFourHoleSumTree leaf {(comp_i, comp_j)} != {(out_i, out_j)}"
                                    )
                                if not (out_i in d_set and out_j in r_set):
                                    raise RuntimeError("lemmaFourHoleSumTree failed Lemma 4.4 live output")
                                conflict_trials += 1
                                leaf_equivalence_trials += 1

                if j0 not in r_set:
                    dead_j0_errors += 1

                # Compute exact surviving & chi(P, rho) = 1 path counts from actual restricted queries!
                surv_u, chi_u, all_sc_u = count_surviving_paths_exact_dfs(
                    quot_m4_d2,
                    n,
                    rho,
                    j0,
                    j1,
                    k,
                    compressed=False,
                    adversarial_count_all_paths_surviving=adversarial_count_all_paths_surviving,
                )
                surv_c, chi_c, all_sc_c = count_surviving_paths_exact_dfs(
                    quot_m4_d2,
                    n,
                    rho,
                    j0,
                    j1,
                    k,
                    compressed=True,
                    adversarial_count_all_paths_surviving=adversarial_count_all_paths_surviving,
                )

                if j0 not in r_set and j1 not in r_set:
                    both_dead_count += 1
                    scalar_collapse_restrictions_checked += 1
                    if not (all_sc_u and all_sc_c):
                        raise RuntimeError("non-scalar query detected when j0, j1 not in R^rho")
                    if surv_u != 1 or chi_u != 1 or surv_c != 1 or chi_c != 1:
                        raise RuntimeError(
                            f"scalar collapse failed at n={n}, p={p}: "
                            f"surv_u={surv_u}, chi_u={chi_u}, surv_c={surv_c}, chi_c={chi_c}"
                        )

                chi_total_pairs += chi_u
                chi_compressed_pairs += chi_c

            if n == 6 and both_dead_count != 42:
                raise RuntimeError(f"expected 42 dead-(0,1) restrictions at n=6, m=4, got {both_dead_count}")
            if dead_j0_errors * n != total_r * (n - m):
                raise RuntimeError("dead_j0_errors identity mismatch")
            if chi_total_pairs * n > total_r * (n + 2 * m * (p**depth)):
                raise RuntimeError("Eq. (3) upper bound violated on lemmaFourHoleSumTree")
            if chi_compressed_pairs * n > total_r * (n + 2 * m * (p**comp_depth)):
                raise RuntimeError("Eq. (3) upper bound violated on compressedLemmaFourHoleSumTree")
            comp_prob = Fraction(chi_compressed_pairs, total_r * (p**comp_depth))
            comp_bound = Fraction(1, p**comp_depth) + Fraction(2 * m, n)
            if comp_prob > comp_bound:
                raise RuntimeError("rational Eq. (3) probability bound violated on compressed tree")
            if conflict_trials == 0 or leaf_equivalence_trials == 0:
                raise RuntimeError("expected positive conflict and leaf-equivalence trials")
            exact_chi_counts[f"p={p},n={n},m=4"] = {
                "both_dead_restrictions": both_dead_count,
                "uncompressed_chi": chi_total_pairs,
                "compressed_chi": chi_compressed_pairs,
            }

    # 3. Sub-unit global Equation (3) probability regime (n=5, m=2, d=1, p=2), where
    #    1 / 2^(k + 1) + 2m / n = 1/16 + 4/5 = 69/80 < 1 (and 1/128 + 4/5 = 517/640 < 1),
    #    so counting all paths as surviving violates the global Eq. (3) bound itself as well!
    quot_m2_d1 = CanonicalRestrictedPcQuotient(m=2, d=1, p=2)
    res_5_2 = enumerate_php_restrictions(5, 2)
    chi_5_2_u = 0
    chi_5_2_c = 0
    dead_pair_5_2 = 0
    for rho in res_5_2:
        r_set = live_holes(5, rho)
        su, cu, sc_u = count_surviving_paths_exact_dfs(
            quot_m2_d1,
            5,
            rho,
            j0,
            j1,
            k,
            compressed=False,
            adversarial_count_all_paths_surviving=adversarial_count_all_paths_surviving,
        )
        sc, cc, sc_c = count_surviving_paths_exact_dfs(
            quot_m2_d1,
            5,
            rho,
            j0,
            j1,
            k,
            compressed=True,
            adversarial_count_all_paths_surviving=adversarial_count_all_paths_surviving,
        )
        if j0 not in r_set and j1 not in r_set:
            dead_pair_5_2 += 1
            if not (sc_u and sc_c) or su != 1 or sc != 1:
                raise RuntimeError("scalar collapse failed at (n=5, m=2, d=1, p=2)")
        chi_5_2_u += cu
        chi_5_2_c += cc

    if dead_pair_5_2 != 360:
        raise RuntimeError(f"expected 360 dead-(0,1) restrictions in Res(5, 2), got {dead_pair_5_2}")
    prob_5_2_u = Fraction(chi_5_2_u, len(res_5_2) * (2**depth))
    bound_5_2_u = Fraction(1, 2**depth) + Fraction(4, 5)
    prob_5_2_c = Fraction(chi_5_2_c, len(res_5_2) * (2**comp_depth))
    bound_5_2_c = Fraction(1, 2**comp_depth) + Fraction(4, 5)
    if bound_5_2_u >= 1 or bound_5_2_c >= 1:
        raise RuntimeError("expected sub-unit Eq. (3) upper bounds at (n=5, m=2, d=1, p=2)")
    if prob_5_2_u > bound_5_2_u or prob_5_2_c > bound_5_2_c:
        raise RuntimeError("sub-unit Eq. (3) bound violated at (n=5, m=2, d=1, p=2)")

    return {
        "checked_n": [5, 6],
        "m": 4,
        "depth": depth,
        "compressed_depth": comp_depth,
        "verified_primes": [2, 3],
        "compressed_leaf_equivalence": True,
        "witness_enumerated_transcripts": witness_enumerated_transcripts,
        "scalar_collapse_restrictions_checked": scalar_collapse_restrictions_checked + dead_pair_5_2,
        "exact_chi_counts": exact_chi_counts,
        "subunit_eq3_compressed_prob": str(prob_5_2_c),
        "subunit_eq3_compressed_bound": str(bound_5_2_c),
    }


def run_all_verifications() -> dict[str, object]:
    return {
        "matched_fiber_and_labeling_error": verify_matched_fiber_and_labeling_universal_error(),
        "selective_design_and_unprunability": verify_selective_design_and_unprunability(),
        "lemma_four_binary_search_tree": verify_lemma_four_binary_search_tree(),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Emit JSON report.")
    args = parser.parse_args(argv)
    report = run_all_verifications()
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print("PASS: all Krajicek Lemma 4.4 / Lemma 5.1 obstruction checks succeeded.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
