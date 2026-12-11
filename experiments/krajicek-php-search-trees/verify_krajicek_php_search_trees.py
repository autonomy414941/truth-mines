#!/usr/bin/env python3
"""Independent exact verifier for Krajicek (arXiv:2609.35927) bounded-support zero-evaluation-path
Equation (3) lower bounds (TruthMines/PvsNPBarriers/KrajicekPhpSearchTrees.lean), stated on
LemmaFour.PhpSearchTree and LemmaFour.krajicekChiEvent from KrajicekLemmaFourObstructions.lean.

Verifies on finite instances with positive and negative controls:
1. Double-counting identities on LemmaFour.PhpRestriction(n, m) (including
   card_restrictions_nonzeroVar_mul alongside the live-pair, matched-pair, and live-hole identities
   from KrajicekLemmaFourObstructions.lean).
2. Regression checks for LemmaFour.explicitDegreeTwoPhpDesign (KrajicekLemmaFourObstructions.lean)
   over F_p (p = 2, 3, 5, 7), checking L(1) == 1 and L(g * f^rho) == 0 for ALL degree-<= 2
   Polynomial Calculus generators of neg-PHP_n^rho.
3. Exact two-condition Krajicek Equation (2) (LemmaFour.krajicekChiEvent) evaluation
   chi(P, rho) = 1 iff lab(P) not in D^rho x R^rho AND 1 not in Span(V(n, 2)^rho U A(P)^rho)
   via exact Gaussian elimination over F_p on the concrete monomial basis of degree-<= 2
   polynomials across nontrivial restrictions rho in Res(n, d), calling the span oracle on every
   (rho, P) pair in every counting loop to confirm:
   - equivalence between restricting all unrestricted degree-<= 2 PC generators g * f of neg-PHP_n
     and the live degree-<= 2 PC basis on D^rho x R^rho across all rho in Res(5, 4),
   - exact Equation (2) counts on the sparse monomial query X_{0,0} * X_{1,1} over Res(5, 4)
     (including the regression restriction {2 -> 0} where X_{0,0}^rho = 0 while X_{1,1} stays live),
   - a non-vacuous Equation (3) sparse lower-bound check over Res(7, 4) (|U| = 1, loss < LHS),
   - exact Equation (2) counts on the unpruned read-once distinct-variable column tree over
     Res(4, 3) and Res(5, 3), confirming the uniform-over-unpruned-trees Equation (3) upper bounds
     and strict separation from consistency-only counts.
"""

from __future__ import annotations

import argparse
import itertools
import json
from typing import Sequence


def enumerate_php_restrictions(n: int, m: int) -> list[dict[int, int]]:
    if m > n or m < 0:
        return []
    k = n - m
    pigeons = list(range(n + 1))
    holes = list(range(n))
    out: list[dict[int, int]] = []
    for dom in itertools.combinations(pigeons, k):
        for img in itertools.permutations(holes, k):
            out.append(dict(zip(dom, img)))
    return out


def live_pigeons(n: int, rho: dict[int, int]) -> set[int]:
    return {i for i in range(n + 1) if i not in rho}


def live_holes(n: int, rho: dict[int, int]) -> set[int]:
    mapped = set(rho.values())
    return {j for j in range(n) if j not in mapped}


def verify_restriction_double_counting() -> dict[str, object]:
    cases_checked = 0
    for n, m in ((3, 2), (4, 3), (5, 4)):
        restrictions = enumerate_php_restrictions(n, m)
        total = len(restrictions)
        if total == 0:
            raise ValueError(f"Expected nonempty restrictions for n={n}, m={m}")
        for rho in restrictions:
            if len(live_holes(n, rho)) != m or len(live_pigeons(n, rho)) != m + 1:
                raise ValueError("Live pigeon/hole cardinality mismatch")
        for i0 in range(n + 1):
            for j0 in range(n):
                c_live = sum(
                    1 for rho in restrictions
                    if i0 in live_pigeons(n, rho) and j0 in live_holes(n, rho)
                )
                c_match = sum(1 for rho in restrictions if rho.get(i0) == j0)
                c_nonzero = sum(
                    1 for rho in restrictions
                    if rho.get(i0) == j0
                    or (i0 in live_pigeons(n, rho) and j0 in live_holes(n, rho))
                )
                if c_live * ((n + 1) * n) != total * ((m + 1) * m):
                    raise ValueError("Live-pair double-counting identity failed")
                if c_match * ((n + 1) * n) != total * (n - m):
                    raise ValueError("Matched-pair double-counting identity failed")
                if c_nonzero * ((n + 1) * n) != total * ((n - m) + (m + 1) * m):
                    raise ValueError("Nonzero-variable double-counting identity failed")
                cases_checked += 1
        for j0 in range(n):
            c_hole = sum(1 for rho in restrictions if j0 in live_holes(n, rho))
            if c_hole * n != total * m:
                raise ValueError("Live-hole double-counting identity failed")
    return {"double_counting_pairs_checked": cases_checked}


def eval_three_hole_design_monomial(
    d_set: set[int],
    h0: int,
    h1: int,
    h2: int,
    monom: tuple[tuple[int, int], ...],
    p: int,
) -> int:
    """Evaluates explicitDegreeTwoPhpDesign on a degree-<= 2 monomial tuple of variables."""
    if len(monom) == 0:
        return 1 % p
    if len(monom) == 1:
        i, j = monom[0]
        return 1 if (i in d_set and j == h0) else 0
    if len(monom) == 2:
        (i1, j1), (i2, j2) = monom
        if (i1, j1) == (i2, j2):
            return 1 if (i1 in d_set and j1 == h0) else 0
        if i1 == i2 or j1 == j2:
            return 0
        if not (i1 in d_set and i2 in d_set):
            return 0
        if i1 > i2:
            i1, j1, i2, j2 = i2, j2, i1, j1
        val = 0
        if j1 == h0 and j2 == h2:
            val += 1
        if j1 == h1 and j2 == h0:
            val += 1
        if j1 == h1 and j2 == h2:
            val -= 1
        return val % p
    return 0


def verify_three_hole_degree_two_design() -> dict[str, object]:
    generators_checked = 0
    primes = [2, 3, 5, 7]
    for p in primes:
        for m in (3, 4):
            d_set = set(range(m + 1))
            r_list = list(range(m))
            h0, h1, h2 = r_list[0], r_list[1], r_list[2]
            if len({h0, h1, h2}) != 3:
                raise ValueError("Need 3 distinct live holes")
            if eval_three_hole_design_monomial(d_set, h0, h1, h2, (), p) != 1:
                raise ValueError("L(1) != 1")
            for i1 in d_set:
                for i2 in d_set:
                    if i1 != i2:
                        for j in r_list:
                            if eval_three_hole_design_monomial(
                                d_set, h0, h1, h2, ((i1, j), (i2, j)), p
                            ) != 0:
                                raise ValueError("Pigeon collision did not vanish")
                            generators_checked += 1
            for i in d_set:
                for j1 in r_list:
                    for j2 in r_list:
                        if j1 != j2:
                            if eval_three_hole_design_monomial(
                                d_set, h0, h1, h2, ((i, j1), (i, j2)), p
                            ) != 0:
                                raise ValueError("Hole collision did not vanish")
                            generators_checked += 1
            for i in d_set:
                for j in r_list:
                    v2 = eval_three_hole_design_monomial(
                        d_set, h0, h1, h2, ((i, j), (i, j)), p
                    )
                    v1 = eval_three_hole_design_monomial(
                        d_set, h0, h1, h2, ((i, j),), p
                    )
                    if (v2 - v1) % p != 0:
                        raise ValueError("Boolean axiom did not vanish")
                    generators_checked += 1
            for i in d_set:
                tot = (
                    1
                    - sum(
                        eval_three_hole_design_monomial(d_set, h0, h1, h2, ((i, j),), p)
                        for j in r_list
                    )
                ) % p
                if tot != 0:
                    raise ValueError("Degree-1 pigeon totality did not vanish")
                generators_checked += 1
                for ip in d_set:
                    for jp in r_list:
                        mul_tot = (
                            eval_three_hole_design_monomial(
                                d_set, h0, h1, h2, ((ip, jp),), p
                            )
                            - sum(
                                eval_three_hole_design_monomial(
                                    d_set, h0, h1, h2, ((ip, jp), (i, j)), p
                                )
                                for j in r_list
                            )
                        ) % p
                        if mul_tot != 0:
                            raise ValueError("Degree-2 multiplied totality did not vanish")
                        generators_checked += 1
    return {"primes_verified": primes, "pc_generators_checked": generators_checked}


def reduce_rows_to_echelon_mod_p(
    rows: Sequence[Sequence[int]],
    num_cols: int,
    p: int,
    initial_pivots: dict[int, list[int]] | None = None,
) -> dict[int, list[int]]:
    """Inserts rows into a row-echelon pivot dictionary over F_p."""
    pivots: dict[int, list[int]] = (
        {} if initial_pivots is None else {c: r[:] for c, r in initial_pivots.items()}
    )
    for row in rows:
        cur = [x % p for x in row]
        if not any(cur):
            continue
        for c in sorted(pivots.keys()):
            if cur[c] != 0:
                factor = cur[c]
                piv = pivots[c]
                cur = [(cur[k] - factor * piv[k]) % p for k in range(num_cols)]
        nz = next((k for k, v in enumerate(cur) if v != 0), None)
        if nz is not None:
            inv = pow(cur[nz], -1, p)
            pivots[nz] = [(v * inv) % p for v in cur]
    return pivots


def unit_col_in_echelon_mod_p(
    pivots: dict[int, list[int]],
    one_col: int,
    num_cols: int,
    p: int,
) -> bool:
    """Tests whether unit vector e_{one_col} lies in the row-span of an echelon pivot dict."""
    target = [1 if k == one_col else 0 for k in range(num_cols)]
    for c in sorted(pivots.keys()):
        if target[c] != 0:
            factor = target[c]
            piv = pivots[c]
            target = [(target[k] - factor * piv[k]) % p for k in range(num_cols)]
    return all(v == 0 for v in target)


def one_in_linear_span_mod_p(
    rows: Sequence[Sequence[int]],
    one_col: int,
    num_cols: int,
    p: int,
) -> bool:
    """Exact Gaussian elimination over F_p testing whether unit vector e_{one_col} lies in row-span."""
    pivots = reduce_rows_to_echelon_mod_p(rows, num_cols, p)
    return unit_col_in_echelon_mod_p(pivots, one_col, num_cols, p)


def build_degree_two_basis(
    live_vars: Sequence[tuple[int, int]],
) -> tuple[dict[tuple[tuple[int, int], ...], int], int]:
    basis: list[tuple[tuple[int, int], ...]] = [()]
    for v in live_vars:
        basis.append((v,))
    for idx1, v1 in enumerate(live_vars):
        for v2 in live_vars[idx1:]:
            basis.append((v1, v2))
    return {b: k for k, b in enumerate(basis)}, len(basis)


def restrict_degree_two_poly(
    poly_terms: Sequence[tuple[int, tuple[tuple[int, int], ...]]],
    rho: dict[int, int],
    p_map: dict[int, int],
    h_map: dict[int, int],
    b_idx: dict[tuple[tuple[int, int], ...], int],
    num_cols: int,
    p: int,
) -> list[int]:
    """Applies applyPhpRestriction rho to a degree-<= 2 polynomial sum_r coeff_r * prod_{(i,j)} X_{i,j}."""
    row = [0] * num_cols
    for coeff, mon in poly_terms:
        c = coeff % p
        if c == 0:
            continue
        live_mon: list[tuple[int, int]] = []
        zeroed = False
        for i, j in mon:
            if rho.get(i) == j:
                continue  # X_{i,j}^rho = 1
            if i in p_map and j in h_map:
                live_mon.append((p_map[i], h_map[j]))
            else:
                zeroed = True  # X_{i,j}^rho = 0
                break
        if zeroed:
            continue
        key = tuple(sorted(live_mon))
        row[b_idx[key]] = (row[b_idx[key]] + c) % p
    return row


def build_live_pc_echelon_mod_p(
    d_list: Sequence[int],
    r_list: Sequence[int],
    p: int,
) -> tuple[dict[tuple[tuple[int, int], ...], int], int, list[list[int]], dict[int, list[int]]]:
    """Builds the degree-<= 2 Polynomial Calculus matrix and row-echelon basis on live grid d_list x r_list."""
    live_vars = [(i, j) for i in d_list for j in r_list]
    b_idx, num_cols = build_degree_two_basis(live_vars)

    def mon_key(v1: tuple[int, int], v2: tuple[int, int]) -> tuple[tuple[int, int], ...]:
        return (v1, v2) if v1 <= v2 else (v2, v1)

    pc_rows: list[list[int]] = []
    for a, i1 in enumerate(d_list):
        for i2 in d_list[a + 1 :]:
            for j in r_list:
                row = [0] * num_cols
                row[b_idx[mon_key((i1, j), (i2, j))]] = 1
                pc_rows.append(row)
    for i in d_list:
        for a, j1 in enumerate(r_list):
            for j2 in r_list[a + 1 :]:
                row = [0] * num_cols
                row[b_idx[mon_key((i, j1), (i, j2))]] = 1
                pc_rows.append(row)
    for v in live_vars:
        row = [0] * num_cols
        row[b_idx[(v, v)]] = 1
        row[b_idx[(v,)]] = (-1) % p
        pc_rows.append(row)
    for i in d_list:
        row = [0] * num_cols
        row[b_idx[()]] = 1
        for j in r_list:
            row[b_idx[((i, j),)]] = (row[b_idx[((i, j),)]] - 1) % p
        pc_rows.append(row)
        for v in live_vars:
            mrow = [0] * num_cols
            mrow[b_idx[(v,)]] = 1
            for j in r_list:
                k = b_idx[mon_key(v, (i, j))]
                mrow[k] = (mrow[k] - 1) % p
            pc_rows.append(mrow)

    pivots = reduce_rows_to_echelon_mod_p(pc_rows, num_cols, p)
    return b_idx, num_cols, pc_rows, pivots


def build_full_unrestricted_pc_echelon_for_rho(
    n: int,
    rho: dict[int, int],
    p: int,
) -> tuple[dict[tuple[tuple[int, int], ...], int], int, dict[int, list[int]]]:
    """Enumerates ALL unrestricted degree-<= 2 generators g * f of V(n, 2) (including mapped pigeons
    and occupied holes), restricts each via applyPhpRestriction rho, and reduces to echelon form."""
    d_list = sorted(live_pigeons(n, rho))
    r_list = sorted(live_holes(n, rho))
    p_map = {i: i for i in d_list}
    h_map = {j: j for j in r_list}
    live_vars = [(i, j) for i in d_list for j in r_list]
    b_idx, num_cols = build_degree_two_basis(live_vars)
    all_vars = [(i, j) for i in range(n + 1) for j in range(n)]

    rows: list[list[int]] = []
    # Pigeon collisions x_{i1, j} * x_{i2, j}
    for i1 in range(n + 1):
        for i2 in range(i1 + 1, n + 1):
            for j in range(n):
                rows.append(
                    restrict_degree_two_poly(
                        [(1, ((i1, j), (i2, j)))], rho, p_map, h_map, b_idx, num_cols, p
                    )
                )
    # Hole collisions x_{i, j1} * x_{i, j2}
    for i in range(n + 1):
        for j1 in range(n):
            for j2 in range(j1 + 1, n):
                rows.append(
                    restrict_degree_two_poly(
                        [(1, ((i, j1), (i, j2)))], rho, p_map, h_map, b_idx, num_cols, p
                    )
                )
    # Boolean axioms x_{i, j}^2 - x_{i, j}
    for v in all_vars:
        rows.append(
            restrict_degree_two_poly(
                [(1, (v, v)), (-1, (v,))], rho, p_map, h_map, b_idx, num_cols, p
            )
        )
    # Pigeon totality 1 - sum_j x_{i, j} and x_v * (1 - sum_j x_{i, j})
    for i in range(n + 1):
        tot_terms: list[tuple[int, tuple[tuple[int, int], ...]]] = [(1, ())]
        for j in range(n):
            tot_terms.append((-1, ((i, j),)))
        rows.append(restrict_degree_two_poly(tot_terms, rho, p_map, h_map, b_idx, num_cols, p))
        for v in all_vars:
            mul_terms: list[tuple[int, tuple[tuple[int, int], ...]]] = [(1, (v,))]
            for j in range(n):
                mul_terms.append((-1, (v, (i, j))))
            rows.append(
                restrict_degree_two_poly(mul_terms, rho, p_map, h_map, b_idx, num_cols, p)
            )

    return b_idx, num_cols, reduce_rows_to_echelon_mod_p(rows, num_cols, p)


def evaluate_exact_chi_with_span_oracle(
    n: int,
    rho: dict[int, int],
    path_query_Equations: Sequence[Sequence[tuple[int, tuple[tuple[int, int], ...]]]],
    leaf_label: tuple[int, int],
    p: int,
    canonical_cache: tuple[
        dict[tuple[tuple[int, int], ...], int], int, dict[int, list[int]]
    ]
    | None = None,
) -> tuple[bool, bool, bool]:
    """Evaluates (label_errs, path_survives_span_oracle, chi_eq_one) for a single (rho, P) pair
    by exact Gaussian elimination on V(n, 2)^rho + Span(A(P)^rho)."""
    d_list = sorted(live_pigeons(n, rho))
    r_list = sorted(live_holes(n, rho))
    if canonical_cache is None:
        p_map = {i: i for i in d_list}
        h_map = {j: j for j in r_list}
        b_idx, num_cols, _, base_pivots = build_live_pc_echelon_mod_p(d_list, r_list, p)
    else:
        p_map = {i: idx for idx, i in enumerate(d_list)}
        h_map = {j: idx for idx, j in enumerate(r_list)}
        b_idx, num_cols, base_pivots = canonical_cache

    extra_rows = [
        restrict_degree_two_poly(eq_poly, rho, p_map, h_map, b_idx, num_cols, p)
        for eq_poly in path_query_Equations
    ]
    nz_extra = [r for r in extra_rows if any(r)]
    pivots = (
        base_pivots
        if not nz_extra
        else reduce_rows_to_echelon_mod_p(nz_extra, num_cols, p, initial_pivots=base_pivots)
    )
    survives = not unit_col_in_echelon_mod_p(pivots, 0, num_cols, p)
    label_errs = not (leaf_label[0] in p_map and leaf_label[1] in h_map)
    return label_errs, survives, (label_errs and survives)


def verify_exact_krajicek_eq_two_span_and_bounds() -> dict[str, object]:
    """Calls the exact Gaussian-elimination span oracle on every (rho, P) pair across:
    1. three-hole identity control (n=3, m=3) + zeroed-row negative control,
    2. nontrivial Res(5, 4) sparse monomial tree X_{0,0}*X_{1,1} (including full unrestricted PC
       generator equivalence and the regression restriction {2 -> 0}),
    3. non-vacuous Res(7, 4) sparse variable tree X_{0,0} (|U| = 1, loss < LHS),
    4. unpruned read-once distinct-variable column trees on Res(4, 3) and Res(5, 3).
    """
    p = 2
    span_oracle_calls = 0

    # 1. Three-hole identity restriction (n = 3, m = 3) positive & negative controls
    n, m = 3, 3
    restrictions = enumerate_php_restrictions(n, m)
    if len(restrictions) != 1:
        raise RuntimeError(f"expected 1 identity restriction at n=m=3, got {len(restrictions)}")
    rho0 = restrictions[0]
    d_list0 = sorted(live_pigeons(n, rho0))
    r_list0 = sorted(live_holes(n, rho0))
    b_idx0, num_cols0, pc_rows0, pivots0 = build_live_pc_echelon_mod_p(d_list0, r_list0, p)
    span_oracle_calls += 1
    if unit_col_in_echelon_mod_p(pivots0, 0, num_cols0, p):
        raise ValueError("1 unexpectedly found in V(3, 2)^rho")

    inconsistent_extra: list[list[int]] = []
    for j in r_list0:
        qrow = [0] * num_cols0
        qrow[b_idx0[((0, j),)]] = 1
        inconsistent_extra.append(qrow)
    pivots_incons = reduce_rows_to_echelon_mod_p(
        inconsistent_extra, num_cols0, p, initial_pivots=pivots0
    )
    span_oracle_calls += 1
    if not unit_col_in_echelon_mod_p(pivots_incons, 0, num_cols0, p):
        raise ValueError("Negative control failed: full zeroed row must put 1 in Span(W(P)^rho)")

    # 2. Exact span-oracle count on nontrivial Res(5, 4) for depth-1 sparse monomial query
    #    q_0 = X_{0,0} * X_{1,1}, lab(0) = (0,0), lab(1) = (1,1), U = {(0,0), (1,1)}
    n2, m2 = 5, 4
    rest2 = enumerate_php_restrictions(n2, m2)
    u_set2 = {(0, 0), (1, 1)}
    chi_sparse_n5 = 0
    chi_sparse_n5_zero_path = 0
    regression_rho = {2: 0}
    regression_seen = False

    for rho2 in rest2:
        # Verify full unrestricted V(5, 2)^rho agrees identically with live PC echelon
        _, _, full_pivs = build_full_unrestricted_pc_echelon_for_rho(n2, rho2, p)
        _, _, _, live_pivs = build_live_pc_echelon_for_rho_direct(n2, rho2, p)
        if full_pivs != live_pivs:
            raise ValueError("Unrestricted V(5, 2)^rho echelon differed from live PC echelon")

        for a0 in (0, 1):
            eq_poly = [(1, ((0, 0), (1, 1))), (-a0, ())]
            lbl = (0, 0) if a0 == 0 else (1, 1)
            lbl_err, survives, chi = evaluate_exact_chi_with_span_oracle(
                n2, rho2, [eq_poly], lbl, p, canonical_cache=None
            )
            span_oracle_calls += 1
            if rho2 == regression_rho:
                regression_seen = True
                if a0 == 0 and not (lbl_err and survives and chi):
                    raise ValueError(
                        "Regression {2 -> 0} on zero path failed: X_{0,0}^rho = 0 kills query "
                        "0 * X_{1,1} = 0 while X_{1,1} stays live, so chi((0), {2 -> 0}) must be 1"
                    )
                if a0 == 1 and (survives or chi):
                    raise ValueError("Regression {2 -> 0} on answer 1 must put 1 in span (chi = 0)")
            if chi:
                chi_sparse_n5 += 1
                if a0 == 0:
                    chi_sparse_n5_zero_path += 1

    if not regression_seen:
        raise ValueError("Regression restriction {2 -> 0} was not enumerated in Res(5, 4)")
    if chi_sparse_n5 != 11 or chi_sparse_n5_zero_path != 10:
        raise ValueError(
            f"Unexpected exact span-oracle sparse count on Res(5, 4): got {chi_sparse_n5} "
            f"(zero-path {chi_sparse_n5_zero_path}), expected 11 (zero-path 10)"
        )
    lhs_sparse_n5 = len(rest2) * ((n2 + 1) * n2)
    rhs_sparse_n5 = chi_sparse_n5 * ((n2 + 1) * n2) + len(rest2) * (20 + len(u_set2) * (n2 + 16))
    if not (lhs_sparse_n5 <= rhs_sparse_n5):
        raise ValueError("Sparse-path Equation (3) lower bound violated on Res(5, 4)")

    # 3. Non-vacuous sparse Equation (3) lower-bound check on Res(7, 4):
    #    depth-1 query q_0 = X_{0,0}, lab(0) = (0,0), lab(1) = (1,1), U = {(0,0)} (|U| = 1),
    #    where loss = |Res(7,4)| * 43 < |Res(7,4)| * 56 = LHS (strictly non-vacuous!)
    n_nv, m_nv = 7, 4
    rest_nv = enumerate_php_restrictions(n_nv, m_nv)
    b_idx_m4, num_cols_m4, _, pivs_m4 = build_live_pc_echelon_mod_p(
        list(range(m_nv + 1)), list(range(m_nv)), p
    )
    cache_m4 = (b_idx_m4, num_cols_m4, pivs_m4)
    chi_nonvacuous = 0
    for rho_nv in rest_nv:
        for a0 in (0, 1):
            eq_poly = [(1, ((0, 0),)), (-a0, ())]
            lbl = (0, 0) if a0 == 0 else (1, 1)
            _, _, chi = evaluate_exact_chi_with_span_oracle(
                n_nv, rho_nv, [eq_poly], lbl, p, canonical_cache=cache_m4
            )
            span_oracle_calls += 1
            if chi:
                chi_nonvacuous += 1
    lhs_nv = len(rest_nv) * ((n_nv + 1) * n_nv)
    loss_nv = len(rest_nv) * (20 + 1 * (n_nv + 16))
    rhs_nv = chi_nonvacuous * ((n_nv + 1) * n_nv) + loss_nv
    if not (loss_nv < lhs_nv):
        raise ValueError("Expected strictly non-vacuous sparse lower-bound regime (loss < LHS)")
    if not (lhs_nv <= rhs_nv):
        raise ValueError("Non-vacuous sparse-path Equation (3) lower bound violated on Res(7, 4)")
    if chi_nonvacuous != 10260:
        raise ValueError(f"Unexpected exact chi count on Res(7, 4): {chi_nonvacuous}")

    # 4. Exact span-oracle counts on unpruned read-once distinct-variable column trees:
    #    (a) un-cached literal span oracle on Res(4, 3), e = 5, j0 = 0, constant label (4, 3)
    n_ro4, m_ro4, e_ro4 = 4, 3, 5
    rest_ro4 = enumerate_php_restrictions(n_ro4, m_ro4)
    chi_ro4 = 0
    surv_ro4 = 0
    for rho4 in rest_ro4:
        for path in itertools.product(range(p), repeat=e_ro4):
            eqs = [[(1, ((t, 0),)), (-path[t], ())] for t in range(e_ro4)]
            _, survives, chi = evaluate_exact_chi_with_span_oracle(
                n_ro4, rho4, eqs, (4, 3), p, canonical_cache=None
            )
            span_oracle_calls += 1
            if survives:
                surv_ro4 += 1
            if chi:
                chi_ro4 += 1
    if chi_ro4 != 113 or surv_ro4 != 245:
        raise ValueError(
            f"Unexpected exact span-oracle read-once counts on Res(4, 3): chi={chi_ro4}, surv={surv_ro4}"
        )
    if not (chi_ro4 <= len(rest_ro4) * (p ** (m_ro4 + 1))):
        raise ValueError("Uniform unpruned read-once upper bound violated on Res(4, 3)")
    if not (chi_ro4 * n_ro4 <= len(rest_ro4) * ((n_ro4 - m_ro4) + m_ro4 * (p ** (m_ro4 + 1)))):
        raise ValueError("Refined unpruned read-once upper bound violated on Res(4, 3)")

    #    (b) canonical-basis exact span oracle on Res(5, 3), e = 6, j0 = 0, constant label (5, 4)
    n3, m3, e3 = 5, 3, 6
    rest3 = enumerate_php_restrictions(n3, m3)
    b_idx_m3, num_cols_m3, _, pivs_m3 = build_live_pc_echelon_mod_p(
        list(range(m3 + 1)), list(range(m3)), p
    )
    cache_m3 = (b_idx_m3, num_cols_m3, pivs_m3)
    chi_col = 0
    cons_only_col = 0
    for rho3 in rest3:
        for path in itertools.product(range(p), repeat=e3):
            eqs = [[(1, ((t, 0),)), (-path[t], ())] for t in range(e3)]
            _, survives, chi = evaluate_exact_chi_with_span_oracle(
                n3, rho3, eqs, (5, 4), p, canonical_cache=cache_m3
            )
            span_oracle_calls += 1
            if survives:
                cons_only_col += 1
            if chi:
                chi_col += 1
    if chi_col != 1980 or cons_only_col != 3000:
        raise ValueError(
            f"Unexpected exact span-oracle read-once counts on Res(5, 3): chi={chi_col}, surv={cons_only_col}"
        )
    if not (chi_col <= len(rest3) * (p ** (m3 + 1))):
        raise ValueError("Uniform unpruned read-once upper bound violated on Res(5, 3)")
    if not (chi_col * n3 <= len(rest3) * ((n3 - m3) + m3 * (p ** (m3 + 1)))):
        raise ValueError("Refined unpruned read-once upper bound violated on Res(5, 3)")
    if not (chi_col < cons_only_col):
        raise ValueError("Expected strict gap between two-condition Eq. (2) and consistency-only")

    return {
        "basis_dimension_checked": num_cols0,
        "pc_spanning_rows": len(pc_rows0),
        "span_oracle_calls": span_oracle_calls,
        "exact_sparse_n5_chi_ones": chi_sparse_n5,
        "exact_sparse_n5_zero_path_chi_ones": chi_sparse_n5_zero_path,
        "nonvacuous_sparse_n7_chi_ones": chi_nonvacuous,
        "nonvacuous_sparse_n7_lhs": lhs_nv,
        "nonvacuous_sparse_n7_loss": loss_nv,
        "read_once_n4_chi_ones": chi_ro4,
        "read_once_n4_consistency_only": surv_ro4,
        "read_once_chi_ones": chi_col,
        "read_once_consistency_only": cons_only_col,
    }


def build_live_pc_echelon_for_rho_direct(
    n: int,
    rho: dict[int, int],
    p: int,
) -> tuple[dict[tuple[tuple[int, int], ...], int], int, list[list[int]], dict[int, list[int]]]:
    d_list = sorted(live_pigeons(n, rho))
    r_list = sorted(live_holes(n, rho))
    return build_live_pc_echelon_mod_p(d_list, r_list, p)


def run_all_checks() -> dict[str, object]:
    return {
        "restriction_double_counting": verify_restriction_double_counting(),
        "three_hole_degree_two_design": verify_three_hole_degree_two_design(),
        "exact_eq_two_bounds": verify_exact_krajicek_eq_two_span_and_bounds(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Emit JSON verification report")
    args = parser.parse_args()
    report = run_all_checks()
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True))
    else:
        print("All Krajicek PHP search-tree checks passed:", report)


if __name__ == "__main__":
    main()
