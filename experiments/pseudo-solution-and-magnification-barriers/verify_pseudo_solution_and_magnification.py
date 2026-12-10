#!/usr/bin/env python3
"""Exact integer and GF(p) verifier for PseudoSolutionRankDefect,
QuadraticBilinearDispersion, and MagnificationLocalityBarrier.
"""

from __future__ import annotations

import argparse
import itertools
import json
from typing import Sequence


def rank_mod_prime(rows: Sequence[Sequence[int]], prime: int) -> int:
    if not rows:
        return 0
    mat = [[x % prime for x in r] for r in rows]
    num_rows = len(mat)
    num_cols = len(mat[0])
    pivot_row = 0
    for col in range(num_cols):
        if pivot_row >= num_rows:
            break
        found = None
        for r in range(pivot_row, num_rows):
            if mat[r][col] % prime != 0:
                found = r
                break
        if found is None:
            continue
        mat[pivot_row], mat[found] = mat[found], mat[pivot_row]
        inv = pow(mat[pivot_row][col], prime - 2, prime)
        mat[pivot_row] = [(val * inv) % prime for val in mat[pivot_row]]
        for r in range(num_rows):
            if r != pivot_row and mat[r][col] != 0:
                factor = mat[r][col]
                mat[r] = [
                    (mat[r][c] - factor * mat[pivot_row][c]) % prime
                    for c in range(num_cols)
                ]
        pivot_row += 1
    return pivot_row


def check_rank_defect_bound_holds(
    accept_chi: int, prime: int, depth: int, accept_paths: int, dual_card: int, delta: int
) -> bool:
    return accept_chi * (prime ** depth) <= accept_paths * dual_card * (prime ** delta)


def verify_pseudo_solution_rank_defect() -> dict[str, object]:
    checked_cases = 0
    for prime in (2, 3, 5):
        dim_p = 3
        dual_space = list(itertools.product(range(prime), repeat=dim_p))
        dual_card = len(dual_space)
        queries = [(1, 0, 0), (0, 1, 0), (1, 1, 0)]
        eff_rank = rank_mod_prime(queries, prime)
        defect = len(queries) - eff_rank
        if (eff_rank, defect) != (2, 1):
            raise ValueError("Unexpected rank/defect on test query tuple")
        for answers in itertools.product(range(prime), repeat=3):
            matches = sum(
                1
                for chi in dual_space
                if tuple(
                    sum(chi[i] * q[i] for i in range(dim_p)) % prime
                    for q in queries
                )
                == answers
            )
            consistent = (answers[0] + answers[1]) % prime == answers[2]
            if consistent:
                if matches * (prime ** 3) != dual_card * (prime ** defect):
                    raise ValueError(f"Fiber rank-defect identity failed at p={prime}")
            else:
                if matches != 0:
                    raise ValueError(f"Inconsistent answers matched at p={prime}")
            checked_cases += 1

        d = 2
        accept_paths = [
            c for c in itertools.product(range(prime), repeat=d + 1)
            if all(c[i + 1] == c[0] for i in range(d))
        ]
        if len(accept_paths) != prime:
            raise ValueError(f"Expected {prime} accepting paths, got {len(accept_paths)}")
        if check_rank_defect_bound_holds(dual_card, prime, d + 1, len(accept_paths), dual_card, 0):
            raise ValueError(f"RepeatedQueryTree failed to violate delta=0 bound at p={prime}")
        if not check_rank_defect_bound_holds(dual_card, prime, d + 1, len(accept_paths), dual_card, d):
            raise ValueError(f"RepeatedQueryTree violated true rank-defect delta={d} bound at p={prime}")
    return {"primes_verified": [2, 3, 5], "fiber_outcomes_checked": checked_cases}


def check_polar_pointwise_bound(prime: int, fiber_card: int, space_card: int, polar_rank: int) -> bool:
    lhs = ((prime * fiber_card - space_card) ** 2) * (prime ** polar_rank)
    rhs = prime * (prime - 1) * (space_card ** 2)
    return lhs <= rhs


def verify_quadratic_polar_dispersion() -> dict[str, object]:
    checked_quadratics = 0
    for prime in (2, 3, 5):
        n = 3
        space = list(itertools.product(range(prime), repeat=n))
        card_v = len(space)
        quad_specs = [
            (
                lambda x: (x[0] * x[0] + x[1] * x[2] + x[2] + 1) % prime,
                lambda v: ((2 * v[0]) % prime, v[2] % prime, v[1] % prime),
            ),
            (
                lambda x: (x[0] * x[1]) % prime,
                lambda v: (v[1] % prime, v[0] % prime, 0),
            ),
            (
                lambda x: (x[0] * x[0]) % prime,
                lambda v: ((2 * v[0]) % prime, 0, 0),
            ),
        ]
        for q_fn, b_fn in quad_specs:
            q_zero = q_fn((0, 0, 0))
            for u in space[:12]:
                for v in space[:12]:
                    uv = tuple((u[i] + v[i]) % prime for i in range(n))
                    lhs = (q_fn(uv) - q_fn(u)) % prime
                    bv = b_fn(v)
                    rhs = (sum(bv[i] * u[i] for i in range(n)) + q_fn(v) - q_zero) % prime
                    if lhs != rhs:
                        raise ValueError(f"Polar identity failed at p={prime}")
            basis_images = [b_fn((1, 0, 0)), b_fn((0, 1, 0)), b_fn((0, 0, 1))]
            polar_rank = rank_mod_prime(basis_images, prime)
            counts = {c: 0 for c in range(prime)}
            for u in space:
                counts[q_fn(u)] += 1
            l2_lhs = sum((prime * counts[c] - card_v) ** 2 for c in range(prime)) * (
                prime ** polar_rank
            )
            l2_rhs = prime * (prime - 1) * (card_v ** 2)
            if l2_lhs > l2_rhs:
                raise ValueError(f"L2 polar variance bound violated at p={prime}: {l2_lhs} > {l2_rhs}")
            for c in range(prime):
                if not check_polar_pointwise_bound(prime, counts[c], card_v, polar_rank):
                    raise ValueError(f"Pointwise polar bound violated at p={prime}")
            checked_quadratics += 1
    return {"quadratic_instances_checked": checked_quadratics}


def exists_linear_parity_oracle_circuit(
    n: int, k: int, num_oracles: int, lang: set[tuple[int, ...]]
) -> bool:
    inputs = list(itertools.product((0, 1), repeat=n))
    rows = list(itertools.product((0, 1), repeat=n))
    matrices = list(itertools.product(rows, repeat=k))
    for cand in itertools.combinations_with_replacement(matrices, num_oracles):
        oracles = [
            {
                tuple(sum(r[i] * x[i] for i in range(n)) % 2 for r in mat)
                for x in lang
            }
            for mat in cand
        ]
        if all(
            (
                all(
                    tuple(sum(r[i] * y[i] for i in range(n)) % 2 for r in cand[idx])
                    in oracles[idx]
                    for idx in range(num_oracles)
                )
                == (y in lang)
            )
            for y in inputs
        ):
            return True
    return False


def verify_magnification_locality_barrier() -> dict[str, object]:
    n, k = 3, 2
    rows = list(itertools.product((0, 1), repeat=n))
    matrices = list(itertools.product(rows, repeat=k))
    x0, y0 = (1, 0, 1), (0, 1, 1)
    collisions = sum(
        1
        for mat in matrices
        if tuple(sum(r[i] * x0[i] for i in range(n)) % 2 for r in mat)
        == tuple(sum(r[i] * y0[i] for i in range(n)) % 2 for r in mat)
    )
    if collisions * (1 << k) != len(matrices):
        raise ValueError("Linear projection collision count mismatch")

    lang = {(0, 0, 1), (1, 1, 0)}
    if 2 * len(lang) > (1 << k):
        raise ValueError("Sparsity precondition violated")
    if not exists_linear_parity_oracle_circuit(n, k, n + 1, lang):
        raise ValueError("Expected deterministic (n+1)-oracle circuit for sparse language")
    return {"collision_count": collisions, "oracle_gates": n + 1}


def run_all_checks() -> dict[str, object]:
    return {
        "pseudo_solution_rank_defect": verify_pseudo_solution_rank_defect(),
        "quadratic_polar_dispersion": verify_quadratic_polar_dispersion(),
        "magnification_locality": verify_magnification_locality_barrier(),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Print JSON verification report.")
    args = parser.parse_args()
    report = run_all_checks()
    if args.json:
        print(json.dumps(report, indent=2, default=str))
    else:
        print("All pseudo-solution and magnification checks PASSED:", report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
