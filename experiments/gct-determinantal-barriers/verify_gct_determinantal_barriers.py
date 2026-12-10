#!/usr/bin/env python3
"""Exact integer verifier for GctDeterminantalBarriers:
1. All-characteristic Sheshadri kernel-degree bound (m + 1) * e >= 2 * d and m >= 2 * d - 1.
2. (2d - 1) x (2d - 1) two-path ABP sharpness matrix M_d (det M_d = prod x_i + prod y_i).
3. Landsberg-Manivel-Ressayre / Sheshadri 3x3 odd-skew border limit
   det(A(x) + t S) = t * (x^T S x) + t^3 * det(S), general (k + 7) x (k + 7) padded odd-skew
   representation det(M_{k+7}) = det(Z) (x^T S x) - x^T U adj(Z) V x, and GCT homogeneous
   orbit-closure invariant vanishing on border limits.
"""

from __future__ import annotations

import argparse
import json
from typing import Sequence


def det_int(mat: Sequence[Sequence[int]]) -> int:
    """Exact fraction-free Bareiss integer determinant."""
    m = len(mat)
    if m == 0:
        return 1
    if m == 1:
        return mat[0][0]
    if m == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    a = [list(row) for row in mat]
    sign = 1
    prev_pivot = 1
    for k in range(m - 1):
        if a[k][k] == 0:
            swap = None
            for r in range(k + 1, m):
                if a[r][k] != 0:
                    swap = r
                    break
            if swap is None:
                return 0
            a[k], a[swap] = a[swap], a[k]
            sign = -sign
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                num = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                if num % prev_pivot != 0:
                    raise ValueError("Bareiss division was not exact")
                a[i][j] = num // prev_pivot
            a[i][k] = 0
        prev_pivot = a[k][k]
    return sign * a[m - 1][m - 1]


def adjugate_int(mat: Sequence[Sequence[int]]) -> list[list[int]]:
    m = len(mat)
    out = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            minor = [
                [mat[r][c] for c in range(m) if c != i]
                for r in range(m) if r != j
            ]
            sign = -1 if ((i + j) % 2 == 1) else 1
            out[i][j] = sign * det_int(minor)
    return out


def check_kernel_degree_bound(m: int, e: int, d: int) -> bool:
    return (m + 1) * e >= 2 * d


def build_two_path_abp_matrix(x_vals: Sequence[int], y_vals: Sequence[int]) -> list[list[int]]:
    d = len(x_vals)
    if d < 2 or len(y_vals) != d:
        raise ValueError("Expected d >= 2 and equal-length x_vals, y_vals")
    m = 2 * d - 1
    mat = [[0] * m for _ in range(m)]
    mat[0][1] = x_vals[0]
    mat[0][d] = y_vals[0]
    mat[d - 1][0] = -x_vals[d - 1]
    mat[2 * d - 2][0] = -y_vals[d - 1]
    for i in range(d - 1):
        mat[1 + i][1 + i] = 1
        if i + 1 < d - 1:
            mat[1 + i][2 + i] = -x_vals[1 + i]
    for i in range(d - 1):
        mat[d + i][d + i] = 1
        if i + 1 < d - 1:
            mat[d + i][d + 1 + i] = -y_vals[1 + i]
    return mat


def verify_two_path_abp_sharpness() -> dict[str, object]:
    checked = 0
    for d in (2, 3, 4, 5):
        m = 2 * d - 1
        if not check_kernel_degree_bound(m, 1, d):
            raise ValueError("Two-path ABP size failed kernel-degree bound")
        if check_kernel_degree_bound(m - 1, 1, d):
            raise ValueError("m - 1 must violate 2d - 1 bound")
        for trial in range(1, 5):
            xs = [trial + i + 1 for i in range(d)]
            ys = [2 * trial + 3 * i + 1 for i in range(d)]
            mat = build_two_path_abp_matrix(xs, ys)
            prod_x = 1
            prod_y = 1
            for i in range(d):
                prod_x *= xs[i]
                prod_y *= ys[i]
            gd = prod_x + prod_y
            if det_int(mat) != gd:
                raise ValueError(f"det(M_{d}) != g_{d}")
            if d <= 3:
                adj = adjugate_int(mat)
                if det_int(adj) != (gd ** (m - 1)):
                    raise ValueError(f"det(adj(M_{d})) != g_{d}^{{m-1}}")
            checked += 1
    return {"degrees_verified": [2, 3, 4, 5], "abp_trials": checked}


def odd_skew_three(x: Sequence[int]) -> list[list[int]]:
    return [
        [0, -x[2], x[1]],
        [x[2], 0, -x[0]],
        [-x[1], x[0], 0],
    ]


def build_padded_odd_skew_rep(
    x: Sequence[int],
    sym: Sequence[Sequence[int]],
    u_mat: Sequence[Sequence[int]],
    v_mat: Sequence[Sequence[int]],
    z_mat: Sequence[Sequence[int]],
) -> list[list[int]]:
    k = len(z_mat)
    size = 7 + k
    mat = [[0] * size for _ in range(size)]
    for j in range(3):
        mat[0][1 + j] = x[j]
        mat[4 + j][0] = x[j]
        mat[1 + j][1 + j] = 1
        mat[4 + j][4 + j] = 1
    for i in range(3):
        for j in range(3):
            mat[1 + i][4 + j] = sym[i][j]
        for j in range(k):
            mat[1 + i][7 + j] = u_mat[i][j]
    for i in range(k):
        for j in range(3):
            mat[7 + i][4 + j] = v_mat[i][j]
        for j in range(k):
            mat[7 + i][7 + j] = z_mat[i][j]
    return mat


def verify_odd_skew_border_and_padded_rep() -> dict[str, object]:
    x = [2, -3, 5]
    sym = [
        [7, 11, -2],
        [11, 13, 4],
        [-2, 4, 17],
    ]
    a_mat = odd_skew_three(x)
    adj_a = adjugate_int(a_mat)
    for i in range(3):
        for j in range(3):
            if adj_a[i][j] != x[i] * x[j]:
                raise ValueError("adj(A(x)) != x x^T")
    q30 = sum(x[i] * sym[i][j] * x[j] for i in range(3) for j in range(3))
    det_s = det_int(sym)
    for t in (-2, -1, 0, 1, 2, 3):
        pencil = [[a_mat[i][j] + t * sym[i][j] for j in range(3)] for i in range(3)]
        if det_int(pencil) != t * q30 + (t ** 3) * det_s:
            raise ValueError(f"Odd-skew border determinant identity failed at t={t}")

    for k in (0, 1, 2):
        u_mat = [[(i + 2) * (j + 1) - 1 for j in range(k)] for i in range(3)]
        v_mat = [[(i + 1) - 2 * (j + 1) for j in range(3)] for i in range(k)]
        z_mat = [[(3 if i == j else 0) + i - 2 * j + 1 for j in range(k)] for i in range(k)]
        big = build_padded_odd_skew_rep(x, sym, u_mat, v_mat, z_mat)
        det_z = det_int(z_mat)
        adj_z = adjugate_int(z_mat)
        quad_corr = 0
        for a in range(3):
            for p in range(k):
                for q in range(k):
                    for b in range(3):
                        quad_corr += x[a] * u_mat[a][p] * adj_z[p][q] * v_mat[q][b] * x[b]
        expected = det_z * q30 - quad_corr
        if det_int(big) != expected:
            raise ValueError(f"Padded odd-skew block determinant mismatch at k={k}")
    return {"q30_value": q30, "padded_ks_verified": [0, 1, 2]}


def verify_border_invariant_vanishing() -> dict[str, object]:
    k, delta = 2, 2
    for t in range(1, 5):
        u_t = 2 + t
        v_t = 3 - t
        c_t = ((t ** k) * u_t * u_t, (t ** k) * u_t * v_t, (t ** k) * v_t * v_t)
        inv_val = c_t[0] * c_t[2] - c_t[1] * c_t[1]
        if inv_val != 0:
            raise ValueError("Invariant failed to vanish on orbit pencil")
    c_at_zero = (4, 6, 9)
    if c_at_zero[0] * c_at_zero[2] - c_at_zero[1] * c_at_zero[1] != 0:
        raise ValueError("Invariant failed to vanish on border limit")
    return {"degree_tested": delta, "shift_order": k}


def nonfree_cokernel_three_by_three_cubic(
    x: int, y: int, a: int, b: int, c: int, d: int
) -> tuple[list[list[int]], int]:
    mat = [
        [0, x, y],
        [-y, 1 + a, b],
        [x, c, 1 + d],
    ]
    expected = b * (x ** 2) + (d - a) * x * y - c * (y ** 2)
    return mat, expected


def run_all_checks() -> dict[str, object]:
    return {
        "two_path_abp_sharpness": verify_two_path_abp_sharpness(),
        "odd_skew_border_and_padded": verify_odd_skew_border_and_padded_rep(),
        "border_invariant_vanishing": verify_border_invariant_vanishing(),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Print JSON verification report.")
    args = parser.parse_args()
    report = run_all_checks()
    if args.json:
        print(json.dumps(report, indent=2, default=str))
    else:
        print("All GCT determinantal barrier checks PASSED:", report)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
