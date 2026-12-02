#!/usr/bin/env python3
"""Exact finite-field constructive verifier for generalized matrix commutators.

Accompanies the Lean 4 proof in ``TruthMines/MatrixGeneralizedCommutator/``
for the ``R = M_n(F)`` part of Question 7.2 of de Mello and Saini
(arXiv:2610.04466, ``q:CSA subspace``). The universal theorem for every field F
and every dimension n is proved in Lean; this script executes exhaustive and
deterministic sampled checks on specified finite prime fields F_p (p in {2,3,5})
for the generalized commutator map

    Phi_{A, B}(X, Y) = A X Y - B Y X

and its three-way subspace classification:
  - A * sl_n(F_p) = {Z in M_n(F_p) : tr(A^{-1} Z) = 0}  when A = B is invertible;
  - A M_n(F_p)                                          when A = B is singular;
  - A M_n(F_p) + B M_n(F_p)                             when A != B.

Every witness is constructed directly without brute-force search over GL_n(F_p):
  1. For trace-zero matrices M in sl_n(F_p), the Krylov-permutation block-shift
     Albert-Muckenhoupt-Shoda algorithm constructs explicit (X, Y) with
     X Y - Y X = M, uniformly handling non-scalar matrices, scalar matrices in
     characteristic p | n, and characteristic 2.
  2. For singular A = B, the rank-1 trace-1 kernel-shift construction maps every
     element A W in A M_n(F_p) to a trace-zero M with A M = A W and factors M
     as X Y - Y X so that Phi_{A, A}(X, Y) = A W.
  3. For distinct pairs A != B, the column-sum lifting and full-sum witness
     constructions produce an explicit invertible X_0 in GL_n(F_p) whose linear
     slice psi_{X_0}^{A, B}(Y) = A X_0 Y - B Y X_0 satisfies both
     Im(psi_{X_0}^{A, B}) subseteq A M_n(F_p) + B M_n(F_p) and
     rank(psi_{X_0}^{A, B}) = n * dim(col(A) + col(B)), proving exact equality.

All arithmetic is exact modulo prime p. No floats and no assert statements
appear anywhere in this module.
"""

from __future__ import annotations

from collections.abc import Mapping, Set as AbstractSet
from dataclasses import dataclass
import random
from types import MappingProxyType
from typing import Dict, List, Sequence, Tuple


Matrix = Tuple[Tuple[int, ...], ...]

DISTINCT_SUBCASE_KEYS: Tuple[str, ...] = (
    "r<n",
    "A_inv",
    "B_inv",
    "both_sing_d2=0",
    "both_sing_d2>0",
)

DEFAULT_STRESS_SEED: int = 202610
DEFAULT_DIMENSION_ONE_PRIMES: Tuple[int, ...] = (2, 3, 5)
DEFAULT_EQUAL_HIGHER_CONFIGS: Tuple[Tuple[int, int, int], ...] = (
    (3, 2, 24),
    (3, 3, 24),
    (3, 5, 20),
    (4, 2, 24),
    (4, 3, 20),
    (5, 2, 18),
)
DEFAULT_STRESS_CONFIGS: Tuple[Tuple[int, int, int], ...] = (
    (2, 3, 120),
    (3, 2, 180),
    (3, 3, 150),
    (3, 5, 120),
    (4, 2, 100),
    (4, 3, 80),
    (5, 2, 48),
)


class VerificationFailure(RuntimeError):
    """Raised when an exact mathematical verification check fails."""


def _require_condition(condition: bool, message: str) -> None:
    """Raise VerificationFailure if condition is False."""
    if not condition:
        raise VerificationFailure(message)


def require_strict_int(value: object, label: str) -> int:
    """Validate that value is an exact built-in int (rejecting bool and subclasses)."""
    if type(value) is not int:
        raise ValueError(f"{label} must be an exact int, got {type(value).__name__}")
    return value


def require_strict_bool(value: object, label: str) -> bool:
    """Validate that value is an exact built-in bool."""
    if type(value) is not bool:
        raise ValueError(f"{label} must be an exact bool, got {type(value).__name__}")
    return value


def is_prime_int(candidate: int) -> bool:
    """Return True if candidate is a rational prime."""
    value = require_strict_int(candidate, "candidate")
    if value < 2:
        return False
    if value == 2:
        return True
    if value % 2 == 0:
        return False
    divisor = 3
    while divisor * divisor <= value:
        if value % divisor == 0:
            return False
        divisor += 2
    return True


def require_prime(prime: object, label: str = "prime") -> int:
    """Validate that prime is an exact rational prime integer."""
    value = require_strict_int(prime, label)
    if not is_prime_int(value):
        raise ValueError(f"{label} must be a prime integer, got {value}")
    return value


def require_dimension(dimension: object, label: str = "dimension") -> int:
    """Validate that dimension is an exact positive integer."""
    value = require_strict_int(dimension, label)
    if value < 1:
        raise ValueError(f"{label} must be >= 1, got {value}")
    return value


def require_field_entry(value: object, prime: int, label: str) -> int:
    """Validate that value is an exact int in [0, prime - 1]."""
    valid_prime = require_prime(prime, "prime")
    checked = require_strict_int(value, label)
    if not (0 <= checked < valid_prime):
        raise ValueError(
            f"{label} must be in [0, {valid_prime - 1}], got {checked}"
        )
    return checked


def require_strict_sequence(raw: object, label: str) -> Tuple[object, ...]:
    """Convert an ordered non-string/non-bytes/non-mapping/non-set container to a tuple."""
    if isinstance(raw, (str, bytes, bytearray, memoryview, Mapping, AbstractSet)):
        raise ValueError(
            f"{label} must be a sequence of items, got {type(raw).__name__}"
        )
    try:
        items = tuple(raw)  # type: ignore[arg-type]
    except (TypeError, NotImplementedError) as exc:
        raise ValueError(f"{label} is not an iterable sequence: {exc}") from exc
    return items


def require_matrix_mod_p(
    raw: object,
    prime: int,
    label: str = "matrix",
    expected_rows: int | None = None,
    expected_cols: int | None = None,
) -> Matrix:
    """Validate a nonempty rectangular matrix over F_p without short-circuiting."""
    valid_prime = require_prime(prime, "prime")
    exp_rows = (
        require_dimension(expected_rows, "expected_rows")
        if expected_rows is not None
        else None
    )
    exp_cols = (
        require_dimension(expected_cols, "expected_cols")
        if expected_cols is not None
        else None
    )
    rows_raw = require_strict_sequence(raw, label)
    if len(rows_raw) == 0:
        raise ValueError(f"{label} must be a nonempty matrix")
    row_tuples: List[Tuple[object, ...]] = []
    for row_index, row_raw in enumerate(rows_raw):
        row_seq = require_strict_sequence(row_raw, f"{label}[{row_index}]")
        if len(row_seq) == 0:
            raise ValueError(f"{label}[{row_index}] must be nonempty")
        row_tuples.append(row_seq)
    col_count = len(row_tuples[0])
    validated_rows: List[Tuple[int, ...]] = []
    for row_index, row in enumerate(row_tuples):
        validated_row: List[int] = []
        for col_index, entry in enumerate(row):
            validated_row.append(
                require_field_entry(
                    entry,
                    valid_prime,
                    f"{label}[{row_index}][{col_index}]",
                )
            )
        if len(validated_row) != col_count:
            raise ValueError(
                f"{label} must be rectangular (expected {col_count} columns, "
                f"row {row_index} has {len(validated_row)})"
            )
        validated_rows.append(tuple(validated_row))
    row_count = len(validated_rows)
    if exp_rows is not None and row_count != exp_rows:
        raise ValueError(f"{label} must have {exp_rows} rows, got {row_count}")
    if exp_cols is not None and col_count != exp_cols:
        raise ValueError(f"{label} must have {exp_cols} columns, got {col_count}")
    return tuple(validated_rows)


def require_square_matrix_mod_p(
    raw: object,
    prime: int,
    label: str = "matrix",
    expected_dim: int | None = None,
) -> Matrix:
    """Validate a nonempty square matrix over F_p without short-circuiting."""
    valid_prime = require_prime(prime, "prime")
    exp_dim = (
        require_dimension(expected_dim, "expected_dim")
        if expected_dim is not None
        else None
    )
    matrix = require_matrix_mod_p(raw, valid_prime, label)
    row_count = len(matrix)
    col_count = len(matrix[0])
    if row_count != col_count:
        raise ValueError(f"{label} must be square, got {row_count} x {col_count}")
    if exp_dim is not None and row_count != exp_dim:
        raise ValueError(f"{label} must have dimension {exp_dim}, got {row_count}")
    return matrix


def _require_prime_tuple(raw: object, label: str) -> Tuple[int, ...]:
    if type(raw) is not tuple or len(raw) == 0:
        raise ValueError(f"{label} must be a nonempty tuple of primes")
    result: List[int] = []
    for idx, item in enumerate(raw):
        result.append(require_prime(item, f"{label}[{idx}]"))
    if len(set(result)) != len(result):
        raise ValueError(f"{label} must not contain duplicate primes")
    return tuple(result)


def _require_subcase_dict(raw: object, label: str) -> Mapping[str, int]:
    if type(raw) not in (dict, MappingProxyType):
        raise ValueError(
            f"{label} must be an exact dict or MappingProxyType, got {type(raw).__name__}"
        )
    for key in raw.keys():
        if type(key) is not str:
            raise ValueError(f"{label} keys must be exact str, got {type(key).__name__}")
    expected_keys = set(DISTINCT_SUBCASE_KEYS)
    if set(raw.keys()) != expected_keys:
        raise ValueError(
            f"{label} keys must equal {DISTINCT_SUBCASE_KEYS}, got {tuple(raw.keys())}"
        )
    validated: Dict[str, int] = {}
    for key in DISTINCT_SUBCASE_KEYS:
        val = require_strict_int(raw[key], f"{label}[{key!r}]")
        if val < 0:
            raise ValueError(f"{label}[{key!r}] must be non-negative, got {val}")
        validated[key] = val
    return MappingProxyType(validated)


# ---------------------------------------------------------------------------
# Fast internal F_p linear algebra primitives (on already-validated matrices)
# ---------------------------------------------------------------------------


def _freeze(rows: Sequence[Sequence[int]]) -> Matrix:
    return tuple(tuple(row) for row in rows)


def _mat_zero_fast(rows: int, cols: int) -> Matrix:
    zero_row = (0,) * cols
    return (zero_row,) * rows


def _mat_eye_fast(dim: int) -> Matrix:
    return tuple(
        tuple(1 if i == j else 0 for j in range(dim))
        for i in range(dim)
    )


def _mat_add_fast(left: Matrix, right: Matrix, prime: int) -> Matrix:
    return tuple(
        tuple((left[i][j] + right[i][j]) % prime for j in range(len(left[0])))
        for i in range(len(left))
    )


def _mat_sub_fast(left: Matrix, right: Matrix, prime: int) -> Matrix:
    return tuple(
        tuple((left[i][j] - right[i][j]) % prime for j in range(len(left[0])))
        for i in range(len(left))
    )


def _mat_mul_fast(left: Matrix, right: Matrix, prime: int) -> Matrix:
    row_count = len(left)
    inner_dim = len(right)
    col_count = len(right[0])
    right_cols = [
        [right[k][j] for k in range(inner_dim)]
        for j in range(col_count)
    ]
    result: List[Tuple[int, ...]] = []
    for i in range(row_count):
        left_row = left[i]
        out_row: List[int] = []
        for j in range(col_count):
            col_vec = right_cols[j]
            acc = 0
            for k in range(inner_dim):
                acc += left_row[k] * col_vec[k]
            out_row.append(acc % prime)
        result.append(tuple(out_row))
    return tuple(result)


def _mat_transpose_fast(matrix: Matrix) -> Matrix:
    row_count = len(matrix)
    col_count = len(matrix[0])
    return tuple(
        tuple(matrix[i][j] for i in range(row_count))
        for j in range(col_count)
    )


def _rref_fast(matrix: Matrix, prime: int) -> Tuple[Matrix, Tuple[int, ...]]:
    work = [list(row) for row in matrix]
    row_count = len(work)
    col_count = len(work[0])
    pivots: List[int] = []
    pivot_row = 0
    for col in range(col_count):
        if pivot_row == row_count:
            break
        found: int | None = None
        for row_idx in range(pivot_row, row_count):
            if work[row_idx][col] != 0:
                found = row_idx
                break
        if found is None:
            continue
        if found != pivot_row:
            work[pivot_row], work[found] = work[found], work[pivot_row]
        piv_val = work[pivot_row][col]
        if piv_val != 1:
            inv = pow(piv_val, -1, prime)
            work[pivot_row] = [(entry * inv) % prime for entry in work[pivot_row]]
        piv_vec = work[pivot_row]
        for row_idx in range(row_count):
            if row_idx != pivot_row:
                factor = work[row_idx][col]
                if factor != 0:
                    cur_vec = work[row_idx]
                    work[row_idx] = [
                        (cur_vec[j] - factor * piv_vec[j]) % prime
                        for j in range(col_count)
                    ]
        pivots.append(col)
        pivot_row += 1
    return _freeze(work), tuple(pivots)


def _mat_rank_fast(matrix: Matrix, prime: int) -> int:
    _, pivots = _rref_fast(matrix, prime)
    return len(pivots)


def _mat_det_fast(matrix: Matrix, prime: int) -> int:
    dim = len(matrix)
    work = [list(row) for row in matrix]
    det = 1
    for col in range(dim):
        found: int | None = None
        for row_idx in range(col, dim):
            if work[row_idx][col] != 0:
                found = row_idx
                break
        if found is None:
            return 0
        if found != col:
            work[col], work[found] = work[found], work[col]
            det = (-det) % prime
        piv = work[col][col]
        det = (det * piv) % prime
        inv = pow(piv, -1, prime)
        piv_row = work[col]
        for row_idx in range(col + 1, dim):
            factor = work[row_idx][col]
            if factor != 0:
                scale = (factor * inv) % prime
                cur_row = work[row_idx]
                for j in range(col + 1, dim):
                    cur_row[j] = (cur_row[j] - scale * piv_row[j]) % prime
                cur_row[col] = 0
    return det


def _mat_inv_fast(matrix: Matrix, prime: int) -> Matrix | None:
    dim = len(matrix)
    augmented = tuple(
        matrix[i] + tuple(1 if i == j else 0 for j in range(dim))
        for i in range(dim)
    )
    reduced, pivots = _rref_fast(augmented, prime)
    if len(pivots) < dim or pivots[-1] >= dim:
        return None
    return tuple(row[dim:] for row in reduced)


def _mat_vec_mul_fast(matrix: Matrix, vec: Tuple[int, ...], prime: int) -> Tuple[int, ...]:
    return tuple(
        sum(row[j] * vec[j] for j in range(len(vec))) % prime
        for row in matrix
    )


def _extend_rows_to_gl_fast(rows_mat: Matrix, prime: int) -> Matrix:
    """Given r x n matrix of full row rank r, return invertible n x n matrix with top r rows equal to rows_mat."""
    row_count = len(rows_mat)
    col_count = len(rows_mat[0])
    _, pivots = _rref_fast(rows_mat, prime)
    _require_condition(
        len(pivots) == row_count,
        f"Expected full row rank {row_count}, got {len(pivots)}",
    )
    pivot_set = set(pivots)
    extended: List[Tuple[int, ...]] = list(rows_mat)
    for col in range(col_count):
        if col not in pivot_set:
            extended.append(tuple(1 if j == col else 0 for j in range(col_count)))
    result = tuple(extended)
    _require_condition(
        _mat_det_fast(result, prime) != 0,
        "Row extension failed to produce an invertible matrix",
    )
    return result


def _extend_cols_to_gl_fast(cols_mat: Matrix, prime: int) -> Matrix:
    """Given n x r matrix of full column rank r, return invertible n x n matrix with left r columns equal to cols_mat."""
    return _mat_transpose_fast(_extend_rows_to_gl_fast(_mat_transpose_fast(cols_mat), prime))


def _right_reduce_to_identity_fast(rows_mat: Matrix, prime: int) -> Matrix:
    """Given k x n matrix U of full row rank k, return Q in GL_n(F_p) with U Q = (0 | I_k)."""
    row_count = len(rows_mat)
    col_count = len(rows_mat[0])
    extended_top = _extend_rows_to_gl_fast(rows_mat, prime)
    reordered = extended_top[row_count:] + extended_top[:row_count]
    mat_q = _mat_inv_fast(reordered, prime)
    _require_condition(mat_q is not None, "Right-reduction basis matrix is singular")
    reduced_prod = _mat_mul_fast(rows_mat, mat_q, prime)  # type: ignore[arg-type]
    for i in range(row_count):
        for j in range(col_count):
            expected = 1 if j == (col_count - row_count + i) else 0
            _require_condition(
                reduced_prod[i][j] == expected,
                f"Right-reduction check failed at ({i}, {j})",
            )
    return mat_q  # type: ignore[return-value]


def _left_nullspace_fast(matrix: Matrix, prime: int) -> Tuple[Tuple[int, ...], ...]:
    """Return basis rows for the left nullspace {v^T : v^T M = 0} of an m x k matrix."""
    transposed = _mat_transpose_fast(matrix)
    reduced, pivots = _rref_fast(transposed, prime)
    row_count = len(matrix)
    pivot_set = set(pivots)
    basis: List[Tuple[int, ...]] = []
    for free_col in range(row_count):
        if free_col not in pivot_set:
            vec = [0] * row_count
            vec[free_col] = 1
            for piv_row_idx, piv_col in enumerate(pivots):
                vec[piv_col] = (-reduced[piv_row_idx][free_col]) % prime
            basis.append(tuple(vec))
    return tuple(basis)


# ---------------------------------------------------------------------------
# Public validated F_p linear algebra API
# ---------------------------------------------------------------------------


def mat_zero(rows: int, cols: int) -> Matrix:
    """Return the rows x cols zero matrix."""
    valid_rows = require_dimension(rows, "rows")
    valid_cols = require_dimension(cols, "cols")
    return _mat_zero_fast(valid_rows, valid_cols)


def mat_eye(dimension: int) -> Matrix:
    """Return the dimension x dimension identity matrix."""
    valid_dim = require_dimension(dimension, "dimension")
    return _mat_eye_fast(valid_dim)


def mat_add(left: object, right: object, prime: int) -> Matrix:
    """Return left + right over F_p."""
    valid_prime = require_prime(prime, "prime")
    mat_l = require_matrix_mod_p(left, valid_prime, "left")
    mat_r = require_matrix_mod_p(
        right,
        valid_prime,
        "right",
        expected_rows=len(mat_l),
        expected_cols=len(mat_l[0]),
    )
    return _mat_add_fast(mat_l, mat_r, valid_prime)


def mat_sub(left: object, right: object, prime: int) -> Matrix:
    """Return left - right over F_p."""
    valid_prime = require_prime(prime, "prime")
    mat_l = require_matrix_mod_p(left, valid_prime, "left")
    mat_r = require_matrix_mod_p(
        right,
        valid_prime,
        "right",
        expected_rows=len(mat_l),
        expected_cols=len(mat_l[0]),
    )
    return _mat_sub_fast(mat_l, mat_r, valid_prime)


def mat_mul(left: object, right: object, prime: int) -> Matrix:
    """Return left @ right over F_p."""
    valid_prime = require_prime(prime, "prime")
    mat_l = require_matrix_mod_p(left, valid_prime, "left")
    mat_r = require_matrix_mod_p(right, valid_prime, "right", expected_rows=len(mat_l[0]))
    return _mat_mul_fast(mat_l, mat_r, valid_prime)


def mat_transpose(matrix: object, prime: int) -> Matrix:
    """Return the transpose of a matrix over F_p."""
    valid_prime = require_prime(prime, "prime")
    mat = require_matrix_mod_p(matrix, valid_prime, "matrix")
    return _mat_transpose_fast(mat)


def mat_trace(matrix: object, prime: int) -> int:
    """Return tr(matrix) mod prime."""
    valid_prime = require_prime(prime, "prime")
    mat = require_square_matrix_mod_p(matrix, valid_prime, "matrix")
    return sum(mat[i][i] for i in range(len(mat))) % valid_prime


def rref_mod_p(matrix: object, prime: int) -> Tuple[Matrix, Tuple[int, ...]]:
    """Return (reduced row echelon form, pivot column indices) over F_p."""
    valid_prime = require_prime(prime, "prime")
    mat = require_matrix_mod_p(matrix, valid_prime, "matrix")
    return _rref_fast(mat, valid_prime)


def mat_rank_mod_p(matrix: object, prime: int) -> int:
    """Return the rank of matrix over F_p."""
    valid_prime = require_prime(prime, "prime")
    mat = require_matrix_mod_p(matrix, valid_prime, "matrix")
    return _mat_rank_fast(mat, valid_prime)


def mat_det_mod_p(matrix: object, prime: int) -> int:
    """Return det(matrix) mod prime."""
    valid_prime = require_prime(prime, "prime")
    mat = require_square_matrix_mod_p(matrix, valid_prime, "matrix")
    return _mat_det_fast(mat, valid_prime)


def mat_inv_mod_p(matrix: object, prime: int) -> Matrix | None:
    """Return the inverse of matrix over F_p, or None if singular."""
    valid_prime = require_prime(prime, "prime")
    mat = require_square_matrix_mod_p(matrix, valid_prime, "matrix")
    return _mat_inv_fast(mat, valid_prime)


def generalized_commutator(
    mat_a: object,
    mat_b: object,
    mat_x: object,
    mat_y: object,
    prime: int,
) -> Matrix:
    """Return Phi_{A, B}(X, Y) = A X Y - B Y X over F_p."""
    valid_prime = require_prime(prime, "prime")
    a_mat = require_square_matrix_mod_p(mat_a, valid_prime, "mat_a")
    dim = len(a_mat)
    b_mat = require_square_matrix_mod_p(mat_b, valid_prime, "mat_b", expected_dim=dim)
    x_mat = require_square_matrix_mod_p(mat_x, valid_prime, "mat_x", expected_dim=dim)
    y_mat = require_square_matrix_mod_p(mat_y, valid_prime, "mat_y", expected_dim=dim)
    left_term = _mat_mul_fast(_mat_mul_fast(a_mat, x_mat, valid_prime), y_mat, valid_prime)
    right_term = _mat_mul_fast(_mat_mul_fast(b_mat, y_mat, valid_prime), x_mat, valid_prime)
    return _mat_sub_fast(left_term, right_term, valid_prime)


# ---------------------------------------------------------------------------
# Constructive witness algorithms (zero search)
# ---------------------------------------------------------------------------


def _in_span_fast(basis_cols: List[Tuple[int, ...]], vec: Tuple[int, ...], prime: int) -> bool:
    """Return True if vec lies in the F_p-span of linearly independent columns basis_cols."""
    if not basis_cols:
        return all(entry == 0 for entry in vec)
    dim = len(vec)
    augmented = tuple(
        tuple(col[row] for col in basis_cols) + (vec[row],)
        for row in range(dim)
    )
    return _mat_rank_fast(augmented, prime) == len(basis_cols)


def _construct_commutator_factors_fast(target: Matrix, prime: int) -> Tuple[Matrix, Matrix]:
    """Krylov-permutation block-shift Albert-Muckenhoupt-Shoda commutator factorization.

    Given any n x n trace-zero matrix M over F_p (including scalar matrices when
    p | n and matrices over F_2), constructs explicit X, Y in M_n(F_p) with
    X Y - Y X = M directly with zero search.
    """
    dim = len(target)
    if dim == 1:
        zero_one = _mat_zero_fast(1, 1)
        return zero_one, zero_one

    # Step 1: Krylov chain basis decomposition.
    # For every non-last basis vector e_j, M e_j = e_{j+1} exactly.
    # For every last basis vector e_j, M e_j lies in span(e_0, ..., e_j).
    basis_cols: List[Tuple[int, ...]] = []
    is_last: List[bool] = []
    for coord in range(dim):
        if len(basis_cols) == dim:
            break
        vec = tuple(1 if i == coord else 0 for i in range(dim))
        if _in_span_fast(basis_cols, vec, prime):
            continue
        while True:
            basis_cols.append(vec)
            next_vec = _mat_vec_mul_fast(target, vec, prime)
            if _in_span_fast(basis_cols, next_vec, prime):
                is_last.append(True)
                break
            is_last.append(False)
            vec = next_vec

    _require_condition(
        len(basis_cols) == dim,
        f"Krylov basis construction produced {len(basis_cols)} vectors, expected {dim}",
    )

    # Step 2: Permute basis to (shift_indices, last_indices).
    # In this basis, M2 = Q^{-1} M Q = [[A, B], [C, D]] where:
    #   - A (m x m) has nonzero entries only on the first subdiagonal (i == j + 1);
    #   - D (s x s) is upper triangular with tr(D) == 0 (mod p).
    shift_indices = [idx for idx in range(dim) if not is_last[idx]]
    last_indices = [idx for idx in range(dim) if is_last[idx]]
    m_size = len(shift_indices)
    s_size = len(last_indices)
    _require_condition(
        s_size >= 1 and m_size + s_size == dim,
        f"Invalid Krylov partition sizes m={m_size}, s={s_size} for dim={dim}",
    )

    ordered_cols = [basis_cols[idx] for idx in shift_indices + last_indices]
    mat_q = tuple(
        tuple(ordered_cols[j][i] for j in range(dim))
        for i in range(dim)
    )
    mat_q_inv = _mat_inv_fast(mat_q, prime)
    _require_condition(mat_q_inv is not None, "Krylov-permutation basis matrix is singular")
    mat_m2 = _mat_mul_fast(_mat_mul_fast(mat_q_inv, target, prime), mat_q, prime)  # type: ignore[arg-type]

    # Verify structural invariants of A and D directly.
    for i in range(m_size):
        for j in range(m_size):
            if i != j + 1:
                _require_condition(
                    mat_m2[i][j] == 0,
                    f"Krylov top-left block A has unexpected entry at ({i}, {j}): {mat_m2[i][j]}",
                )
    for i in range(s_size):
        for j in range(i):
            _require_condition(
                mat_m2[m_size + i][m_size + j] == 0,
                f"Krylov bottom-right block D is not upper triangular at ({i}, {j})",
            )
    d_trace = sum(mat_m2[m_size + i][m_size + i] for i in range(s_size)) % prime
    _require_condition(
        d_trace == 0,
        f"Krylov bottom-right block D must have trace 0 mod {prime}, got {d_trace}",
    )

    # Step 3: Block-shift witness X2 = diag(L_m, I_s + J_s) and explicit Y2.
    # L_m has 1s on first subdiagonal (i == j + 1); J_s has 1s on first superdiagonal (j == i + 1).
    x2_rows = [[0] * dim for _ in range(dim)]
    for j in range(m_size - 1):
        x2_rows[j + 1][j] = 1
    for i in range(s_size):
        x2_rows[m_size + i][m_size + i] = 1
        if i + 1 < s_size:
            x2_rows[m_size + i][m_size + i + 1] = 1
    mat_x2 = _freeze(x2_rows)

    y2_rows = [[0] * dim for _ in range(dim)]

    # Block (1, 1): L_m Y11 - Y11 L_m = A via diagonal Y11.
    if m_size > 0:
        diag_val = 0
        y2_rows[0][0] = 0
        for j in range(m_size - 1):
            diag_val = (diag_val - mat_m2[j + 1][j]) % prime
            y2_rows[j + 1][j + 1] = diag_val

    # Block (2, 2): J_s Y22 - Y22 J_s = D for upper-triangular trace-zero D.
    acc_trace = 0
    for i in range(s_size - 1):
        acc_trace = (acc_trace + mat_m2[m_size + i][m_size + i]) % prime
        y2_rows[m_size + i + 1][m_size + i] = acc_trace
    for diag_offset in range(1, s_size):
        for i in range(s_size - diag_offset):
            prev_val = y2_rows[m_size + i][m_size + i + diag_offset - 1]
            d_entry = mat_m2[m_size + i][m_size + i + diag_offset]
            y2_rows[m_size + i + 1][m_size + i + diag_offset] = (prev_val + d_entry) % prime

    # Off-diagonal Sylvester blocks via finite nilpotent Neumann series (length <= m + s - 1).
    if m_size > 0:
        # Block (1, 2): L_m Y12 - Y12 (I_s + J_s) = B  <=>  (I - N)(Y12) = -B
        # where N(Z) = L_m Z - Z J_s is nilpotent with N^{m + s - 1} = 0.
        term_b = [
            [(-mat_m2[i][m_size + j]) % prime for j in range(s_size)]
            for i in range(m_size)
        ]
        y12_acc = [row[:] for row in term_b]
        for _ in range(m_size + s_size - 2):
            next_b = [[0] * s_size for _ in range(m_size)]
            nonzero = False
            for i in range(m_size):
                for j in range(s_size):
                    left_val = term_b[i - 1][j] if i > 0 else 0
                    right_val = term_b[i][j - 1] if j > 0 else 0
                    val = (left_val - right_val) % prime
                    if val != 0:
                        nonzero = True
                    next_b[i][j] = val
                    y12_acc[i][j] = (y12_acc[i][j] + val) % prime
            if not nonzero:
                break
            term_b = next_b
        for i in range(m_size):
            for j in range(s_size):
                y2_rows[i][m_size + j] = y12_acc[i][j]

        # Block (2, 1): (I_s + J_s) Y21 - Y21 L_m = C  <=>  (I - M)(Y21) = C
        # where M(Z) = Z L_m - J_s Z is nilpotent with M^{m + s - 1} = 0.
        term_c = [
            [mat_m2[m_size + i][j] for j in range(m_size)]
            for i in range(s_size)
        ]
        y21_acc = [row[:] for row in term_c]
        for _ in range(m_size + s_size - 2):
            next_c = [[0] * m_size for _ in range(s_size)]
            nonzero = False
            for i in range(s_size):
                for j in range(m_size):
                    right_shift = term_c[i][j + 1] if j + 1 < m_size else 0
                    up_shift = term_c[i + 1][j] if i + 1 < s_size else 0
                    val = (right_shift - up_shift) % prime
                    if val != 0:
                        nonzero = True
                    next_c[i][j] = val
                    y21_acc[i][j] = (y21_acc[i][j] + val) % prime
            if not nonzero:
                break
            term_c = next_c
        for i in range(s_size):
            for j in range(m_size):
                y2_rows[m_size + i][j] = y21_acc[i][j]

    mat_y2 = _freeze(y2_rows)
    mat_x = _mat_mul_fast(_mat_mul_fast(mat_q, mat_x2, prime), mat_q_inv, prime)  # type: ignore[arg-type]
    mat_y = _mat_mul_fast(_mat_mul_fast(mat_q, mat_y2, prime), mat_q_inv, prime)  # type: ignore[arg-type]

    comm = _mat_sub_fast(
        _mat_mul_fast(mat_x, mat_y, prime),
        _mat_mul_fast(mat_y, mat_x, prime),
        prime,
    )
    _require_condition(
        comm == target,
        "Krylov-permutation block-shift factorization failed to reproduce target matrix",
    )
    return mat_x, mat_y


def construct_commutator_factors(target: object, prime: int) -> Tuple[Matrix, Matrix]:
    """Construct explicit (X, Y) in M_n(F_p) with X Y - Y X = target for trace-zero target."""
    valid_prime = require_prime(prime, "prime")
    mat = require_square_matrix_mod_p(target, valid_prime, "target")
    trace_val = sum(mat[i][i] for i in range(len(mat))) % valid_prime
    if trace_val != 0:
        raise ValueError(
            f"target must have trace 0 mod {valid_prime}, got trace {trace_val}"
        )
    return _construct_commutator_factors_fast(mat, valid_prime)


def _construct_equal_singular_witness_fast(
    mat_a: Matrix,
    right_factor: Matrix,
    prime: int,
) -> Tuple[Matrix, Matrix]:
    """Rank-1 trace-1 kernel-shift witness for singular A = B: returns (X, Y) with A(XY - YX) = A W."""
    dim = len(mat_a)
    zero_mat = _mat_zero_fast(dim, dim)
    if mat_a == zero_mat:
        return zero_mat, zero_mat

    # Find a nonzero kernel vector v in ker(A) directly from RREF(A).
    reduced, pivots = _rref_fast(mat_a, prime)
    _require_condition(
        len(pivots) < dim,
        "Expected singular matrix A in equal-singular witness construction",
    )
    pivot_set = set(pivots)
    free_col = next(col for col in range(dim) if col not in pivot_set)
    kernel_vec = [0] * dim
    kernel_vec[free_col] = 1
    for piv_row_idx, piv_col in enumerate(pivots):
        kernel_vec[piv_col] = (-reduced[piv_row_idx][free_col]) % prime
    kernel_tuple = tuple(kernel_vec)

    # Verify A v = 0 and build rank-1 trace-1 shift R = v * (v_k^{-1} e_k^T).
    av_vec = _mat_vec_mul_fast(mat_a, kernel_tuple, prime)
    _require_condition(
        all(entry == 0 for entry in av_vec),
        "Constructed kernel vector failed A v = 0",
    )
    pivot_coord = next(idx for idx in range(dim) if kernel_tuple[idx] != 0)
    scale = pow(kernel_tuple[pivot_coord], -1, prime)
    rank_one_shift = tuple(
        tuple((kernel_tuple[i] * scale) % prime if j == pivot_coord else 0 for j in range(dim))
        for i in range(dim)
    )
    _require_condition(
        _mat_mul_fast(mat_a, rank_one_shift, prime) == zero_mat,
        "Rank-1 kernel shift failed A R = 0",
    )
    _require_condition(
        sum(rank_one_shift[i][i] for i in range(dim)) % prime == 1,
        "Rank-1 kernel shift failed tr(R) = 1",
    )

    # M = W - tr(W) R has tr(M) = 0 and A M = A W.
    w_trace = sum(right_factor[i][i] for i in range(dim)) % prime
    shifted_m = tuple(
        tuple((right_factor[i][j] - w_trace * rank_one_shift[i][j]) % prime for j in range(dim))
        for i in range(dim)
    )
    _require_condition(
        sum(shifted_m[i][i] for i in range(dim)) % prime == 0,
        "Kernel-shifted matrix M failed tr(M) = 0",
    )
    target_aw = _mat_mul_fast(mat_a, right_factor, prime)
    _require_condition(
        _mat_mul_fast(mat_a, shifted_m, prime) == target_aw,
        "Kernel-shifted matrix M failed A M = A W",
    )

    mat_x, mat_y = _construct_commutator_factors_fast(shifted_m, prime)
    phi_val = _mat_sub_fast(
        _mat_mul_fast(_mat_mul_fast(mat_a, mat_x, prime), mat_y, prime),
        _mat_mul_fast(_mat_mul_fast(mat_a, mat_y, prime), mat_x, prime),
        prime,
    )
    _require_condition(
        phi_val == target_aw,
        "Equal-singular witness failed Phi_{A, A}(X, Y) = A W",
    )
    return mat_x, mat_y


def construct_equal_singular_witness(
    mat_a: object,
    right_factor: object,
    prime: int,
) -> Tuple[Matrix, Matrix]:
    """For singular A in M_n(F_p) and arbitrary W, return (X, Y) with A X Y - A Y X = A W."""
    valid_prime = require_prime(prime, "prime")
    a_mat = require_square_matrix_mod_p(mat_a, valid_prime, "mat_a")
    dim = len(a_mat)
    w_mat = require_square_matrix_mod_p(right_factor, valid_prime, "right_factor", expected_dim=dim)
    if _mat_det_fast(a_mat, valid_prime) != 0:
        raise ValueError("mat_a must be singular for construct_equal_singular_witness")
    return _construct_equal_singular_witness_fast(a_mat, w_mat, valid_prime)


def _find_non_eigenvector_fast(matrix: Matrix, prime: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """For a non-scalar n x n matrix M over F_p, return (u, M u) linearly independent."""
    dim = len(matrix)
    for idx in range(dim):
        cand = tuple(1 if i == idx else 0 for i in range(dim))
        img = _mat_vec_mul_fast(matrix, cand, prime)
        if _mat_rank_fast((cand, img), prime) == 2:
            return cand, img
    for first in range(dim):
        for second in range(first + 1, dim):
            cand = tuple(1 if k in (first, second) else 0 for k in range(dim))
            img = _mat_vec_mul_fast(matrix, cand, prime)
            if _mat_rank_fast((cand, img), prime) == 2:
                return cand, img
    raise VerificationFailure("Non-scalar matrix failed to produce a linearly independent pair (u, M u)")


def _construct_unipotent_conjugate_witness_fast(
    diff_mat: Matrix,
    prime: int,
    invert_x: bool,
) -> Matrix:
    """Given nonzero singular M = A^{-1} B - I (or B^{-1} A - I), construct unipotent X_bar conjugate."""
    dim = len(diff_mat)
    vec_u, vec_mu = _find_non_eigenvector_fast(diff_mat, prime)
    two_cols = tuple((vec_u[i], vec_mu[i]) for i in range(dim))
    ext = _extend_cols_to_gl_fast(two_cols, prime)
    # Reorder columns so col 0 = u, cols 1..n-2 = complement, col n-1 = M u.
    mat_q = tuple(
        (ext[i][0],) + tuple(ext[i][k] for k in range(2, dim)) + (ext[i][1],)
        for i in range(dim)
    )
    mat_q_inv = _mat_inv_fast(mat_q, prime)
    _require_condition(mat_q_inv is not None, "Similarity basis Q is singular")
    m_bar = _mat_mul_fast(_mat_mul_fast(mat_q_inv, diff_mat, prime), mat_q, prime)  # type: ignore[arg-type]

    # Strictly upper-triangular N so that M_bar - N has unit superdiagonal and e_{n-1} in column 0.
    n_rows = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(i + 1, dim):
            if j == i + 1:
                n_rows[i][j] = (m_bar[i][j] - 1) % prime
            else:
                n_rows[i][j] = m_bar[i][j]
    mat_n = _freeze(n_rows)
    _require_condition(
        _mat_det_fast(_mat_sub_fast(m_bar, mat_n, prime), prime) != 0,
        "Constructed M_bar - N is not invertible",
    )
    unit_plus_n = _mat_add_fast(_mat_eye_fast(dim), mat_n, prime)
    if invert_x:
        x_bar = _mat_inv_fast(unit_plus_n, prime)
        _require_condition(x_bar is not None, "Unipotent matrix I + N failed inversion")
    else:
        x_bar = unit_plus_n
    return _mat_mul_fast(_mat_mul_fast(mat_q, x_bar, prime), mat_q_inv, prime)  # type: ignore[arg-type]


def _construct_distinct_witness_full_sum_fast(
    mat_a: Matrix,
    mat_b: Matrix,
    prime: int,
) -> Matrix:
    """Construct X_0 in GL_n(F_p) given col(A) + col(B) = F_p^n and A != B (Step 3.2)."""
    dim = len(mat_a)
    _require_condition(mat_a != mat_b, "Full-sum witness requires A != B")

    # Subcase 3.2a: A invertible.
    a_inv = _mat_inv_fast(mat_a, prime)
    if a_inv is not None:
        b_reduced = _mat_mul_fast(a_inv, mat_b, prime)
        diff_mat = _mat_sub_fast(b_reduced, _mat_eye_fast(dim), prime)
        if _mat_det_fast(diff_mat, prime) != 0:
            return _mat_eye_fast(dim)
        return _construct_unipotent_conjugate_witness_fast(diff_mat, prime, invert_x=False)

    # Subcase 3.2b: B invertible.
    b_inv = _mat_inv_fast(mat_b, prime)
    if b_inv is not None:
        a_reduced = _mat_mul_fast(b_inv, mat_a, prime)
        diff_mat = _mat_sub_fast(a_reduced, _mat_eye_fast(dim), prime)
        if _mat_det_fast(diff_mat, prime) != 0:
            return _mat_eye_fast(dim)
        return _construct_unipotent_conjugate_witness_fast(diff_mat, prime, invert_x=True)

    # Subcase 3.2c: both A and B singular, col(A) + col(B) = F_p^n.
    def _col_basis(mat: Matrix) -> List[Tuple[int, ...]]:
        _, pivs = _rref_fast(mat, prime)
        return [tuple(mat[i][c] for i in range(dim)) for c in pivs]

    col_a = _col_basis(mat_a)
    col_b = _col_basis(mat_b)
    rank_a = len(col_a)
    rank_b = len(col_b)
    _require_condition(
        1 <= rank_a < dim and 1 <= rank_b < dim,
        f"Expected both A and B singular with positive rank, got ({rank_a}, {rank_b})",
    )

    # Basis of col(A) cap col(B) via kernel of [col_a | -col_b].
    combined_h = tuple(
        tuple(col_a[j][i] for j in range(rank_a))
        + tuple((-col_b[j][i]) % prime for j in range(rank_b))
        for i in range(dim)
    )
    red_h, pivs_h = _rref_fast(combined_h, prime)
    piv_h_set = set(pivs_h)
    inter_basis: List[Tuple[int, ...]] = []
    for free_idx in range(rank_a + rank_b):
        if free_idx not in piv_h_set:
            sol = [0] * (rank_a + rank_b)
            sol[free_idx] = 1
            for row_idx, piv_col in enumerate(pivs_h):
                sol[piv_col] = (-red_h[row_idx][free_idx]) % prime
            inter_vec = tuple(
                sum(sol[j] * col_a[j][i] for j in range(rank_a)) % prime
                for i in range(dim)
            )
            inter_basis.append(inter_vec)

    d2 = len(inter_basis)
    d1 = rank_a - d2
    d3 = rank_b - d2
    _require_condition(
        d1 >= 1 and d3 >= 1 and d1 + d2 + d3 == dim,
        f"Invalid intersection decomposition d1={d1}, d2={d2}, d3={d3} for dim={dim}",
    )

    def _extend_subset(
        sub: List[Tuple[int, ...]],
        full: List[Tuple[int, ...]],
    ) -> List[Tuple[int, ...]]:
        current = list(sub)
        added: List[Tuple[int, ...]] = []
        for vec in full:
            if not _in_span_fast(current, vec, prime):
                current.append(vec)
                added.append(vec)
        return added

    c1_basis = _extend_subset(inter_basis, col_a)
    c3_basis = _extend_subset(inter_basis, col_b)
    _require_condition(
        len(c1_basis) == d1 and len(c3_basis) == d3,
        f"Complement extension mismatch: got ({len(c1_basis)}, {len(c3_basis)}), expected ({d1}, {d3})",
    )

    all_cols = c1_basis + inter_basis + c3_basis
    mat_p_inv = tuple(
        tuple(all_cols[j][i] for j in range(dim))
        for i in range(dim)
    )
    mat_p = _mat_inv_fast(mat_p_inv, prime)
    _require_condition(mat_p is not None, "Intersection-adapted basis matrix P^{-1} is singular")
    pa_mat = _mat_mul_fast(mat_p, mat_a, prime)  # type: ignore[arg-type]
    pb_mat = _mat_mul_fast(mat_p, mat_b, prime)  # type: ignore[arg-type]
    for i in range(d1 + d2, dim):
        _require_condition(all(entry == 0 for entry in pa_mat[i]), "PA bottom rows must vanish")
    for i in range(d1):
        _require_condition(all(entry == 0 for entry in pb_mat[i]), "PB top rows must vanish")

    # Right-reduce bottom (d2 + d3) rows of PB to (0 | I_{d2 + d3}).
    mat_q = _right_reduce_to_identity_fast(pb_mat[d1:], prime)
    mat_q_inv = _mat_inv_fast(mat_q, prime)
    _require_condition(mat_q_inv is not None, "Right-reduction matrix Q is singular")
    a_std = _mat_mul_fast(pa_mat, mat_q, prime)
    u_top = a_std[:rank_a]
    u_tilde = _extend_rows_to_gl_fast(u_top, prime)
    u_tilde_inv = _mat_inv_fast(u_tilde, prime)
    _require_condition(u_tilde_inv is not None, "Extended matrix U_tilde is singular")

    # Cyclic permutation block M of size rank_a x rank_a inside diag(M, I_{d3}).
    diag_rows = [[1 if i == j else 0 for j in range(dim)] for i in range(dim)]
    for i in range(rank_a):
        for j in range(rank_a):
            diag_rows[i][j] = 1 if i == (j + 1) % rank_a else 0
    diag_cyclic = _freeze(diag_rows)
    x_std = _mat_mul_fast(u_tilde_inv, diag_cyclic, prime)  # type: ignore[arg-type]
    return _mat_mul_fast(_mat_mul_fast(mat_q, x_std, prime), mat_q_inv, prime)  # type: ignore[arg-type]


def _construct_distinct_pair_witness_fast(
    mat_a: Matrix,
    mat_b: Matrix,
    prime: int,
) -> Matrix:
    """Construct explicit X_0 in GL_n(F_p) for any distinct pair A != B (Steps 3.1-3.2)."""
    dim = len(mat_a)
    _require_condition(mat_a != mat_b, "Distinct pair witness requires A != B")
    ab_concat = tuple(mat_a[i] + mat_b[i] for i in range(dim))
    _, pivs = _rref_fast(ab_concat, prime)
    col_sum_dim = len(pivs)
    _require_condition(col_sum_dim >= 1, "Distinct pair A != B cannot have zero column sum")

    if col_sum_dim == dim:
        return _construct_distinct_witness_full_sum_fast(mat_a, mat_b, prime)

    # Step 3.1: Move col(A) + col(B) to top r coordinates, then lift bottom (n - r) rows.
    basis_cols = tuple(
        tuple(ab_concat[i][c] for c in pivs)
        for i in range(dim)
    )
    mat_p_inv = _extend_cols_to_gl_fast(basis_cols, prime)
    mat_p = _mat_inv_fast(mat_p_inv, prime)
    _require_condition(mat_p is not None, "Column-sum basis matrix is singular")
    pa_mat = _mat_mul_fast(mat_p, mat_a, prime)  # type: ignore[arg-type]
    pb_mat = _mat_mul_fast(mat_p, mat_b, prime)  # type: ignore[arg-type]

    a_top = pa_mat[:col_sum_dim]
    b_top = pb_mat[:col_sum_dim]
    _, pivs_a = _rref_fast(a_top, prime)
    pivs_a_set = set(pivs_a)
    a_bottom: List[Tuple[int, ...]] = []
    for col in range(dim):
        if col not in pivs_a_set and len(a_bottom) < dim - col_sum_dim:
            a_bottom.append(tuple(1 if j == col else 0 for j in range(dim)))
    _require_condition(
        len(a_bottom) == dim - col_sum_dim,
        f"Failed to pick {dim - col_sum_dim} complementary rows for lifting",
    )
    a_lifted = a_top + tuple(a_bottom)
    b_lifted = b_top + _mat_zero_fast(dim - col_sum_dim, dim)
    return _construct_distinct_witness_full_sum_fast(a_lifted, b_lifted, prime)


def construct_distinct_pair_witness(
    mat_a: object,
    mat_b: object,
    prime: int,
) -> Matrix:
    """Construct explicit invertible X_0 in GL_n(F_p) proving Im(psi_{X_0}^{A, B}) = A M_n + B M_n."""
    valid_prime = require_prime(prime, "prime")
    a_mat = require_square_matrix_mod_p(mat_a, valid_prime, "mat_a")
    dim = len(a_mat)
    b_mat = require_square_matrix_mod_p(mat_b, valid_prime, "mat_b", expected_dim=dim)
    if a_mat == b_mat:
        raise ValueError("mat_a and mat_b must be distinct for construct_distinct_pair_witness")
    return _construct_distinct_pair_witness_fast(a_mat, b_mat, valid_prime)


def _classify_distinct_pair_subcase_fast(
    mat_a: Matrix,
    mat_b: Matrix,
    prime: int,
) -> str:
    dim = len(mat_a)
    col_sum_dim = _mat_rank_fast(tuple(mat_a[i] + mat_b[i] for i in range(dim)), prime)
    if col_sum_dim < dim:
        return "r<n"
    if _mat_det_fast(mat_a, prime) != 0:
        return "A_inv"
    if _mat_det_fast(mat_b, prime) != 0:
        return "B_inv"
    d2 = _mat_rank_fast(mat_a, prime) + _mat_rank_fast(mat_b, prime) - dim
    return "both_sing_d2=0" if d2 == 0 else "both_sing_d2>0"


def classify_distinct_pair_subcase(
    mat_a: object,
    mat_b: object,
    prime: int,
) -> str:
    """Classify a distinct pair (A, B) into one of the five structural subcases."""
    valid_prime = require_prime(prime, "prime")
    a_mat = require_square_matrix_mod_p(mat_a, valid_prime, "mat_a")
    dim = len(a_mat)
    b_mat = require_square_matrix_mod_p(mat_b, valid_prime, "mat_b", expected_dim=dim)
    if a_mat == b_mat:
        raise ValueError("mat_a and mat_b must be distinct")
    return _classify_distinct_pair_subcase_fast(a_mat, b_mat, valid_prime)


def _verify_distinct_pair_surjectivity_fast(
    mat_a: Matrix,
    mat_b: Matrix,
    witness_x: Matrix,
    prime: int,
) -> Tuple[int, int]:
    """Verify det(X_0) != 0, Im(psi_{X_0}) subseteq A M_n + B M_n, and exact rank r * n."""
    dim = len(mat_a)
    det_x = _mat_det_fast(witness_x, prime)
    _require_condition(
        det_x != 0,
        f"Witness X_0 is singular mod {prime} (det = 0)",
    )
    x_inv = _mat_inv_fast(witness_x, prime)
    _require_condition(
        x_inv is not None and _mat_mul_fast(witness_x, x_inv, prime) == _mat_eye_fast(dim),
        "Witness X_0 failed explicit inverse verification",
    )

    ab_concat = tuple(mat_a[i] + mat_b[i] for i in range(dim))
    col_sum_dim = _mat_rank_fast(ab_concat, prime)
    left_ann = _left_nullspace_fast(ab_concat, prime)
    _require_condition(
        len(left_ann) == dim - col_sum_dim,
        f"Left annihilator basis size {len(left_ann)} != {dim - col_sum_dim}",
    )
    if left_ann:
        _require_condition(
            _mat_rank_fast(left_ann, prime) == dim - col_sum_dim,
            "Left annihilator basis is not linearly independent",
        )
        zero_ann = _mat_zero_fast(len(left_ann), dim)
        _require_condition(
            _mat_mul_fast(left_ann, mat_a, prime) == zero_ann
            and _mat_mul_fast(left_ann, mat_b, prime) == zero_ann,
            "Left annihilator failed N_L A = 0 and N_L B = 0",
        )

    ax_mat = _mat_mul_fast(mat_a, witness_x, prime)
    image_vectors: List[Tuple[int, ...]] = []
    for row_e in range(dim):
        for col_e in range(dim):
            # Z = (A X_0) E_{row_e, col_e} - B E_{row_e, col_e} X_0.
            z_rows = tuple(
                tuple(
                    ((ax_mat[i][row_e] if j == col_e else 0) - mat_b[i][row_e] * witness_x[col_e][j])
                    % prime
                    for j in range(dim)
                )
                for i in range(dim)
            )
            if left_ann:
                ann_prod = _mat_mul_fast(left_ann, z_rows, prime)
                for ann_row in ann_prod:
                    for entry in ann_row:
                        _require_condition(
                            entry == 0,
                            "Image containment Im(psi_{X_0}) subseteq A M_n + B M_n failed",
                        )
            image_vectors.append(tuple(entry for row in z_rows for entry in row))

    image_rank = _mat_rank_fast(tuple(image_vectors), prime)
    expected_rank = col_sum_dim * dim
    _require_condition(
        image_rank == expected_rank,
        f"Surjectivity check failed: got rank {image_rank}, expected {expected_rank}",
    )
    return col_sum_dim, image_rank


def verify_distinct_pair_surjectivity(
    mat_a: object,
    mat_b: object,
    witness_x: object,
    prime: int,
) -> Tuple[int, int]:
    """Validate and verify that witness_x in GL_n(F_p) maps M_n(F_p) onto A M_n + B M_n."""
    valid_prime = require_prime(prime, "prime")
    a_mat = require_square_matrix_mod_p(mat_a, valid_prime, "mat_a")
    dim = len(a_mat)
    b_mat = require_square_matrix_mod_p(mat_b, valid_prime, "mat_b", expected_dim=dim)
    x_mat = require_square_matrix_mod_p(witness_x, valid_prime, "witness_x", expected_dim=dim)
    if a_mat == b_mat:
        raise ValueError("mat_a and mat_b must be distinct")
    return _verify_distinct_pair_surjectivity_fast(a_mat, b_mat, x_mat, valid_prime)


def _basis_right_factors_for_col_ideal_fast(mat_a: Matrix, prime: int) -> Tuple[Matrix, ...]:
    """Return right factors E_{c, j} whose images A E_{c, j} form a basis of A M_n(F_p)."""
    dim = len(mat_a)
    _, pivot_cols = _rref_fast(mat_a, prime)
    factors: List[Matrix] = []
    for piv_col in pivot_cols:
        for col_j in range(dim):
            factors.append(
                tuple(
                    tuple(1 if (r == piv_col and c == col_j) else 0 for c in range(dim))
                    for r in range(dim)
                )
            )
    return tuple(factors)


def _verify_equal_invertible_pair_fast(
    mat_a: Matrix,
    trace_zero_samples: Sequence[Matrix],
    prime: int,
) -> int:
    """Verify A = B invertible: every M in samples is realized as A(XY - YX) and tr(A^{-1} Phi) = 0."""
    dim = len(mat_a)
    a_inv = _mat_inv_fast(mat_a, prime)
    _require_condition(
        a_inv is not None and _mat_det_fast(mat_a, prime) != 0,
        "Expected invertible matrix A",
    )
    checked = 0
    for target_m in trace_zero_samples:
        mat_x, mat_y = _construct_commutator_factors_fast(target_m, prime)
        phi_val = _mat_sub_fast(
            _mat_mul_fast(_mat_mul_fast(mat_a, mat_x, prime), mat_y, prime),
            _mat_mul_fast(_mat_mul_fast(mat_a, mat_y, prime), mat_x, prime),
            prime,
        )
        expected_am = _mat_mul_fast(mat_a, target_m, prime)
        _require_condition(
            phi_val == expected_am,
            "Equal invertible witness failed Phi_{A, A}(X, Y) = A M",
        )
        a_inv_phi = _mat_mul_fast(a_inv, phi_val, prime)  # type: ignore[arg-type]
        _require_condition(
            sum(a_inv_phi[i][i] for i in range(dim)) % prime == 0,
            "Equal invertible containment failed tr(A^{-1} Phi_{A, A}(X, Y)) = 0",
        )
        checked += 1
    return checked


def _verify_equal_singular_pair_fast(mat_a: Matrix, prime: int) -> int:
    """Verify A = B singular: every basis vector A E_{c, j} of A M_n(F_p) is hit by Phi_{A, A}."""
    dim = len(mat_a)
    _require_condition(_mat_det_fast(mat_a, prime) == 0, "Expected singular matrix A")
    basis_factors = _basis_right_factors_for_col_ideal_fast(mat_a, prime)
    rank_a = _mat_rank_fast(mat_a, prime)
    _require_condition(
        len(basis_factors) == rank_a * dim,
        f"Basis factor count {len(basis_factors)} != {rank_a * dim}",
    )
    left_ann = _left_nullspace_fast(mat_a, prime)
    if not basis_factors:
        # A = 0: verify trivial realization 0 = Phi_{0, 0}(0, 0).
        zero_mat = _mat_zero_fast(dim, dim)
        mat_x, mat_y = _construct_equal_singular_witness_fast(mat_a, zero_mat, prime)
        phi_val = _mat_sub_fast(
            _mat_mul_fast(_mat_mul_fast(mat_a, mat_x, prime), mat_y, prime),
            _mat_mul_fast(_mat_mul_fast(mat_a, mat_y, prime), mat_x, prime),
            prime,
        )
        _require_condition(phi_val == zero_mat, "Zero matrix singular check failed")
        return 0

    realized_vecs: List[Tuple[int, ...]] = []
    for right_factor in basis_factors:
        mat_x, mat_y = _construct_equal_singular_witness_fast(mat_a, right_factor, prime)
        phi_val = _mat_sub_fast(
            _mat_mul_fast(_mat_mul_fast(mat_a, mat_x, prime), mat_y, prime),
            _mat_mul_fast(_mat_mul_fast(mat_a, mat_y, prime), mat_x, prime),
            prime,
        )
        expected = _mat_mul_fast(mat_a, right_factor, prime)
        _require_condition(
            phi_val == expected,
            "Equal singular basis realization failed Phi_{A, A}(X, Y) = A E_{c, j}",
        )
        if left_ann:
            ann_prod = _mat_mul_fast(left_ann, phi_val, prime)
            for ann_row in ann_prod:
                for entry in ann_row:
                    _require_condition(
                        entry == 0,
                        "Equal singular containment Phi_{A, A}(X, Y) in A M_n failed",
                    )
        realized_vecs.append(tuple(entry for row in phi_val for entry in row))

    _require_condition(
        _mat_rank_fast(tuple(realized_vecs), prime) == rank_a * dim,
        "Realized singular basis vectors failed to span A M_n(F_p)",
    )
    return len(basis_factors)


# ---------------------------------------------------------------------------
# Frozen verification report dataclasses with strict invariant enforcement
# ---------------------------------------------------------------------------


@dataclass(frozen=True)
class CommutatorSweepResult:
    dimension: int
    prime: int
    exhaustive: bool
    matrices_checked: int
    scalar_trace_zero_checked: int

    def __post_init__(self) -> None:
        dim = require_dimension(self.dimension, "dimension")
        prime = require_prime(self.prime, "prime")
        exhaustive = require_strict_bool(self.exhaustive, "exhaustive")
        matrices_checked = require_strict_int(self.matrices_checked, "matrices_checked")
        scalar_checked = require_strict_int(
            self.scalar_trace_zero_checked,
            "scalar_trace_zero_checked",
        )
        if matrices_checked <= 0:
            raise ValueError("matrices_checked must be positive")
        expected_scalars = prime if (dim % prime == 0) else 1
        if scalar_checked != expected_scalars or scalar_checked > matrices_checked:
            raise ValueError(
                f"scalar_trace_zero_checked for sl_{dim}(F_{prime}) must equal {expected_scalars} "
                f"(and be <= matrices_checked={matrices_checked}), got {scalar_checked}"
            )
        if exhaustive:
            expected_total = prime ** (dim * dim - 1)
            if matrices_checked != expected_total:
                raise ValueError(
                    f"Exhaustive sl_{dim}(F_{prime}) sweep must check {expected_total} matrices, "
                    f"got {matrices_checked}"
                )


@dataclass(frozen=True)
class EqualCaseReport:
    commutator_sweeps: Tuple[CommutatorSweepResult, ...]
    invertible_pairs_checked: int
    singular_pairs_checked: int
    singular_basis_elements_verified: int
    trace_zero_checks_verified: int

    def __post_init__(self) -> None:
        if type(self.commutator_sweeps) is not tuple or len(self.commutator_sweeps) == 0:
            raise ValueError("commutator_sweeps must be a nonempty tuple")
        total_sweep_matrices = 0
        seen_pairs: set[Tuple[int, int]] = set()
        for idx, sweep in enumerate(self.commutator_sweeps):
            if type(sweep) is not CommutatorSweepResult:
                raise ValueError(
                    f"commutator_sweeps[{idx}] must be CommutatorSweepResult, "
                    f"got {type(sweep).__name__}"
                )
            CommutatorSweepResult.__post_init__(sweep)
            key = (sweep.dimension, sweep.prime)
            if key in seen_pairs:
                raise ValueError(f"Duplicate (dimension, prime) entry {key} in commutator_sweeps")
            seen_pairs.add(key)
            total_sweep_matrices += sweep.matrices_checked
        inv_pairs = require_strict_int(self.invertible_pairs_checked, "invertible_pairs_checked")
        sing_pairs = require_strict_int(self.singular_pairs_checked, "singular_pairs_checked")
        sing_basis = require_strict_int(
            self.singular_basis_elements_verified,
            "singular_basis_elements_verified",
        )
        tz_checks = require_strict_int(
            self.trace_zero_checks_verified,
            "trace_zero_checks_verified",
        )
        if inv_pairs <= 0:
            raise ValueError("invertible_pairs_checked must be positive")
        if sing_pairs <= 0:
            raise ValueError("singular_pairs_checked must be positive")
        if sing_basis <= 0:
            raise ValueError("singular_basis_elements_verified must be positive")
        if tz_checks < total_sweep_matrices:
            raise ValueError(
                f"trace_zero_checks_verified ({tz_checks}) must be >= total sweep matrices "
                f"({total_sweep_matrices})"
            )


@dataclass(frozen=True)
class DimensionOneReport:
    primes_checked: Tuple[int, ...]
    total_pairs_checked: int
    equal_invertible_pairs: int
    equal_singular_pairs: int
    distinct_pairs: int

    def __post_init__(self) -> None:
        primes = _require_prime_tuple(self.primes_checked, "primes_checked")
        total = require_strict_int(self.total_pairs_checked, "total_pairs_checked")
        eq_inv = require_strict_int(self.equal_invertible_pairs, "equal_invertible_pairs")
        eq_sing = require_strict_int(self.equal_singular_pairs, "equal_singular_pairs")
        distinct = require_strict_int(self.distinct_pairs, "distinct_pairs")
        expected_total = sum(p * p for p in primes)
        expected_eq_sing = len(primes)
        expected_eq_inv = sum(p - 1 for p in primes)
        expected_distinct = sum(p * (p - 1) for p in primes)
        if total != expected_total:
            raise ValueError(f"total_pairs_checked must be {expected_total}, got {total}")
        if eq_sing != expected_eq_sing:
            raise ValueError(f"equal_singular_pairs must be {expected_eq_sing}, got {eq_sing}")
        if eq_inv != expected_eq_inv:
            raise ValueError(f"equal_invertible_pairs must be {expected_eq_inv}, got {eq_inv}")
        if distinct != expected_distinct:
            raise ValueError(f"distinct_pairs must be {expected_distinct}, got {distinct}")
        if eq_inv + eq_sing + distinct != total:
            raise ValueError("DimensionOneReport counts do not sum to total_pairs_checked")


@dataclass(frozen=True)
class ExhaustiveM2F2Report:
    total_pairs: int
    equal_invertible_pairs: int
    equal_singular_pairs: int
    distinct_pairs: int
    equal_invertible_witnesses_verified: int
    equal_singular_basis_verified: int
    distinct_subcase_counts: Mapping[str, int]

    def __post_init__(self) -> None:
        total = require_strict_int(self.total_pairs, "total_pairs")
        eq_inv = require_strict_int(self.equal_invertible_pairs, "equal_invertible_pairs")
        eq_sing = require_strict_int(self.equal_singular_pairs, "equal_singular_pairs")
        distinct = require_strict_int(self.distinct_pairs, "distinct_pairs")
        eq_inv_w = require_strict_int(
            self.equal_invertible_witnesses_verified,
            "equal_invertible_witnesses_verified",
        )
        eq_sing_b = require_strict_int(
            self.equal_singular_basis_verified,
            "equal_singular_basis_verified",
        )
        subcases = _require_subcase_dict(self.distinct_subcase_counts, "distinct_subcase_counts")
        object.__setattr__(self, "distinct_subcase_counts", subcases)
        if total != 256:
            raise ValueError(f"M_2(F_2) has 256 pairs, got {total}")
        if eq_inv != 6:
            raise ValueError(f"|GL_2(F_2)| is 6, got {eq_inv}")
        if eq_sing != 10:
            raise ValueError(f"M_2(F_2) has 10 singular matrices, got {eq_sing}")
        if distinct != 240:
            raise ValueError(f"M_2(F_2) has 240 distinct pairs, got {distinct}")
        if eq_inv + eq_sing + distinct != total:
            raise ValueError("ExhaustiveM2F2Report pair counts do not sum to 256")
        if eq_inv_w != 48:
            raise ValueError(f"Expected 6 * 8 = 48 equal-invertible witnesses, got {eq_inv_w}")
        if eq_sing_b != 18:
            raise ValueError(f"Expected 9 * 2 = 18 equal-singular basis elements, got {eq_sing_b}")
        if sum(subcases.values()) != distinct:
            raise ValueError(
                f"distinct_subcase_counts sum ({sum(subcases.values())}) != {distinct}"
            )
        expected_m2f2_subcases = {
            "r<n": 36,
            "A_inv": 90,
            "B_inv": 60,
            "both_sing_d2=0": 54,
            "both_sing_d2>0": 0,
        }
        if dict(subcases) != expected_m2f2_subcases:
            raise ValueError(
                f"M_2(F_2) exact subcase counts must be {expected_m2f2_subcases}, got {dict(subcases)}"
            )


@dataclass(frozen=True)
class StressSuiteEntry:
    dimension: int
    prime: int
    distinct_pairs_checked: int
    equal_invertible_checked: int
    equal_singular_checked: int
    subcase_counts: Mapping[str, int]

    def __post_init__(self) -> None:
        dim = require_dimension(self.dimension, "dimension")
        if dim < 2:
            raise ValueError(f"StressSuiteEntry dimension must be >= 2, got {dim}")
        require_prime(self.prime, "prime")
        distinct = require_strict_int(self.distinct_pairs_checked, "distinct_pairs_checked")
        eq_inv = require_strict_int(self.equal_invertible_checked, "equal_invertible_checked")
        eq_sing = require_strict_int(self.equal_singular_checked, "equal_singular_checked")
        subcases = _require_subcase_dict(self.subcase_counts, "subcase_counts")
        object.__setattr__(self, "subcase_counts", subcases)
        if distinct <= 0:
            raise ValueError("distinct_pairs_checked must be positive")
        if eq_inv <= 0:
            raise ValueError("equal_invertible_checked must be positive")
        if eq_sing <= 0:
            raise ValueError("equal_singular_checked must be positive")
        if sum(subcases.values()) != distinct:
            raise ValueError(
                f"subcase_counts sum ({sum(subcases.values())}) != distinct_pairs_checked ({distinct})"
            )
        if dim == 2:
            if subcases["both_sing_d2>0"] != 0:
                raise ValueError("Dimension 2 cannot have both_sing_d2>0")
            for key in ("r<n", "A_inv", "B_inv", "both_sing_d2=0"):
                if subcases[key] <= 0:
                    raise ValueError(f"Dimension 2 entry must cover subcase {key!r}")
        else:
            for key in DISTINCT_SUBCASE_KEYS:
                if subcases[key] <= 0:
                    raise ValueError(f"Dimension {dim} entry must cover all 5 subcases; missing {key!r}")


@dataclass(frozen=True)
class StressSuiteReport:
    seed: int
    entries: Tuple[StressSuiteEntry, ...]
    total_distinct_pairs: int
    total_equal_pairs: int

    def __post_init__(self) -> None:
        require_strict_int(self.seed, "seed")
        if type(self.entries) is not tuple or len(self.entries) == 0:
            raise ValueError("entries must be a nonempty tuple of StressSuiteEntry")
        sum_distinct = 0
        sum_equal = 0
        seen_pairs: set[Tuple[int, int]] = set()
        for idx, entry in enumerate(self.entries):
            if type(entry) is not StressSuiteEntry:
                raise ValueError(
                    f"entries[{idx}] must be StressSuiteEntry, got {type(entry).__name__}"
                )
            StressSuiteEntry.__post_init__(entry)
            key = (entry.dimension, entry.prime)
            if key in seen_pairs:
                raise ValueError(f"Duplicate (dimension, prime) entry {key} in entries")
            seen_pairs.add(key)
            sum_distinct += entry.distinct_pairs_checked
            sum_equal += entry.equal_invertible_checked + entry.equal_singular_checked
        total_distinct = require_strict_int(self.total_distinct_pairs, "total_distinct_pairs")
        total_equal = require_strict_int(self.total_equal_pairs, "total_equal_pairs")
        if total_distinct != sum_distinct:
            raise ValueError(
                f"total_distinct_pairs ({total_distinct}) != sum of entry counts ({sum_distinct})"
            )
        if total_equal != sum_equal:
            raise ValueError(
                f"total_equal_pairs ({total_equal}) != sum of entry equal counts ({sum_equal})"
            )


@dataclass(frozen=True)
class FullVerificationReport:
    dimension_one: DimensionOneReport
    equal_case: EqualCaseReport
    exhaustive_m2_f2: ExhaustiveM2F2Report
    stress_suite: StressSuiteReport

    def __post_init__(self) -> None:
        _validate_full_verification_report(self)


def _validate_full_verification_report(report: object) -> FullVerificationReport:
    """Validate a FullVerificationReport via direct class __post_init__ calls (immune to shadowing)."""
    if type(report) is not FullVerificationReport:
        raise ValueError(
            f"report must be a FullVerificationReport, got {type(report).__name__}"
        )
    if type(report.dimension_one) is not DimensionOneReport:
        raise ValueError("dimension_one must be a DimensionOneReport")
    DimensionOneReport.__post_init__(report.dimension_one)
    if type(report.equal_case) is not EqualCaseReport:
        raise ValueError("equal_case must be an EqualCaseReport")
    EqualCaseReport.__post_init__(report.equal_case)
    if type(report.exhaustive_m2_f2) is not ExhaustiveM2F2Report:
        raise ValueError("exhaustive_m2_f2 must be an ExhaustiveM2F2Report")
    ExhaustiveM2F2Report.__post_init__(report.exhaustive_m2_f2)
    if type(report.stress_suite) is not StressSuiteReport:
        raise ValueError("stress_suite must be a StressSuiteReport")
    StressSuiteReport.__post_init__(report.stress_suite)
    return report


# ---------------------------------------------------------------------------
# Verification suites
# ---------------------------------------------------------------------------


def _enumerate_all_m2_matrices(prime: int) -> Tuple[Matrix, ...]:
    matrices: List[Matrix] = []
    for a00 in range(prime):
        for a01 in range(prime):
            for a10 in range(prime):
                for a11 in range(prime):
                    matrices.append(((a00, a01), (a10, a11)))
    return tuple(matrices)


def _enumerate_trace_zero_m2(prime: int) -> Tuple[Matrix, ...]:
    matrices: List[Matrix] = []
    for a00 in range(prime):
        a11 = (-a00) % prime
        for a01 in range(prime):
            for a10 in range(prime):
                matrices.append(((a00, a01), (a10, a11)))
    return tuple(matrices)


def _random_trace_zero_matrix(dim: int, prime: int, rng: random.Random) -> Matrix:
    rows = [[rng.randrange(prime) for _ in range(dim)] for _ in range(dim)]
    partial_trace = sum(rows[i][i] for i in range(dim - 1)) % prime
    rows[dim - 1][dim - 1] = (-partial_trace) % prime
    return _freeze(rows)


def _random_invertible_matrix(dim: int, prime: int, rng: random.Random) -> Matrix:
    # Product of random unit lower and random upper triangular matrices with nonzero diagonal.
    lower = [[1 if i == j else (rng.randrange(prime) if i > j else 0) for j in range(dim)] for i in range(dim)]
    upper = [
        [rng.randrange(1, prime) if i == j else (rng.randrange(prime) if i < j else 0) for j in range(dim)]
        for i in range(dim)
    ]
    mat = _mat_mul_fast(_freeze(lower), _freeze(upper), prime)
    # Apply a random row permutation to break triangular bias.
    perm = list(range(dim))
    rng.shuffle(perm)
    return tuple(mat[idx] for idx in perm)


def _random_singular_matrix(dim: int, prime: int, target_rank: int, rng: random.Random) -> Matrix:
    left_gl = _random_invertible_matrix(dim, prime, rng)
    right_gl = _random_invertible_matrix(dim, prime, rng)
    diag = tuple(
        tuple(1 if (i == j and i < target_rank) else 0 for j in range(dim))
        for i in range(dim)
    )
    return _mat_mul_fast(_mat_mul_fast(left_gl, diag, prime), right_gl, prime)


def verify_dimension_one_exhaustive(
    primes: Sequence[int] = (2, 3, 5),
) -> DimensionOneReport:
    """Exhaustively verify all pairs (A, B) in M_1(F_p)^2 for small primes."""
    raw_primes = require_strict_sequence(primes, "primes")
    valid_primes = _require_prime_tuple(raw_primes, "primes")
    total_pairs = 0
    eq_inv = 0
    eq_sing = 0
    distinct = 0
    for prime in valid_primes:
        for a_val in range(prime):
            mat_a = ((a_val,),)
            for b_val in range(prime):
                mat_b = ((b_val,),)
                total_pairs += 1
                if a_val == b_val:
                    if a_val == 0:
                        eq_sing += 1
                        _verify_equal_singular_pair_fast(mat_a, prime)
                    else:
                        eq_inv += 1
                        _verify_equal_invertible_pair_fast(mat_a, (((0,),),), prime)
                else:
                    distinct += 1
                    witness_x = _construct_distinct_pair_witness_fast(mat_a, mat_b, prime)
                    _verify_distinct_pair_surjectivity_fast(mat_a, mat_b, witness_x, prime)
    return DimensionOneReport(
        primes_checked=valid_primes,
        total_pairs_checked=total_pairs,
        equal_invertible_pairs=eq_inv,
        equal_singular_pairs=eq_sing,
        distinct_pairs=distinct,
    )


def verify_equal_case_constructions(
    seed: int = DEFAULT_STRESS_SEED,
) -> EqualCaseReport:
    """Verify Krylov-permutation block-shift commutator factorization and singular kernel shift."""
    valid_seed = require_strict_int(seed, "seed")
    rng = random.Random(valid_seed)
    sweeps: List[CommutatorSweepResult] = []
    inv_pairs_checked = 0
    sing_pairs_checked = 0
    sing_basis_verified = 0
    trace_zero_checks = 0

    # Exhaustive sl_2(F_2) and sl_2(F_3).
    for prime in (2, 3):
        tz_all = _enumerate_trace_zero_m2(prime)
        scalar_count = 0
        for mat in tz_all:
            _construct_commutator_factors_fast(mat, prime)
            if mat[0][1] == 0 and mat[1][0] == 0 and mat[0][0] == mat[1][1]:
                scalar_count += 1
        sweeps.append(
            CommutatorSweepResult(
                dimension=2,
                prime=prime,
                exhaustive=True,
                matrices_checked=len(tz_all),
                scalar_trace_zero_checked=scalar_count,
            )
        )
        # Verify with concrete invertible and singular A = B.
        inv_a = _random_invertible_matrix(2, prime, rng)
        trace_zero_checks += _verify_equal_invertible_pair_fast(inv_a, tz_all, prime)
        inv_pairs_checked += 1
        for rank in (0, 1):
            sing_a = _random_singular_matrix(2, prime, rank, rng)
            sing_basis_verified += _verify_equal_singular_pair_fast(sing_a, prime)
            sing_pairs_checked += 1

    # Sampled higher-dimension sweeps including every trace-zero scalar matrix exactly once.
    for dim, prime, sample_count in DEFAULT_EQUAL_HIGHER_CONFIGS:
        samples: List[Matrix] = []
        seen_samples: set[Matrix] = set()
        scalar_count = 0
        # Include every scalar trace-zero matrix c I_n (c in F_p when p | n, else c = 0).
        scalar_values = range(prime) if (dim % prime == 0) else (0,)
        for scalar in scalar_values:
            scalar_mat = tuple(
                tuple(scalar if i == j else 0 for j in range(dim))
                for i in range(dim)
            )
            samples.append(scalar_mat)
            seen_samples.add(scalar_mat)
            scalar_count += 1
        # Include a trace-zero companion matrix.
        comp_rows = [[0] * dim for _ in range(dim)]
        for i in range(dim - 1):
            comp_rows[i + 1][i] = 1
        for i in range(dim - 1):
            comp_rows[i][dim - 1] = (i + 1) % prime
        comp_mat = _freeze(comp_rows)
        if comp_mat not in seen_samples:
            samples.append(comp_mat)
            seen_samples.add(comp_mat)
        while len(samples) < sample_count:
            cand = _random_trace_zero_matrix(dim, prime, rng)
            if cand in seen_samples:
                continue
            samples.append(cand)
            seen_samples.add(cand)

        for mat in samples:
            _construct_commutator_factors_fast(mat, prime)

        sweeps.append(
            CommutatorSweepResult(
                dimension=dim,
                prime=prime,
                exhaustive=False,
                matrices_checked=len(samples),
                scalar_trace_zero_checked=scalar_count,
            )
        )

        # Verify equal-invertible A = B across all samples, and singular A = B across ranks.
        inv_a = _random_invertible_matrix(dim, prime, rng)
        trace_zero_checks += _verify_equal_invertible_pair_fast(inv_a, samples, prime)
        inv_pairs_checked += 1
        for rank in (0, 1, dim - 1):
            sing_a = _random_singular_matrix(dim, prime, rank, rng)
            sing_basis_verified += _verify_equal_singular_pair_fast(sing_a, prime)
            sing_pairs_checked += 1

    return EqualCaseReport(
        commutator_sweeps=tuple(sweeps),
        invertible_pairs_checked=inv_pairs_checked,
        singular_pairs_checked=sing_pairs_checked,
        singular_basis_elements_verified=sing_basis_verified,
        trace_zero_checks_verified=trace_zero_checks,
    )


def verify_exhaustive_m2_f2() -> ExhaustiveM2F2Report:
    """Exhaustively verify all 16 x 16 = 256 pairs (A, B) in M_2(F_2)^2."""
    prime = 2
    all_mats = _enumerate_all_m2_matrices(prime)
    tz_all = _enumerate_trace_zero_m2(prime)
    eq_inv = 0
    eq_sing = 0
    distinct = 0
    eq_inv_witnesses = 0
    eq_sing_basis = 0
    subcase_counts: Dict[str, int] = {key: 0 for key in DISTINCT_SUBCASE_KEYS}

    for mat_a in all_mats:
        for mat_b in all_mats:
            if mat_a == mat_b:
                if _mat_det_fast(mat_a, prime) != 0:
                    eq_inv += 1
                    eq_inv_witnesses += _verify_equal_invertible_pair_fast(mat_a, tz_all, prime)
                else:
                    eq_sing += 1
                    eq_sing_basis += _verify_equal_singular_pair_fast(mat_a, prime)
            else:
                distinct += 1
                subcase = _classify_distinct_pair_subcase_fast(mat_a, mat_b, prime)
                subcase_counts[subcase] += 1
                witness_x = _construct_distinct_pair_witness_fast(mat_a, mat_b, prime)
                _verify_distinct_pair_surjectivity_fast(mat_a, mat_b, witness_x, prime)

    return ExhaustiveM2F2Report(
        total_pairs=eq_inv + eq_sing + distinct,
        equal_invertible_pairs=eq_inv,
        equal_singular_pairs=eq_sing,
        distinct_pairs=distinct,
        equal_invertible_witnesses_verified=eq_inv_witnesses,
        equal_singular_basis_verified=eq_sing_basis,
        distinct_subcase_counts=subcase_counts,
    )


def _sample_distinct_pair_for_mode(
    dim: int,
    prime: int,
    mode: int,
    rng: random.Random,
) -> Tuple[Matrix, Matrix]:
    """Generate deterministic test pairs hitting all five structural subcases."""
    if mode == 0:
        # Uniform random pair.
        mat_a = _freeze([[rng.randrange(prime) for _ in range(dim)] for _ in range(dim)])
        mat_b = _freeze([[rng.randrange(prime) for _ in range(dim)] for _ in range(dim)])
        return mat_a, mat_b
    if mode == 1:
        # Force r < n (shared column space of dimension r0 < n).
        r0 = rng.randint(1, dim - 1)
        left_gl = _random_invertible_matrix(dim, prime, rng)
        a_raw = _freeze([[rng.randrange(prime) if i < r0 else 0 for _ in range(dim)] for i in range(dim)])
        b_raw = _freeze([[rng.randrange(prime) if i < r0 else 0 for _ in range(dim)] for i in range(dim)])
        return _mat_mul_fast(left_gl, a_raw, prime), _mat_mul_fast(left_gl, b_raw, prime)
    if mode == 2:
        # Force A invertible with det(A^{-1} B - I) = 0 (unipotent conjugate branch of 3.2a).
        mat_a = _random_invertible_matrix(dim, prime, rng)
        b_rel = [list(row) for row in _mat_eye_fast(dim)]
        b_rel[0][0] = 0
        b_rel[0][1] = rng.randrange(prime)
        mat_b = _mat_mul_fast(mat_a, _freeze(b_rel), prime)
        return mat_a, mat_b
    if mode == 3:
        # Force B invertible, A singular with det(B^{-1} A - I) = 0 (unipotent conjugate branch of 3.2b).
        mat_b = _random_invertible_matrix(dim, prime, rng)
        a_rel = [list(row) for row in _mat_eye_fast(dim)]
        a_rel[0][0] = 0
        a_rel[1][0] = rng.randrange(prime)
        mat_a = _mat_mul_fast(mat_b, _freeze(a_rel), prime)
        return mat_a, mat_b
    if mode == 4:
        # Force both singular, col(A) + col(B) = F_p^n, d2 = 0 (direct sum of column spaces).
        d1 = rng.randint(1, dim - 1)
        left_gl = _random_invertible_matrix(dim, prime, rng)
        right_a = _random_invertible_matrix(dim, prime, rng)
        right_b = _random_invertible_matrix(dim, prime, rng)
        proj_a = tuple(tuple(1 if (i == j and i < d1) else 0 for j in range(dim)) for i in range(dim))
        proj_b = tuple(tuple(1 if (i == j and i >= d1) else 0 for j in range(dim)) for i in range(dim))
        mat_a = _mat_mul_fast(_mat_mul_fast(left_gl, proj_a, prime), right_a, prime)
        mat_b = _mat_mul_fast(_mat_mul_fast(left_gl, proj_b, prime), right_b, prime)
        return mat_a, mat_b
    # mode == 5: Force both singular, col(A) + col(B) = F_p^n, d2 > 0 (when dim >= 3; else d2 = 0).
    if dim >= 3:
        d1 = rng.randint(1, dim - 2)
        d3 = rng.randint(1, dim - d1 - 1)
    else:
        d1 = 1
        d3 = 1
    d2 = dim - d1 - d3
    left_gl = _random_invertible_matrix(dim, prime, rng)
    right_a = _random_invertible_matrix(dim, prime, rng)
    right_b = _random_invertible_matrix(dim, prime, rng)
    proj_a = tuple(tuple(1 if (i == j and i < d1 + d2) else 0 for j in range(dim)) for i in range(dim))
    proj_b = tuple(tuple(1 if (i == j and i >= d1) else 0 for j in range(dim)) for i in range(dim))
    mat_a = _mat_mul_fast(_mat_mul_fast(left_gl, proj_a, prime), right_a, prime)
    mat_b = _mat_mul_fast(_mat_mul_fast(left_gl, proj_b, prime), right_b, prime)
    return mat_a, mat_b


def verify_multi_prime_stress_suite(
    seed: int = DEFAULT_STRESS_SEED,
) -> StressSuiteReport:
    """Run deterministic multi-prime stress verification across all five structural subcases."""
    valid_seed = require_strict_int(seed, "seed")
    rng = random.Random(valid_seed)
    configs: Tuple[Tuple[int, int, int], ...] = DEFAULT_STRESS_CONFIGS

    entries: List[StressSuiteEntry] = []
    total_distinct = 0
    total_equal = 0

    for dim, prime, target_distinct in configs:
        subcase_counts: Dict[str, int] = {key: 0 for key in DISTINCT_SUBCASE_KEYS}
        distinct_checked = 0
        trial_idx = 0
        while distinct_checked < target_distinct:
            mode = trial_idx % 6
            trial_idx += 1
            mat_a, mat_b = _sample_distinct_pair_for_mode(dim, prime, mode, rng)
            if mat_a == mat_b:
                continue
            subcase = _classify_distinct_pair_subcase_fast(mat_a, mat_b, prime)
            subcase_counts[subcase] += 1
            witness_x = _construct_distinct_pair_witness_fast(mat_a, mat_b, prime)
            _verify_distinct_pair_surjectivity_fast(mat_a, mat_b, witness_x, prime)
            distinct_checked += 1

        # Also check equal invertible and singular pairs for each (dim, prime).
        eq_inv_checked = 2
        for _ in range(eq_inv_checked):
            inv_a = _random_invertible_matrix(dim, prime, rng)
            tz_samples = [_random_trace_zero_matrix(dim, prime, rng) for _ in range(3)]
            _verify_equal_invertible_pair_fast(inv_a, tz_samples, prime)

        eq_sing_checked = 2
        for rank in (1, dim - 1):
            sing_a = _random_singular_matrix(dim, prime, rank, rng)
            _verify_equal_singular_pair_fast(sing_a, prime)

        entries.append(
            StressSuiteEntry(
                dimension=dim,
                prime=prime,
                distinct_pairs_checked=distinct_checked,
                equal_invertible_checked=eq_inv_checked,
                equal_singular_checked=eq_sing_checked,
                subcase_counts=subcase_counts,
            )
        )
        total_distinct += distinct_checked
        total_equal += eq_inv_checked + eq_sing_checked

    return StressSuiteReport(
        seed=valid_seed,
        entries=tuple(entries),
        total_distinct_pairs=total_distinct,
        total_equal_pairs=total_equal,
    )


def run_all_verifications(seed: int = DEFAULT_STRESS_SEED) -> FullVerificationReport:
    """Run all four constructive verification suites and return a validated report."""
    valid_seed = require_strict_int(seed, "seed")
    return FullVerificationReport(
        dimension_one=verify_dimension_one_exhaustive(),
        equal_case=verify_equal_case_constructions(seed=valid_seed),
        exhaustive_m2_f2=verify_exhaustive_m2_f2(),
        stress_suite=verify_multi_prime_stress_suite(seed=valid_seed),
    )


def _validate_default_cli_report(report: object) -> FullVerificationReport:
    """Validate that report is a sound FullVerificationReport covering the full default CLI suite."""
    checked = _validate_full_verification_report(report)
    if checked.dimension_one.primes_checked != DEFAULT_DIMENSION_ONE_PRIMES:
        raise ValueError(
            f"CLI report must verify default 1D primes {DEFAULT_DIMENSION_ONE_PRIMES}, "
            f"got {checked.dimension_one.primes_checked}"
        )
    expected_equal_sweeps = (
        (2, 2, True, 8),
        (2, 3, True, 27),
    ) + tuple(
        (dim, prime, False, count)
        for dim, prime, count in DEFAULT_EQUAL_HIGHER_CONFIGS
    )
    actual_equal_sweeps = tuple(
        (s.dimension, s.prime, s.exhaustive, s.matrices_checked)
        for s in checked.equal_case.commutator_sweeps
    )
    if actual_equal_sweeps != expected_equal_sweeps:
        raise ValueError(
            f"CLI report equal-case sweeps must match {expected_equal_sweeps}, "
            f"got {actual_equal_sweeps}"
        )
    expected_inv_pairs = len(expected_equal_sweeps)
    expected_sing_pairs = 2 * 2 + 3 * len(DEFAULT_EQUAL_HIGHER_CONFIGS)
    expected_sing_basis = 2 * (0 + 1) * 2 + sum(
        (0 + 1 + (dim - 1)) * dim for dim, _, _ in DEFAULT_EQUAL_HIGHER_CONFIGS
    )
    expected_tz_checks = sum(count for _, _, _, count in expected_equal_sweeps)
    if checked.equal_case.invertible_pairs_checked != expected_inv_pairs:
        raise ValueError(
            f"CLI report equal-case invertible_pairs_checked must be {expected_inv_pairs}, "
            f"got {checked.equal_case.invertible_pairs_checked}"
        )
    if checked.equal_case.singular_pairs_checked != expected_sing_pairs:
        raise ValueError(
            f"CLI report equal-case singular_pairs_checked must be {expected_sing_pairs}, "
            f"got {checked.equal_case.singular_pairs_checked}"
        )
    if checked.equal_case.singular_basis_elements_verified != expected_sing_basis:
        raise ValueError(
            f"CLI report equal-case singular_basis_elements_verified must be {expected_sing_basis}, "
            f"got {checked.equal_case.singular_basis_elements_verified}"
        )
    if checked.equal_case.trace_zero_checks_verified != expected_tz_checks:
        raise ValueError(
            f"CLI report equal-case trace_zero_checks_verified must be {expected_tz_checks}, "
            f"got {checked.equal_case.trace_zero_checks_verified}"
        )
    if checked.stress_suite.seed != DEFAULT_STRESS_SEED:
        raise ValueError(
            f"CLI report stress suite seed must be {DEFAULT_STRESS_SEED}, "
            f"got {checked.stress_suite.seed}"
        )
    actual_stress_configs = tuple(
        (e.dimension, e.prime, e.distinct_pairs_checked)
        for e in checked.stress_suite.entries
    )
    if actual_stress_configs != DEFAULT_STRESS_CONFIGS:
        raise ValueError(
            f"CLI report stress configs must match {DEFAULT_STRESS_CONFIGS}, "
            f"got {actual_stress_configs}"
        )
    for entry in checked.stress_suite.entries:
        if entry.equal_invertible_checked != 2 or entry.equal_singular_checked != 2:
            raise ValueError(
                f"CLI report stress entry {(entry.dimension, entry.prime)} must check 2 invertible "
                f"and 2 singular equal pairs"
            )
    return checked


def main() -> int:
    report = _validate_default_cli_report(run_all_verifications())
    dim1 = report.dimension_one
    eq = report.equal_case
    m2f2 = report.exhaustive_m2_f2
    stress = report.stress_suite

    print("1. Exhaustive M_1(F_p) classification: OK")
    print(
        f"   - primes={dim1.primes_checked}, total_pairs={dim1.total_pairs_checked} "
        f"(eq_inv={dim1.equal_invertible_pairs}, eq_sing={dim1.equal_singular_pairs}, "
        f"distinct={dim1.distinct_pairs})"
    )
    print("2. Equal-pair Krylov-permutation block-shift & kernel-shift witnesses: OK")
    for sweep in eq.commutator_sweeps:
        kind = "exhaustive" if sweep.exhaustive else "sampled"
        print(
            f"   - sl_{sweep.dimension}(F_{sweep.prime}) [{kind}]: "
            f"{sweep.matrices_checked} matrices ({sweep.scalar_trace_zero_checked} scalar)"
        )
    print(
        f"   - invertible pairs={eq.invertible_pairs_checked} "
        f"(tr(A^-1 Phi)=0 checks={eq.trace_zero_checks_verified}), "
        f"singular pairs={eq.singular_pairs_checked} "
        f"(basis elements realized={eq.singular_basis_elements_verified})"
    )
    print("3. Exhaustive M_2(F_2)^2 (all 256 pairs): OK")
    print(
        f"   - equal_inv={m2f2.equal_invertible_pairs} ({m2f2.equal_invertible_witnesses_verified} witnesses), "
        f"equal_sing={m2f2.equal_singular_pairs} ({m2f2.equal_singular_basis_verified} basis vectors), "
        f"distinct={m2f2.distinct_pairs}, subcases={dict(m2f2.distinct_subcase_counts)}"
    )
    print(f"4. Multi-prime stress suite (seed={stress.seed}): OK")
    for entry in stress.entries:
        print(
            f"   - M_{entry.dimension}(F_{entry.prime}): distinct={entry.distinct_pairs_checked}, "
            f"equal={entry.equal_invertible_checked + entry.equal_singular_checked}, "
            f"subcases={dict(entry.subcase_counts)}"
        )
    print(
        f"   - total stress pairs: distinct={stress.total_distinct_pairs}, "
        f"equal={stress.total_equal_pairs}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
