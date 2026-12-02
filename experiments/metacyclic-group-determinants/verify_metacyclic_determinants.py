#!/usr/bin/env python3
"""Exact algebraic-number-theory verifier for metacyclic group determinants.

Independently verifies the core algebraic identities behind the obstruction
showing that +/- p^(2p + 3) is not an integer group determinant of
G_p = C_{p^2} rtimes C_p for every prime p >= 5 (extending Chatchawan
Panraksa, arXiv:2611.38870, Section 8 open question):

1. Exact full group determinant and Frobenius factorization at p = 3 (exact
   27 x 27 Bareiss determinant over Z, contrasting 3^9 in S(G_3)) and exact
   twisted degree-p representation determinant at p = 5 and p = 7 (including
   Panraksa's explicit family F_t with D_{G_5}(F_t) = 5^14 * t, the coprime
   witness for 57, and sharp valuation-(2p + 3) witnesses).
2. Newton-trace and Delta(F) congruences modulo pi^p O over Z[zeta_p] for
   p in {5, 7}: p^2 | (det(M) - tr_0(M^p)), pi^p | (det(A + pi B) - det(A)),
   and pi^p | (Delta(F) - (alpha_inf + theta(f) - c)).
3. Wolstenholme's congruence p^3 | (binom(2p, p) - 2) for every prime
   5 <= p <= 47 (and its failure at p = 3), together with the trace identity
   Tr((pi * gamma)^p) / p^3 == a * ell_{p-2}(gamma) (mod p), vanishing of
   Tr(pi^p) and Tr((pi^2 * gamma)^p) (mod p^4), Galois equivariance, and
   normalization on 1 - pi^(p-2) for p in {5, 7, 11, 13}.
4. Kronecker unit vanishing ell_{p-2}(eps) == 0 (mod p) on roots of unity,
   cyclotomic units, their exact inverses, and products at p in {5, 7, 11, 13},
   contrasted with split prime-ideal generators of nonzero ell_{p-2}.
5. Character orthogonality p^2 * theta(f) == c^p + sum_L Tr(alpha_L^p) in Z
   for p in {3, 5, 7}, plus direct verification of the generalized boundary
   valuation obstruction formula at p in {5, 7}.

All arithmetic is exact (arbitrary-precision int and fractions.Fraction).
No floats and no assert statements appear anywhere in this module.
"""

from __future__ import annotations

from collections.abc import Mapping, Set as AbstractSet
from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Callable, Dict, List, Set, Tuple, TypeVar


ElementType = TypeVar("ElementType")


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


def require_odd_prime(prime: object, label: str = "prime") -> int:
    """Validate that prime is an exact odd prime integer."""
    value = require_strict_int(prime, label)
    if value < 3 or not is_prime_int(value):
        raise ValueError(f"{label} must be an odd prime, got {value}")
    return value


def require_strict_sequence(raw: object, label: str) -> Tuple[object, ...]:
    """Convert an ordered non-string/non-bytes/non-mapping/non-set container to a tuple strictly."""
    if isinstance(raw, (str, bytes, bytearray, memoryview, Mapping, AbstractSet)):
        raise ValueError(f"{label} must be a sequence of items, got {type(raw).__name__}")
    try:
        items = tuple(raw)  # type: ignore[arg-type]
    except (TypeError, NotImplementedError) as exc:
        raise ValueError(f"{label} is not an iterable sequence: {exc}") from exc
    return items


def require_int_sequence(
    raw: object,
    label: str,
    expected_length: int | None = None,
) -> Tuple[int, ...]:
    """Validate every item as a strict int before checking optional length."""
    items = require_strict_sequence(raw, label)
    validated: List[int] = []
    for index, item in enumerate(items):
        validated.append(require_strict_int(item, f"{label}[{index}]"))
    if expected_length is not None:
        exp_len = require_strict_int(expected_length, "expected_length")
        if len(validated) != exp_len:
            raise ValueError(f"{label} must have length {exp_len}, got {len(validated)}")
    return tuple(validated)


def require_square_matrix(
    raw: object,
    label: str,
    entry_validator: Callable[[object, str], ElementType],
    expected_dim: int | None = None,
) -> Tuple[Tuple[ElementType, ...], ...]:
    """Validate a nonempty square matrix and every entry without short-circuiting."""
    rows_raw = require_strict_sequence(raw, label)
    if len(rows_raw) == 0:
        raise ValueError(f"{label} must be a nonempty square matrix")
    row_tuples: List[Tuple[object, ...]] = []
    for row_index, row_raw in enumerate(rows_raw):
        row_tuples.append(require_strict_sequence(row_raw, f"{label}[{row_index}]"))
    dimension = len(row_tuples)
    for row_index, row in enumerate(row_tuples):
        if len(row) != dimension:
            raise ValueError(
                f"{label} must be square ({dimension} x {dimension}), "
                f"row {row_index} has length {len(row)}"
            )
    if expected_dim is not None:
        exp_dim = require_strict_int(expected_dim, "expected_dim")
        if dimension != exp_dim:
            raise ValueError(f"{label} must have dimension {exp_dim}, got {dimension}")
    validated_rows: List[Tuple[ElementType, ...]] = []
    for row_index, row in enumerate(row_tuples):
        validated_row: List[ElementType] = []
        for col_index, entry in enumerate(row):
            validated_row.append(
                entry_validator(entry, f"{label}[{row_index}][{col_index}]")
            )
        validated_rows.append(tuple(validated_row))
    return tuple(validated_rows)


def _require_cyclotomic_int(value: object, prime: int, label: str) -> "CyclotomicInt":
    """Validate concrete CyclotomicInt instance matching prime and exact int coefficients."""
    expected_prime = require_odd_prime(prime, "prime")
    if type(value) is not CyclotomicInt:
        raise ValueError(f"{label} must be a CyclotomicInt, got {type(value).__name__}")
    val_prime = require_odd_prime(value.prime, f"{label}.prime")
    if val_prime != expected_prime:
        raise ValueError(
            f"{label} has prime {val_prime}, expected {expected_prime}"
        )
    if type(value.coeffs) is not tuple:
        raise ValueError(
            f"{label}.coeffs must be a tuple, got {type(value.coeffs).__name__}"
        )
    if len(value.coeffs) != expected_prime - 1:
        raise ValueError(
            f"{label}.coeffs must have length {expected_prime - 1}, got {len(value.coeffs)}"
        )
    for idx, coeff in enumerate(value.coeffs):
        require_strict_int(coeff, f"{label}.coeffs[{idx}]")
    return value


def _require_truncated_poly(value: object, prime: int, label: str) -> "TruncatedPoly":
    """Validate concrete TruncatedPoly instance matching prime and exact F_p coefficients."""
    expected_prime = require_odd_prime(prime, "prime")
    if type(value) is not TruncatedPoly:
        raise ValueError(f"{label} must be a TruncatedPoly, got {type(value).__name__}")
    val_prime = require_odd_prime(value.prime, f"{label}.prime")
    if val_prime != expected_prime:
        raise ValueError(
            f"{label} has prime {val_prime}, expected {expected_prime}"
        )
    if type(value.coeffs) is not tuple:
        raise ValueError(
            f"{label}.coeffs must be a tuple, got {type(value.coeffs).__name__}"
        )
    if len(value.coeffs) != expected_prime - 1:
        raise ValueError(
            f"{label}.coeffs must have length {expected_prime - 1}, got {len(value.coeffs)}"
        )
    for idx, coeff in enumerate(value.coeffs):
        checked = require_strict_int(coeff, f"{label}.coeffs[{idx}]")
        if not (0 <= checked < expected_prime):
            raise ValueError(
                f"{label}.coeffs[{idx}] must be in [0, {expected_prime - 1}], got {checked}"
            )
    return value


class CyclotomicInt:
    """Exact element of Z[zeta_p] = Z[x] / (1 + x + ... + x^(p-1)) for odd prime p."""

    __slots__ = ("prime", "coeffs")

    def __init__(self, prime: int, coeffs: object) -> None:
        valid_prime = require_odd_prime(prime, "prime")
        valid_coeffs = require_int_sequence(coeffs, "coeffs", expected_length=valid_prime - 1)
        self.prime: int = valid_prime
        self.coeffs: Tuple[int, ...] = valid_coeffs

    @classmethod
    def _unchecked(cls, prime: int, coeffs: Tuple[int, ...]) -> "CyclotomicInt":
        obj = cls.__new__(cls)
        obj.prime = prime
        obj.coeffs = coeffs
        return obj

    @classmethod
    def zero(cls, prime: int) -> "CyclotomicInt":
        valid_prime = require_odd_prime(prime, "prime")
        return cls._unchecked(valid_prime, (0,) * (valid_prime - 1))

    @classmethod
    def one(cls, prime: int) -> "CyclotomicInt":
        valid_prime = require_odd_prime(prime, "prime")
        return cls._unchecked(valid_prime, (1,) + (0,) * (valid_prime - 2))

    @classmethod
    def from_int(cls, prime: int, scalar: int) -> "CyclotomicInt":
        valid_prime = require_odd_prime(prime, "prime")
        valid_scalar = require_strict_int(scalar, "scalar")
        return cls._unchecked(valid_prime, (valid_scalar,) + (0,) * (valid_prime - 2))

    @classmethod
    def omega_power(cls, prime: int, exponent: int) -> "CyclotomicInt":
        valid_prime = require_odd_prime(prime, "prime")
        valid_exp = require_strict_int(exponent, "exponent")
        degree = valid_prime - 1
        reduced = valid_exp % valid_prime
        if reduced == degree:
            return cls._unchecked(valid_prime, (-1,) * degree)
        entries = [0] * degree
        entries[reduced] = 1
        return cls._unchecked(valid_prime, tuple(entries))

    @classmethod
    def uniformizer(cls, prime: int) -> "CyclotomicInt":
        """Return pi = 1 - omega in Z[zeta_p]."""
        valid_prime = require_odd_prime(prime, "prime")
        degree = valid_prime - 1
        entries = [0] * degree
        entries[0] = 1
        entries[1] = -1
        return cls._unchecked(valid_prime, tuple(entries))

    @classmethod
    def cyclotomic_unit(cls, prime: int, step: int) -> "CyclotomicInt":
        """Return (omega^step - 1) / (omega - 1) = 1 + omega + ... + omega^(step-1)."""
        valid_prime = require_odd_prime(prime, "prime")
        valid_step = require_strict_int(step, "step")
        if valid_step % valid_prime == 0:
            raise ValueError(f"step must be coprime to {valid_prime}, got {valid_step}")
        reduced = valid_step % valid_prime
        result = cls.zero(valid_prime)
        for index in range(reduced):
            result = result + cls.omega_power(valid_prime, index)
        return result

    @classmethod
    def cyclotomic_unit_inverse(cls, prime: int, step: int) -> "CyclotomicInt":
        """Return exact inverse of (omega^step - 1) / (omega - 1) in Z[zeta_p]."""
        valid_prime = require_odd_prime(prime, "prime")
        valid_step = require_strict_int(step, "step")
        if valid_step % valid_prime == 0:
            raise ValueError(f"step must be coprime to {valid_prime}, got {valid_step}")
        inv_step = pow(valid_step, -1, valid_prime)
        result = cls.zero(valid_prime)
        for index in range(inv_step):
            result = result + cls.omega_power(valid_prime, index * valid_step)
        return result

    def __eq__(self, other: object) -> bool:
        if type(other) is not CyclotomicInt:
            return False
        return self.prime == other.prime and self.coeffs == other.coeffs

    def __hash__(self) -> int:
        return hash((self.prime, self.coeffs))

    def __repr__(self) -> str:
        return f"CyclotomicInt(prime={self.prime}, coeffs={self.coeffs!r})"

    def is_zero(self) -> bool:
        return all(coeff == 0 for coeff in self.coeffs)

    def __neg__(self) -> "CyclotomicInt":
        lhs = _require_cyclotomic_int(self, self.prime, "self")
        return CyclotomicInt._unchecked(lhs.prime, tuple(-coeff for coeff in lhs.coeffs))

    def __add__(self, other: object) -> "CyclotomicInt":
        lhs = _require_cyclotomic_int(self, self.prime, "self")
        rhs = _require_cyclotomic_int(other, lhs.prime, "other")
        return CyclotomicInt._unchecked(
            lhs.prime,
            tuple(left_c + right_c for left_c, right_c in zip(lhs.coeffs, rhs.coeffs)),
        )

    def __sub__(self, other: object) -> "CyclotomicInt":
        lhs = _require_cyclotomic_int(self, self.prime, "self")
        rhs = _require_cyclotomic_int(other, lhs.prime, "other")
        return CyclotomicInt._unchecked(
            lhs.prime,
            tuple(left_c - right_c for left_c, right_c in zip(lhs.coeffs, rhs.coeffs)),
        )

    def scale(self, scalar: int) -> "CyclotomicInt":
        lhs = _require_cyclotomic_int(self, self.prime, "self")
        valid_scalar = require_strict_int(scalar, "scalar")
        return CyclotomicInt._unchecked(
            lhs.prime,
            tuple(coeff * valid_scalar for coeff in lhs.coeffs),
        )

    def __mul__(self, other: object) -> "CyclotomicInt":
        lhs = _require_cyclotomic_int(self, self.prime, "self")
        rhs = _require_cyclotomic_int(other, lhs.prime, "other")
        prime = lhs.prime
        degree = prime - 1
        left_c = lhs.coeffs
        right_c = rhs.coeffs
        accum = [0] * (2 * degree - 1)
        for left_idx in range(degree):
            left_val = left_c[left_idx]
            if left_val:
                for right_idx in range(degree):
                    right_val = right_c[right_idx]
                    if right_val:
                        accum[left_idx + right_idx] += left_val * right_val
        reduced = accum[:degree]
        for power_idx in range(degree, len(accum)):
            coeff = accum[power_idx]
            if coeff:
                rem = power_idx % prime
                if rem == degree:
                    for pos in range(degree):
                        reduced[pos] -= coeff
                else:
                    reduced[rem] += coeff
        return CyclotomicInt._unchecked(prime, tuple(reduced))

    def power(self, exponent: int) -> "CyclotomicInt":
        valid_exp = require_strict_int(exponent, "exponent")
        if valid_exp < 0:
            raise ValueError(f"exponent must be non-negative, got {valid_exp}")
        result = CyclotomicInt.one(self.prime)
        base = self
        remaining = valid_exp
        while remaining > 0:
            if remaining & 1:
                result = result * base
            base = base * base
            remaining >>= 1
        return result

    def galois_conjugate(self, step: int) -> "CyclotomicInt":
        """Apply sigma_step: omega |-> omega^step for step coprime to p."""
        valid_step = require_strict_int(step, "step")
        prime = self.prime
        if valid_step % prime == 0:
            raise ValueError(f"Galois step must be coprime to {prime}, got {valid_step}")
        degree = prime - 1
        result = [0] * degree
        for index, coeff in enumerate(self.coeffs):
            if coeff:
                rem = (index * valid_step) % prime
                if rem == degree:
                    for pos in range(degree):
                        result[pos] -= coeff
                else:
                    result[rem] += coeff
        return CyclotomicInt._unchecked(prime, tuple(result))

    def complex_conjugate(self) -> "CyclotomicInt":
        return self.galois_conjugate(self.prime - 1)

    def trace(self) -> int:
        """Return Tr_{Q(zeta_p)/Q}(self) = p * c_0 - sum(c_i)."""
        return self.prime * self.coeffs[0] - sum(self.coeffs)

    def norm(self) -> int:
        """Return exact integer norm N_{Q(zeta_p)/Q}(self)."""
        prod = CyclotomicInt.one(self.prime)
        for step in range(1, self.prime):
            prod = prod * self.galois_conjugate(step)
        _require_condition(
            all(coeff == 0 for coeff in prod.coeffs[1:]),
            f"Norm product did not land in Z: {prod}",
        )
        return prod.coeffs[0]

    def residue_mod_pi(self) -> int:
        """Return self mod pi in {0, ..., p - 1}, i.e., sum(coeffs) mod p."""
        return sum(self.coeffs) % self.prime

    def is_divisible_by_int(self, divisor: int) -> bool:
        valid_div = require_strict_int(divisor, "divisor")
        if valid_div == 0:
            raise ValueError("divisor must be nonzero")
        return all(coeff % valid_div == 0 for coeff in self.coeffs)

    def exact_div_int(self, divisor: int) -> "CyclotomicInt":
        valid_div = require_strict_int(divisor, "divisor")
        if valid_div == 0:
            raise ValueError("divisor must be nonzero")
        if not self.is_divisible_by_int(valid_div):
            raise ValueError(f"{self} is not divisible by {valid_div} in Z[zeta_{self.prime}]")
        return CyclotomicInt._unchecked(
            self.prime,
            tuple(coeff // valid_div for coeff in self.coeffs),
        )

    def exact_div_pi(self) -> "CyclotomicInt":
        """Divide exactly by pi = 1 - omega in Z[zeta_p] if divisible."""
        prime = self.prime
        degree = prime - 1
        prefix_sums: List[int] = []
        running = 0
        for coeff in self.coeffs:
            running += coeff
            prefix_sums.append(running)
        total = prefix_sums[-1]
        if total % prime != 0:
            raise ValueError(f"{self} is not divisible by pi in Z[zeta_{prime}]")
        top_coeff = total // prime
        quotient = tuple(
            prefix_sums[index] - (index + 1) * top_coeff
            for index in range(degree)
        )
        return CyclotomicInt._unchecked(prime, quotient)

    def pi_valuation(self) -> int:
        """Return exact pi-adic valuation v_pi(self) for a nonzero element."""
        if self.is_zero():
            raise ValueError("pi_valuation is undefined for zero")
        valuation = 0
        current = self
        while current.residue_mod_pi() == 0:
            current = current.exact_div_pi()
            valuation += 1
        return valuation

    def divisible_by_pi_power(self, exponent: int) -> bool:
        """Return True iff pi^exponent divides self in Z[zeta_p]."""
        valid_exp = require_strict_int(exponent, "exponent")
        if valid_exp < 0:
            raise ValueError(f"exponent must be non-negative, got {valid_exp}")
        if self.is_zero():
            return True
        current = self
        for _ in range(valid_exp):
            if current.residue_mod_pi() != 0:
                return False
            current = current.exact_div_pi()
        return True

    def exact_div_pi_power(self, exponent: int) -> "CyclotomicInt":
        """Return self / pi^exponent in Z[zeta_p]."""
        valid_exp = require_strict_int(exponent, "exponent")
        if valid_exp < 0:
            raise ValueError(f"exponent must be non-negative, got {valid_exp}")
        current = self
        for _ in range(valid_exp):
            current = current.exact_div_pi()
        return current


def _poly_trim_rat(poly: List[Fraction]) -> List[Fraction]:
    end = len(poly)
    while end > 0 and poly[end - 1] == 0:
        end -= 1
    return poly[:end]


def _poly_divmod_rat(
    dividend: List[Fraction],
    divisor: List[Fraction],
) -> Tuple[List[Fraction], List[Fraction]]:
    rem = _poly_trim_rat(list(dividend))
    div = _poly_trim_rat(list(divisor))
    if not div:
        raise ZeroDivisionError("Polynomial division by zero")
    deg_div = len(div) - 1
    lead_div = div[-1]
    if len(rem) < len(div):
        return [], rem
    quot = [Fraction(0)] * (len(rem) - len(div) + 1)
    while len(rem) >= len(div):
        shift = len(rem) - len(div)
        factor = rem[-1] / lead_div
        quot[shift] = factor
        for index in range(deg_div + 1):
            rem[shift + index] -= factor * div[index]
        rem = _poly_trim_rat(rem)
    return _poly_trim_rat(quot), rem


def _poly_sub_mul_rat(
    base: List[Fraction],
    quot: List[Fraction],
    factor: List[Fraction],
) -> List[Fraction]:
    prod_len = len(quot) + len(factor) - 1 if quot and factor else 0
    size = max(len(base), prod_len)
    out = [Fraction(0)] * size
    for idx, val in enumerate(base):
        out[idx] = val
    for q_idx, q_val in enumerate(quot):
        if q_val:
            for f_idx, f_val in enumerate(factor):
                if f_val:
                    out[q_idx + f_idx] -= q_val * f_val
    return _poly_trim_rat(out)


class _CyclotomicRat:
    """Exact element of Q(zeta_p) represented as Fractions modulo Phi_p(x)."""

    __slots__ = ("prime", "coeffs")

    def __init__(self, prime: int, coeffs: Tuple[Fraction, ...]) -> None:
        self.prime: int = prime
        self.coeffs: Tuple[Fraction, ...] = coeffs

    @classmethod
    def from_cyclotomic_int(cls, elem: CyclotomicInt) -> "_CyclotomicRat":
        return cls(elem.prime, tuple(Fraction(coeff, 1) for coeff in elem.coeffs))

    @classmethod
    def zero(cls, prime: int) -> "_CyclotomicRat":
        return cls(prime, (Fraction(0),) * (prime - 1))

    @classmethod
    def one(cls, prime: int) -> "_CyclotomicRat":
        return cls(prime, (Fraction(1),) + (Fraction(0),) * (prime - 2))

    def is_zero(self) -> bool:
        return all(coeff == 0 for coeff in self.coeffs)

    def __neg__(self) -> "_CyclotomicRat":
        return _CyclotomicRat(self.prime, tuple(-coeff for coeff in self.coeffs))

    def __sub__(self, other: "_CyclotomicRat") -> "_CyclotomicRat":
        return _CyclotomicRat(
            self.prime,
            tuple(left_c - right_c for left_c, right_c in zip(self.coeffs, other.coeffs)),
        )

    def __mul__(self, other: "_CyclotomicRat") -> "_CyclotomicRat":
        prime = self.prime
        degree = prime - 1
        accum = [Fraction(0)] * (2 * degree - 1)
        for left_idx, left_val in enumerate(self.coeffs):
            if left_val:
                for right_idx, right_val in enumerate(other.coeffs):
                    if right_val:
                        accum[left_idx + right_idx] += left_val * right_val
        reduced = accum[:degree]
        for power_idx in range(degree, len(accum)):
            coeff = accum[power_idx]
            if coeff:
                rem = power_idx % prime
                if rem == degree:
                    for pos in range(degree):
                        reduced[pos] -= coeff
                else:
                    reduced[rem] += coeff
        return _CyclotomicRat(prime, tuple(reduced))

    def inverse(self) -> "_CyclotomicRat":
        """Compute exact multiplicative inverse in Q(zeta_p) via extended GCD."""
        if self.is_zero():
            raise ZeroDivisionError("Zero is not invertible in Q(zeta_p)")
        prime = self.prime
        degree = prime - 1
        old_rem = [Fraction(1)] * prime
        rem = _poly_trim_rat(list(self.coeffs))
        old_t: List[Fraction] = []
        cur_t: List[Fraction] = [Fraction(1)]
        while rem:
            quot, next_rem = _poly_divmod_rat(old_rem, rem)
            next_t = _poly_sub_mul_rat(old_t, quot, cur_t)
            old_rem, rem = rem, next_rem
            old_t, cur_t = cur_t, next_t
        _require_condition(
            len(old_rem) == 1 and old_rem[0] != 0,
            f"Cyclotomic polynomial Phi_{prime} gcd failed: {old_rem}",
        )
        scale = old_rem[0]
        inv_poly = [coeff / scale for coeff in old_t]
        padded = tuple(
            inv_poly[index] if index < len(inv_poly) else Fraction(0)
            for index in range(degree)
        )
        return _CyclotomicRat(prime, padded)

    def to_cyclotomic_int(self) -> CyclotomicInt:
        int_coeffs: List[int] = []
        for coeff in self.coeffs:
            _require_condition(
                coeff.denominator == 1,
                f"Expected integral cyclotomic element, got denominator {coeff.denominator}",
            )
            int_coeffs.append(coeff.numerator)
        return CyclotomicInt._unchecked(self.prime, tuple(int_coeffs))


def integer_matrix_det_bareiss(matrix: object) -> int:
    """Compute exact determinant of an integer matrix using Bareiss algorithm."""
    validated = require_square_matrix(matrix, "matrix", require_strict_int)
    size = len(validated)
    grid = [list(row) for row in validated]
    sign = 1
    prev_pivot = 1
    for col in range(size):
        pivot_row = col
        while pivot_row < size and grid[pivot_row][col] == 0:
            pivot_row += 1
        if pivot_row == size:
            return 0
        if pivot_row != col:
            grid[col], grid[pivot_row] = grid[pivot_row], grid[col]
            sign = -sign
        pivot = grid[col][col]
        for row in range(col + 1, size):
            row_col = grid[row][col]
            for inner_col in range(col + 1, size):
                numerator = grid[row][inner_col] * pivot - row_col * grid[col][inner_col]
                _require_condition(
                    numerator % prev_pivot == 0,
                    "Bareiss exact division invariant violated",
                )
                grid[row][inner_col] = numerator // prev_pivot
            grid[row][col] = 0
        prev_pivot = pivot
    return sign * grid[size - 1][size - 1]


def cyclotomic_matrix_det(matrix: object, prime: int) -> CyclotomicInt:
    """Compute exact determinant of a square matrix over Z[zeta_p] via Q(zeta_p)."""
    valid_prime = require_odd_prime(prime, "prime")
    validated = require_square_matrix(
        matrix,
        "matrix",
        lambda entry, label: _require_cyclotomic_int(entry, valid_prime, label),
    )
    size = len(validated)
    grid = [
        [_CyclotomicRat.from_cyclotomic_int(entry) for entry in row]
        for row in validated
    ]
    det = _CyclotomicRat.one(valid_prime)
    for col in range(size):
        pivot_row = col
        while pivot_row < size and grid[pivot_row][col].is_zero():
            pivot_row += 1
        if pivot_row == size:
            return CyclotomicInt.zero(valid_prime)
        if pivot_row != col:
            grid[col], grid[pivot_row] = grid[pivot_row], grid[col]
            det = -det
        pivot = grid[col][col]
        det = det * pivot
        inv_pivot = pivot.inverse()
        for row in range(col + 1, size):
            if grid[row][col].is_zero():
                continue
            factor = grid[row][col] * inv_pivot
            for inner_col in range(col + 1, size):
                if not grid[col][inner_col].is_zero():
                    grid[row][inner_col] = grid[row][inner_col] - factor * grid[col][inner_col]
    return det.to_cyclotomic_int()


def cyclotomic_matrix_add(
    left: object,
    right: object,
    prime: int,
) -> Tuple[Tuple[CyclotomicInt, ...], ...]:
    valid_prime = require_odd_prime(prime, "prime")
    left_mat = require_square_matrix(
        left,
        "left",
        lambda entry, label: _require_cyclotomic_int(entry, valid_prime, label),
    )
    right_mat = require_square_matrix(
        right,
        "right",
        lambda entry, label: _require_cyclotomic_int(entry, valid_prime, label),
        expected_dim=len(left_mat),
    )
    size = len(left_mat)
    return tuple(
        tuple(left_mat[row][col] + right_mat[row][col] for col in range(size))
        for row in range(size)
    )


def cyclotomic_matrix_scale(
    matrix: object,
    scalar: CyclotomicInt,
    prime: int,
) -> Tuple[Tuple[CyclotomicInt, ...], ...]:
    valid_prime = require_odd_prime(prime, "prime")
    valid_scalar = _require_cyclotomic_int(scalar, valid_prime, "scalar")
    validated = require_square_matrix(
        matrix,
        "matrix",
        lambda entry, label: _require_cyclotomic_int(entry, valid_prime, label),
    )
    return tuple(
        tuple(entry * valid_scalar for entry in row)
        for row in validated
    )


def cyclotomic_matrix_mul(
    left: object,
    right: object,
    prime: int,
) -> Tuple[Tuple[CyclotomicInt, ...], ...]:
    valid_prime = require_odd_prime(prime, "prime")
    left_mat = require_square_matrix(
        left,
        "left",
        lambda entry, label: _require_cyclotomic_int(entry, valid_prime, label),
    )
    right_mat = require_square_matrix(
        right,
        "right",
        lambda entry, label: _require_cyclotomic_int(entry, valid_prime, label),
        expected_dim=len(left_mat),
    )
    size = len(left_mat)
    zero_elem = CyclotomicInt.zero(valid_prime)
    rows: List[Tuple[CyclotomicInt, ...]] = []
    for row_idx in range(size):
        row_out: List[CyclotomicInt] = []
        for col_idx in range(size):
            total = zero_elem
            for mid_idx in range(size):
                left_val = left_mat[row_idx][mid_idx]
                right_val = right_mat[mid_idx][col_idx]
                if not left_val.is_zero() and not right_val.is_zero():
                    total = total + left_val * right_val
            row_out.append(total)
        rows.append(tuple(row_out))
    return tuple(rows)


def cyclotomic_matrix_power(
    matrix: object,
    exponent: int,
    prime: int,
) -> Tuple[Tuple[CyclotomicInt, ...], ...]:
    valid_prime = require_odd_prime(prime, "prime")
    valid_exp = require_strict_int(exponent, "exponent")
    if valid_exp < 0:
        raise ValueError(f"exponent must be non-negative, got {valid_exp}")
    base = require_square_matrix(
        matrix,
        "matrix",
        lambda entry, label: _require_cyclotomic_int(entry, valid_prime, label),
    )
    size = len(base)
    zero_elem = CyclotomicInt.zero(valid_prime)
    one_elem = CyclotomicInt.one(valid_prime)
    result = tuple(
        tuple(one_elem if row == col else zero_elem for col in range(size))
        for row in range(size)
    )
    remaining = valid_exp
    current = base
    while remaining > 0:
        if remaining & 1:
            result = cyclotomic_matrix_mul(result, current, valid_prime)
        current = cyclotomic_matrix_mul(current, current, valid_prime)
        remaining >>= 1
    return result


def cyclotomic_matrix_trace_zero(matrix: object, prime: int) -> CyclotomicInt:
    """Return tr_0(M) = tr(M) / p in Z[zeta_p] for a matrix M in Lambda."""
    valid_prime = require_odd_prime(prime, "prime")
    validated = require_square_matrix(
        matrix,
        "matrix",
        lambda entry, label: _require_cyclotomic_int(entry, valid_prime, label),
        expected_dim=valid_prime,
    )
    total = CyclotomicInt.zero(valid_prime)
    for index in range(valid_prime):
        total = total + validated[index][index]
    return total.exact_div_int(valid_prime)


class TruncatedPoly:
    """Exact element of F_p[w] / (w^(p-1)) for an odd prime p."""

    __slots__ = ("prime", "coeffs")

    def __init__(self, prime: int, coeffs: object) -> None:
        valid_prime = require_odd_prime(prime, "prime")
        valid_coeffs = require_int_sequence(coeffs, "coeffs", expected_length=valid_prime - 1)
        self.prime: int = valid_prime
        self.coeffs: Tuple[int, ...] = tuple(coeff % valid_prime for coeff in valid_coeffs)

    @classmethod
    def _unchecked(cls, prime: int, coeffs: Tuple[int, ...]) -> "TruncatedPoly":
        obj = cls.__new__(cls)
        obj.prime = prime
        obj.coeffs = coeffs
        return obj

    @classmethod
    def zero(cls, prime: int) -> "TruncatedPoly":
        valid_prime = require_odd_prime(prime, "prime")
        return cls._unchecked(valid_prime, (0,) * (valid_prime - 1))

    @classmethod
    def truncated_exp(cls, prime: int) -> "TruncatedPoly":
        """Return E(w) = sum_{k=0}^{p-2} w^k / k! in F_p[w]/(w^(p-1))."""
        valid_prime = require_odd_prime(prime, "prime")
        degree = valid_prime - 1
        coeffs: List[int] = []
        factorial_mod = 1
        for index in range(degree):
            if index > 0:
                factorial_mod = (factorial_mod * index) % valid_prime
            coeffs.append(pow(factorial_mod, -1, valid_prime))
        return cls._unchecked(valid_prime, tuple(coeffs))

    def __eq__(self, other: object) -> bool:
        if type(other) is not TruncatedPoly:
            return False
        return self.prime == other.prime and self.coeffs == other.coeffs

    def __repr__(self) -> str:
        return f"TruncatedPoly(prime={self.prime}, coeffs={self.coeffs!r})"

    def __add__(self, other: object) -> "TruncatedPoly":
        lhs = _require_truncated_poly(self, self.prime, "self")
        rhs = _require_truncated_poly(other, lhs.prime, "other")
        prime = lhs.prime
        return TruncatedPoly._unchecked(
            prime,
            tuple((left_c + right_c) % prime for left_c, right_c in zip(lhs.coeffs, rhs.coeffs)),
        )

    def scale(self, scalar: int) -> "TruncatedPoly":
        lhs = _require_truncated_poly(self, self.prime, "self")
        valid_scalar = require_strict_int(scalar, "scalar") % lhs.prime
        prime = lhs.prime
        return TruncatedPoly._unchecked(
            prime,
            tuple((coeff * valid_scalar) % prime for coeff in lhs.coeffs),
        )

    def __mul__(self, other: object) -> "TruncatedPoly":
        lhs = _require_truncated_poly(self, self.prime, "self")
        rhs = _require_truncated_poly(other, lhs.prime, "other")
        prime = lhs.prime
        degree = prime - 1
        out = [0] * degree
        for left_idx in range(degree):
            left_val = lhs.coeffs[left_idx]
            if left_val:
                for right_idx in range(degree - left_idx):
                    right_val = rhs.coeffs[right_idx]
                    if right_val:
                        out[left_idx + right_idx] = (
                            out[left_idx + right_idx] + left_val * right_val
                        ) % prime
        return TruncatedPoly._unchecked(prime, tuple(out))


def cyclotomic_to_truncated(elem: CyclotomicInt) -> TruncatedPoly:
    """Map Z[zeta_p] -> F_p[w]/(w^(p-1)) via omega |-> E(w)."""
    if type(elem) is not CyclotomicInt:
        raise ValueError(f"elem must be a CyclotomicInt, got {type(elem).__name__}")
    checked_elem = _require_cyclotomic_int(elem, elem.prime, "elem")
    prime = checked_elem.prime
    degree = prime - 1
    exp_coeffs = TruncatedPoly.truncated_exp(prime).coeffs
    accum = [0] * degree
    for index, coeff in enumerate(elem.coeffs):
        coeff_mod = coeff % prime
        if coeff_mod:
            step_power = 1
            for term_deg in range(degree):
                accum[term_deg] = (
                    accum[term_deg] + coeff_mod * exp_coeffs[term_deg] * step_power
                ) % prime
                step_power = (step_power * index) % prime
    return TruncatedPoly._unchecked(prime, tuple(accum))


def normalized_truncated_log(elem: CyclotomicInt) -> Tuple[int, TruncatedPoly]:
    """Return (a, log(elem(w) / a)) in F_p^x x F_p[w]/(w^(p-1)) for pi not dividing elem."""
    poly = cyclotomic_to_truncated(elem)
    prime = poly.prime
    degree = prime - 1
    leading = poly.coeffs[0]
    if leading == 0:
        raise ValueError(f"Element is divisible by pi mod {prime}, normalized log undefined")
    inv_leading = pow(leading, -1, prime)
    shifted = TruncatedPoly._unchecked(
        prime,
        (0,) + tuple((poly.coeffs[idx] * inv_leading) % prime for idx in range(1, degree)),
    )
    total = TruncatedPoly.zero(prime)
    current_power = shifted
    for term_idx in range(1, degree):
        inv_term = pow(term_idx, -1, prime)
        coeff = inv_term if (term_idx % 2 == 1) else (prime - inv_term) % prime
        total = total + current_power.scale(coeff)
        current_power = current_power * shifted
    return leading, total


def ell_top(elem: CyclotomicInt) -> int:
    """Return ell_{p-2}(elem) in F_p, the w^(p-2) coefficient of normalized log."""
    _, log_poly = normalized_truncated_log(elem)
    return log_poly.coeffs[elem.prime - 2]


def trace_homomorphism_psi(elem: CyclotomicInt) -> int:
    """Return Psi(elem) = a^(-1) * (Tr((pi * elem)^p) / p^3) mod p for p >= 5."""
    if type(elem) is not CyclotomicInt:
        raise ValueError(f"elem must be a CyclotomicInt, got {type(elem).__name__}")
    prime = elem.prime
    if prime < 5:
        raise ValueError(f"trace_homomorphism_psi requires prime >= 5, got {prime}")
    residue = elem.residue_mod_pi()
    if residue == 0:
        raise ValueError("Element must be coprime to pi")
    pi_elem = CyclotomicInt.uniformizer(prime)
    trace_val = (pi_elem * elem).power(prime).trace()
    prime_cube = prime ** 3
    _require_condition(
        trace_val % prime_cube == 0,
        f"p^3 = {prime_cube} does not divide Tr((pi * elem)^p) = {trace_val}",
    )
    quotient = (trace_val // prime_cube) % prime
    return (quotient * pow(residue, -1, prime)) % prime


class AbelianRingElement:
    """Exact element of Z[C_p x C_p] = Z[X, Y] / (X^p - 1, Y^p - 1)."""

    __slots__ = ("prime", "terms")

    def __init__(self, prime: int, terms: object) -> None:
        valid_prime = require_odd_prime(prime, "prime")
        if type(terms) is not dict:
            raise ValueError(f"terms must be an exact dict, got {type(terms).__name__}")
        pairs = tuple(terms.items())
        normalized: Dict[Tuple[int, int], int] = {}
        seen_keys: Set[Tuple[int, int]] = set()
        for index, pair in enumerate(pairs):
            key, coeff = pair
            key_tuple = require_int_sequence(key, f"terms_key[{index}]", expected_length=2)
            exp_x, exp_y = key_tuple
            if not (0 <= exp_x < valid_prime and 0 <= exp_y < valid_prime):
                raise ValueError(
                    f"Abelian exponent {key_tuple} out of range for prime {valid_prime}"
                )
            valid_coeff = require_strict_int(coeff, f"terms_value[{index}]")
            norm_key = (exp_x, exp_y)
            if norm_key in seen_keys:
                raise ValueError(f"Duplicate normalized abelian key {norm_key}")
            seen_keys.add(norm_key)
            if valid_coeff != 0:
                normalized[norm_key] = valid_coeff
        self.prime: int = valid_prime
        self.terms: Dict[Tuple[int, int], int] = normalized

    @classmethod
    def _unchecked(cls, prime: int, terms: Dict[Tuple[int, int], int]) -> "AbelianRingElement":
        obj = cls.__new__(cls)
        obj.prime = prime
        obj.terms = terms
        return obj

    def augmentation(self) -> int:
        return sum(self.terms.values())

    def eval_at_line(self, line: object) -> CyclotomicInt:
        """Evaluate f(omega^line_x, omega^line_y) in Z[zeta_p]."""
        line_x, line_y = require_int_sequence(line, "line", expected_length=2)
        prime = self.prime
        total = CyclotomicInt.zero(prime)
        for (exp_x, exp_y), coeff in self.terms.items():
            omega_term = CyclotomicInt.omega_power(prime, exp_x * line_x + exp_y * line_y)
            total = total + omega_term.scale(coeff)
        return total

    def __mul__(self, other: object) -> "AbelianRingElement":
        if type(other) is not AbelianRingElement or other.prime != self.prime:
            raise ValueError("Can only multiply AbelianRingElement instances of the same prime")
        prime = self.prime
        accum: Dict[Tuple[int, int], int] = {}
        for (left_x, left_y), left_c in self.terms.items():
            for (right_x, right_y), right_c in other.terms.items():
                key = ((left_x + right_x) % prime, (left_y + right_y) % prime)
                accum[key] = accum.get(key, 0) + left_c * right_c
        cleaned = {key: val for key, val in accum.items() if val != 0}
        return AbelianRingElement._unchecked(prime, cleaned)

    def power(self, exponent: int) -> "AbelianRingElement":
        valid_exp = require_strict_int(exponent, "exponent")
        if valid_exp < 0:
            raise ValueError(f"exponent must be non-negative, got {valid_exp}")
        result = AbelianRingElement._unchecked(self.prime, {(0, 0): 1})
        base = self
        remaining = valid_exp
        while remaining > 0:
            if remaining & 1:
                result = result * base
            base = base * base
            remaining >>= 1
        return result

    def theta(self) -> int:
        """Return the constant coefficient (at (0, 0)) of f^p in Z[C_p x C_p]."""
        return self.power(self.prime).terms.get((0, 0), 0)

    def projective_lines(self) -> Tuple[Tuple[int, int], ...]:
        """Return P^1(F_p) = {(1, 0)} union {(a, 1) : 0 <= a < p}."""
        return ((1, 0),) + tuple((slope, 1) for slope in range(self.prime))

    def abelian_determinant(self) -> int:
        """Return M_1(f) = f(1, 1) * prod_{L in P^1(F_p)} N(f(omega^{L_x}, omega^{L_y}))."""
        product = self.augmentation()
        for line in self.projective_lines():
            product *= self.eval_at_line(line).norm()
        return product


class MetacyclicGroup:
    """Exact metacyclic group G_p = <x, y | x^(p^2) = y^p = 1, y x y^(-1) = x^(1+p)>."""

    __slots__ = ("prime", "prime_sq", "order")

    def __init__(self, prime: int) -> None:
        valid_prime = require_odd_prime(prime, "prime")
        self.prime: int = valid_prime
        self.prime_sq: int = valid_prime * valid_prime
        self.order: int = valid_prime ** 3

    def _validate_elem(self, elem: object, label: str) -> Tuple[int, int]:
        exp_x, exp_y = require_int_sequence(elem, label, expected_length=2)
        if not (0 <= exp_x < self.prime_sq and 0 <= exp_y < self.prime):
            raise ValueError(
                f"{label} = {(exp_x, exp_y)} out of range for G_{self.prime}"
            )
        return exp_x, exp_y

    def identity(self) -> Tuple[int, int]:
        return (0, 0)

    def elements(self) -> Tuple[Tuple[int, int], ...]:
        return tuple(
            (exp_x, exp_y)
            for exp_x in range(self.prime_sq)
            for exp_y in range(self.prime)
        )

    def multiply(self, left: object, right: object) -> Tuple[int, int]:
        left_x, left_y = self._validate_elem(left, "left")
        right_x, right_y = self._validate_elem(right, "right")
        new_x = (left_x + right_x * (1 + left_y * self.prime)) % self.prime_sq
        new_y = (left_y + right_y) % self.prime
        return (new_x, new_y)

    def invert(self, elem: object) -> Tuple[int, int]:
        exp_x, exp_y = self._validate_elem(elem, "elem")
        inv_x = (-exp_x * (1 - exp_y * self.prime)) % self.prime_sq
        inv_y = (-exp_y) % self.prime
        return (inv_x, inv_y)

    def power(self, elem: object, exponent: int) -> Tuple[int, int]:
        valid_elem = self._validate_elem(elem, "elem")
        valid_exp = require_strict_int(exponent, "exponent")
        if valid_exp < 0:
            valid_elem = self.invert(valid_elem)
            valid_exp = -valid_exp
        result = self.identity()
        base = valid_elem
        remaining = valid_exp
        while remaining > 0:
            if remaining & 1:
                result = self.multiply(result, base)
            base = self.multiply(base, base)
            remaining >>= 1
        return result

    def verify_axioms(self, check_all_triples: bool = False) -> None:
        """Verify group axioms and defining presentation relations."""
        if type(check_all_triples) is not bool:
            raise ValueError("check_all_triples must be a bool")
        elems = self.elements()
        _require_condition(len(elems) == self.order, "Unexpected group order")
        ident = self.identity()
        for elem in elems:
            _require_condition(self.multiply(ident, elem) == elem, "Left identity failed")
            _require_condition(self.multiply(elem, ident) == elem, "Right identity failed")
            inv = self.invert(elem)
            _require_condition(self.multiply(elem, inv) == ident, "Right inverse failed")
            _require_condition(self.multiply(inv, elem) == ident, "Left inverse failed")
        gen_x = (1, 0)
        gen_y = (0, 1)
        _require_condition(self.power(gen_x, self.prime_sq) == ident, "x^(p^2) != 1")
        _require_condition(self.power(gen_x, self.prime) != ident, "x^p == 1")
        _require_condition(self.power(gen_y, self.prime) == ident, "y^p != 1")
        conj = self.multiply(self.multiply(gen_y, gen_x), self.invert(gen_y))
        _require_condition(conj == self.power(gen_x, 1 + self.prime), "y x y^(-1) != x^(1+p)")
        _require_condition(
            self.multiply(gen_x, gen_y) != self.multiply(gen_y, gen_x),
            "Group must be nonabelian",
        )
        if check_all_triples:
            for first in elems:
                for second in elems:
                    left_pair = self.multiply(first, second)
                    for third in elems:
                        lhs = self.multiply(left_pair, third)
                        rhs = self.multiply(first, self.multiply(second, third))
                        _require_condition(lhs == rhs, "Associativity failed")


class GroupRingElement:
    """Exact element of Z[G_p] represented sparsely as {(exp_x, exp_y): coeff}."""

    __slots__ = ("prime", "group", "terms")

    def __init__(self, prime: int, terms: object) -> None:
        valid_prime = require_odd_prime(prime, "prime")
        group = MetacyclicGroup(valid_prime)
        if type(terms) is not dict:
            raise ValueError(f"terms must be an exact dict, got {type(terms).__name__}")
        pairs = tuple(terms.items())
        normalized: Dict[Tuple[int, int], int] = {}
        seen_keys: Set[Tuple[int, int]] = set()
        for index, pair in enumerate(pairs):
            key, coeff = pair
            valid_key = group._validate_elem(key, f"terms_key[{index}]")
            valid_coeff = require_strict_int(coeff, f"terms_value[{index}]")
            if valid_key in seen_keys:
                raise ValueError(f"Duplicate normalized group key {valid_key}")
            seen_keys.add(valid_key)
            if valid_coeff != 0:
                normalized[valid_key] = valid_coeff
        self.prime: int = valid_prime
        self.group: MetacyclicGroup = group
        self.terms: Dict[Tuple[int, int], int] = normalized

    @classmethod
    def _unchecked(
        cls,
        prime: int,
        group: MetacyclicGroup,
        terms: Dict[Tuple[int, int], int],
    ) -> "GroupRingElement":
        obj = cls.__new__(cls)
        obj.prime = prime
        obj.group = group
        obj.terms = terms
        return obj

    @classmethod
    def from_monomial(cls, prime: int, exp_x: int, exp_y: int, coeff: int = 1) -> "GroupRingElement":
        valid_prime = require_odd_prime(prime, "prime")
        valid_x = require_strict_int(exp_x, "exp_x") % (valid_prime * valid_prime)
        valid_y = require_strict_int(exp_y, "exp_y") % valid_prime
        valid_c = require_strict_int(coeff, "coeff")
        return cls(valid_prime, {(valid_x, valid_y): valid_c})

    def __add__(self, other: object) -> "GroupRingElement":
        if type(other) is not GroupRingElement or other.prime != self.prime:
            raise ValueError("Can only add GroupRingElement instances of the same prime")
        merged = dict(self.terms)
        for key, coeff in other.terms.items():
            new_val = merged.get(key, 0) + coeff
            if new_val == 0:
                merged.pop(key, None)
            else:
                merged[key] = new_val
        return GroupRingElement._unchecked(self.prime, self.group, merged)

    def __sub__(self, other: object) -> "GroupRingElement":
        if type(other) is not GroupRingElement or other.prime != self.prime:
            raise ValueError("Can only subtract GroupRingElement instances of the same prime")
        return self + other.scale(-1)

    def scale(self, scalar: int) -> "GroupRingElement":
        valid_scalar = require_strict_int(scalar, "scalar")
        if valid_scalar == 0:
            return GroupRingElement._unchecked(self.prime, self.group, {})
        scaled = {key: coeff * valid_scalar for key, coeff in self.terms.items()}
        return GroupRingElement._unchecked(self.prime, self.group, scaled)

    def __mul__(self, other: object) -> "GroupRingElement":
        if type(other) is not GroupRingElement or other.prime != self.prime:
            raise ValueError("Can only multiply GroupRingElement instances of the same prime")
        accum: Dict[Tuple[int, int], int] = {}
        group = self.group
        for left_key, left_c in self.terms.items():
            for right_key, right_c in other.terms.items():
                prod_key = group.multiply(left_key, right_key)
                accum[prod_key] = accum.get(prod_key, 0) + left_c * right_c
        cleaned = {key: val for key, val in accum.items() if val != 0}
        return GroupRingElement._unchecked(self.prime, group, cleaned)

    def augmentation(self) -> int:
        return sum(self.terms.values())

    def abelianization(self) -> AbelianRingElement:
        """Project Z[G_p] -> Z[C_p x C_p] via x |-> X, y |-> Y."""
        prime = self.prime
        accum: Dict[Tuple[int, int], int] = {}
        for (exp_x, exp_y), coeff in self.terms.items():
            key = (exp_x % prime, exp_y % prime)
            accum[key] = accum.get(key, 0) + coeff
        cleaned = {key: val for key, val in accum.items() if val != 0}
        return AbelianRingElement._unchecked(prime, cleaned)

    def full_group_matrix(self) -> Tuple[Tuple[int, ...], ...]:
        """Build exact p^3 x p^3 integral group matrix (a_{g h^(-1)})_{g, h in G_p}."""
        elems = self.group.elements()
        inverses = [self.group.invert(elem) for elem in elems]
        rows: List[Tuple[int, ...]] = []
        for row_elem in elems:
            row_vals = [
                self.terms.get(self.group.multiply(row_elem, col_inv), 0)
                for col_inv in inverses
            ]
            rows.append(tuple(row_vals))
        return tuple(rows)

    def full_group_determinant(self) -> int:
        """Compute exact integer determinant D_{G_p}(self) directly from the p^3 x p^3 matrix."""
        return integer_matrix_det_bareiss(self.full_group_matrix())

    def representation_matrix(self) -> Tuple[Tuple[CyclotomicInt, ...], ...]:
        """Return exact p x p matrix rho(self) over Z[zeta_p] in the (T, U) model.

        T is the companion matrix of X^p - omega (T e_r = e_{r+1}, T e_{p-1} = omega e_0),
        and U = diag(1, omega, ..., omega^(p-1)), satisfying U T = omega T U, T^p = omega I,
        and U^p = I. Thus x |-> T, y |-> U gives an irreducible degree-p representation of G_p.
        """
        prime = self.prime
        zero_elem = CyclotomicInt.zero(prime)
        grid: List[List[CyclotomicInt]] = [
            [zero_elem for _ in range(prime)]
            for _ in range(prime)
        ]
        for (exp_x, exp_y), coeff in self.terms.items():
            quot_x = exp_x // prime
            rem_x = exp_x % prime
            for col in range(prime):
                row = (col + rem_x) % prime
                wrap = 1 if (col + rem_x >= prime) else 0
                omega_exp = quot_x + wrap + col * exp_y
                entry = CyclotomicInt.omega_power(prime, omega_exp).scale(coeff)
                grid[row][col] = grid[row][col] + entry
        return tuple(tuple(row) for row in grid)

    def delta(self) -> CyclotomicInt:
        """Compute exact Delta(self) = det(rho(self)) in Z[zeta_p]."""
        return cyclotomic_matrix_det(self.representation_matrix(), self.prime)

    def frobenius_factorization(self) -> "FrobeniusFactorization":
        """Compute exact Frobenius factorization c * (prod_L N(alpha_L)) * N(Delta)^p."""
        abelian = self.abelianization()
        aug = abelian.augmentation()
        line_norms: Dict[Tuple[int, int], int] = {}
        line_prod = 1
        for line in abelian.projective_lines():
            norm_val = abelian.eval_at_line(line).norm()
            line_norms[line] = norm_val
            line_prod *= norm_val
        abelian_det = aug * line_prod
        delta_val = self.delta()
        delta_norm = delta_val.norm()
        total_det = abelian_det * (delta_norm ** self.prime)
        return FrobeniusFactorization(
            prime=self.prime,
            augmentation=aug,
            line_norms=line_norms,
            abelian_det=abelian_det,
            delta=delta_val,
            delta_norm=delta_norm,
            group_determinant=total_det,
        )


@dataclass(frozen=True)
class FrobeniusFactorization:
    prime: int
    augmentation: int
    line_norms: Dict[Tuple[int, int], int]
    abelian_det: int
    delta: CyclotomicInt
    delta_norm: int
    group_determinant: int


def _require_int_tuple(raw: object, label: str, expected_length: int | None = None) -> Tuple[int, ...]:
    if type(raw) is not tuple:
        raise ValueError(f"{label} must be a tuple, got {type(raw).__name__}")
    return require_int_sequence(raw, label, expected_length=expected_length)


def _require_odd_prime_tuple(raw: object, label: str) -> Tuple[int, ...]:
    vals = _require_int_tuple(raw, label)
    if not vals:
        raise ValueError(f"{label} must be nonempty")
    for idx, val in enumerate(vals):
        require_odd_prime(val, f"{label}[{idx}]")
    return vals


def _require_int_dict(raw: object, label: str) -> Dict[int, int]:
    if type(raw) is not dict:
        raise ValueError(f"{label} must be an exact dict, got {type(raw).__name__}")
    for key, val in raw.items():
        require_strict_int(key, f"{label} key")
        require_strict_int(val, f"{label}[{key!r}]")
    return raw


@dataclass(frozen=True)
class SmallPrimeVerificationResult:
    three_sharp_det: int
    three_residue_dets: Tuple[int, ...]
    three_coprime_dets: Tuple[int, int]
    five_family_dets: Dict[int, int]
    five_coprime_det: int
    five_sharp_valuation: int
    five_sharp_cofactor: int
    seven_sharp_valuation: int
    seven_sharp_cofactor: int

    def __post_init__(self) -> None:
        if require_strict_int(self.three_sharp_det, "three_sharp_det") != 3 ** 9:
            raise ValueError(f"three_sharp_det must equal 3^9, got {self.three_sharp_det}")
        expected_residues = tuple((3 ** 9) * k for k in range(5))
        if _require_int_tuple(self.three_residue_dets, "three_residue_dets", expected_length=5) != expected_residues:
            raise ValueError("three_residue_dets does not match 3^9 * k for k = 0..4")
        _require_int_tuple(self.three_coprime_dets, "three_coprime_dets", expected_length=2)
        family_map = _require_int_dict(self.five_family_dets, "five_family_dets")
        expected_family = {t: (5 ** 14) * t for t in (-2, -1, 0, 1, 2, 3)}
        if family_map != expected_family:
            raise ValueError("five_family_dets does not match 5^14 * t for t in -2..3")
        if require_strict_int(self.five_coprime_det, "five_coprime_det") != 57:
            raise ValueError(f"five_coprime_det must equal 57, got {self.five_coprime_det}")
        if require_strict_int(self.five_sharp_valuation, "five_sharp_valuation") != 13:
            raise ValueError(f"five_sharp_valuation must equal 13, got {self.five_sharp_valuation}")
        five_cof = require_strict_int(self.five_sharp_cofactor, "five_sharp_cofactor")
        if five_cof <= 0 or five_cof % 5 == 0:
            raise ValueError("five_sharp_cofactor must be positive and coprime to 5")
        if require_strict_int(self.seven_sharp_valuation, "seven_sharp_valuation") != 17:
            raise ValueError(f"seven_sharp_valuation must equal 17, got {self.seven_sharp_valuation}")
        seven_cof = require_strict_int(self.seven_sharp_cofactor, "seven_sharp_cofactor")
        if seven_cof <= 0 or seven_cof % 7 == 0:
            raise ValueError("seven_sharp_cofactor must be positive and coprime to 7")


@dataclass(frozen=True)
class CongruenceVerificationResult:
    primes_checked: Tuple[int, ...]
    newton_pairs_checked: int
    lift_pairs_checked: int
    delta_congruences_checked: int

    def __post_init__(self) -> None:
        _require_odd_prime_tuple(self.primes_checked, "primes_checked")
        if require_strict_int(self.newton_pairs_checked, "newton_pairs_checked") <= 0:
            raise ValueError("newton_pairs_checked must be positive")
        if require_strict_int(self.lift_pairs_checked, "lift_pairs_checked") <= 0:
            raise ValueError("lift_pairs_checked must be positive")
        if require_strict_int(self.delta_congruences_checked, "delta_congruences_checked") <= 0:
            raise ValueError("delta_congruences_checked must be positive")


@dataclass(frozen=True)
class WolstenholmeTraceResult:
    wolstenholme_primes: Tuple[int, ...]
    prime_three_remainder_mod_cube: int
    prime_three_pi_sixth_trace: int
    trace_primes_checked: Tuple[int, ...]
    elements_checked_per_prime: Dict[int, int]

    def __post_init__(self) -> None:
        _require_odd_prime_tuple(self.wolstenholme_primes, "wolstenholme_primes")
        require_strict_int(self.prime_three_remainder_mod_cube, "prime_three_remainder_mod_cube")
        require_strict_int(self.prime_three_pi_sixth_trace, "prime_three_pi_sixth_trace")
        trace_primes = _require_odd_prime_tuple(self.trace_primes_checked, "trace_primes_checked")
        checked_map = _require_int_dict(self.elements_checked_per_prime, "elements_checked_per_prime")
        if set(checked_map.keys()) != set(trace_primes):
            raise ValueError("elements_checked_per_prime keys must match trace_primes_checked")
        for key, val in checked_map.items():
            if val <= 0:
                raise ValueError(f"elements_checked_per_prime[{key}] must be positive")


@dataclass(frozen=True)
class UnitVanishingResult:
    primes_checked: Tuple[int, ...]
    units_checked_per_prime: Dict[int, int]
    prime_norm_witnesses: Dict[int, Tuple[Tuple[int, int], ...]]

    def __post_init__(self) -> None:
        primes = _require_odd_prime_tuple(self.primes_checked, "primes_checked")
        units_map = _require_int_dict(self.units_checked_per_prime, "units_checked_per_prime")
        if set(units_map.keys()) != set(primes):
            raise ValueError("units_checked_per_prime keys must match primes_checked")
        for key, val in units_map.items():
            if val <= 0:
                raise ValueError(f"units_checked_per_prime[{key}] must be positive")
        if type(self.prime_norm_witnesses) is not dict:
            raise ValueError("prime_norm_witnesses must be an exact dict")
        if set(self.prime_norm_witnesses.keys()) != set(primes):
            raise ValueError("prime_norm_witnesses keys must match primes_checked")
        for key, pairs in self.prime_norm_witnesses.items():
            require_odd_prime(key, "prime_norm_witnesses key")
            if type(pairs) is not tuple or not pairs:
                raise ValueError(f"prime_norm_witnesses[{key}] must be a nonempty tuple")
            for idx, pair in enumerate(pairs):
                _require_int_tuple(pair, f"prime_norm_witnesses[{key}][{idx}]", expected_length=2)


@dataclass(frozen=True)
class OrthogonalityVerificationResult:
    primes_checked: Tuple[int, ...]
    identities_checked: int
    boundary_obstruction_primes: Tuple[int, ...]

    def __post_init__(self) -> None:
        _require_odd_prime_tuple(self.primes_checked, "primes_checked")
        if require_strict_int(self.identities_checked, "identities_checked") <= 0:
            raise ValueError("identities_checked must be positive")
        _require_odd_prime_tuple(self.boundary_obstruction_primes, "boundary_obstruction_primes")


@dataclass(frozen=True)
class FullVerificationReport:
    small_prime_witnesses: SmallPrimeVerificationResult
    delta_congruences: CongruenceVerificationResult
    wolstenholme_and_trace: WolstenholmeTraceResult
    unit_vanishing: UnitVanishingResult
    orthogonality_and_obstruction: OrthogonalityVerificationResult

    def __post_init__(self) -> None:
        _validate_full_verification_report(self)


def _validate_full_verification_report(report: object) -> FullVerificationReport:
    if type(report) is not FullVerificationReport:
        raise ValueError(f"report must be a FullVerificationReport, got {type(report).__name__}")
    if type(report.small_prime_witnesses) is not SmallPrimeVerificationResult:
        raise ValueError("small_prime_witnesses must be a SmallPrimeVerificationResult")
    SmallPrimeVerificationResult.__post_init__(report.small_prime_witnesses)
    if type(report.delta_congruences) is not CongruenceVerificationResult:
        raise ValueError("delta_congruences must be a CongruenceVerificationResult")
    CongruenceVerificationResult.__post_init__(report.delta_congruences)
    if type(report.wolstenholme_and_trace) is not WolstenholmeTraceResult:
        raise ValueError("wolstenholme_and_trace must be a WolstenholmeTraceResult")
    WolstenholmeTraceResult.__post_init__(report.wolstenholme_and_trace)
    if type(report.unit_vanishing) is not UnitVanishingResult:
        raise ValueError("unit_vanishing must be a UnitVanishingResult")
    UnitVanishingResult.__post_init__(report.unit_vanishing)
    if type(report.orthogonality_and_obstruction) is not OrthogonalityVerificationResult:
        raise ValueError("orthogonality_and_obstruction must be an OrthogonalityVerificationResult")
    OrthogonalityVerificationResult.__post_init__(report.orthogonality_and_obstruction)
    return report


def _build_sharp_witness(prime: int) -> GroupRingElement:
    """Return p + (1 - x) + (1 - y)^2 in Z[G_p]."""
    one_elem = GroupRingElement.from_monomial(prime, 0, 0, 1)
    gen_x = GroupRingElement.from_monomial(prime, 1, 0, 1)
    gen_y = GroupRingElement.from_monomial(prime, 0, 1, 1)
    one_minus_y = one_elem - gen_y
    return one_elem.scale(prime) + (one_elem - gen_x) + (one_minus_y * one_minus_y)


def exact_p_adic_valuation(value: int, prime: int) -> Tuple[int, int]:
    """Return (v_p(value), abs(value) // p^v) for nonzero integer value."""
    valid_val = require_strict_int(value, "value")
    valid_prime = require_odd_prime(prime, "prime")
    if valid_val == 0:
        raise ValueError("p-adic valuation is undefined for zero")
    remaining = abs(valid_val)
    valuation = 0
    while remaining % valid_prime == 0:
        remaining //= valid_prime
        valuation += 1
    return valuation, remaining


def verify_frobenius_and_small_prime_witnesses() -> SmallPrimeVerificationResult:
    """Verify exact 27x27 Bareiss determinant vs Frobenius factorization at p = 3, and Frobenius-factorization witnesses at p = 5, 7."""
    prime_three = 3
    group_three = MetacyclicGroup(prime_three)
    group_three.verify_axioms(check_all_triples=True)

    # Panraksa Theorem A(c) sharp witness: x^4 + x^7 + x^6 y^2 with D_{G_3} = 3^9.
    three_sharp = GroupRingElement(prime_three, {(4, 0): 1, (7, 0): 1, (6, 2): 1})
    sharp_full_det = three_sharp.full_group_determinant()
    sharp_frob = three_sharp.frobenius_factorization()
    expected_three_ninth = 3 ** 9
    _require_condition(
        sharp_full_det == expected_three_ninth,
        f"Expected D_{{G_3}}(x^4 + x^7 + x^6 y^2) = {expected_three_ninth}, got {sharp_full_det}",
    )
    _require_condition(
        sharp_frob.group_determinant == sharp_full_det
        and sharp_frob.abelian_det == 3 ** 6
        and sharp_frob.delta_norm == 3,
        f"Frobenius factorization mismatch on sharp G_3 witness: {sharp_frob}",
    )

    # Panraksa Section 5.2 witnesses F_zero .. F_four giving D_{G_3}(F_c) = 3^9 * c.
    residue_witnesses = (
        GroupRingElement(prime_three, {(3, 0): -1, (0, 2): 1, (1, 2): -1, (2, 2): 1}),
        GroupRingElement(prime_three, {(1, 0): 1, (2, 0): 1, (0, 1): -1, (0, 2): 1, (1, 2): 1}),
        GroupRingElement(
            prime_three,
            {(2, 0): 1, (0, 1): 1, (1, 1): 2, (2, 1): 1, (2, 2): 1},
        ),
        GroupRingElement(
            prime_three,
            {(0, 0): 1, (1, 0): 1, (2, 0): 2, (2, 1): 1, (0, 2): 1, (1, 2): 2, (2, 2): 1},
        ),
        GroupRingElement(
            prime_three,
            {
                (0, 0): 2, (1, 0): 1, (2, 0): 2,
                (0, 1): 1, (1, 1): 1, (2, 1): 1, (7, 1): -1,
                (0, 2): 2, (1, 2): 2, (2, 2): 1,
            },
        ),
    )
    expected_deltas = (
        CyclotomicInt(prime_three, (-1, 1)),
        CyclotomicInt(prime_three, (2, 1)),
        CyclotomicInt(prime_three, (1, 2)),
        CyclotomicInt(prime_three, (1, -1)),
        CyclotomicInt(prime_three, (1, 2)),
    )
    residue_dets: List[int] = []
    for residue_idx, (witness, expected_delta) in enumerate(zip(residue_witnesses, expected_deltas)):
        full_det = witness.full_group_determinant()
        frob = witness.frobenius_factorization()
        expected_det = expected_three_ninth * residue_idx
        _require_condition(
            full_det == expected_det and frob.group_determinant == expected_det,
            f"G_3 residue witness {residue_idx} mismatch: full={full_det}, frob={frob}",
        )
        _require_condition(
            frob.augmentation == 3 * residue_idx
            and frob.delta == expected_delta
            and frob.delta_norm == 3,
            f"G_3 residue witness {residue_idx} factor mismatch: {frob}",
        )
        residue_dets.append(full_det)

    # Two coprime G_3 witnesses from Panraksa: 1 + (1-x)(1-y) -> 24470992, and Example -> 62.
    one_three = GroupRingElement.from_monomial(prime_three, 0, 0, 1)
    gen_x_three = GroupRingElement.from_monomial(prime_three, 1, 0, 1)
    gen_y_three = GroupRingElement.from_monomial(prime_three, 0, 1, 1)
    coprime_basis_witness = one_three + (one_three - gen_x_three) * (one_three - gen_y_three)
    basis_full_det = coprime_basis_witness.full_group_determinant()
    basis_frob = coprime_basis_witness.frobenius_factorization()
    _require_condition(
        basis_full_det == 24470992
        and basis_frob.group_determinant == 24470992
        and basis_frob.abelian_det == 208
        and basis_frob.delta_norm == 49,
        f"G_3 coprime basis witness mismatch: full={basis_full_det}, frob={basis_frob}",
    )

    sixty_two_witness = GroupRingElement(
        prime_three,
        {
            (0, 2): -1, (1, 0): 2, (1, 1): 2, (1, 2): -1, (2, 0): -1, (2, 2): -3,
            (3, 0): 2, (3, 1): 1, (3, 2): -1, (4, 1): -2, (5, 0): 2, (5, 1): -1,
            (5, 2): -1, (6, 0): -2, (6, 2): 1, (7, 0): -1, (7, 1): 1, (8, 1): 2,
            (8, 2): 3,
        },
    )
    sixty_two_full_det = sixty_two_witness.full_group_determinant()
    sixty_two_frob = sixty_two_witness.frobenius_factorization()
    _require_condition(
        sixty_two_full_det == 62
        and sixty_two_frob.group_determinant == 62
        and sixty_two_frob.abelian_det == 62
        and sixty_two_frob.delta == CyclotomicInt.from_int(prime_three, -1),
        f"G_3 sixty-two witness mismatch: full={sixty_two_full_det}, frob={sixty_two_frob}",
    )

    # Panraksa explicit p = 5 family F_t with Delta(F_t) = pi and D_{G_5}(F_t) = 5^14 * t.
    prime_five = 5
    MetacyclicGroup(prime_five).verify_axioms(check_all_triples=False)
    pi_five = CyclotomicInt.uniformizer(prime_five)
    base_five = GroupRingElement(prime_five, {(0, 1): 1, (0, 4): 1, (0, 0): -1, (1, 0): -1})
    sum_x_shift = GroupRingElement(
        prime_five,
        {(exp_x, 0): 1 for exp_x in range(1, 6)},
    )
    sum_y_all = GroupRingElement(
        prime_five,
        {(0, exp_y): 1 for exp_y in range(prime_five)},
    )
    family_shift = sum_x_shift * sum_y_all
    five_family_dets: Dict[int, int] = {}
    for param in (-2, -1, 0, 1, 2, 3):
        elem_t = base_five + family_shift.scale(param)
        frob = elem_t.frobenius_factorization()
        expected_abelian = (5 ** 9) * param
        expected_det = (5 ** 14) * param
        _require_condition(
            frob.delta == pi_five
            and frob.abelian_det == expected_abelian
            and frob.group_determinant == expected_det,
            f"G_5 explicit family mismatch at t={param}: {frob}",
        )
        five_family_dets[param] = frob.group_determinant

    # Panraksa coprime p = 5 witness for D_{G_5}(F) = 57.
    fifty_seven_x = GroupRingElement(
        prime_five,
        {(0, 0): -1, (1, 0): 2, (2, 0): 3, (3, 0): 3, (4, 0): 2, (10, 0): 1, (15, 0): 1},
    )
    fifty_seven_witness = (
        GroupRingElement(prime_five, {(0, 2): 1, (0, 3): 1})
        + fifty_seven_x * sum_y_all
    )
    fifty_seven_frob = fifty_seven_witness.frobenius_factorization()
    expected_delta_fifty_seven = CyclotomicInt(prime_five, (-3, 0, 5, 5))
    one_plus_omega_fifth = CyclotomicInt(prime_five, (1, 1, 0, 0)).power(prime_five)
    _require_condition(
        expected_delta_fifty_seven == one_plus_omega_fifth
        and fifty_seven_frob.delta == expected_delta_fifty_seven
        and fifty_seven_frob.delta_norm == 1
        and fifty_seven_frob.group_determinant == 57,
        f"G_5 coprime witness for 57 mismatch: {fifty_seven_frob}",
    )

    # Sharp valuation-(2p + 3) witnesses at p = 5 and p = 7.
    five_sharp = _build_sharp_witness(prime_five)
    five_sharp_frob = five_sharp.frobenius_factorization()
    five_val, five_cofactor = exact_p_adic_valuation(five_sharp_frob.group_determinant, prime_five)
    _require_condition(
        five_sharp_frob.delta.pi_valuation() == 1
        and exact_p_adic_valuation(five_sharp_frob.abelian_det, prime_five)[0] == 8
        and five_val == 2 * prime_five + 3
        and five_cofactor > 1,
        f"G_5 sharp valuation witness mismatch: {five_sharp_frob}",
    )

    prime_seven = 7
    MetacyclicGroup(prime_seven).verify_axioms(check_all_triples=False)
    seven_sharp = _build_sharp_witness(prime_seven)
    seven_sharp_frob = seven_sharp.frobenius_factorization()
    seven_val, seven_cofactor = exact_p_adic_valuation(
        seven_sharp_frob.group_determinant,
        prime_seven,
    )
    _require_condition(
        seven_sharp_frob.delta.pi_valuation() == 1
        and exact_p_adic_valuation(seven_sharp_frob.abelian_det, prime_seven)[0] == 10
        and seven_val == 2 * prime_seven + 3
        and seven_cofactor > 1,
        f"G_7 sharp valuation witness mismatch: {seven_sharp_frob}",
    )

    return SmallPrimeVerificationResult(
        three_sharp_det=sharp_full_det,
        three_residue_dets=tuple(residue_dets),
        three_coprime_dets=(basis_full_det, sixty_two_full_det),
        five_family_dets=five_family_dets,
        five_coprime_det=fifty_seven_frob.group_determinant,
        five_sharp_valuation=five_val,
        five_sharp_cofactor=five_cofactor,
        seven_sharp_valuation=seven_val,
        seven_sharp_cofactor=seven_cofactor,
    )


def verify_newton_trace_and_delta_congruences() -> CongruenceVerificationResult:
    """Verify Newton-trace and Delta(F) congruences modulo pi^p O for p in {5, 7}."""
    primes_to_check = (5, 7)
    newton_count = 0
    lift_count = 0
    delta_count = 0

    for prime in primes_to_check:
        pi_elem = CyclotomicInt.uniformizer(prime)
        prime_sq = prime * prime
        samples = (
            _build_sharp_witness(prime),
            GroupRingElement(
                prime,
                {(0, 0): 2, (1, 0): -1, (0, 1): 1, (2, 1): 1, (prime + 1, 2): -1},
            ),
            GroupRingElement(
                prime,
                {(0, 0): prime, (1, 0): 2, (2, 0): -1, (0, 1): 1, (1, 1): -1, (prime, 1): 3},
            ),
            GroupRingElement(
                prime,
                {(0, 0): -1, (1, 2): 2, (3, 1): -1, (prime + 2, 0): 1, (2 * prime + 1, 3): 2},
            ),
        )
        perturbations = (
            GroupRingElement(prime, {(0, 0): 1, (1, 0): -1, (0, 1): 2}),
            GroupRingElement(prime, {(1, 1): 1, (2, 0): -1, (prime + 1, 2): 1}),
        )
        central_diff = GroupRingElement(prime, {(prime, 0): 1, (0, 0): -1})

        for elem in samples:
            mat_a = elem.representation_matrix()
            det_a = cyclotomic_matrix_det(mat_a, prime)
            mat_a_pow = cyclotomic_matrix_power(mat_a, prime, prime)
            tr_zero_pow = cyclotomic_matrix_trace_zero(mat_a_pow, prime)
            _require_condition(
                (det_a - tr_zero_pow).is_divisible_by_int(prime_sq),
                f"Newton-trace congruence failed at p={prime}: det={det_a}, tr_0={tr_zero_pow}",
            )
            newton_count += 1

            abelian = elem.abelianization()
            alpha_inf = abelian.eval_at_line((1, 0))
            theta_val = abelian.theta()
            aug = abelian.augmentation()
            rhs = alpha_inf + CyclotomicInt.from_int(prime, theta_val - aug)
            _require_condition(
                (det_a - rhs).divisible_by_pi_power(prime),
                f"Delta congruence mod pi^p failed at p={prime}: det={det_a}, rhs={rhs}",
            )
            delta_count += 1

            for pert in perturbations:
                mat_b = pert.representation_matrix()
                mat_lifted = cyclotomic_matrix_add(
                    mat_a,
                    cyclotomic_matrix_scale(mat_b, pi_elem, prime),
                    prime,
                )
                det_lifted = cyclotomic_matrix_det(mat_lifted, prime)
                _require_condition(
                    (det_lifted - det_a).divisible_by_pi_power(prime),
                    f"Lift invariance det(A + pi B) == det(A) mod pi^p failed at p={prime}",
                )
                # Also check the corresponding group-ring lift F + (x^p - 1) H.
                ring_lifted = elem + central_diff * pert
                ring_det = ring_lifted.delta()
                _require_condition(
                    (ring_det - det_a).divisible_by_pi_power(prime),
                    f"Group-ring lift invariance failed at p={prime}",
                )
                lift_count += 1

    return CongruenceVerificationResult(
        primes_checked=primes_to_check,
        newton_pairs_checked=newton_count,
        lift_pairs_checked=lift_count,
        delta_congruences_checked=delta_count,
    )


def verify_wolstenholme_and_trace_homomorphism() -> WolstenholmeTraceResult:
    """Verify Wolstenholme's theorem and the Galois-equivariant trace homomorphism."""
    # Wolstenholme fails at p = 3, explaining why 3^9 in S(G_3) escapes the obstruction.
    prime_three = 3
    three_wolstenholme_rem = (math.comb(2 * prime_three, prime_three) - 2) % (prime_three ** 3)
    _require_condition(
        three_wolstenholme_rem == 18,
        f"Expected (binom(6, 3) - 2) mod 27 == 18, got {three_wolstenholme_rem}",
    )
    pi_three_sixth_trace = CyclotomicInt.uniformizer(prime_three).power(6).trace()
    _require_condition(
        pi_three_sixth_trace == -54 and pi_three_sixth_trace % (prime_three ** 4) != 0,
        f"Expected Tr(pi_3^6) = -54 (not div by 81), got {pi_three_sixth_trace}",
    )

    wolstenholme_primes = tuple(
        candidate for candidate in range(5, 48) if is_prime_int(candidate)
    )
    for prime in wolstenholme_primes:
        diff = math.comb(2 * prime, prime) - 2
        _require_condition(
            diff % (prime ** 3) == 0,
            f"Wolstenholme congruence failed at p={prime}",
        )

    trace_primes = (5, 7, 11, 13)
    checked_counts: Dict[int, int] = {}
    for prime in trace_primes:
        pi_elem = CyclotomicInt.uniformizer(prime)
        pi_sq = pi_elem * pi_elem
        _require_condition(
            pi_elem.power(prime).trace() == 0,
            f"Tr(pi^p) != 0 at p={prime}",
        )

        # Normalization element 1 - pi^(p-2) has residue 1 and ell_{p-2} == 1.
        norm_witness = CyclotomicInt.one(prime) - pi_elem.power(prime - 2)
        _require_condition(
            ell_top(norm_witness) == 1 and trace_homomorphism_psi(norm_witness) == 1,
            f"Normalization on 1 - pi^(p-2) failed at p={prime}",
        )

        # Build a deterministic set of elements prime to pi.
        test_elements: List[CyclotomicInt] = [
            norm_witness,
            CyclotomicInt.from_int(prime, 2) + CyclotomicInt.omega_power(prime, 1),
            CyclotomicInt.one(prime)
            - CyclotomicInt.omega_power(prime, 1)
            - CyclotomicInt.omega_power(prime, 2),
            CyclotomicInt.one(prime)
            - CyclotomicInt.omega_power(prime, 1)
            - CyclotomicInt.omega_power(prime, 3),
            CyclotomicInt.from_int(prime, 3)
            + CyclotomicInt.omega_power(prime, 1).scale(2)
            - CyclotomicInt.omega_power(prime, 2),
            CyclotomicInt.cyclotomic_unit(prime, 2),
            CyclotomicInt.cyclotomic_unit(prime, 3) + pi_elem.power(prime - 2).scale(2),
        ]
        # Filter to ensure every chosen sample is coprime to pi (and assert none was dropped).
        _require_condition(
            all(sample.residue_mod_pi() != 0 for sample in test_elements),
            f"Internal test sample divisible by pi at p={prime}",
        )

        prime_cube = prime ** 3
        prime_fourth = prime ** 4
        for sample in test_elements:
            trace_sq = (pi_sq * sample).power(prime).trace()
            _require_condition(
                trace_sq % prime_fourth == 0,
                f"p^4 does not divide Tr((pi^2 * gamma)^p) at p={prime}: {trace_sq}",
            )
            trace_lin = (pi_elem * sample).power(prime).trace()
            _require_condition(
                trace_lin % prime_cube == 0,
                f"p^3 does not divide Tr((pi * gamma)^p) at p={prime}: {trace_lin}",
            )
            residue = sample.residue_mod_pi()
            ell_val = ell_top(sample)
            lhs_mod = (trace_lin // prime_cube) % prime
            rhs_mod = (residue * ell_val) % prime
            _require_condition(
                lhs_mod == rhs_mod,
                f"Trace-log mismatch at p={prime}: lhs={lhs_mod}, rhs={rhs_mod}",
            )
            psi_val = trace_homomorphism_psi(sample)
            _require_condition(psi_val == ell_val, f"Psi != ell_top at p={prime}")

            # Verify Galois equivariance Psi(sigma_g(gamma)) == g^(-1) * Psi(gamma).
            for galois_step in range(1, prime):
                conj = sample.galois_conjugate(galois_step)
                psi_conj = trace_homomorphism_psi(conj)
                expected_conj = (pow(galois_step, -1, prime) * psi_val) % prime
                _require_condition(
                    psi_conj == expected_conj,
                    f"Galois equivariance failed at p={prime}, g={galois_step}",
                )

        # Verify homomorphism property Psi(gamma * delta) == Psi(gamma) + Psi(delta).
        for idx in range(len(test_elements) - 1):
            left_elem = test_elements[idx]
            right_elem = test_elements[idx + 1]
            prod_elem = left_elem * right_elem
            _require_condition(
                trace_homomorphism_psi(prod_elem)
                == (trace_homomorphism_psi(left_elem) + trace_homomorphism_psi(right_elem)) % prime,
                f"Psi homomorphism property failed at p={prime}",
            )
        checked_counts[prime] = len(test_elements)

    return WolstenholmeTraceResult(
        wolstenholme_primes=wolstenholme_primes,
        prime_three_remainder_mod_cube=three_wolstenholme_rem,
        prime_three_pi_sixth_trace=pi_three_sixth_trace,
        trace_primes_checked=trace_primes,
        elements_checked_per_prime=checked_counts,
    )


def verify_kronecker_unit_vanishing() -> UnitVanishingResult:
    """Verify ell_{p-2}(eps) = 0 on units and nonzero values on prime-ideal generators."""
    primes_checked = (5, 7, 11, 13)
    units_checked: Dict[int, int] = {}
    prime_norm_witnesses: Dict[int, Tuple[Tuple[int, int], ...]] = {}

    for prime in primes_checked:
        one_elem = CyclotomicInt.one(prime)
        count = 0
        # Roots of unity +/- omega^s.
        for shift in range(prime):
            root = CyclotomicInt.omega_power(prime, shift)
            for unit in (root, -root):
                _require_condition(unit.norm() == 1, f"Root norm != 1 at p={prime}")
                _require_condition(ell_top(unit) == 0, f"Root ell_top != 0 at p={prime}")
                count += 1

        # Cyclotomic units (omega^a - 1)/(omega - 1), exact inverses, and products.
        cyc_units: List[CyclotomicInt] = []
        for step in range(2, prime):
            unit = CyclotomicInt.cyclotomic_unit(prime, step)
            inv_unit = CyclotomicInt.cyclotomic_unit_inverse(prime, step)
            _require_condition(
                unit * inv_unit == one_elem,
                f"Cyclotomic unit inverse failed at p={prime}, step={step}",
            )
            _require_condition(unit.norm() == 1, f"Cyclotomic unit norm != 1 at p={prime}")
            _require_condition(ell_top(unit) == 0, f"Cyclotomic unit ell_top != 0 at p={prime}")
            _require_condition(
                ell_top(inv_unit) == 0,
                f"Cyclotomic unit inverse ell_top != 0 at p={prime}",
            )
            cyc_units.append(unit)
            count += 2

        # Products and powers of cyclotomic units and roots of unity.
        running_prod = CyclotomicInt.omega_power(prime, 2)
        for index, unit in enumerate(cyc_units):
            running_prod = running_prod * unit
            _require_condition(
                running_prod.norm() == 1 and ell_top(running_prod) == 0,
                f"Product of cyclotomic units failed at p={prime}, index={index}",
            )
            count += 1
        units_checked[prime] = count

    # Concrete prime-ideal generators (non-units) at p in {5, 7, 11, 13}.
    non_unit_specs: Dict[int, Tuple[Tuple[CyclotomicInt, int, bool], ...]] = {
        5: (
            (CyclotomicInt(5, (2, 1, 0, 0)), 11, True),
        ),
        7: (
            (CyclotomicInt(7, (1, -1, -1, 0, 0, 0)), 29, True),
        ),
        11: (
            # Both a vanishing split prime (23) and a non-vanishing split prime (67).
            (CyclotomicInt(11, (1, -1, 0, 1, 0, 0, 0, 0, 0, 0)), 23, False),
            (CyclotomicInt(11, (1, -1, 0, -1, 0, 0, 0, 0, 0, 0)), 67, True),
        ),
        13: (
            (CyclotomicInt(13, (1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0)), 53, True),
        ),
    }

    for prime, specs in non_unit_specs.items():
        records: List[Tuple[int, int]] = []
        for generator, expected_norm, expect_nonzero in specs:
            norm_val = generator.norm()
            ell_val = ell_top(generator)
            _require_condition(
                norm_val == expected_norm,
                f"Expected norm {expected_norm} at p={prime}, got {norm_val}",
            )
            if expect_nonzero:
                _require_condition(
                    ell_val != 0,
                    f"Expected nonzero ell_{prime - 2} for norm {expected_norm} at p={prime}",
                )
            else:
                _require_condition(
                    ell_val == 0,
                    f"Expected zero ell_{prime - 2} for norm {expected_norm} at p={prime}",
                )
            for galois_step in range(1, prime):
                conj_ell = ell_top(generator.galois_conjugate(galois_step))
                expected_conj = (pow(galois_step, -1, prime) * ell_val) % prime
                _require_condition(
                    conj_ell == expected_conj,
                    f"Non-unit ell Galois equivariance failed at p={prime}, g={galois_step}",
                )
            records.append((norm_val, ell_val))
        prime_norm_witnesses[prime] = tuple(records)

    return UnitVanishingResult(
        primes_checked=primes_checked,
        units_checked_per_prime=units_checked,
        prime_norm_witnesses=prime_norm_witnesses,
    )


def verify_character_orthogonality_and_obstruction() -> OrthogonalityVerificationResult:
    """Verify p^2 * theta(f) = c^p + sum_L Tr(alpha_L^p) and boundary obstruction identity."""
    primes_checked = (3, 5, 7)
    identities_checked = 0

    for prime in primes_checked:
        sharp_abelian = _build_sharp_witness(prime).abelianization()
        samples = [
            sharp_abelian,
            AbelianRingElement(
                prime,
                {(0, 0): 2, (1, 0): -1, (0, 1): 3, (1, 1): -1, (prime - 1, 1): 2},
            ),
            AbelianRingElement(
                prime,
                {(0, 0): -1, (1, 0): 1, (2, 0): 2, (0, 2): -2, (1, 2): 1},
            ),
        ]
        if prime == 5:
            # Panraksa's f_0 + Sigma' from Section 7.3.
            f_zero_shift = {
                (exp_x, exp_y): 1
                for exp_x in range(prime)
                for exp_y in range(prime)
            }
            f_zero_shift[(0, 1)] += 1
            f_zero_shift[(0, 4)] += 1
            f_zero_shift[(0, 0)] -= 1
            f_zero_shift[(1, 0)] -= 1
            samples.append(AbelianRingElement(prime, f_zero_shift))

        for poly in samples:
            aug = poly.augmentation()
            theta_val = poly.theta()
            trace_sum = 0
            for line in poly.projective_lines():
                alpha_line = poly.eval_at_line(line)
                trace_sum += alpha_line.power(prime).trace()
            lhs = (prime * prime) * theta_val
            rhs = (aug ** prime) + trace_sum
            _require_condition(
                lhs == rhs,
                f"Character orthogonality failed at p={prime}: lhs={lhs}, rhs={rhs}",
            )
            identities_checked += 1

    # Verify the combined boundary-valuation obstruction identity on sharp witnesses at p = 5, 7.
    obstruction_primes = (5, 7)
    for prime in obstruction_primes:
        sharp_elem = _build_sharp_witness(prime)
        abelian = sharp_elem.abelianization()
        aug = abelian.augmentation()
        _require_condition(aug % prime == 0 and (aug // prime) % prime != 0, "Expected v_p(c) == 1")
        aug_unit = (aug // prime) % prime

        delta_unit = sharp_elem.delta().exact_div_pi()
        alpha_inf_unit = abelian.eval_at_line((1, 0)).exact_div_pi()
        a_inf = alpha_inf_unit.residue_mod_pi()
        _require_condition(a_inf != 0, "Expected v_pi(alpha_inf) == 1")

        weighted_ell_sum = 0
        double_vanish_lines = 0
        for line in abelian.projective_lines():
            alpha_line = abelian.eval_at_line(line)
            val = alpha_line.pi_valuation()
            if val == 1:
                unit_part = alpha_line.exact_div_pi()
                weighted_ell_sum = (
                    weighted_ell_sum + unit_part.residue_mod_pi() * ell_top(unit_part)
                ) % prime
            elif val == 2:
                double_vanish_lines += 1
            else:
                raise VerificationFailure(
                    f"Unexpected line valuation {val} on sharp witness at p={prime}"
                )
        _require_condition(
            double_vanish_lines == 1,
            f"Expected exactly one valuation-2 line at p={prime}, got {double_vanish_lines}",
        )

        # Verify theta(f) / p == sum_{L != L_*} a_L * ell_{p-2}(eta_L) (mod p).
        theta_val = abelian.theta()
        _require_condition(theta_val % prime == 0, f"Expected p | theta(f) at p={prime}")
        _require_condition(
            (theta_val // prime) % prime == weighted_ell_sum,
            f"Boundary trace formula failed at p={prime}",
        )

        # Verify ell_{p-2}(Delta/pi) == ell_{p-2}(alpha_inf/pi) + (weighted_ell_sum - r) / a_inf.
        lhs_ell = ell_top(delta_unit)
        rhs_ell = (
            ell_top(alpha_inf_unit)
            + ((weighted_ell_sum - aug_unit) * pow(a_inf, -1, prime))
        ) % prime
        _require_condition(
            lhs_ell == rhs_ell,
            f"Boundary obstruction identity failed at p={prime}: lhs={lhs_ell}, rhs={rhs_ell}",
        )

    return OrthogonalityVerificationResult(
        primes_checked=primes_checked,
        identities_checked=identities_checked,
        boundary_obstruction_primes=obstruction_primes,
    )


def run_all_verifications() -> FullVerificationReport:
    """Execute all five independent exact algebraic-number-theory verifications."""
    return FullVerificationReport(
        small_prime_witnesses=verify_frobenius_and_small_prime_witnesses(),
        delta_congruences=verify_newton_trace_and_delta_congruences(),
        wolstenholme_and_trace=verify_wolstenholme_and_trace_homomorphism(),
        unit_vanishing=verify_kronecker_unit_vanishing(),
        orthogonality_and_obstruction=verify_character_orthogonality_and_obstruction(),
    )


def main() -> int:
    report = _validate_full_verification_report(run_all_verifications())
    small = report.small_prime_witnesses
    cong = report.delta_congruences
    wolst = report.wolstenholme_and_trace
    units = report.unit_vanishing
    ortho = report.orthogonality_and_obstruction

    print("1. Small-prime Frobenius & determinant witnesses: OK")
    print(f"   - p=3 sharp 27x27 determinant: {small.three_sharp_det} (= 3^9)")
    print(f"   - p=3 residue progression 27x27 dets: {small.three_residue_dets}")
    print(f"   - p=3 coprime 27x27 dets: {small.three_coprime_dets}")
    print(f"   - p=5 explicit family D_{{G_5}}(F_t): {small.five_family_dets}")
    print(f"   - p=5 coprime witness: {small.five_coprime_det}")
    print(
        f"   - p=5 sharp valuation: 5^{small.five_sharp_valuation} * {small.five_sharp_cofactor}"
    )
    print(
        f"   - p=7 sharp valuation: 7^{small.seven_sharp_valuation} * {small.seven_sharp_cofactor}"
    )
    print("2. Newton-trace & Delta(F) congruences mod pi^p O: OK")
    print(
        f"   - primes={cong.primes_checked}, newton_checks={cong.newton_pairs_checked}, "
        f"lift_checks={cong.lift_pairs_checked}, delta_congruences={cong.delta_congruences_checked}"
    )
    print("3. Wolstenholme & Galois-equivariant trace homomorphism: OK")
    print(
        f"   - Wolstenholme verified on {len(wolst.wolstenholme_primes)} primes "
        f"({wolst.wolstenholme_primes[0]}..{wolst.wolstenholme_primes[-1]}); "
        f"fails at p=3: rem={wolst.prime_three_remainder_mod_cube} (mod 27), "
        f"Tr(pi_3^6)={wolst.prime_three_pi_sixth_trace}"
    )
    print(f"   - Trace-log identity & equivariance checked: {wolst.elements_checked_per_prime}")
    print("4. Kronecker unit vanishing & prime-ideal contrast: OK")
    print(f"   - Units verified per prime: {units.units_checked_per_prime}")
    print(f"   - Split prime (norm, ell_{{p-2}}) witnesses: {units.prime_norm_witnesses}")
    print("5. Character orthogonality & boundary obstruction identity: OK")
    print(
        f"   - Orthogonality verified on primes={ortho.primes_checked} "
        f"({ortho.identities_checked} exact identities); "
        f"boundary obstruction verified at primes={ortho.boundary_obstruction_primes}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
