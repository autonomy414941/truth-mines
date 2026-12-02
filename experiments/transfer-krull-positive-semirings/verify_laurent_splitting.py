#!/usr/bin/env python3
"""Exact symbolic verification for the Graded Laurent Splitting Tower counterexample.

Independently verifies using exact integer and rational arithmetic only
(zero floating-point operations and zero ``assert`` statements):

1. Graded Laurent Splitting Tower mechanics on finite truncations across
   multiple splitting steps (splitting 4 = 2 * 2, 6 = 2 * 3, 9 = 3 * 3,
   the dependent split (2 * y_0)^2 = (2 * y_0) * (2 * y_0), and a
   non-monomial split (1 + 2 * y_0) * (1 + 2 * y_0^{-1})):
   - closure identity c_d * c_e = c_{d+e} * f^m for all (d, e) in [-4, 4]^2;
   - Z-linear independence and unique nonnegative integer decomposition of
     pairwise basis products via both exact Laurent division and independent
     sparse rational RREF;
   - unit exclusion: no nontrivial monomial unit other than 1 lies in the
     nonnegative basis span;
   - explicit splitting witnesses and prime factor counts Omega.
2. Kainrath's polynomial K(x) = x^4 + 2x^3 - x^2 + 4x + 2 from Section 2.3
   and Example 6.5 of arXiv:2611.38692v1:
   - nonnegative coefficients of (x + 1) * K(x) and K(x)^2;
   - exhaustive irreducibility over Z;
   - exact algebraic positivity certificate on x >= 0;
   - splitting K(x)^2 = (y * K(x)) * (y^{-1} * K(x)) without forcing K(x)
     into the semiring.
3. Example 6.3 (N_0[sqrt(2)]) exact arithmetic and exhaustive coefficient-bound
   atomicity checks for 1 + sqrt(2), 1 + 2*sqrt(2), and 19 + 3*sqrt(2).
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
import itertools
import math


def _require_exact_int(value: object, name: str) -> int:
    """Validate that value is an exact int (and not a bool)."""
    if not isinstance(value, int) or isinstance(value, bool):
        raise ValueError(f"{name} must be an exact int, got {type(value).__name__}")
    return value


def _require_nonnegative_int(value: object, name: str) -> int:
    """Validate that value is a nonnegative exact int."""
    parsed = _require_exact_int(value, name)
    if parsed < 0:
        raise ValueError(f"{name} must be nonnegative, got {parsed}")
    return parsed


def _require_exact_fraction(value: object, name: str) -> Fraction:
    """Validate that value is an exact Fraction or exact int (not bool or float)."""
    if isinstance(value, Fraction):
        return value
    if isinstance(value, int) and not isinstance(value, bool):
        return Fraction(value, 1)
    raise ValueError(f"{name} must be an exact int or Fraction, got {type(value).__name__}")


def integer_prime_factor_count(value: int) -> int:
    """Return Omega(abs(value)), the total number of prime factors with multiplicity."""
    parsed = _require_exact_int(value, "value")
    if parsed == 0:
        raise ValueError("Omega is undefined for 0")
    remaining = abs(parsed)
    count = 0
    divisor = 2
    while divisor * divisor <= remaining:
        while remaining % divisor == 0:
            remaining //= divisor
            count += 1
        divisor += 1 if divisor == 2 else 2
    if remaining > 1:
        count += 1
    return count


def integer_divisors(value: int) -> list[int]:
    """Return all positive and negative integer divisors of a nonzero integer."""
    parsed = _require_exact_int(value, "value")
    if parsed == 0:
        raise ValueError("Divisor list is infinite for 0")
    target = abs(parsed)
    positives: list[int] = []
    divisor = 1
    while divisor * divisor <= target:
        if target % divisor == 0:
            positives.append(divisor)
            other = target // divisor
            if other != divisor:
                positives.append(other)
        divisor += 1
    positives.sort()
    return [-d for d in reversed(positives)] + positives


class LaurentPoly:
    """Immutable exact sparse multivariate Laurent polynomial over Z."""

    __slots__ = ("_num_vars", "_terms", "_hash")

    def __init__(self, num_vars: int, terms: Mapping[tuple[int, ...], int]) -> None:
        parsed_vars = _require_nonnegative_int(num_vars, "num_vars")
        if not isinstance(terms, Mapping):
            raise ValueError(f"terms must be a mapping, got {type(terms).__name__}")
        canonical: dict[tuple[int, ...], int] = {}
        for monomial, coeff in terms.items():
            if not isinstance(monomial, tuple):
                raise ValueError(
                    f"Monomial exponent key must be a tuple, got {type(monomial).__name__}"
                )
            if len(monomial) != parsed_vars:
                raise ValueError(
                    f"Monomial arity {len(monomial)} does not match num_vars={parsed_vars}"
                )
            checked_exponents = tuple(
                _require_exact_int(exp, "exponent") for exp in monomial
            )
            checked_coeff = _require_exact_int(coeff, "coefficient")
            if checked_coeff != 0:
                canonical[checked_exponents] = checked_coeff
        self._num_vars = parsed_vars
        self._terms = canonical
        self._hash = hash((parsed_vars, tuple(sorted(canonical.items()))))

    @property
    def num_vars(self) -> int:
        return self._num_vars

    @property
    def terms(self) -> dict[tuple[int, ...], int]:
        """Return a fresh copy of the sparse monomial-to-coefficient mapping."""
        return dict(self._terms)

    @classmethod
    def zero(cls, num_vars: int) -> LaurentPoly:
        return cls(num_vars, {})

    @classmethod
    def constant(cls, value: int, num_vars: int) -> LaurentPoly:
        parsed_vars = _require_nonnegative_int(num_vars, "num_vars")
        parsed_value = _require_exact_int(value, "value")
        if parsed_value == 0:
            return cls(parsed_vars, {})
        return cls(parsed_vars, {(0,) * parsed_vars: parsed_value})

    @classmethod
    def monomial(cls, exponents: tuple[int, ...], coeff: int = 1) -> LaurentPoly:
        if not isinstance(exponents, tuple):
            raise ValueError(
                f"exponents must be a tuple of exact ints, got {type(exponents).__name__}"
            )
        checked_exponents = tuple(_require_exact_int(exp, "exponent") for exp in exponents)
        return cls(len(checked_exponents), {checked_exponents: coeff})

    @classmethod
    def variable(cls, index: int, num_vars: int, degree: int = 1) -> LaurentPoly:
        parsed_vars = _require_nonnegative_int(num_vars, "num_vars")
        parsed_index = _require_exact_int(index, "index")
        parsed_degree = _require_exact_int(degree, "degree")
        if parsed_index < 0 or parsed_index >= parsed_vars:
            raise ValueError(
                f"Variable index {parsed_index} out of range for num_vars={parsed_vars}"
            )
        exponents = [0] * parsed_vars
        exponents[parsed_index] = parsed_degree
        return cls(parsed_vars, {tuple(exponents): 1})

    def _require_compatible(self, other: object) -> LaurentPoly:
        if not isinstance(other, LaurentPoly):
            raise ValueError(f"Expected LaurentPoly, got {type(other).__name__}")
        if self._num_vars != other._num_vars:
            raise ValueError(
                f"Variable count mismatch: {self._num_vars} != {other._num_vars}"
            )
        return other

    def is_zero(self) -> bool:
        return not self._terms

    def is_monomial(self) -> bool:
        return len(self._terms) == 1

    def is_constant(self) -> bool:
        if not self._terms:
            return True
        return len(self._terms) == 1 and ((0,) * self._num_vars) in self._terms

    def constant_value(self) -> int:
        if not self.is_constant():
            raise ValueError("Laurent polynomial is not a constant")
        return self._terms.get((0,) * self._num_vars, 0)

    def is_unit(self) -> bool:
        """Return True iff this polynomial is a unit +- y^e in Z[y_0^{+-1}, ...]."""
        if len(self._terms) != 1:
            return False
        only_coeff = next(iter(self._terms.values()))
        return only_coeff in (1, -1)

    def has_nonnegative_coeffs(self) -> bool:
        return all(coeff >= 0 for coeff in self._terms.values())

    def embed(self, new_num_vars: int) -> LaurentPoly:
        """Embed into a Laurent polynomial ring with additional trailing variables."""
        target_vars = _require_nonnegative_int(new_num_vars, "new_num_vars")
        if target_vars < self._num_vars:
            raise ValueError(
                f"Cannot shrink num_vars from {self._num_vars} to {target_vars}"
            )
        if target_vars == self._num_vars:
            return self
        padding = (0,) * (target_vars - self._num_vars)
        return LaurentPoly(
            target_vars,
            {monomial + padding: coeff for monomial, coeff in self._terms.items()},
        )

    def degree_in(self, var_index: int) -> tuple[int, int]:
        """Return (min_degree, max_degree) in variable var_index for a nonzero polynomial."""
        parsed_index = _require_exact_int(var_index, "var_index")
        if parsed_index < 0 or parsed_index >= self._num_vars:
            raise ValueError(
                f"var_index {parsed_index} out of range for num_vars={self._num_vars}"
            )
        if not self._terms:
            raise ValueError("Zero polynomial has no degree")
        degrees = [monomial[parsed_index] for monomial in self._terms]
        return (min(degrees), max(degrees))

    def min_exponents(self) -> tuple[int, ...]:
        """Return componentwise minimum exponents of a nonzero Laurent polynomial."""
        if not self._terms:
            raise ValueError("Zero polynomial has no minimum exponents")
        if self._num_vars == 0:
            return ()
        keys = list(self._terms.keys())
        return tuple(
            min(monomial[idx] for monomial in keys) for idx in range(self._num_vars)
        )

    def slice_by_var(self, var_index: int) -> dict[int, LaurentPoly]:
        """Group terms by exponent of var_index, dropping var_index from coefficients."""
        parsed_index = _require_exact_int(var_index, "var_index")
        if parsed_index < 0 or parsed_index >= self._num_vars:
            raise ValueError(
                f"var_index {parsed_index} out of range for num_vars={self._num_vars}"
            )
        grouped: dict[int, dict[tuple[int, ...], int]] = {}
        for monomial, coeff in self._terms.items():
            deg = monomial[parsed_index]
            reduced = monomial[:parsed_index] + monomial[parsed_index + 1 :]
            bucket = grouped.setdefault(deg, {})
            bucket[reduced] = coeff
        return {
            deg: LaurentPoly(self._num_vars - 1, terms)
            for deg, terms in grouped.items()
        }

    def slice_by_last_var(self) -> dict[int, LaurentPoly]:
        """Group terms by exponent of the last variable."""
        if self._num_vars == 0:
            raise ValueError("Cannot slice a 0-variable polynomial by last variable")
        return self.slice_by_var(self._num_vars - 1)

    def evaluate_rational(self, point: Sequence[Fraction | int]) -> Fraction:
        """Evaluate exactly at a tuple of rational numbers."""
        if not isinstance(point, Sequence) or isinstance(point, (str, bytes)):
            raise ValueError("point must be a sequence of exact ints or Fractions")
        if len(point) != self._num_vars:
            raise ValueError(
                f"Evaluation point length {len(point)} does not match num_vars={self._num_vars}"
            )
        coords = tuple(
            _require_exact_fraction(coord, f"point[{idx}]")
            for idx, coord in enumerate(point)
        )
        total = Fraction(0, 1)
        for monomial, coeff in self._terms.items():
            term_val = Fraction(coeff, 1)
            for coord, exp in zip(coords, monomial):
                if exp == 0:
                    continue
                if exp < 0 and coord == 0:
                    raise ValueError("Cannot evaluate negative Laurent exponent at 0")
                term_val *= coord**exp
            total += term_val
        return total

    def __neg__(self) -> LaurentPoly:
        return LaurentPoly(
            self._num_vars, {monomial: -coeff for monomial, coeff in self._terms.items()}
        )

    def __add__(self, other: LaurentPoly) -> LaurentPoly:
        rhs = self._require_compatible(other)
        combined = dict(self._terms)
        for monomial, coeff in rhs._terms.items():
            updated = combined.get(monomial, 0) + coeff
            if updated == 0:
                combined.pop(monomial, None)
            else:
                combined[monomial] = updated
        return LaurentPoly(self._num_vars, combined)

    def __sub__(self, other: LaurentPoly) -> LaurentPoly:
        rhs = self._require_compatible(other)
        return self + (-rhs)

    def __mul__(self, other: LaurentPoly) -> LaurentPoly:
        rhs = self._require_compatible(other)
        if not self._terms or not rhs._terms:
            return LaurentPoly.zero(self._num_vars)
        product: dict[tuple[int, ...], int] = {}
        for left_exp, left_coeff in self._terms.items():
            for right_exp, right_coeff in rhs._terms.items():
                combined_exp = tuple(
                    a + b for a, b in zip(left_exp, right_exp)
                )
                updated = product.get(combined_exp, 0) + left_coeff * right_coeff
                if updated == 0:
                    product.pop(combined_exp, None)
                else:
                    product[combined_exp] = updated
        return LaurentPoly(self._num_vars, product)

    def __pow__(self, exponent: int) -> LaurentPoly:
        parsed_exp = _require_exact_int(exponent, "exponent")
        if parsed_exp == 0:
            return LaurentPoly.constant(1, self._num_vars)
        if parsed_exp < 0:
            if not self.is_unit():
                raise ValueError(
                    "Negative exponent is only valid for Laurent units +- y^e"
                )
            only_exp, only_coeff = next(iter(self._terms.items()))
            inverted_exp = tuple(exp * parsed_exp for exp in only_exp)
            inverted_coeff = 1 if (parsed_exp % 2 == 0 or only_coeff == 1) else -1
            return LaurentPoly(self._num_vars, {inverted_exp: inverted_coeff})
        result = LaurentPoly.constant(1, self._num_vars)
        base = self
        remaining = parsed_exp
        while remaining > 0:
            if remaining & 1:
                result = result * base
            remaining >>= 1
            if remaining > 0:
                base = base * base
        return result

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, LaurentPoly):
            return False
        return self._num_vars == other._num_vars and self._terms == other._terms

    def __hash__(self) -> int:
        return self._hash

    def __repr__(self) -> str:
        return f"LaurentPoly(num_vars={self._num_vars}, terms={self._terms!r})"


def monomial_omega(poly: LaurentPoly) -> int:
    """Return Omega(poly) in D_n for a nonzero monomial poly = c * y^e."""
    if not isinstance(poly, LaurentPoly):
        raise ValueError(f"Expected LaurentPoly, got {type(poly).__name__}")
    if not poly.is_monomial():
        raise ValueError("monomial_omega requires a nonzero single-term Laurent monomial")
    only_coeff = next(iter(poly.terms.values()))
    return integer_prime_factor_count(only_coeff)


def exact_div_laurent(dividend: LaurentPoly, divisor: LaurentPoly) -> LaurentPoly | None:
    """Compute exact quotient dividend / divisor in Z[y_0^{+-1}, ...], or None if indivisible."""
    if not isinstance(dividend, LaurentPoly) or not isinstance(divisor, LaurentPoly):
        raise ValueError("dividend and divisor must be LaurentPoly instances")
    if dividend.num_vars != divisor.num_vars:
        raise ValueError(
            f"Variable count mismatch: {dividend.num_vars} != {divisor.num_vars}"
        )
    if divisor.is_zero():
        raise ValueError("Division by zero Laurent polynomial")
    if dividend.is_zero():
        return LaurentPoly.zero(dividend.num_vars)

    num_vars = dividend.num_vars
    min_dividend = dividend.min_exponents()
    min_divisor = divisor.min_exponents()

    # Shift both polynomials so every variable has minimum exponent 0.
    # Because shifted_divisor is not divisible by any variable, divisibility in
    # the Laurent ring is equivalent to divisibility in Z[y_0, ..., y_{n-1}].
    rem: dict[tuple[int, ...], int] = {
        tuple(e - m for e, m in zip(exp, min_dividend)): coeff
        for exp, coeff in dividend.terms.items()
    }
    shifted_divisor: dict[tuple[int, ...], int] = {
        tuple(e - m for e, m in zip(exp, min_divisor)): coeff
        for exp, coeff in divisor.terms.items()
    }

    lead_div_exp = max(shifted_divisor)
    lead_div_coeff = shifted_divisor[lead_div_exp]
    shifted_quotient: dict[tuple[int, ...], int] = {}

    while rem:
        lead_rem_exp = max(rem)
        lead_rem_coeff = rem[lead_rem_exp]
        q_exp = tuple(re - de for re, de in zip(lead_rem_exp, lead_div_exp))
        if any(e < 0 for e in q_exp):
            return None
        if lead_rem_coeff % lead_div_coeff != 0:
            return None
        q_coeff = lead_rem_coeff // lead_div_coeff
        if q_exp in shifted_quotient:
            return None
        shifted_quotient[q_exp] = q_coeff
        for div_exp, div_coeff in shifted_divisor.items():
            sub_exp = tuple(qe + de for qe, de in zip(q_exp, div_exp))
            updated = rem.get(sub_exp, 0) - q_coeff * div_coeff
            if updated == 0:
                rem.pop(sub_exp, None)
            else:
                rem[sub_exp] = updated

    shift = tuple(md - mv for md, mv in zip(min_dividend, min_divisor))
    quotient = LaurentPoly(
        num_vars,
        {
            tuple(qe + sh for qe, sh in zip(q_exp, shift)): coeff
            for q_exp, coeff in shifted_quotient.items()
        },
    )
    if quotient * divisor != dividend:
        raise ValueError("Internal exact division verification failed")
    return quotient


class SparseRationalBasisSolver:
    """Exact sparse RREF solver over Q for a finite family of Laurent polynomials."""

    def __init__(self, basis_polys: Sequence[LaurentPoly]) -> None:
        if not isinstance(basis_polys, Sequence) or isinstance(
            basis_polys, (str, bytes, bytearray, memoryview)
        ):
            raise ValueError(
                f"basis_polys must be a sequence of LaurentPoly, got {type(basis_polys).__name__}"
            )
        try:
            polys = list(basis_polys)
        except (TypeError, NotImplementedError) as exc:
            raise ValueError(
                f"basis_polys could not be iterated as a sequence of LaurentPoly: {exc}"
            ) from exc
        if not polys:
            raise ValueError("basis_polys must be nonempty")
        for poly in polys:
            if not isinstance(poly, LaurentPoly):
                raise ValueError(f"Expected LaurentPoly, got {type(poly).__name__}")
        num_vars = polys[0].num_vars
        for poly in polys:
            if poly.num_vars != num_vars:
                raise ValueError("All basis polynomials must share the same num_vars")

        self.num_vars = num_vars
        self.basis_polys = polys
        monomial_set: set[tuple[int, ...]] = set()
        for poly in self.basis_polys:
            monomial_set.update(poly.terms.keys())
        sorted_monomials = sorted(monomial_set)
        self.monomial_to_row = {
            monomial: row_idx for row_idx, monomial in enumerate(sorted_monomials)
        }
        num_rows = len(sorted_monomials)
        num_cols = len(self.basis_polys)

        rows: list[dict[int, Fraction]] = [{} for _ in range(num_rows)]
        col_rows: list[set[int]] = [set() for _ in range(num_cols)]
        for col_idx, poly in enumerate(self.basis_polys):
            for monomial, coeff in poly.terms.items():
                row_idx = self.monomial_to_row[monomial]
                rows[row_idx][col_idx] = Fraction(coeff, 1)
                col_rows[col_idx].add(row_idx)

        pivot_row_to_col: dict[int, int] = {}
        pivot_diag: list[Fraction] = []
        used_rows: set[int] = set()
        # Record elementary elimination operations (pivot_row, target_row, factor)
        # so any RHS vector is reduced identically before dividing pivot rows.
        elim_ops: list[tuple[int, int, Fraction]] = []
        independent = True

        for col_idx in range(num_cols):
            candidates = [r for r in col_rows[col_idx] if r not in used_rows]
            if not candidates:
                independent = False
                break
            # Pick the sparsest available pivot row to keep fill-in minimal.
            pivot_row = min(candidates, key=lambda r: (len(rows[r]), r))
            used_rows.add(pivot_row)
            pivot_row_to_col[pivot_row] = col_idx

            pivot_val = rows[pivot_row][col_idx]
            pivot_snapshot = list(rows[pivot_row].items())
            targets = [r for r in list(col_rows[col_idx]) if r != pivot_row]
            for target_row in targets:
                factor = rows[target_row][col_idx] / pivot_val
                elim_ops.append((pivot_row, target_row, factor))
                for c, pval in pivot_snapshot:
                    updated = rows[target_row].get(c, Fraction(0, 1)) - factor * pval
                    if updated == 0:
                        if c in rows[target_row]:
                            del rows[target_row][c]
                            col_rows[c].discard(target_row)
                    else:
                        rows[target_row][c] = updated
                        col_rows[c].add(target_row)

        if independent:
            col_to_pivot_row = {col: row for row, col in pivot_row_to_col.items()}
            pivot_diag = [
                rows[col_to_pivot_row[col_idx]][col_idx]
                for col_idx in range(num_cols)
            ]

        self.is_independent = independent
        self._pivot_row_to_col = pivot_row_to_col
        self._pivot_diag = pivot_diag
        self._elim_ops = elim_ops

    def solve_sparse(self, target: LaurentPoly) -> dict[int, Fraction] | None:
        """Return sparse {basis_index: Fraction} coordinates of target, or None if outside span."""
        if not self.is_independent:
            raise ValueError("Cannot solve unique coordinates for a linearly dependent basis")
        if not isinstance(target, LaurentPoly) or target.num_vars != self.num_vars:
            raise ValueError("target must be a compatible LaurentPoly")
        rhs: dict[int, Fraction] = {}
        for monomial, coeff in target.terms.items():
            row_idx = self.monomial_to_row.get(monomial)
            if row_idx is None:
                return None
            rhs[row_idx] = Fraction(coeff, 1)

        for pivot_row, target_row, factor in self._elim_ops:
            pivot_val = rhs.get(pivot_row)
            if pivot_val is not None:
                updated = rhs.get(target_row, Fraction(0, 1)) - factor * pivot_val
                if updated == 0:
                    rhs.pop(target_row, None)
                else:
                    rhs[target_row] = updated

        sparse_coords: dict[int, Fraction] = {}
        for row_idx, val in rhs.items():
            col_idx = self._pivot_row_to_col.get(row_idx)
            if col_idx is None:
                return None
            sparse_coords[col_idx] = val / self._pivot_diag[col_idx]
        return sparse_coords

    def solve(self, target: LaurentPoly) -> list[Fraction] | None:
        """Return the unique exact rational coordinates of target, or None if outside span."""
        sparse_coords = self.solve_sparse(target)
        if sparse_coords is None:
            return None
        return [
            sparse_coords.get(col_idx, Fraction(0, 1))
            for col_idx in range(len(self.basis_polys))
        ]

    def solve_nonnegative_integers(self, target: LaurentPoly) -> dict[int, int] | None:
        """Return {basis_index: coeff} if target is a unique N_0-combination, else None."""
        sparse_coords = self.solve_sparse(target)
        if sparse_coords is None:
            return None
        sparse_int: dict[int, int] = {}
        for col_idx, value in sparse_coords.items():
            if value.denominator != 1 or value.numerator < 0:
                return None
            if value.numerator > 0:
                sparse_int[col_idx] = value.numerator
        return sparse_int


@dataclass(frozen=True)
class SplittingStep:
    """One splitting step f = left_factor * right_factor introducing a new Laurent variable."""

    label: str
    product: LaurentPoly
    left_factor: LaurentPoly
    right_factor: LaurentPoly

    def coeff_poly(self, degree: int) -> LaurentPoly:
        """Return c_d = left_factor^d (d >= 0) or right_factor^{-d} (d < 0)."""
        parsed_degree = _require_exact_int(degree, "degree")
        if parsed_degree >= 0:
            return self.left_factor**parsed_degree
        return self.right_factor ** (-parsed_degree)

    def closure_exponent(self, left_degree: int, right_degree: int) -> int:
        """Return exact nonnegative integer m such that c_d * c_e = c_{d+e} * f^m."""
        d = _require_exact_int(left_degree, "left_degree")
        e = _require_exact_int(right_degree, "right_degree")
        if d * e >= 0:
            return 0
        return min(abs(d), abs(e))

    def verify_closure_identity(self, degree_bound: int = 4) -> int:
        """Verify c_d * c_e = c_{d+e} * f^m for all (d, e) in [-degree_bound, degree_bound]^2."""
        bound = _require_nonnegative_int(degree_bound, "degree_bound")
        checked = 0
        for d in range(-bound, bound + 1):
            c_d = self.coeff_poly(d)
            for e in range(-bound, bound + 1):
                c_e = self.coeff_poly(e)
                m = self.closure_exponent(d, e)
                if m < 0:
                    raise ValueError(f"Negative closure exponent m={m} at ({d}, {e})")
                lhs = c_d * c_e
                rhs = self.coeff_poly(d + e) * (self.product**m)
                if lhs != rhs:
                    raise ValueError(
                        f"Closure identity failed in step {self.label} at (d={d}, e={e}, m={m})"
                    )
                checked += 1
        return checked


class SplittingTower:
    """Finite prefix of the Graded Laurent Splitting Tower starting from S_0 = N_0."""

    def __init__(self) -> None:
        self._steps: list[SplittingStep] = []

    @property
    def num_vars(self) -> int:
        return len(self._steps)

    @property
    def steps(self) -> tuple[SplittingStep, ...]:
        return tuple(self._steps)

    def add_step(
        self,
        left_factor: LaurentPoly,
        right_factor: LaurentPoly,
        label: str,
    ) -> SplittingStep:
        """Validate and append one splitting step f = left_factor * right_factor."""
        if not isinstance(left_factor, LaurentPoly) or not isinstance(right_factor, LaurentPoly):
            raise ValueError("left_factor and right_factor must be LaurentPoly instances")
        if left_factor.num_vars != self.num_vars or right_factor.num_vars != self.num_vars:
            raise ValueError(
                f"Splitting factors must have num_vars={self.num_vars}"
            )
        if left_factor.is_zero() or right_factor.is_zero():
            raise ValueError("Splitting factors must be nonzero")
        if left_factor.is_unit() or right_factor.is_unit():
            raise ValueError("Splitting factors must be nonunits of the ambient Laurent ring")
        positive_points = [
            tuple(Fraction(idx + 2, idx + 3) for idx in range(self.num_vars)),
            tuple(Fraction(2 * idx + 3, 2) for idx in range(self.num_vars)),
        ]
        for point in positive_points:
            if left_factor.evaluate_rational(point) <= 0 or right_factor.evaluate_rational(point) <= 0:
                raise ValueError(
                    f"Splitting factors for step {label!r} must evaluate strictly positive at {point}"
                )
        product = left_factor * right_factor
        if self.decompose_nonnegative(product) is None:
            raise ValueError(
                f"Product for step {label!r} does not lie in the current positive semiring"
            )
        step = SplittingStep(
            label=label,
            product=product,
            left_factor=left_factor,
            right_factor=right_factor,
        )
        self._steps.append(step)
        return step

    def basis_element(self, degrees: tuple[int, ...]) -> LaurentPoly:
        """Build the basis element b_d = prod_k y_k^{d_k} c^{(k)}_{d_k} in D_n."""
        if not isinstance(degrees, tuple) or len(degrees) != self.num_vars:
            raise ValueError(
                f"degrees must be a tuple of length {self.num_vars}"
            )
        checked = tuple(_require_exact_int(d, "degree") for d in degrees)
        acc = LaurentPoly.constant(1, self.num_vars)
        for stage_idx, (step, deg) in enumerate(zip(self._steps, checked)):
            var_factor = LaurentPoly.variable(stage_idx, self.num_vars, deg)
            coeff_factor = step.coeff_poly(deg).embed(self.num_vars)
            acc = acc * var_factor * coeff_factor
        return acc

    def split_witness_pair(self, stage_idx: int) -> tuple[LaurentPoly, LaurentPoly]:
        """Return (a, b) = (y_k * g_k, y_k^{-1} * h_k) in D_n for step stage_idx."""
        idx = _require_exact_int(stage_idx, "stage_idx")
        if idx < 0 or idx >= self.num_vars:
            raise ValueError(f"stage_idx {idx} out of range for {self.num_vars} steps")
        pos_degrees = tuple(1 if k == idx else 0 for k in range(self.num_vars))
        neg_degrees = tuple(-1 if k == idx else 0 for k in range(self.num_vars))
        return (self.basis_element(pos_degrees), self.basis_element(neg_degrees))

    def _decompose_recursive(
        self,
        poly: LaurentPoly,
        stage_count: int,
    ) -> dict[tuple[int, ...], int] | None:
        if stage_count == 0:
            val = poly.constant_value()
            return {} if val == 0 else {(): val}
        step = self._steps[stage_count - 1]
        slices = poly.slice_by_last_var()
        combined: dict[tuple[int, ...], int] = {}
        for deg, slice_poly in slices.items():
            quotient = exact_div_laurent(slice_poly, step.coeff_poly(deg))
            if quotient is None:
                return None
            sub_decomp = self._decompose_recursive(quotient, stage_count - 1)
            if sub_decomp is None:
                return None
            for prefix_deg, coeff in sub_decomp.items():
                combined[prefix_deg + (deg,)] = coeff
        return combined

    def decompose(self, poly: LaurentPoly) -> dict[tuple[int, ...], int] | None:
        """Compute unique Z-basis coordinates in B_n, or None if not in Z B_n."""
        if not isinstance(poly, LaurentPoly) or poly.num_vars != self.num_vars:
            raise ValueError(f"Expected LaurentPoly with num_vars={self.num_vars}")
        decomp = self._decompose_recursive(poly, self.num_vars)
        if decomp is None:
            return None
        reconstructed = LaurentPoly.zero(self.num_vars)
        for degrees, coeff in decomp.items():
            reconstructed = reconstructed + (
                LaurentPoly.constant(coeff, self.num_vars) * self.basis_element(degrees)
            )
        if reconstructed != poly:
            raise ValueError("Internal basis decomposition reconstruction mismatch")
        return decomp

    def decompose_nonnegative(self, poly: LaurentPoly) -> dict[tuple[int, ...], int] | None:
        """Return unique N_0-basis coordinates if poly lies in S_n = N_0 B_n, else None."""
        decomp = self.decompose(poly)
        if decomp is None:
            return None
        if any(coeff < 0 for coeff in decomp.values()):
            return None
        return decomp

    def verify_truncated_window(
        self,
        window_bound: int,
        unit_bound: int | None = None,
    ) -> dict[str, int]:
        """Verify multiplicative closure, linear independence, positivity, and unit exclusion."""
        bound = _require_nonnegative_int(window_bound, "window_bound")
        effective_unit_bound = (
            bound if unit_bound is None else _require_nonnegative_int(unit_bound, "unit_bound")
        )
        degree_range = range(-bound, bound + 1)
        window_indices = list(itertools.product(degree_range, repeat=self.num_vars))
        window_basis = {idx: self.basis_element(idx) for idx in window_indices}

        # Verify positivity at deterministic positive rational points.
        positive_points = [
            tuple(Fraction(idx + 2, idx + 3) for idx in range(self.num_vars)),
            tuple(Fraction(2 * idx + 3, 2) for idx in range(self.num_vars)),
        ]
        for idx, poly in window_basis.items():
            for point in positive_points:
                if poly.evaluate_rational(point) <= 0:
                    raise ValueError(
                        f"Basis element {idx} failed positivity at {point}"
                    )

        # Compute all pairwise products and their exact recursive decompositions.
        ambient_indices_set: set[tuple[int, ...]] = set(window_indices)
        products_with_decomp: list[tuple[LaurentPoly, dict[tuple[int, ...], int]]] = []
        for left_idx in window_indices:
            left_poly = window_basis[left_idx]
            for right_idx in window_indices:
                right_poly = window_basis[right_idx]
                prod = left_poly * right_poly
                decomp = self.decompose_nonnegative(prod)
                if decomp is None or not decomp:
                    raise ValueError(
                        f"Pairwise product b_{left_idx} * b_{right_idx} failed N_0-closure"
                    )
                ambient_indices_set.update(decomp.keys())
                products_with_decomp.append((prod, decomp))

        ambient_indices = sorted(ambient_indices_set)
        ambient_polys = [self.basis_element(idx) for idx in ambient_indices]

        # Independently verify Z/Q-linear independence and unique N_0 decomposition via RREF.
        solver = SparseRationalBasisSolver(ambient_polys)
        if not solver.is_independent:
            raise ValueError("Ambient basis polynomials are not linearly independent over Q")

        for prod, expected_decomp in products_with_decomp:
            rref_decomp = solver.solve_nonnegative_integers(prod)
            if rref_decomp is None:
                raise ValueError("RREF failed to find unique N_0 decomposition for pairwise product")
            mapped_rref = {
                ambient_indices[col]: coeff for col, coeff in rref_decomp.items()
            }
            if mapped_rref != expected_decomp:
                raise ValueError(
                    f"RREF decomposition {mapped_rref} disagreed with recursive {expected_decomp}"
                )

        # Verify unit exclusion across [-effective_unit_bound, effective_unit_bound]^n.
        unit_range = range(-effective_unit_bound, effective_unit_bound + 1)
        units_checked = 0
        zero_tuple = (0,) * self.num_vars
        for exp_tuple in itertools.product(unit_range, repeat=self.num_vars):
            for sign in (1, -1):
                if sign == 1 and exp_tuple == zero_tuple:
                    continue
                unit_poly = LaurentPoly.monomial(exp_tuple, sign)
                if not unit_poly.is_unit():
                    raise ValueError(f"Expected {unit_poly} to be a Laurent unit")
                if self.decompose_nonnegative(unit_poly) is not None:
                    raise ValueError(f"Nontrivial unit {unit_poly} lay in S_n")
                if solver.solve_nonnegative_integers(unit_poly) is not None:
                    raise ValueError(
                        f"Nontrivial unit {unit_poly} lay in ambient N_0 basis span"
                    )
                units_checked += 1

        return {
            "window_basis_size": len(window_indices),
            "ambient_basis_size": len(ambient_indices),
            "pairwise_products_checked": len(products_with_decomp),
            "nontrivial_units_excluded": units_checked,
        }


def kainrath_polynomial(num_vars: int = 1) -> LaurentPoly:
    """Return Kainrath's polynomial K(x) = x^4 + 2x^3 - x^2 + 4x + 2 in variable 0."""
    parsed_vars = _require_nonnegative_int(num_vars, "num_vars")
    if parsed_vars < 1:
        raise ValueError("kainrath_polynomial requires at least 1 variable")
    tail = (0,) * (parsed_vars - 1)
    return LaurentPoly(
        parsed_vars,
        {
            (4,) + tail: 1,
            (3,) + tail: 2,
            (2,) + tail: -1,
            (1,) + tail: 4,
            (0,) + tail: 2,
        },
    )


def analyze_monic_quartic_irreducibility_over_z(poly: LaurentPoly) -> dict[str, object]:
    """Exhaustively test whether a monic quartic in Z[x] with nonzero constant term is irreducible."""
    if not isinstance(poly, LaurentPoly) or poly.num_vars != 1:
        raise ValueError("Expected a 1-variable LaurentPoly")
    if poly.is_zero():
        raise ValueError("Zero polynomial is not a monic quartic")
    min_deg, max_deg = poly.degree_in(0)
    if min_deg < 0 or max_deg != 4:
        raise ValueError(
            f"Expected an ordinary polynomial of degree 4, got degree range {(min_deg, max_deg)}"
        )
    terms = poly.terms
    coeff_lead = terms.get((4,), 0)
    coeff_cubic = terms.get((3,), 0)
    coeff_quad = terms.get((2,), 0)
    coeff_const = terms.get((0,), 0)
    if coeff_lead != 1:
        raise ValueError(f"Expected monic quartic, got leading coefficient {coeff_lead}")
    if coeff_const == 0:
        raise ValueError("Expected nonzero constant term for divisor-based irreducibility test")

    # 1. Rational Root Theorem: every rational root of a monic integer polynomial
    # is an integer divisor of the constant term.
    root_candidates = integer_divisors(coeff_const)
    rational_roots: list[int] = []
    for candidate in root_candidates:
        if poly.evaluate_rational((Fraction(candidate, 1),)) == 0:
            rational_roots.append(candidate)

    # 2. Exhaustive monic quadratic factorizations (x^2 + a*x + b)(x^2 + c*x + d).
    # Matching coefficients requires b*d = coeff_const, a + c = coeff_cubic,
    # and a*c = coeff_quad - b - d.
    quadratic_candidates_tested = 0
    quadratic_factorizations: list[tuple[LaurentPoly, LaurentPoly]] = []
    for b in root_candidates:
        d = coeff_const // b
        ac_target = coeff_quad - b - d
        if ac_target == 0:
            ac_pairs = [(0, coeff_cubic), (coeff_cubic, 0)]
        else:
            ac_pairs = [
                (a, ac_target // a)
                for a in integer_divisors(ac_target)
            ]
        for a, c in ac_pairs:
            quadratic_candidates_tested += 1
            if a + c != coeff_cubic:
                continue
            left_quad = LaurentPoly(1, {(2,): 1, (1,): a, (0,): b})
            right_quad = LaurentPoly(1, {(2,): 1, (1,): c, (0,): d})
            if left_quad * right_quad == poly:
                quadratic_factorizations.append((left_quad, right_quad))

    is_irreducible = (not rational_roots) and (not quadratic_factorizations)
    return {
        "is_irreducible": is_irreducible,
        "rational_root_candidates": len(root_candidates),
        "rational_roots": rational_roots,
        "quadratic_candidates_tested": quadratic_candidates_tested,
        "quadratic_factorizations": quadratic_factorizations,
    }


def verify_kainrath_identities_and_evasion() -> dict[str, int]:
    """Verify Kainrath's polynomial identities, irreducibility, positivity, and splitting evasion."""
    k_poly = kainrath_polynomial(1)
    x_poly = LaurentPoly.variable(0, 1)
    one_poly = LaurentPoly.constant(1, 1)

    if k_poly.has_nonnegative_coeffs() or (-k_poly).has_nonnegative_coeffs():
        raise ValueError("K(x) and -K(x) must both have negative coefficients")

    expected_multiple = LaurentPoly(
        1, {(5,): 1, (4,): 3, (3,): 1, (2,): 3, (1,): 6, (0,): 2}
    )
    actual_multiple = (x_poly + one_poly) * k_poly
    if actual_multiple != expected_multiple or not actual_multiple.has_nonnegative_coeffs():
        raise ValueError("Identity for (x + 1) * K(x) failed")

    expected_square = LaurentPoly(
        1, {(8,): 1, (7,): 4, (6,): 2, (5,): 4, (4,): 21, (2,): 12, (1,): 16, (0,): 4}
    )
    actual_square = k_poly**2
    if actual_square != expected_square or not actual_square.has_nonnegative_coeffs():
        raise ValueError("Identity for K(x)^2 failed")

    # Verify the Lemma 6.4 power-obstruction equation in N_0[x].
    if actual_multiple**2 != actual_square * ((x_poly + one_poly) ** 2):
        raise ValueError("Power-obstruction identity ((x + 1)K)^2 = K^2 (x + 1)^2 failed")

    # Exact algebraic positivity certificate: 8 K(x) = 8 x^4 + x (4x - 1)^2 + 31 x + 16.
    # For every real x >= 0, every term is nonnegative and the constant is 16, so K(x) >= 2 > 0.
    four_x_minus_one = LaurentPoly(1, {(1,): 4, (0,): -1})
    positivity_rhs = (
        LaurentPoly(1, {(4,): 8, (1,): 31, (0,): 16})
        + x_poly * (four_x_minus_one**2)
    )
    if LaurentPoly.constant(8, 1) * k_poly != positivity_rhs:
        raise ValueError("Exact algebraic positivity identity for 8 * K(x) failed")

    # Exhaustive irreducibility over Z, plus primitivity and nonzero constant term
    # (ensuring K(x) stays prime in Z[x^{+-1}, y^{+-1}]).
    irred_report = analyze_monic_quartic_irreducibility_over_z(k_poly)
    if not irred_report["is_irreducible"]:
        raise ValueError(f"Expected K(x) to be irreducible over Z: {irred_report}")
    if math.gcd(*k_poly.terms.values()) != 1 or k_poly.terms.get((0,), 0) == 0:
        raise ValueError("K(x) must be primitive with nonzero constant term")

    # Apply one Graded Laurent Splitting step to K(x)^2 = K(x) * K(x) over N_0[x].
    k_step = SplittingStep(
        label="split_kainrath_square",
        product=actual_square,
        left_factor=k_poly,
        right_factor=k_poly,
    )
    closure_pairs = k_step.verify_closure_identity(degree_bound=4)

    k_in_two = k_poly.embed(2)
    y_pos = LaurentPoly.variable(1, 2, 1)
    y_neg = LaurentPoly.variable(1, 2, -1)
    split_left = y_pos * k_in_two
    split_right = y_neg * k_in_two
    if split_left * split_right != actual_square.embed(2):
        raise ValueError("Splitting witness (y * K(x)) * (y^{-1} * K(x)) = K(x)^2 failed")
    if split_left.is_unit() or split_right.is_unit():
        raise ValueError("Splitting witnesses of K(x)^2 must be nonunits")

    # Exact rational positivity checks on a grid of (x, y) with x >= 0, y > 0.
    x_grid = [Fraction(0, 1), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2), Fraction(1, 1), Fraction(7, 3)]
    y_grid = [Fraction(1, 5), Fraction(1, 1), Fraction(5, 2)]
    positivity_points = 0
    for x_val in x_grid:
        for y_val in y_grid:
            a_val = split_left.evaluate_rational((x_val, y_val))
            b_val = split_right.evaluate_rational((x_val, y_val))
            if a_val < 2 * y_val or b_val < Fraction(2, 1) / y_val:
                raise ValueError(
                    f"Positivity lower bound failed at (x={x_val}, y={y_val}): a={a_val}, b={b_val}"
                )
            positivity_points += 1

    # Materialize the basis B_split = { y^d * K(x)^{|d|} * x^k } on a bounded window
    # and independently verify linear independence, multiplicative closure, and evasion of K(x).
    def basis_poly(x_deg: int, y_deg: int) -> LaurentPoly:
        return (
            LaurentPoly.variable(1, 2, y_deg)
            * k_step.coeff_poly(y_deg).embed(2)
            * LaurentPoly.variable(0, 2, x_deg)
        )

    def decompose_split_basis(poly: LaurentPoly) -> dict[tuple[int, int], int] | None:
        slices = poly.slice_by_last_var()
        result: dict[tuple[int, int], int] = {}
        for y_deg, x_slice in slices.items():
            quot = exact_div_laurent(x_slice, k_step.coeff_poly(y_deg))
            if quot is None:
                return None
            for (x_deg,), coeff in quot.terms.items():
                if x_deg < 0:
                    return None
                result[(x_deg, y_deg)] = coeff
        return result

    window_pairs = [
        (x_deg, y_deg)
        for x_deg in range(0, 3)
        for y_deg in range(-2, 3)
    ]
    ambient_pairs_set: set[tuple[int, int]] = set(window_pairs)
    # Include y = 0 up to x^8 so K(x), (x+1)K(x), and K(x)^2 lie inside the ambient span.
    for x_deg in range(0, 9):
        ambient_pairs_set.add((x_deg, 0))

    product_checks: list[tuple[LaurentPoly, dict[tuple[int, int], int]]] = []
    for left_pair in window_pairs:
        left_b = basis_poly(*left_pair)
        for right_pair in window_pairs:
            right_b = basis_poly(*right_pair)
            prod = left_b * right_b
            decomp = decompose_split_basis(prod)
            if decomp is None or any(c < 0 for c in decomp.values()):
                raise ValueError(
                    f"Kainrath split basis closure failed for {left_pair} * {right_pair}"
                )
            ambient_pairs_set.update(decomp.keys())
            product_checks.append((prod, decomp))

    ambient_pairs = sorted(ambient_pairs_set)
    ambient_polys = [basis_poly(*pair) for pair in ambient_pairs]
    solver = SparseRationalBasisSolver(ambient_polys)
    if not solver.is_independent:
        raise ValueError("Kainrath split ambient basis is not linearly independent over Q")

    for prod, expected in product_checks:
        rref_res = solver.solve_nonnegative_integers(prod)
        if rref_res is None:
            raise ValueError("RREF failed on Kainrath split pairwise product")
        mapped = {ambient_pairs[col]: coeff for col, coeff in rref_res.items()}
        if mapped != expected:
            raise ValueError("RREF disagreed with exact division on Kainrath split product")

    # Confirm K(x)^2, (x+1)K(x), y*K(x), y^{-1}*K(x) are in S_split, while K(x) is NOT.
    for member_label, member_poly in (
        ("K(x)^2", actual_square.embed(2)),
        ("(x+1)*K(x)", actual_multiple.embed(2)),
        ("y*K(x)", split_left),
        ("y^{-1}*K(x)", split_right),
    ):
        if solver.solve_nonnegative_integers(member_poly) is None:
            raise ValueError(f"Expected {member_label} to lie in S_split")

    k_coords = solver.solve(k_in_two)
    if k_coords is None:
        raise ValueError("Expected K(x) to lie in Q-span of B_split at y^0")
    x_squared_col = ambient_pairs.index((2, 0))
    if k_coords[x_squared_col] != Fraction(-1, 1):
        raise ValueError("Expected K(x) to have unique coordinate -1 on x^2 in B_split")
    if solver.solve_nonnegative_integers(k_in_two) is not None:
        raise ValueError("K(x) must NOT lie in the nonnegative span S_split")
    k_decomp = decompose_split_basis(k_in_two)
    if k_decomp is None or k_decomp.get((2, 0)) != -1:
        raise ValueError("Recursive decomposition of K(x) must exhibit negative x^2 coordinate")

    # Exclude nontrivial units +- y^d != 1 of Z[x, y^{+-1}] for d in [-4, 4].
    units_excluded = 0
    for y_deg in range(-4, 5):
        for sign in (1, -1):
            if sign == 1 and y_deg == 0:
                continue
            unit_poly = LaurentPoly.monomial((0, y_deg), sign)
            if solver.solve_nonnegative_integers(unit_poly) is not None:
                raise ValueError(f"Nontrivial unit {unit_poly} lay in Kainrath S_split")
            decomp = decompose_split_basis(unit_poly)
            if decomp is not None and all(c >= 0 for c in decomp.values()):
                raise ValueError(f"Nontrivial unit {unit_poly} decomposed nonnegatively in S_split")
            units_excluded += 1

    return {
        "rational_root_candidates": int(irred_report["rational_root_candidates"]),
        "quadratic_candidates_tested": int(irred_report["quadratic_candidates_tested"]),
        "closure_pairs_checked": closure_pairs,
        "positivity_points_checked": positivity_points,
        "window_products_checked": len(product_checks),
        "ambient_basis_size": len(ambient_pairs),
        "units_excluded": units_excluded,
    }


@dataclass(frozen=True)
class ZSqrtTwo:
    """Exact element a + b * sqrt(2) of Z[sqrt(2)]."""

    a: int
    b: int

    def __post_init__(self) -> None:
        _require_exact_int(self.a, "a")
        _require_exact_int(self.b, "b")

    def norm(self) -> int:
        return self.a * self.a - 2 * self.b * self.b

    def conjugate(self) -> ZSqrtTwo:
        return ZSqrtTwo(self.a, -self.b)

    def is_zero(self) -> bool:
        return self.a == 0 and self.b == 0

    def is_one(self) -> bool:
        return self.a == 1 and self.b == 0

    def is_in_positive_semiring(self) -> bool:
        return self.a >= 0 and self.b >= 0

    def is_in_nonzero_monoid(self) -> bool:
        return self.is_in_positive_semiring() and not self.is_zero()

    def __add__(self, other: ZSqrtTwo) -> ZSqrtTwo:
        if not isinstance(other, ZSqrtTwo):
            raise ValueError(f"Expected ZSqrtTwo, got {type(other).__name__}")
        return ZSqrtTwo(self.a + other.a, self.b + other.b)

    def __sub__(self, other: ZSqrtTwo) -> ZSqrtTwo:
        if not isinstance(other, ZSqrtTwo):
            raise ValueError(f"Expected ZSqrtTwo, got {type(other).__name__}")
        return ZSqrtTwo(self.a - other.a, self.b - other.b)

    def __mul__(self, other: ZSqrtTwo) -> ZSqrtTwo:
        if not isinstance(other, ZSqrtTwo):
            raise ValueError(f"Expected ZSqrtTwo, got {type(other).__name__}")
        return ZSqrtTwo(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __pow__(self, exponent: int) -> ZSqrtTwo:
        parsed_exp = _require_nonnegative_int(exponent, "exponent")
        result = ZSqrtTwo(1, 0)
        base = self
        remaining = parsed_exp
        while remaining > 0:
            if remaining & 1:
                result = result * base
            remaining >>= 1
            if remaining > 0:
                base = base * base
        return result


def nontrivial_factorizations_sqrt_two(
    element: ZSqrtTwo,
) -> list[tuple[ZSqrtTwo, ZSqrtTwo]]:
    """Find all ordered nontrivial factorizations in N_0[sqrt(2)]^bullet via exhaustive bounds.

    If (a + b*sqrt(2))(c + d*sqrt(2)) = A + B*sqrt(2) with a, b, c, d >= 0 and
    neither factor zero, then c >= 1 or d >= 1 forces:
      a <= max(A, B)  and  b <= max(A // 2, B),
    and symmetrically for c and d.
    """
    if not isinstance(element, ZSqrtTwo):
        raise ValueError(f"Expected ZSqrtTwo, got {type(element).__name__}")
    if not element.is_in_nonzero_monoid():
        raise ValueError("Element must lie in N_0[sqrt(2)]^bullet")

    max_a = max(element.a, element.b)
    max_b = max(element.a // 2, element.b)
    direct_found: list[tuple[ZSqrtTwo, ZSqrtTwo]] = []

    for a in range(max_a + 1):
        for b in range(max_b + 1):
            if (a == 0 and b == 0) or (a == 1 and b == 0):
                continue
            for c in range(max_a + 1):
                ac = a * c
                if ac > element.a:
                    break
                for d in range(max_b + 1):
                    if (c == 0 and d == 0) or (c == 1 and d == 0):
                        continue
                    if ac + 2 * b * d == element.a and a * d + b * c == element.b:
                        direct_found.append((ZSqrtTwo(a, b), ZSqrtTwo(c, d)))

    # Independent cross-check using exact norm division in Q(sqrt(2)).
    norm_found: list[tuple[ZSqrtTwo, ZSqrtTwo]] = []
    for a in range(max_a + 1):
        for b in range(max_b + 1):
            left = ZSqrtTwo(a, b)
            if left.is_zero() or left.is_one():
                continue
            norm_left = left.norm()
            numer = element * left.conjugate()
            if numer.a % norm_left != 0 or numer.b % norm_left != 0:
                continue
            right = ZSqrtTwo(numer.a // norm_left, numer.b // norm_left)
            if right.is_in_nonzero_monoid() and not right.is_one():
                if left * right != element:
                    raise ValueError("Norm division consistency error in Z[sqrt(2)]")
                norm_found.append((left, right))

    if direct_found != norm_found:
        raise ValueError(
            f"Exhaustive box factorizations {direct_found} disagreed with norm division {norm_found}"
        )
    return direct_found


def is_atom_sqrt_two(element: ZSqrtTwo) -> bool:
    """Return True iff element is an atom of N_0[sqrt(2)]^bullet."""
    if not isinstance(element, ZSqrtTwo):
        raise ValueError(f"Expected ZSqrtTwo, got {type(element).__name__}")
    if not element.is_in_nonzero_monoid():
        raise ValueError("Element must lie in N_0[sqrt(2)]^bullet")
    if element.is_one():
        return False
    return len(nontrivial_factorizations_sqrt_two(element)) == 0


def verify_sqrt_two_example() -> dict[str, object]:
    """Verify Example 6.3 (N_0[sqrt(2)]) identities and exhaustive atomicity."""
    one = ZSqrtTwo(1, 0)
    sqrt_two = ZSqrtTwo(0, 1)
    one_plus_sqrt_two = ZSqrtTwo(1, 1)
    one_plus_two_sqrt_two = ZSqrtTwo(1, 2)
    nineteen_plus_three_sqrt_two = ZSqrtTwo(19, 3)
    target = ZSqrtTwo(25, 22)

    if one_plus_two_sqrt_two**3 != target:
        raise ValueError("(1 + 2*sqrt(2))^3 != 25 + 22*sqrt(2)")
    if nineteen_plus_three_sqrt_two * one_plus_sqrt_two != target:
        raise ValueError("(19 + 3*sqrt(2)) * (1 + sqrt(2)) != 25 + 22*sqrt(2)")

    # Verify the omega-primality obstruction identity: 1 + (1 + sqrt(2)) = (1 + sqrt(2)) * sqrt(2).
    if one + one_plus_sqrt_two != one_plus_sqrt_two * sqrt_two:
        raise ValueError("Omega-primality identity 1 + (1 + sqrt(2)) = (1 + sqrt(2)) * sqrt(2) failed")

    # Verify norm consistency across both factorizations.
    if (
        one_plus_two_sqrt_two.norm() ** 3 != target.norm()
        or nineteen_plus_three_sqrt_two.norm() * one_plus_sqrt_two.norm() != target.norm()
    ):
        raise ValueError("Norm multiplicativity check failed in Z[sqrt(2)]")

    for atom_label, atom_elem in (
        ("1 + sqrt(2)", one_plus_sqrt_two),
        ("1 + 2*sqrt(2)", one_plus_two_sqrt_two),
        ("19 + 3*sqrt(2)", nineteen_plus_three_sqrt_two),
    ):
        if not is_atom_sqrt_two(atom_elem):
            raise ValueError(f"Expected {atom_label} to be an atom of N_0[sqrt(2)]^bullet")

    if is_atom_sqrt_two(target):
        raise ValueError("25 + 22*sqrt(2) must not be an atom of N_0[sqrt(2)]^bullet")

    target_factorizations = nontrivial_factorizations_sqrt_two(target)
    if (nineteen_plus_three_sqrt_two, one_plus_sqrt_two) not in target_factorizations:
        raise ValueError("Expected (19 + 3*sqrt(2), 1 + sqrt(2)) among factorizations of 25 + 22*sqrt(2)")
    if (one_plus_two_sqrt_two, one_plus_two_sqrt_two**2) not in target_factorizations:
        raise ValueError("Expected (1 + 2*sqrt(2), (1 + 2*sqrt(2))^2) among factorizations of 25 + 22*sqrt(2)")

    return {
        "target_norm": target.norm(),
        "atoms_verified": ["1 + sqrt(2)", "1 + 2*sqrt(2)", "19 + 3*sqrt(2)"],
        "target_ordered_two_factorizations": len(target_factorizations),
    }


def build_primary_splitting_tower() -> SplittingTower:
    """Build the 3-step tower splitting 4 = 2*2, 6 = 2*3, and 9 = 3*3."""
    tower = SplittingTower()
    tower.add_step(
        LaurentPoly.constant(2, 0),
        LaurentPoly.constant(2, 0),
        label="split_four",
    )
    tower.add_step(
        LaurentPoly.constant(2, 1),
        LaurentPoly.constant(3, 1),
        label="split_six",
    )
    tower.add_step(
        LaurentPoly.constant(3, 2),
        LaurentPoly.constant(3, 2),
        label="split_nine",
    )
    return tower


def build_dependent_four_step_tower() -> SplittingTower:
    """Extend the primary tower with a 4th step splitting (2 * y_0)^2 = (2 * y_0) * (2 * y_0)."""
    tower = build_primary_splitting_tower()
    two_y_first = LaurentPoly.constant(2, 3) * LaurentPoly.variable(0, 3, 1)
    tower.add_step(
        two_y_first,
        two_y_first,
        label="split_two_y_zero_squared",
    )
    return tower


def build_nonmonomial_splitting_tower() -> SplittingTower:
    """Build a 2-step tower splitting 4 = 2*2, then (1 + 2*y_0) * (1 + 2*y_0^{-1})."""
    tower = SplittingTower()
    tower.add_step(
        LaurentPoly.constant(2, 0),
        LaurentPoly.constant(2, 0),
        label="split_four",
    )
    one_in_one = LaurentPoly.constant(1, 1)
    two_in_one = LaurentPoly.constant(2, 1)
    left_binomial = one_in_one + two_in_one * LaurentPoly.variable(0, 1, 1)
    right_binomial = one_in_one + two_in_one * LaurentPoly.variable(0, 1, -1)
    tower.add_step(
        left_binomial,
        right_binomial,
        label="split_binomial_product",
    )
    return tower


def verify_graded_laurent_towers() -> dict[str, dict[str, int]]:
    """Run all finite-truncation tower checks, closure identities, and splitting witnesses."""
    primary = build_primary_splitting_tower()
    primary_closure = sum(
        step.verify_closure_identity(degree_bound=4) for step in primary.steps
    )
    primary_window = primary.verify_truncated_window(window_bound=1, unit_bound=2)
    primary_window["closure_pairs_checked"] = primary_closure

    # Verify explicit splitting witnesses for 4, 6, and 9 in the 3-step tower.
    expected_splits = [
        (0, 4, LaurentPoly.monomial((1, 0, 0), 2), LaurentPoly.monomial((-1, 0, 0), 2)),
        (1, 6, LaurentPoly.monomial((0, 1, 0), 2), LaurentPoly.monomial((0, -1, 0), 3)),
        (2, 9, LaurentPoly.monomial((0, 0, 1), 3), LaurentPoly.monomial((0, 0, -1), 3)),
    ]
    for stage_idx, integer_value, expected_left, expected_right in expected_splits:
        actual_left, actual_right = primary.split_witness_pair(stage_idx)
        if actual_left != expected_left or actual_right != expected_right:
            raise ValueError(f"Unexpected splitting witness at stage {stage_idx}")
        if primary.decompose_nonnegative(actual_left) is None:
            raise ValueError(f"Left witness for {integer_value} not in S_3")
        if primary.decompose_nonnegative(actual_right) is None:
            raise ValueError(f"Right witness for {integer_value} not in S_3")
        product = actual_left * actual_right
        if product != LaurentPoly.constant(integer_value, 3):
            raise ValueError(f"Splitting witness product mismatch for {integer_value}")
        if actual_left.is_constant() or actual_right.is_constant():
            raise ValueError(f"Splitting witnesses for {integer_value} must lie outside N_0")
        if monomial_omega(actual_left) != 1 or monomial_omega(actual_right) != 1:
            raise ValueError(f"Splitting witnesses for {integer_value} must satisfy Omega = 1")
        if monomial_omega(product) != 2:
            raise ValueError(f"Split integer {integer_value} must satisfy Omega = 2")

    # Verify the dependent 4th step splitting (2 * y_0)^2 = (2 * y_0) * (2 * y_0).
    dependent = build_dependent_four_step_tower()
    dep_closure = dependent.steps[-1].verify_closure_identity(degree_bound=4)
    dep_left, dep_right = dependent.split_witness_pair(3)
    expected_dep_left = LaurentPoly.monomial((1, 0, 0, 1), 2)
    expected_dep_right = LaurentPoly.monomial((1, 0, 0, -1), 2)
    if dep_left != expected_dep_left or dep_right != expected_dep_right:
        raise ValueError("Unexpected splitting witness for (2 * y_0)^2")
    if dep_left * dep_right != LaurentPoly.monomial((2, 0, 0, 0), 4):
        raise ValueError("Product of splitting witnesses for (2 * y_0)^2 failed")
    if monomial_omega(dep_left) != 1 or monomial_omega(dep_right) != 1:
        raise ValueError("Splitting witnesses of (2 * y_0)^2 must have Omega = 1")
    dependent_window = dependent.verify_truncated_window(window_bound=1, unit_bound=1)
    dependent_window["closure_pairs_checked"] = dep_closure

    # Verify the non-monomial 2-step tower with multi-term overlapping basis polynomials.
    nonmonomial = build_nonmonomial_splitting_tower()
    nonmon_closure = sum(
        step.verify_closure_identity(degree_bound=4) for step in nonmonomial.steps
    )
    nonmon_left, nonmon_right = nonmonomial.split_witness_pair(1)
    nonmon_product = nonmon_left * nonmon_right
    nonmon_decomp = nonmonomial.decompose_nonnegative(nonmon_product)
    expected_nonmon_decomp = {(0, 0): 5, (1, 0): 1, (-1, 0): 1}
    if nonmon_decomp != expected_nonmon_decomp:
        raise ValueError(
            f"Unexpected multi-term product decomposition: {nonmon_decomp} != {expected_nonmon_decomp}"
        )
    nonmonomial_window = nonmonomial.verify_truncated_window(window_bound=2, unit_bound=2)
    nonmonomial_window["closure_pairs_checked"] = nonmon_closure

    return {
        "primary_three_step": primary_window,
        "dependent_four_step": dependent_window,
        "nonmonomial_two_step": nonmonomial_window,
    }


def run_all_verifications() -> dict[str, object]:
    """Execute every independent verification suite and return structured summaries."""
    return {
        "towers": verify_graded_laurent_towers(),
        "kainrath": verify_kainrath_identities_and_evasion(),
        "sqrt_two": verify_sqrt_two_example(),
    }


def main() -> None:
    report = run_all_verifications()
    towers = report["towers"]
    kainrath = report["kainrath"]
    sqrt_two = report["sqrt_two"]

    print("Graded Laurent Splitting Tower verification passed:")
    print(f"  primary_three_step (4, 6, 9): {towers['primary_three_step']}")
    print(f"  dependent_four_step (+ (2*y_0)^2): {towers['dependent_four_step']}")
    print(f"  nonmonomial_two_step (4, (1+2*y_0)(1+2*y_0^-1)): {towers['nonmonomial_two_step']}")
    print(f"Kainrath polynomial & evasion verification passed: {kainrath}")
    print(f"Example 6.3 (N_0[sqrt(2)]) verification passed: {sqrt_two}")


if __name__ == "__main__":
    main()
