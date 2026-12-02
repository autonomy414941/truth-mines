#!/usr/bin/env python3
"""Independent exact symbolic and finite-field verifier for characteristic-2 varieties.

Verifies the algebraic and geometric results of TruthMines/ModularIsomorphismVarieties
concerning Problem 5.6 of Garcia-Lucas and Margolis (arXiv:2306.06957) and the
characteristic-2 varieties V_F(g_{r,k}, h_r) of Kao and Sun (arXiv:2611.38589).

All computations use exact arithmetic only (zero floating-point operations and
zero ``assert`` statements), raising ``ValueError`` on verification failures and
invalid inputs:

1. Exhaustive F_2 zero counts for r in {1, 2, 3, 4} and all 0 <= k <= r,
   confirming h_r == 0 identically on F_2^{2r} and the exact parity dichotomy
   |V_{F_2}(g_{r,k}, h_r)| = 2^{2r-1} + (-1)^k * 2^{r-1}.
2. Exact Kao-Sun Theorem A point-count cross-checks over F_2, F_4, and F_8 via
   exhaustive enumeration (for all q^{2r} <= 4096) and independent exact
   pair-sum fiber stratification (extending to F_4 at r = 4 and F_8 at r = 3).
3. Exhaustive assumption-free RREF search of all r-dimensional F_4-subspaces
   inside V_{F_4}(g_r, h_r) and V_{F_4}(f_r, h_r) for r in {1, 2, 3}, confirming:
   - zero r-dimensional subspaces inside V_{F_4}(g_r, h_r);
   - exactly prod_{j=0}^{r-1} (2^j + 1) in {2, 6, 30} r-dimensional subspaces
     inside V_{F_4}(f_r, h_r), every one of which is Lagrangian, closed under
     componentwise Frobenius squaring, and has its unique RREF basis in F_2;
   - the quadratic negative control L_quad subset V_{F_4}(g_r) fails h_r = 0.
4. Exact transcendental-field symbolic identities over F_2[t], F_4[t], F_2(t),
   F_4(t), F_2[t][s], and F_4[t][s] (outside the scope of Kao-Sun's algebraic
   extension argument): polarization of g_{r,k}, cubic expansion of h_r(u+sv),
   Kao-Sun symplectic involution phi_k, and Frobenius descent of scrambled
   transcendental bases over F_2(t) and F_4(t) down to F_2-defined RREF bases.
"""

from __future__ import annotations

from collections.abc import Sequence
import itertools


def _require_exact_int(value: object, name: str) -> int:
    """Validate that value is an exact built-in int (not a bool or int subclass)."""
    if type(value) is not int:
        raise ValueError(f"{name} must be an exact int, got {type(value).__name__}")
    return value


def _require_positive_int(value: object, name: str) -> int:
    """Validate that value is an exact int >= 1."""
    parsed = _require_exact_int(value, name)
    if parsed < 1:
        raise ValueError(f"{name} must be >= 1, got {parsed}")
    return parsed


def _require_nonnegative_int(value: object, name: str) -> int:
    """Validate that value is an exact int >= 0."""
    parsed = _require_exact_int(value, name)
    if parsed < 0:
        raise ValueError(f"{name} must be >= 0, got {parsed}")
    return parsed


def _require_sequence_tuple(value: object, name: str) -> tuple[object, ...]:
    """Convert a non-textual Sequence to a tuple, raising ValueError on bad containers."""
    if isinstance(value, (str, bytes, bytearray, memoryview)) or not isinstance(value, Sequence):
        raise ValueError(f"{name} must be a non-textual sequence, got {type(value).__name__}")
    try:
        return tuple(value)
    except (TypeError, NotImplementedError) as exc:
        raise ValueError(f"{name} could not be iterated as a sequence") from exc


def _require_rank_and_shift(rank: object, shift_count: object) -> tuple[int, int]:
    """Validate rank r >= 1 and shift count 0 <= k <= r."""
    parsed_rank = _require_positive_int(rank, "rank")
    parsed_shift = _require_nonnegative_int(shift_count, "shift_count")
    if parsed_shift > parsed_rank:
        raise ValueError(
            f"shift_count must satisfy 0 <= shift_count <= rank, got shift_count={parsed_shift}, rank={parsed_rank}"
        )
    return parsed_rank, parsed_shift


class CharTwoRing:
    """Abstract interface for exact commutative rings of characteristic 2."""

    @property
    def name(self) -> str:
        raise NotImplementedError

    @property
    def zero(self) -> object:
        raise NotImplementedError

    @property
    def one(self) -> object:
        raise NotImplementedError

    def is_member(self, elem: object) -> bool:
        raise NotImplementedError

    def require_elem(self, elem: object, name: str = "elem") -> object:
        if not self.is_member(elem):
            raise ValueError(
                f"{name} is not an element of {self.name}, got {elem!r} ({type(elem).__name__})"
            )
        return elem

    def is_zero(self, elem: object) -> bool:
        checked = self.require_elem(elem)
        return checked == self.zero

    def is_prime_subfield_elem(self, elem: object) -> bool:
        checked = self.require_elem(elem)
        return checked == self.zero or checked == self.one

    def from_bit(self, bit: object) -> object:
        parsed = _require_exact_int(bit, "bit")
        if parsed == 0:
            return self.zero
        if parsed == 1:
            return self.one
        raise ValueError(f"bit must be 0 or 1, got {parsed}")

    def add(self, left: object, right: object) -> object:
        raise NotImplementedError

    def mul(self, left: object, right: object) -> object:
        raise NotImplementedError

    def square(self, elem: object) -> object:
        checked = self.require_elem(elem)
        return self.mul(checked, checked)

    def power(self, elem: object, exponent: object) -> object:
        checked = self.require_elem(elem)
        parsed_exp = _require_nonnegative_int(exponent, "exponent")
        result = self.one
        base = checked
        remaining = parsed_exp
        while remaining > 0:
            if remaining & 1:
                result = self.mul(result, base)
            remaining >>= 1
            if remaining > 0:
                base = self.square(base)
        return result


class CharTwoField(CharTwoRing):
    """Abstract interface for exact fields of characteristic 2."""

    def inv(self, elem: object) -> object:
        raise NotImplementedError

    def div(self, left: object, right: object) -> object:
        checked_left = self.require_elem(left, "left")
        checked_right = self.require_elem(right, "right")
        return self.mul(checked_left, self.inv(checked_right))


def _require_ring(ring: object, name: str = "ring") -> CharTwoRing:
    if not isinstance(ring, CharTwoRing) or type(ring) in (CharTwoRing, CharTwoField):
        raise ValueError(f"{name} must be a concrete CharTwoRing, got {type(ring).__name__}")
    return ring


def _require_field(field: object, name: str = "field") -> CharTwoField:
    if not isinstance(field, CharTwoField) or type(field) is CharTwoField:
        raise ValueError(f"{name} must be a concrete CharTwoField, got {type(field).__name__}")
    return field


class BinaryExtensionField(CharTwoField):
    """Exact finite field F_{2^n} = F_2[gamma]/(modulus) with integer bitmask elements."""

    def __init__(self, name: str, degree: int, modulus: int) -> None:
        if not isinstance(name, str) or not name:
            raise ValueError("name must be a non-empty string")
        parsed_degree = _require_positive_int(degree, "degree")
        parsed_modulus = _require_positive_int(modulus, "modulus")
        top_bit = 1 << parsed_degree
        if parsed_modulus < top_bit or parsed_modulus >= (top_bit << 1):
            raise ValueError(
                f"modulus must have exact binary degree {parsed_degree}, got {bin(parsed_modulus)}"
            )
        self._name = name
        self._degree = parsed_degree
        self._modulus = parsed_modulus
        self._order = top_bit

        mul_rows: list[tuple[int, ...]] = []
        for left_elem in range(self._order):
            row: list[int] = []
            for right_elem in range(self._order):
                row.append(self._raw_mul(left_elem, right_elem))
            mul_rows.append(tuple(row))
        self._mul_table: tuple[tuple[int, ...], ...] = tuple(mul_rows)
        self._square_table: tuple[int, ...] = tuple(
            self._mul_table[elem][elem] for elem in range(self._order)
        )

        inverses: list[int] = [0]
        for elem in range(1, self._order):
            inv_found = 0
            for candidate in range(1, self._order):
                if self._mul_table[elem][candidate] == 1:
                    if inv_found != 0:
                        raise ValueError(f"modulus {bin(parsed_modulus)} is not irreducible over F_2")
                    inv_found = candidate
            if inv_found == 0:
                raise ValueError(f"modulus {bin(parsed_modulus)} is not irreducible over F_2")
            inverses.append(inv_found)
        self._inv_table: tuple[int, ...] = tuple(inverses)

    def _raw_mul(self, left_elem: int, right_elem: int) -> int:
        product = 0
        for bit_pos in range(self._degree):
            if (right_elem >> bit_pos) & 1:
                product ^= left_elem << bit_pos
        for high_pos in range(2 * self._degree - 2, self._degree - 1, -1):
            if (product >> high_pos) & 1:
                product ^= self._modulus << (high_pos - self._degree)
        return product

    @property
    def name(self) -> str:
        return self._name

    @property
    def degree(self) -> int:
        return self._degree

    @property
    def modulus(self) -> int:
        return self._modulus

    @property
    def order(self) -> int:
        return self._order

    @property
    def zero(self) -> int:
        return 0

    @property
    def one(self) -> int:
        return 1

    @property
    def generator(self) -> int:
        if self._degree == 1:
            return 1
        return 2

    def elements(self) -> tuple[int, ...]:
        return tuple(range(self._order))

    def is_member(self, elem: object) -> bool:
        return type(elem) is int and 0 <= elem < self._order

    def add(self, left: object, right: object) -> int:
        checked_left = self.require_elem(left, "left")
        checked_right = self.require_elem(right, "right")
        return int(checked_left) ^ int(checked_right)

    def mul(self, left: object, right: object) -> int:
        checked_left = self.require_elem(left, "left")
        checked_right = self.require_elem(right, "right")
        return self._mul_table[int(checked_left)][int(checked_right)]

    def square(self, elem: object) -> int:
        checked = self.require_elem(elem)
        return self._square_table[int(checked)]

    def inv(self, elem: object) -> int:
        checked = self.require_elem(elem)
        if checked == 0:
            raise ValueError(f"Zero has no multiplicative inverse in {self._name}")
        return self._inv_table[int(checked)]

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, BinaryExtensionField):
            return False
        return self._degree == other._degree and self._modulus == other._modulus

    def __hash__(self) -> int:
        return hash(("BinaryExtensionField", self._degree, self._modulus))

    def __repr__(self) -> str:
        return (
            f"BinaryExtensionField(name={self._name!r}, degree={self._degree}, "
            f"modulus={bin(self._modulus)})"
        )


def _require_binary_field(field: object, name: str = "field") -> BinaryExtensionField:
    if not isinstance(field, BinaryExtensionField):
        raise ValueError(f"{name} must be a BinaryExtensionField, got {type(field).__name__}")
    return field


class UnivariatePoly:
    """Immutable exact univariate polynomial over a CharTwoRing."""

    __slots__ = ("_base_ring", "_indeterminate", "_coeffs", "_hash")

    def __init__(
        self,
        base_ring: CharTwoRing,
        coeffs: Sequence[object],
        indeterminate: str = "t",
    ) -> None:
        checked_ring = _require_ring(base_ring, "base_ring")
        if not isinstance(indeterminate, str) or not indeterminate:
            raise ValueError("indeterminate must be a non-empty string")
        raw_coeffs = _require_sequence_tuple(coeffs, "coeffs")
        validated = [checked_ring.require_elem(coeff, "coeff") for coeff in raw_coeffs]
        while validated and checked_ring.is_zero(validated[-1]):
            validated.pop()
        self._base_ring = checked_ring
        self._indeterminate = indeterminate
        self._coeffs: tuple[object, ...] = tuple(validated)
        self._hash = hash(("UnivariatePoly", checked_ring, indeterminate, self._coeffs))

    @property
    def base_ring(self) -> CharTwoRing:
        return self._base_ring

    @property
    def indeterminate(self) -> str:
        return self._indeterminate

    @property
    def coeffs(self) -> tuple[object, ...]:
        return self._coeffs

    @property
    def degree(self) -> int:
        return len(self._coeffs) - 1

    def is_zero(self) -> bool:
        return len(self._coeffs) == 0

    def is_constant(self) -> bool:
        return len(self._coeffs) <= 1

    def leading_coeff(self) -> object:
        if not self._coeffs:
            raise ValueError("Zero polynomial has no leading coefficient")
        return self._coeffs[-1]

    def is_monic(self) -> bool:
        return bool(self._coeffs) and self._coeffs[-1] == self._base_ring.one

    def constant_value(self) -> object:
        if not self._coeffs:
            return self._base_ring.zero
        if len(self._coeffs) == 1:
            return self._coeffs[0]
        raise ValueError("Non-constant polynomial has no scalar constant value")

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, UnivariatePoly):
            return False
        return (
            self._base_ring == other._base_ring
            and self._indeterminate == other._indeterminate
            and self._coeffs == other._coeffs
        )

    def __hash__(self) -> int:
        return self._hash

    def __repr__(self) -> str:
        return (
            f"UnivariatePoly(base_ring={self._base_ring.name!r}, "
            f"indeterminate={self._indeterminate!r}, coeffs={self._coeffs!r})"
        )


class UnivariatePolyRing(CharTwoRing):
    """Exact univariate polynomial ring R[indeterminate] over any CharTwoRing R."""

    def __init__(self, base_ring: CharTwoRing, indeterminate: str = "t") -> None:
        checked_ring = _require_ring(base_ring, "base_ring")
        if not isinstance(indeterminate, str) or not indeterminate:
            raise ValueError("indeterminate must be a non-empty string")
        self._base_ring = checked_ring
        self._indeterminate = indeterminate
        self._name = f"{checked_ring.name}[{indeterminate}]"
        self._zero = UnivariatePoly(checked_ring, (), indeterminate)
        self._one = UnivariatePoly(checked_ring, (checked_ring.one,), indeterminate)
        self._var = UnivariatePoly(checked_ring, (checked_ring.zero, checked_ring.one), indeterminate)

    @property
    def name(self) -> str:
        return self._name

    @property
    def base_ring(self) -> CharTwoRing:
        return self._base_ring

    @property
    def indeterminate(self) -> str:
        return self._indeterminate

    @property
    def zero(self) -> UnivariatePoly:
        return self._zero

    @property
    def one(self) -> UnivariatePoly:
        return self._one

    @property
    def var(self) -> UnivariatePoly:
        return self._var

    def is_member(self, elem: object) -> bool:
        return (
            isinstance(elem, UnivariatePoly)
            and elem.base_ring == self._base_ring
            and elem.indeterminate == self._indeterminate
        )

    def constant(self, elem: object) -> UnivariatePoly:
        checked = self._base_ring.require_elem(elem, "elem")
        if self._base_ring.is_zero(checked):
            return self._zero
        return UnivariatePoly(self._base_ring, (checked,), self._indeterminate)

    def from_coeffs(self, coeffs: Sequence[object]) -> UnivariatePoly:
        return UnivariatePoly(self._base_ring, coeffs, self._indeterminate)

    def add(self, left: object, right: object) -> UnivariatePoly:
        poly_left = self.require_elem(left, "left")
        poly_right = self.require_elem(right, "right")
        left_coeffs = poly_left.coeffs
        right_coeffs = poly_right.coeffs
        max_len = max(len(left_coeffs), len(right_coeffs))
        result: list[object] = []
        for deg_idx in range(max_len):
            left_term = left_coeffs[deg_idx] if deg_idx < len(left_coeffs) else self._base_ring.zero
            right_term = (
                right_coeffs[deg_idx] if deg_idx < len(right_coeffs) else self._base_ring.zero
            )
            result.append(self._base_ring.add(left_term, right_term))
        return UnivariatePoly(self._base_ring, result, self._indeterminate)

    def mul(self, left: object, right: object) -> UnivariatePoly:
        poly_left = self.require_elem(left, "left")
        poly_right = self.require_elem(right, "right")
        left_coeffs = poly_left.coeffs
        right_coeffs = poly_right.coeffs
        if not left_coeffs or not right_coeffs:
            return self._zero
        result: list[object] = [self._base_ring.zero] * (len(left_coeffs) + len(right_coeffs) - 1)
        for left_deg, left_coeff in enumerate(left_coeffs):
            if self._base_ring.is_zero(left_coeff):
                continue
            for right_deg, right_coeff in enumerate(right_coeffs):
                if self._base_ring.is_zero(right_coeff):
                    continue
                term = self._base_ring.mul(left_coeff, right_coeff)
                target_deg = left_deg + right_deg
                result[target_deg] = self._base_ring.add(result[target_deg], term)
        return UnivariatePoly(self._base_ring, result, self._indeterminate)

    def square(self, elem: object) -> UnivariatePoly:
        poly = self.require_elem(elem)
        if poly.is_zero():
            return self._zero
        result: list[object] = [self._base_ring.zero] * (2 * len(poly.coeffs) - 1)
        for deg_idx, coeff in enumerate(poly.coeffs):
            if not self._base_ring.is_zero(coeff):
                result[2 * deg_idx] = self._base_ring.square(coeff)
        return UnivariatePoly(self._base_ring, result, self._indeterminate)

    def evaluate(self, poly: object, point: object) -> object:
        checked_poly = self.require_elem(poly, "poly")
        checked_point = self._base_ring.require_elem(point, "point")
        acc = self._base_ring.zero
        for coeff in reversed(checked_poly.coeffs):
            acc = self._base_ring.add(self._base_ring.mul(acc, checked_point), coeff)
        return acc

    def divmod_poly(self, dividend: object, divisor: object) -> tuple[UnivariatePoly, UnivariatePoly]:
        base_field = _require_field(self._base_ring, "base_ring")
        num_poly = self.require_elem(dividend, "dividend")
        den_poly = self.require_elem(divisor, "divisor")
        if den_poly.is_zero():
            raise ValueError("Polynomial division by zero")
        rem = list(num_poly.coeffs)
        den = den_poly.coeffs
        den_deg = len(den) - 1
        den_lead_inv = base_field.inv(den[-1])
        if len(rem) - 1 < den_deg:
            return self._zero, num_poly
        quot: list[object] = [base_field.zero] * (len(rem) - den_deg)
        while rem and len(rem) - 1 >= den_deg:
            shift = len(rem) - 1 - den_deg
            factor = base_field.mul(rem[-1], den_lead_inv)
            quot[shift] = factor
            for idx, den_coeff in enumerate(den):
                if not base_field.is_zero(den_coeff):
                    rem[shift + idx] = base_field.add(
                        rem[shift + idx], base_field.mul(factor, den_coeff)
                    )
            while rem and base_field.is_zero(rem[-1]):
                rem.pop()
        return (
            UnivariatePoly(base_field, quot, self._indeterminate),
            UnivariatePoly(base_field, rem, self._indeterminate),
        )

    def normalize_monic(self, poly: object) -> UnivariatePoly:
        base_field = _require_field(self._base_ring, "base_ring")
        checked = self.require_elem(poly, "poly")
        if checked.is_zero():
            raise ValueError("Zero polynomial cannot be normalized to monic")
        lead_inv = base_field.inv(checked.leading_coeff())
        scaled = [base_field.mul(coeff, lead_inv) for coeff in checked.coeffs]
        return UnivariatePoly(base_field, scaled, self._indeterminate)

    def gcd_poly(self, left: object, right: object) -> UnivariatePoly:
        _require_field(self._base_ring, "base_ring")
        cur_left = self.require_elem(left, "left")
        cur_right = self.require_elem(right, "right")
        while not cur_right.is_zero():
            _, remainder = self.divmod_poly(cur_left, cur_right)
            cur_left, cur_right = cur_right, remainder
        if cur_left.is_zero():
            return self._zero
        return self.normalize_monic(cur_left)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, UnivariatePolyRing):
            return False
        return (
            self._base_ring == other._base_ring
            and self._indeterminate == other._indeterminate
        )

    def __hash__(self) -> int:
        return hash(("UnivariatePolyRing", self._base_ring, self._indeterminate))

    def __repr__(self) -> str:
        return (
            f"UnivariatePolyRing(base_ring={self._base_ring!r}, "
            f"indeterminate={self._indeterminate!r})"
        )


class RationalFunc:
    """Canonical reduced rational function num/den in K(t) over a CharTwoField K."""

    __slots__ = ("_poly_ring", "_numerator", "_denominator", "_hash")

    def __init__(
        self,
        poly_ring: UnivariatePolyRing,
        numerator: UnivariatePoly,
        denominator: UnivariatePoly | None = None,
    ) -> None:
        if not isinstance(poly_ring, UnivariatePolyRing):
            raise ValueError(
                f"poly_ring must be a UnivariatePolyRing, got {type(poly_ring).__name__}"
            )
        base_field = _require_field(poly_ring.base_ring, "poly_ring.base_ring")
        num_poly = poly_ring.require_elem(numerator, "numerator")
        den_poly = poly_ring.one if denominator is None else poly_ring.require_elem(denominator, "denominator")
        if den_poly.is_zero():
            raise ValueError("RationalFunc denominator cannot be zero")
        if num_poly.is_zero():
            canon_num = poly_ring.zero
            canon_den = poly_ring.one
        else:
            common = poly_ring.gcd_poly(num_poly, den_poly)
            if common.degree > 0:
                reduced_num, rem_num = poly_ring.divmod_poly(num_poly, common)
                reduced_den, rem_den = poly_ring.divmod_poly(den_poly, common)
                if not rem_num.is_zero() or not rem_den.is_zero():
                    raise ValueError("GCD reduction produced a nonzero remainder")
            else:
                reduced_num = num_poly
                reduced_den = den_poly
            lead_inv = base_field.inv(reduced_den.leading_coeff())
            lead_const = poly_ring.constant(lead_inv)
            canon_num = poly_ring.mul(reduced_num, lead_const)
            canon_den = poly_ring.mul(reduced_den, lead_const)
        self._poly_ring = poly_ring
        self._numerator = canon_num
        self._denominator = canon_den
        self._hash = hash(("RationalFunc", poly_ring, canon_num, canon_den))

    @property
    def poly_ring(self) -> UnivariatePolyRing:
        return self._poly_ring

    @property
    def numerator(self) -> UnivariatePoly:
        return self._numerator

    @property
    def denominator(self) -> UnivariatePoly:
        return self._denominator

    def is_zero(self) -> bool:
        return self._numerator.is_zero()

    def is_constant(self) -> bool:
        return self._denominator == self._poly_ring.one and self._numerator.is_constant()

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, RationalFunc):
            return False
        return (
            self._poly_ring == other._poly_ring
            and self._numerator == other._numerator
            and self._denominator == other._denominator
        )

    def __hash__(self) -> int:
        return self._hash

    def __repr__(self) -> str:
        return (
            f"RationalFunc(poly_ring={self._poly_ring.name!r}, "
            f"numerator={self._numerator.coeffs!r}, denominator={self._denominator.coeffs!r})"
        )


class RationalFuncField(CharTwoField):
    """Exact transcendental rational function field K(t) over a CharTwoField K."""

    def __init__(self, poly_ring: UnivariatePolyRing) -> None:
        if not isinstance(poly_ring, UnivariatePolyRing):
            raise ValueError(
                f"poly_ring must be a UnivariatePolyRing, got {type(poly_ring).__name__}"
            )
        _require_field(poly_ring.base_ring, "poly_ring.base_ring")
        self._poly_ring = poly_ring
        self._name = f"{poly_ring.base_ring.name}({poly_ring.indeterminate})"
        self._zero = RationalFunc(poly_ring, poly_ring.zero, poly_ring.one)
        self._one = RationalFunc(poly_ring, poly_ring.one, poly_ring.one)
        self._var = RationalFunc(poly_ring, poly_ring.var, poly_ring.one)

    @property
    def name(self) -> str:
        return self._name

    @property
    def poly_ring(self) -> UnivariatePolyRing:
        return self._poly_ring

    @property
    def base_field(self) -> CharTwoField:
        return _require_field(self._poly_ring.base_ring, "base_field")

    @property
    def zero(self) -> RationalFunc:
        return self._zero

    @property
    def one(self) -> RationalFunc:
        return self._one

    @property
    def var(self) -> RationalFunc:
        return self._var

    def is_member(self, elem: object) -> bool:
        return isinstance(elem, RationalFunc) and elem.poly_ring == self._poly_ring

    def from_poly(self, poly: object) -> RationalFunc:
        checked = self._poly_ring.require_elem(poly, "poly")
        return RationalFunc(self._poly_ring, checked, self._poly_ring.one)

    def from_fraction(self, numerator: object, denominator: object) -> RationalFunc:
        checked_num = self._poly_ring.require_elem(numerator, "numerator")
        checked_den = self._poly_ring.require_elem(denominator, "denominator")
        return RationalFunc(self._poly_ring, checked_num, checked_den)

    def constant(self, elem: object) -> RationalFunc:
        return RationalFunc(self._poly_ring, self._poly_ring.constant(elem), self._poly_ring.one)

    def add(self, left: object, right: object) -> RationalFunc:
        rat_left = self.require_elem(left, "left")
        rat_right = self.require_elem(right, "right")
        num = self._poly_ring.add(
            self._poly_ring.mul(rat_left.numerator, rat_right.denominator),
            self._poly_ring.mul(rat_right.numerator, rat_left.denominator),
        )
        den = self._poly_ring.mul(rat_left.denominator, rat_right.denominator)
        return RationalFunc(self._poly_ring, num, den)

    def mul(self, left: object, right: object) -> RationalFunc:
        rat_left = self.require_elem(left, "left")
        rat_right = self.require_elem(right, "right")
        num = self._poly_ring.mul(rat_left.numerator, rat_right.numerator)
        den = self._poly_ring.mul(rat_left.denominator, rat_right.denominator)
        return RationalFunc(self._poly_ring, num, den)

    def square(self, elem: object) -> RationalFunc:
        rat = self.require_elem(elem)
        return RationalFunc(
            self._poly_ring,
            self._poly_ring.square(rat.numerator),
            self._poly_ring.square(rat.denominator),
        )

    def inv(self, elem: object) -> RationalFunc:
        rat = self.require_elem(elem)
        if rat.is_zero():
            raise ValueError(f"Zero has no multiplicative inverse in {self._name}")
        return RationalFunc(self._poly_ring, rat.denominator, rat.numerator)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, RationalFuncField):
            return False
        return self._poly_ring == other._poly_ring

    def __hash__(self) -> int:
        return hash(("RationalFuncField", self._poly_ring))

    def __repr__(self) -> str:
        return f"RationalFuncField(poly_ring={self._poly_ring!r})"


FIELD_TWO = BinaryExtensionField(name="F_two", degree=1, modulus=0b10)
FIELD_FOUR = BinaryExtensionField(name="F_four", degree=2, modulus=0b111)
FIELD_EIGHT = BinaryExtensionField(name="F_eight", degree=3, modulus=0b1011)

POLY_RING_TWO = UnivariatePolyRing(FIELD_TWO, indeterminate="t")
POLY_RING_FOUR = UnivariatePolyRing(FIELD_FOUR, indeterminate="t")
BIVARIATE_POLY_RING_TWO = UnivariatePolyRing(POLY_RING_TWO, indeterminate="s")
BIVARIATE_POLY_RING_FOUR = UnivariatePolyRing(POLY_RING_FOUR, indeterminate="s")

RAT_FIELD_TWO = RationalFuncField(POLY_RING_TWO)
RAT_FIELD_FOUR = RationalFuncField(POLY_RING_FOUR)


def validate_even_vector(ring: CharTwoRing, vec: object, name: str = "vec") -> tuple[object, ...]:
    """Validate that vec is a non-empty even-length sequence of elements of ring."""
    checked_ring = _require_ring(ring, "ring")
    items = _require_sequence_tuple(vec, name)
    if len(items) < 2 or len(items) % 2 != 0:
        raise ValueError(f"{name} must have positive even length, got length {len(items)}")
    return tuple(checked_ring.require_elem(coord, f"{name}[{idx}]") for idx, coord in enumerate(items))


def add_vectors(
    ring: CharTwoRing, left_vec: object, right_vec: object
) -> tuple[object, ...]:
    """Componentwise vector addition in ring^{2r}."""
    checked_ring = _require_ring(ring, "ring")
    left = validate_even_vector(checked_ring, left_vec, "left_vec")
    right = validate_even_vector(checked_ring, right_vec, "right_vec")
    if len(left) != len(right):
        raise ValueError(
            f"Vector lengths must match, got {len(left)} and {len(right)}"
        )
    return tuple(checked_ring.add(a, b) for a, b in zip(left, right))


def scale_vector(ring: CharTwoRing, scalar: object, vec: object) -> tuple[object, ...]:
    """Scalar multiplication in ring^{2r}."""
    checked_ring = _require_ring(ring, "ring")
    checked_scalar = checked_ring.require_elem(scalar, "scalar")
    coords = validate_even_vector(checked_ring, vec, "vec")
    return tuple(checked_ring.mul(checked_scalar, coord) for coord in coords)


def frobenius_square_vector(ring: CharTwoRing, vec: object) -> tuple[object, ...]:
    """Componentwise Frobenius square v^[2] = (v_0^2, ..., v_{2r-1}^2)."""
    checked_ring = _require_ring(ring, "ring")
    coords = validate_even_vector(checked_ring, vec, "vec")
    return tuple(checked_ring.square(coord) for coord in coords)


def eval_quad_g(ring: CharTwoRing, vec: object, shift_count: int) -> object:
    """Evaluate g_{r,k}(v) = sum_{i < k} (x_i^2 + y_i^2) + sum_{i < r} x_i y_i."""
    checked_ring = _require_ring(ring, "ring")
    coords = validate_even_vector(checked_ring, vec, "vec")
    rank = len(coords) // 2
    _, parsed_shift = _require_rank_and_shift(rank, shift_count)
    acc = checked_ring.zero
    for pair_idx in range(rank):
        x_coord = coords[2 * pair_idx]
        y_coord = coords[2 * pair_idx + 1]
        acc = checked_ring.add(acc, checked_ring.mul(x_coord, y_coord))
        if pair_idx < parsed_shift:
            acc = checked_ring.add(acc, checked_ring.square(x_coord))
            acc = checked_ring.add(acc, checked_ring.square(y_coord))
    return acc


def eval_quad_f(ring: CharTwoRing, vec: object) -> object:
    """Evaluate f_r(v) = g_{r,0}(v) = sum_{i < r} x_i y_i."""
    return eval_quad_g(ring, vec, 0)


def eval_quad_elliptic(ring: CharTwoRing, vec: object) -> object:
    """Evaluate g_r(v) = g_{r,1}(v) = x_0^2 + y_0^2 + sum_{i < r} x_i y_i."""
    return eval_quad_g(ring, vec, 1)


def eval_cubic_h(ring: CharTwoRing, vec: object) -> object:
    """Evaluate h_r(v) = sum_{i < r} x_i y_i (x_i + y_i)."""
    checked_ring = _require_ring(ring, "ring")
    coords = validate_even_vector(checked_ring, vec, "vec")
    rank = len(coords) // 2
    acc = checked_ring.zero
    for pair_idx in range(rank):
        x_coord = coords[2 * pair_idx]
        y_coord = coords[2 * pair_idx + 1]
        prod = checked_ring.mul(x_coord, y_coord)
        pair_sum = checked_ring.add(x_coord, y_coord)
        acc = checked_ring.add(acc, checked_ring.mul(prod, pair_sum))
    return acc


def eval_symplectic(ring: CharTwoRing, left_vec: object, right_vec: object) -> object:
    """Evaluate the standard symplectic form omega(u, v) = sum_i (u_{x,i} v_{y,i} + u_{y,i} v_{x,i})."""
    checked_ring = _require_ring(ring, "ring")
    left = validate_even_vector(checked_ring, left_vec, "left_vec")
    right = validate_even_vector(checked_ring, right_vec, "right_vec")
    if len(left) != len(right):
        raise ValueError(
            f"Vector lengths must match, got {len(left)} and {len(right)}"
        )
    rank = len(left) // 2
    acc = checked_ring.zero
    for pair_idx in range(rank):
        left_x = left[2 * pair_idx]
        left_y = left[2 * pair_idx + 1]
        right_x = right[2 * pair_idx]
        right_y = right[2 * pair_idx + 1]
        acc = checked_ring.add(acc, checked_ring.mul(left_x, right_y))
        acc = checked_ring.add(acc, checked_ring.mul(left_y, right_x))
    return acc


def apply_kao_sun_involution(
    ring: CharTwoRing, vec: object, pair_start: int
) -> tuple[object, ...]:
    """Apply the characteristic-2 linear involution phi_k shifting g_{r,k} <-> g_{r,k+2}.

    On adjacent coordinate pairs pair_start and pair_start + 1, adds their
    four-coordinate sum s = x_left + y_left + x_right + y_right to each of the
    four entries (a symplectic transvection along (1, 1, 1, 1)).
    """
    checked_ring = _require_ring(ring, "ring")
    coords = validate_even_vector(checked_ring, vec, "vec")
    rank = len(coords) // 2
    parsed_start = _require_nonnegative_int(pair_start, "pair_start")
    if rank < 2 or parsed_start > rank - 2:
        raise ValueError(
            f"pair_start must satisfy 0 <= pair_start <= rank - 2, got pair_start={parsed_start}, rank={rank}"
        )
    base_idx = 2 * parsed_start
    x_left = coords[base_idx]
    y_left = coords[base_idx + 1]
    x_right = coords[base_idx + 2]
    y_right = coords[base_idx + 3]
    block_sum = checked_ring.add(
        checked_ring.add(x_left, y_left),
        checked_ring.add(x_right, y_right),
    )
    updated = list(coords)
    updated[base_idx] = checked_ring.add(x_left, block_sum)
    updated[base_idx + 1] = checked_ring.add(y_left, block_sum)
    updated[base_idx + 2] = checked_ring.add(x_right, block_sum)
    updated[base_idx + 3] = checked_ring.add(y_right, block_sum)
    return tuple(updated)


def rref_over_field(
    field: CharTwoField, rows: object
) -> tuple[tuple[tuple[object, ...], ...], tuple[int, ...]]:
    """Compute exact reduced row echelon form over any CharTwoField."""
    checked_field = _require_field(field, "field")
    raw_rows = _require_sequence_tuple(rows, "rows")
    if not raw_rows:
        raise ValueError("rows must be non-empty")
    matrix: list[list[object]] = []
    num_cols: int | None = None
    for row_idx, raw_row in enumerate(raw_rows):
        row_tuple = _require_sequence_tuple(raw_row, f"rows[{row_idx}]")
        if not row_tuple:
            raise ValueError(f"rows[{row_idx}] must be non-empty")
        if num_cols is None:
            num_cols = len(row_tuple)
        elif len(row_tuple) != num_cols:
            raise ValueError(
                f"All rows must have equal length {num_cols}, got {len(row_tuple)} at rows[{row_idx}]"
            )
        matrix.append(
            [
                checked_field.require_elem(entry, f"rows[{row_idx}][{col_idx}]")
                for col_idx, entry in enumerate(row_tuple)
            ]
        )

    col_count = num_cols if num_cols is not None else 0
    pivots: list[int] = []
    pivot_row = 0
    num_rows = len(matrix)
    for col_idx in range(col_count):
        if pivot_row >= num_rows:
            break
        found_row = -1
        for scan_row in range(pivot_row, num_rows):
            if not checked_field.is_zero(matrix[scan_row][col_idx]):
                found_row = scan_row
                break
        if found_row == -1:
            continue
        if found_row != pivot_row:
            matrix[pivot_row], matrix[found_row] = matrix[found_row], matrix[pivot_row]
        piv_inv = checked_field.inv(matrix[pivot_row][col_idx])
        matrix[pivot_row] = [checked_field.mul(entry, piv_inv) for entry in matrix[pivot_row]]
        for other_row in range(num_rows):
            if other_row == pivot_row:
                continue
            factor = matrix[other_row][col_idx]
            if checked_field.is_zero(factor):
                continue
            matrix[other_row] = [
                checked_field.add(
                    matrix[other_row][target_col],
                    checked_field.mul(factor, matrix[pivot_row][target_col]),
                )
                for target_col in range(col_count)
            ]
        pivots.append(col_idx)
        pivot_row += 1

    nonzero_rows = tuple(tuple(row) for row in matrix[:pivot_row])
    return nonzero_rows, tuple(pivots)


def is_vector_in_row_span(
    field: CharTwoField,
    rref_rows: object,
    pivot_cols: object,
    target_vec: object,
) -> bool:
    """Check whether target_vec lies in the F-linear span of a validated RREF basis."""
    checked_field = _require_field(field, "field")
    rows_tuple = _require_sequence_tuple(rref_rows, "rref_rows")
    pivots_raw = _require_sequence_tuple(pivot_cols, "pivot_cols")
    target = _require_sequence_tuple(target_vec, "target_vec")
    if not target:
        raise ValueError("target_vec must be non-empty")
    checked_target = tuple(
        checked_field.require_elem(entry, f"target_vec[{idx}]") for idx, entry in enumerate(target)
    )
    if len(rows_tuple) != len(pivots_raw):
        raise ValueError("rref_rows and pivot_cols must have matching lengths")
    num_cols = len(checked_target)
    validated_rows: list[tuple[object, ...]] = []
    validated_pivots: list[int] = []
    prev_piv = -1
    for idx, (row_obj, piv_obj) in enumerate(zip(rows_tuple, pivots_raw)):
        row_seq = _require_sequence_tuple(row_obj, f"rref_rows[{idx}]")
        if len(row_seq) != num_cols:
            raise ValueError(f"rref_rows[{idx}] length {len(row_seq)} != target length {num_cols}")
        checked_row = tuple(
            checked_field.require_elem(entry, f"rref_rows[{idx}][{col}]")
            for col, entry in enumerate(row_seq)
        )
        piv = _require_nonnegative_int(piv_obj, f"pivot_cols[{idx}]")
        if piv >= num_cols:
            raise ValueError(f"pivot_cols[{idx}]={piv} out of range for dimension {num_cols}")
        if piv <= prev_piv:
            raise ValueError(f"pivot_cols must be strictly increasing, got {piv} after {prev_piv}")
        if checked_row[piv] != checked_field.one:
            raise ValueError(f"rref_rows[{idx}] does not have leading pivot 1 at column {piv}")
        for col_before in range(piv):
            if not checked_field.is_zero(checked_row[col_before]):
                raise ValueError(
                    f"rref_rows[{idx}] has nonzero entry before pivot column {piv} at column {col_before}"
                )
        prev_piv = piv
        validated_rows.append(checked_row)
        validated_pivots.append(piv)

    for row_idx, checked_row in enumerate(validated_rows):
        for other_idx, other_piv in enumerate(validated_pivots):
            if other_idx != row_idx and not checked_field.is_zero(checked_row[other_piv]):
                raise ValueError(
                    f"rref_rows[{row_idx}] is not reduced at pivot column {other_piv}"
                )

    reconstructed = [checked_field.zero] * num_cols
    for row_vec, piv in zip(validated_rows, validated_pivots):
        coeff = checked_target[piv]
        if checked_field.is_zero(coeff):
            continue
        for col_idx in range(num_cols):
            reconstructed[col_idx] = checked_field.add(
                reconstructed[col_idx], checked_field.mul(coeff, row_vec[col_idx])
            )
    return tuple(reconstructed) == checked_target


def is_rref_defined_over_prime_subfield(field: CharTwoField, rref_rows: object) -> bool:
    """Return True iff every entry of rref_rows lies in the prime subfield F_2."""
    checked_field = _require_field(field, "field")
    rows_tuple = _require_sequence_tuple(rref_rows, "rref_rows")
    validated_entries: list[object] = []
    for row_idx, row_obj in enumerate(rows_tuple):
        row_seq = _require_sequence_tuple(row_obj, f"rref_rows[{row_idx}]")
        for col_idx, entry in enumerate(row_seq):
            validated_entries.append(
                checked_field.require_elem(entry, f"rref_rows[{row_idx}][{col_idx}]")
            )
    return all(checked_field.is_prime_subfield_elem(entry) for entry in validated_entries)


def hyperbolic_subspace_basis(
    field: CharTwoField, rank: int
) -> tuple[tuple[object, ...], ...]:
    """Return the canonical RREF basis of L_hyp = {x_i = 0} subset F^{2r}."""
    checked_field = _require_field(field, "field")
    parsed_rank = _require_positive_int(rank, "rank")
    dim = 2 * parsed_rank
    rows: list[tuple[object, ...]] = []
    for pair_idx in range(parsed_rank):
        row = [checked_field.zero] * dim
        row[2 * pair_idx + 1] = checked_field.one
        rows.append(tuple(row))
    return tuple(rows)


def monic_irreducibles_degree_two(order: int) -> int:
    """Exact count I_q(2) = (q^2 - q) / 2 of monic irreducible quadratics over F_q."""
    parsed_order = _require_exact_int(order, "order")
    if parsed_order < 2:
        raise ValueError(f"order must be >= 2, got {parsed_order}")
    numer = parsed_order * parsed_order - parsed_order
    if numer % 2 != 0:
        raise ValueError(f"q^2 - q is not divisible by 2 for order={parsed_order}")
    return numer // 2


def monic_irreducibles_degree_three(order: int) -> int:
    """Exact count I_q(3) = (q^3 - q) / 3 of monic irreducible cubics over F_q."""
    parsed_order = _require_exact_int(order, "order")
    if parsed_order < 2:
        raise ValueError(f"order must be >= 2, got {parsed_order}")
    numer = parsed_order * parsed_order * parsed_order - parsed_order
    if numer % 3 != 0:
        raise ValueError(f"q^3 - q is not divisible by 3 for order={parsed_order}")
    return numer // 3


def binom_choose_three(order: int) -> int:
    """Exact binomial coefficient C(q, 3) = q(q - 1)(q - 2) / 6."""
    parsed_order = _require_nonnegative_int(order, "order")
    numer = parsed_order * (parsed_order - 1) * (parsed_order - 2)
    if numer % 6 != 0:
        raise ValueError(f"q(q-1)(q-2) is not divisible by 6 for order={parsed_order}")
    return numer // 6


def kao_sun_theorem_a_count(extension_degree: int, rank: int, shift_count: int) -> int:
    """Exact Kao-Sun Theorem A formula for |V_{F_q}(g_{r,k}, h_r)| with q = 2^n."""
    parsed_ext = _require_positive_int(extension_degree, "extension_degree")
    parsed_rank, parsed_shift = _require_rank_and_shift(rank, shift_count)
    order = 1 << parsed_ext
    deg_two_irreds = monic_irreducibles_degree_two(order)
    deg_three_irreds = monic_irreducibles_degree_three(order)
    choose_three = binom_choose_three(order)
    if deg_three_irreds % order != 0:
        raise ValueError(f"I_q(3) not divisible by q={order}")
    if choose_three % order != 0:
        raise ValueError(f"C(q, 3) not divisible by q={order}")
    sign_ext_shift = -1 if ((parsed_ext * parsed_shift) & 1) else 1
    sign_shift = -1 if (parsed_shift & 1) else 1
    inner = (order**parsed_rank) + sign_ext_shift * (
        (order - 1)
        + (deg_three_irreds // order)
        + (1 << parsed_rank) * sign_shift * deg_two_irreds
        + (1 << (2 * parsed_rank)) * (choose_three // order)
    )
    numer = (order**parsed_rank) * inner
    denom = order * order
    if numer % denom != 0:
        raise ValueError(
            f"Kao-Sun Theorem A numerator not divisible by q^2 for n={parsed_ext}, r={parsed_rank}, k={parsed_shift}"
        )
    return numer // denom


def field_two_expected_count(rank: int, shift_count: int) -> int:
    """Exact F_2 zero count: 2^{2r-1} + 2^{r-1} for even k, 2^{2r-1} - 2^{r-1} for odd k."""
    parsed_rank, parsed_shift = _require_rank_and_shift(rank, shift_count)
    base = 1 << (2 * parsed_rank - 1)
    offset = 1 << (parsed_rank - 1)
    return base + offset if (parsed_shift & 1) == 0 else base - offset


def expected_hyperbolic_isotropic_subspace_count(rank: int) -> int:
    """Exact count prod_{j=0}^{r-1} (2^j + 1) of r-dimensional F_2-subspaces in V_{F_2}(f_r)."""
    parsed_rank = _require_positive_int(rank, "rank")
    total = 1
    for step in range(parsed_rank):
        total *= (1 << step) + 1
    return total


def count_variety_points_exhaustive(
    field: BinaryExtensionField, rank: int, shift_count: int
) -> tuple[int, int, int]:
    """Exhaustively count zeros of (g_{r,k}, h_r), g_{r,k}, and h_r over field^{2r}.

    Returns (common_zero_count, quad_zero_count, cubic_zero_count).
    """
    checked_field = _require_binary_field(field, "field")
    parsed_rank, parsed_shift = _require_rank_and_shift(rank, shift_count)
    order = checked_field.order
    mul_table = checked_field._mul_table
    square_table = checked_field._square_table

    # Precompute per-pair values (quad_hyper, quad_elliptic, cubic) for all q^2 pairs (x, y).
    pair_hyper: list[tuple[int, int]] = []
    pair_elliptic: list[tuple[int, int]] = []
    for x_coord in range(order):
        x_sq = square_table[x_coord]
        mul_x = mul_table[x_coord]
        for y_coord in range(order):
            xy = mul_x[y_coord]
            cubic = mul_table[xy][x_coord ^ y_coord]
            pair_hyper.append((xy, cubic))
            pair_elliptic.append((xy ^ x_sq ^ square_table[y_coord], cubic))

    pair_choices = [
        pair_elliptic if pair_idx < parsed_shift else pair_hyper
        for pair_idx in range(parsed_rank)
    ]

    common_count = 0
    quad_count = 0
    cubic_count = 0
    for combo in itertools.product(*pair_choices):
        quad_acc = 0
        cubic_acc = 0
        for quad_val, cubic_val in combo:
            quad_acc ^= quad_val
            cubic_acc ^= cubic_val
        if quad_acc == 0:
            quad_count += 1
        if cubic_acc == 0:
            cubic_count += 1
        if quad_acc == 0 and cubic_acc == 0:
            common_count += 1
    return common_count, quad_count, cubic_count


def count_variety_points_by_pair_stratification(
    field: BinaryExtensionField, rank: int, shift_count: int
) -> int:
    """Count |V_{F_q}(g_{r,k}, h_r)| via exact 2D fiber stratification over F_q^2."""
    checked_field = _require_binary_field(field, "field")
    parsed_rank, parsed_shift = _require_rank_and_shift(rank, shift_count)
    order = checked_field.order
    mul_table = checked_field._mul_table
    square_table = checked_field._square_table

    hyper_hist: dict[tuple[int, int], int] = {}
    elliptic_hist: dict[tuple[int, int], int] = {}
    for x_coord in range(order):
        x_sq = square_table[x_coord]
        mul_x = mul_table[x_coord]
        for y_coord in range(order):
            xy = mul_x[y_coord]
            cubic = mul_table[xy][x_coord ^ y_coord]
            hyper_key = (xy, cubic)
            elliptic_key = (xy ^ x_sq ^ square_table[y_coord], cubic)
            hyper_hist[hyper_key] = hyper_hist.get(hyper_key, 0) + 1
            elliptic_hist[elliptic_key] = elliptic_hist.get(elliptic_key, 0) + 1

    dist: dict[tuple[int, int], int] = {(0, 0): 1}
    for pair_idx in range(parsed_rank):
        step_hist = elliptic_hist if pair_idx < parsed_shift else hyper_hist
        next_dist: dict[tuple[int, int], int] = {}
        for (cur_quad, cur_cubic), cur_mult in dist.items():
            for (add_quad, add_cubic), add_mult in step_hist.items():
                next_key = (cur_quad ^ add_quad, cur_cubic ^ add_cubic)
                next_dist[next_key] = next_dist.get(next_key, 0) + cur_mult * add_mult
        dist = next_dist
    return dist.get((0, 0), 0)


def verify_subspace_in_variety_exhaustive(
    field: BinaryExtensionField, basis_rows: object, shift_count: int
) -> int:
    """Verify basis_rows has rank r and every point of its F_q-span lies in V(g_{r,k}, h_r)."""
    checked_field = _require_binary_field(field, "field")
    rref_rows, pivot_cols = rref_over_field(checked_field, basis_rows)
    if not rref_rows:
        raise ValueError("basis_rows spans the zero subspace (rank 0)")
    num_cols = len(rref_rows[0])
    if num_cols < 2 or num_cols % 2 != 0:
        raise ValueError(f"Ambient dimension must be positive and even, got {num_cols}")
    rank = num_cols // 2
    _, parsed_shift = _require_rank_and_shift(rank, shift_count)
    if len(pivot_cols) != rank:
        raise ValueError(
            f"Expected an r-dimensional subspace with r={rank}, got dimension {len(pivot_cols)}"
        )

    checked_count = 0
    for coeffs in itertools.product(checked_field.elements(), repeat=rank):
        vec = [checked_field.zero] * num_cols
        for coeff, row in zip(coeffs, rref_rows):
            if coeff == 0:
                continue
            for col_idx in range(num_cols):
                vec[col_idx] ^= checked_field._mul_table[coeff][int(row[col_idx])]
        vec_tuple = tuple(vec)
        if eval_quad_g(checked_field, vec_tuple, parsed_shift) != 0:
            raise ValueError(
                f"Subspace vector {vec_tuple} fails g_{{r,k}} = 0 for r={rank}, k={parsed_shift}"
            )
        if eval_cubic_h(checked_field, vec_tuple) != 0:
            raise ValueError(
                f"Subspace vector {vec_tuple} fails h_r = 0 for r={rank}, k={parsed_shift}"
            )
        checked_count += 1
    return checked_count


def enumerate_maximal_subspaces_in_variety(
    field: BinaryExtensionField, rank: int, shift_count: int
) -> tuple[tuple[tuple[int, ...], ...], ...]:
    """Exhaustively find all r-dimensional F_q-subspaces inside V_{F_q}(g_{r,k}, h_r).

    Uses ONLY the unique RREF basis characterization and direct membership of
    every span vector in the precomputed variety set (zero theoretical shortcuts).
    """
    checked_field = _require_binary_field(field, "field")
    parsed_rank, parsed_shift = _require_rank_and_shift(rank, shift_count)
    dim = 2 * parsed_rank
    order = checked_field.order
    mul_table = checked_field._mul_table
    square_table = checked_field._square_table

    variety_points: set[tuple[int, ...]] = set()
    normalized_by_pivot: list[list[tuple[int, ...]]] = [[] for _ in range(dim)]

    for vec in itertools.product(range(order), repeat=dim):
        quad_acc = 0
        cubic_acc = 0
        for pair_idx in range(parsed_rank):
            x_coord = vec[2 * pair_idx]
            y_coord = vec[2 * pair_idx + 1]
            xy = mul_table[x_coord][y_coord]
            quad_acc ^= xy
            if pair_idx < parsed_shift:
                quad_acc ^= square_table[x_coord] ^ square_table[y_coord]
            cubic_acc ^= mul_table[xy][x_coord ^ y_coord]
        if quad_acc == 0 and cubic_acc == 0:
            variety_points.add(vec)
            for col_idx, entry in enumerate(vec):
                if entry != 0:
                    if entry == 1:
                        normalized_by_pivot[col_idx].append(vec)
                    break

    nonzero_scalars = tuple(range(1, order))
    zero_vec = (0,) * dim
    found_bases: list[tuple[tuple[int, ...], ...]] = []

    def backtrack(
        depth: int,
        min_pivot: int,
        basis_so_far: list[tuple[int, ...]],
        span_so_far: list[tuple[int, ...]],
    ) -> None:
        if depth == parsed_rank:
            found_bases.append(tuple(basis_so_far))
            return
        max_pivot = dim - (parsed_rank - depth)
        for pivot_col in range(min_pivot, max_pivot + 1):
            if any(prev_row[pivot_col] != 0 for prev_row in basis_so_far):
                continue
            for candidate in normalized_by_pivot[pivot_col]:
                scaled_cands = tuple(
                    tuple(mul_table[scalar][entry] for entry in candidate)
                    for scalar in nonzero_scalars
                )
                valid = True
                expanded_span = list(span_so_far)
                for span_vec in span_so_far:
                    for scaled in scaled_cands:
                        summed = tuple(
                            left_entry ^ right_entry
                            for left_entry, right_entry in zip(span_vec, scaled)
                        )
                        if summed not in variety_points:
                            valid = False
                            break
                        expanded_span.append(summed)
                    if not valid:
                        break
                if valid:
                    basis_so_far.append(candidate)
                    backtrack(depth + 1, pivot_col + 1, basis_so_far, expanded_span)
                    basis_so_far.pop()

    backtrack(0, 0, [], [zero_vec])
    return tuple(found_bases)


def _check_equal(actual: object, expected: object, context: str) -> None:
    if actual != expected:
        raise ValueError(f"{context}: expected {expected!r}, got {actual!r}")


def verify_field_two_zero_counts() -> dict[str, object]:
    """Claim 1: Exhaustive F_2 zero counts for r in {1, 2, 3, 4} and all 0 <= k <= r."""
    records: dict[tuple[int, int], int] = {}
    for rank in (1, 2, 3, 4):
        ambient_size = 1 << (2 * rank)
        for shift_count in range(rank + 1):
            common_cnt, quad_cnt, cubic_cnt = count_variety_points_exhaustive(
                FIELD_TWO, rank, shift_count
            )
            expected = field_two_expected_count(rank, shift_count)
            ks_expected = kao_sun_theorem_a_count(1, rank, shift_count)
            _check_equal(
                cubic_cnt,
                ambient_size,
                f"F_2 h_r identical vanishing failed for r={rank}, k={shift_count}",
            )
            _check_equal(
                common_cnt,
                quad_cnt,
                f"F_2 |V(g_{{r,k}}, h_r)| != |V(g_{{r,k}})| for r={rank}, k={shift_count}",
            )
            _check_equal(
                common_cnt,
                expected,
                f"F_2 count parity formula mismatch for r={rank}, k={shift_count}",
            )
            _check_equal(
                common_cnt,
                ks_expected,
                f"F_2 Kao-Sun Theorem A mismatch for r={rank}, k={shift_count}",
            )
            records[(rank, shift_count)] = common_cnt
    return {
        "checked_pairs": len(records),
        "counts": records,
    }


def verify_kao_sun_theorem_a_counts() -> dict[str, object]:
    """Claim 2: Cross-check Kao-Sun Theorem A over F_2, F_4, and F_8."""
    exhaustive_specs: tuple[tuple[BinaryExtensionField, tuple[int, ...]], ...] = (
        (FIELD_TWO, (1, 2, 3, 4)),
        (FIELD_FOUR, (1, 2, 3)),
        (FIELD_EIGHT, (1, 2)),
    )
    exhaustive_counts: dict[tuple[str, int, int], int] = {}
    for field, ranks in exhaustive_specs:
        for rank in ranks:
            for shift_count in range(rank + 1):
                direct_cnt, _, _ = count_variety_points_exhaustive(field, rank, shift_count)
                strat_cnt = count_variety_points_by_pair_stratification(field, rank, shift_count)
                formula_cnt = kao_sun_theorem_a_count(field.degree, rank, shift_count)
                _check_equal(
                    direct_cnt,
                    formula_cnt,
                    f"Exhaustive vs Kao-Sun Theorem A mismatch on {field.name}, r={rank}, k={shift_count}",
                )
                _check_equal(
                    strat_cnt,
                    formula_cnt,
                    f"Stratification vs Kao-Sun Theorem A mismatch on {field.name}, r={rank}, k={shift_count}",
                )
                exhaustive_counts[(field.name, rank, shift_count)] = direct_cnt

            even_cnt = exhaustive_counts[(field.name, rank, 0)]
            odd_cnt = exhaustive_counts[(field.name, rank, 1)]
            if even_cnt == odd_cnt:
                raise ValueError(
                    f"Expected |V(f_r, h_r)| != |V(g_r, h_r)| on {field.name}, r={rank}, both={even_cnt}"
                )
            for shift_count in range(rank + 1):
                parity_target = even_cnt if (shift_count & 1) == 0 else odd_cnt
                _check_equal(
                    exhaustive_counts[(field.name, rank, shift_count)],
                    parity_target,
                    f"Parity invariance failed on {field.name}, r={rank}, k={shift_count}",
                )

    extended_specs: tuple[tuple[BinaryExtensionField, int], ...] = (
        (FIELD_FOUR, 4),
        (FIELD_EIGHT, 3),
    )
    stratified_counts: dict[tuple[str, int, int], int] = {}
    for field, rank in extended_specs:
        for shift_count in range(rank + 1):
            strat_cnt = count_variety_points_by_pair_stratification(field, rank, shift_count)
            formula_cnt = kao_sun_theorem_a_count(field.degree, rank, shift_count)
            _check_equal(
                strat_cnt,
                formula_cnt,
                f"Extended stratification vs Kao-Sun Theorem A mismatch on {field.name}, r={rank}, k={shift_count}",
            )
            stratified_counts[(field.name, rank, shift_count)] = strat_cnt

    return {
        "exhaustive_cases": len(exhaustive_counts),
        "exhaustive_counts": exhaustive_counts,
        "extended_stratified_cases": len(stratified_counts),
        "extended_stratified_counts": stratified_counts,
    }


def _verify_all_subspaces_descend_to_field_two(
    field: BinaryExtensionField,
    subspaces: tuple[tuple[tuple[int, ...], ...], ...],
    rank: int,
    label: str,
) -> None:
    """Verify every enumerated r-dimensional subspace is Lagrangian, Frobenius-closed, and F_2-defined."""
    for sub_idx, basis in enumerate(subspaces):
        rref_rows, pivot_cols = rref_over_field(field, basis)
        _check_equal(
            len(pivot_cols),
            rank,
            f"{label}[{sub_idx}] rank mismatch",
        )
        _check_equal(
            rref_rows,
            basis,
            f"{label}[{sub_idx}] basis is not canonical RREF",
        )
        for left_row in basis:
            for right_row in basis:
                _check_equal(
                    eval_symplectic(field, left_row, right_row),
                    field.zero,
                    f"{label}[{sub_idx}] failed symplectic isotropy",
                )
            frob_vec = frobenius_square_vector(field, left_row)
            if not is_vector_in_row_span(field, rref_rows, pivot_cols, frob_vec):
                raise ValueError(f"{label}[{sub_idx}] failed Frobenius closure")
        if not is_rref_defined_over_prime_subfield(field, rref_rows):
            raise ValueError(f"{label}[{sub_idx}] RREF basis failed F_2 Frobenius descent")


def verify_field_four_subspace_obstruction() -> dict[str, object]:
    """Claim 3: Exhaustive r-dimensional subspace obstruction over F_4 for r in {1, 2, 3}."""
    alpha = FIELD_FOUR.generator
    elliptic_counts: dict[int, int] = {}
    hyperbolic_counts: dict[int, int] = {}
    field_two_hyperbolic_counts: dict[int, int] = {}
    field_two_elliptic_counts: dict[int, int] = {}

    for rank in (1, 2, 3):
        hyp_basis = hyperbolic_subspace_basis(FIELD_FOUR, rank)
        checked_span = verify_subspace_in_variety_exhaustive(FIELD_FOUR, hyp_basis, 0)
        _check_equal(
            checked_span,
            FIELD_FOUR.order**rank,
            f"L_hyp span cardinality mismatch on F_4, r={rank}",
        )

        # Negative control: L_quad = {(alpha*y_0, y_0, 0, y_1, ...)} lies in V_{F_4}(g_r) but fails h_r.
        quad_basis: list[tuple[int, ...]] = []
        for pair_idx in range(rank):
            row = [0] * (2 * rank)
            if pair_idx == 0:
                row[0] = alpha
                row[1] = 1
            else:
                row[2 * pair_idx + 1] = 1
            quad_basis.append(tuple(row))
        for coeffs in itertools.product(FIELD_FOUR.elements(), repeat=rank):
            vec = [0] * (2 * rank)
            for coeff, row in zip(coeffs, quad_basis):
                if coeff == 0:
                    continue
                for col_idx in range(2 * rank):
                    vec[col_idx] ^= FIELD_FOUR.mul(coeff, row[col_idx])
            _check_equal(
                eval_quad_elliptic(FIELD_FOUR, tuple(vec)),
                0,
                f"Negative control L_quad must satisfy g_r = 0 for r={rank}",
            )
        if eval_cubic_h(FIELD_FOUR, quad_basis[0]) == 0:
            raise ValueError(f"Negative control L_quad unexpectedly vanished on h_r for r={rank}")

        elliptic_subs = enumerate_maximal_subspaces_in_variety(FIELD_FOUR, rank, 1)
        _check_equal(
            len(elliptic_subs),
            0,
            f"Expected zero r-dimensional F_4-subspaces in V(g_r, h_r) for r={rank}",
        )
        elliptic_counts[rank] = len(elliptic_subs)

        hyper_subs = enumerate_maximal_subspaces_in_variety(FIELD_FOUR, rank, 0)
        expected_hyp_cnt = expected_hyperbolic_isotropic_subspace_count(rank)
        _check_equal(
            len(hyper_subs),
            expected_hyp_cnt,
            f"Expected {expected_hyp_cnt} r-dimensional F_4-subspaces in V(f_r, h_r) for r={rank}",
        )
        _verify_all_subspaces_descend_to_field_two(
            FIELD_FOUR, hyper_subs, rank, f"V_F4(f_{rank}, h_{rank})"
        )
        hyperbolic_counts[rank] = len(hyper_subs)

        f_two_hyper = enumerate_maximal_subspaces_in_variety(FIELD_TWO, rank, 0)
        f_two_elliptic = enumerate_maximal_subspaces_in_variety(FIELD_TWO, rank, 1)
        _check_equal(
            set(hyper_subs),
            set(f_two_hyper),
            f"F_4-subspaces of V(f_r, h_r) must exactly match F_2-subspaces of V(f_r) for r={rank}",
        )
        _check_equal(
            len(f_two_elliptic),
            0,
            f"Expected zero r-dimensional F_2-subspaces in V(g_r) for r={rank}",
        )
        field_two_hyperbolic_counts[rank] = len(f_two_hyper)
        field_two_elliptic_counts[rank] = len(f_two_elliptic)

    shift_two_subs = enumerate_maximal_subspaces_in_variety(FIELD_FOUR, 2, 2)
    _check_equal(
        len(shift_two_subs),
        expected_hyperbolic_isotropic_subspace_count(2),
        "Expected 6 2-dimensional F_4-subspaces in V(g_{2,2}, h_2)",
    )
    _verify_all_subspaces_descend_to_field_two(
        FIELD_FOUR, shift_two_subs, 2, "V_F4(g_two_two, h_two)"
    )

    return {
        "field_four_elliptic_subspace_counts": elliptic_counts,
        "field_four_hyperbolic_subspace_counts": hyperbolic_counts,
        "field_two_hyperbolic_subspace_counts": field_two_hyperbolic_counts,
        "field_two_elliptic_subspace_counts": field_two_elliptic_counts,
        "field_four_rank_two_shift_two_count": len(shift_two_subs),
    }


def _build_generic_poly_vector(
    poly_ring: UnivariatePolyRing, rank: int, salt: int
) -> tuple[UnivariatePoly, ...]:
    """Build deterministic transcendental vectors with distinct degrees and base-field coefficients."""
    base_field = _require_binary_field(poly_ring.base_ring, "base_ring")
    order = base_field.order
    coords: list[UnivariatePoly] = []
    for coord_idx in range(2 * rank):
        const_term = (coord_idx + salt + 1) % order
        lin_term = (2 * coord_idx + salt + 1) % order
        if lin_term == 0:
            lin_term = 1
        quad_term = (coord_idx + 2 * salt + 1) % order
        if quad_term == 0:
            quad_term = base_field.generator
        high_deg = 3 + ((coord_idx + salt) % 3)
        coeffs = [0] * (high_deg + 1)
        coeffs[0] = const_term
        coeffs[1] = lin_term
        coeffs[2] = quad_term
        coeffs[high_deg] = 1 if (coord_idx + salt) % 2 == 0 else base_field.generator
        coords.append(poly_ring.from_coeffs(coeffs))
    return tuple(coords)


def _embed_poly_vector_in_bivariate(
    bivariate_ring: UnivariatePolyRing, vec: tuple[UnivariatePoly, ...]
) -> tuple[UnivariatePoly, ...]:
    """Embed a vector over R[t] into R[t][s] as constant polynomials in s."""
    return tuple(bivariate_ring.constant(entry) for entry in vec)


def _verify_cubic_expansion_in_bivariate_ring(
    poly_ring: UnivariatePolyRing,
    bivariate_ring: UnivariatePolyRing,
    vec_u: tuple[UnivariatePoly, ...],
    vec_v: tuple[UnivariatePoly, ...],
    label: str,
) -> None:
    """Verify h_r(u + s*v) = h_r(u) + s*omega(u^[2], v) + s^2*omega(v^[2], u) + s^3*h_r(v) in K[t][s]."""
    u_const = _embed_poly_vector_in_bivariate(bivariate_ring, vec_u)
    v_const = _embed_poly_vector_in_bivariate(bivariate_ring, vec_v)
    s_var = bivariate_ring.var
    shifted = add_vectors(bivariate_ring, u_const, scale_vector(bivariate_ring, s_var, v_const))
    lhs = eval_cubic_h(bivariate_ring, shifted)

    h_u = eval_cubic_h(poly_ring, vec_u)
    h_v = eval_cubic_h(poly_ring, vec_v)
    u_sq = frobenius_square_vector(poly_ring, vec_u)
    v_sq = frobenius_square_vector(poly_ring, vec_v)
    omega_u_sq_v = eval_symplectic(poly_ring, u_sq, vec_v)
    omega_v_sq_u = eval_symplectic(poly_ring, v_sq, vec_u)
    rhs = bivariate_ring.from_coeffs((h_u, omega_u_sq_v, omega_v_sq_u, h_v))
    _check_equal(lhs, rhs, f"Symbolic cubic expansion mismatch in {bivariate_ring.name} ({label})")


def _non_diagonal_prime_isotropic_basis(
    field: CharTwoField, rank: int
) -> tuple[tuple[object, ...], ...]:
    """Build an explicit F_2-defined r-dimensional isotropic basis inside V_F(f_r, h_r)."""
    if rank == 1:
        bit_rows: tuple[tuple[int, ...], ...] = ((0, 1),)
    elif rank == 2:
        bit_rows = (
            (1, 0, 1, 0),
            (0, 1, 0, 1),
        )
    elif rank == 3:
        bit_rows = (
            (1, 0, 1, 0, 1, 0),
            (0, 1, 0, 0, 0, 1),
            (0, 0, 0, 1, 0, 1),
        )
    else:
        raise ValueError(f"Unsupported test rank {rank}")
    return tuple(
        tuple(field.from_bit(bit) for bit in row)
        for row in bit_rows
    )


def _invertible_transcendental_scrambler(
    rat_field: RationalFuncField, rank: int
) -> tuple[tuple[RationalFunc, ...], ...]:
    """Build an invertible r x r matrix over K(t) with genuinely transcendental entries."""
    poly_ring = rat_field.poly_ring
    base_field = _require_binary_field(poly_ring.base_ring, "base_field")
    gen = base_field.generator
    t_poly = poly_ring.var
    t_plus_one = poly_ring.from_coeffs((1, 1))
    t_sq_plus_gen = poly_ring.from_coeffs((gen, 0, 1))
    t_sq_plus_t_plus_one = poly_ring.from_coeffs((1, 1, 1))

    entry_t = rat_field.from_poly(t_poly)
    entry_t_sq_gen = rat_field.from_poly(t_sq_plus_gen)
    entry_frac = rat_field.from_fraction(t_plus_one, t_sq_plus_t_plus_one)
    entry_t_plus_gen = rat_field.from_poly(poly_ring.from_coeffs((gen, 1)))
    entry_frac_alt = rat_field.from_fraction(t_sq_plus_gen, t_plus_one)

    if rank == 1:
        return ((entry_frac_alt,),)
    if rank == 2:
        # Upper-triangular product with non-zero lower entry: det = t*(t^2+gen) + (t+1)/(t^2+t+1)*(t+gen) != 0.
        return (
            (entry_t, entry_t_sq_gen),
            (entry_frac, entry_t_plus_gen),
        )
    if rank == 3:
        return (
            (entry_t, entry_t_sq_gen, entry_frac),
            (entry_t_plus_gen, entry_frac_alt, entry_t),
            (entry_frac, rat_field.one, entry_t_sq_gen),
        )
    raise ValueError(f"Unsupported scrambler rank {rank}")


def _verify_transcendental_frobenius_descent(
    rat_field: RationalFuncField, rank: int
) -> tuple[tuple[RationalFunc, ...], ...]:
    """Scramble an F_2-defined subspace by M in GL_r(K(t)) and verify Frobenius descent."""
    prime_basis = _non_diagonal_prime_isotropic_basis(rat_field, rank)
    expected_rref, expected_pivots = rref_over_field(rat_field, prime_basis)
    _check_equal(len(expected_pivots), rank, f"Prime basis rank mismatch for r={rank}")

    scrambler = _invertible_transcendental_scrambler(rat_field, rank)
    dim = 2 * rank
    scrambled_basis: list[tuple[RationalFunc, ...]] = []
    for row_idx in range(rank):
        combined = [rat_field.zero] * dim
        for src_idx in range(rank):
            weight = scrambler[row_idx][src_idx]
            src_vec = prime_basis[src_idx]
            for col_idx in range(dim):
                combined[col_idx] = rat_field.add(
                    combined[col_idx], rat_field.mul(weight, src_vec[col_idx])
                )
        scrambled_basis.append(tuple(combined))

    if is_rref_defined_over_prime_subfield(rat_field, scrambled_basis):
        raise ValueError(
            f"Scrambled basis over {rat_field.name} at r={rank} must contain transcendental entries"
        )
    if not any(not entry.is_constant() for row in scrambled_basis for entry in row):
        raise ValueError(
            f"Scrambled basis over {rat_field.name} at r={rank} lacks non-constant rational functions"
        )

    t_elem = rat_field.var
    poly_ring = rat_field.poly_ring
    base_field = _require_binary_field(poly_ring.base_ring, "base_field")
    alt_scalar = rat_field.from_poly(poly_ring.from_coeffs((base_field.generator, 0, 1)))

    for left_vec in scrambled_basis:
        _check_equal(
            eval_quad_f(rat_field, left_vec),
            rat_field.zero,
            f"Scrambled basis vector failed f_r = 0 over {rat_field.name}",
        )
        _check_equal(
            eval_cubic_h(rat_field, left_vec),
            rat_field.zero,
            f"Scrambled basis vector failed h_r = 0 over {rat_field.name}",
        )
        left_sq = frobenius_square_vector(rat_field, left_vec)
        for right_vec in scrambled_basis:
            _check_equal(
                eval_symplectic(rat_field, left_vec, right_vec),
                rat_field.zero,
                f"Scrambled basis failed omega(u, v) = 0 over {rat_field.name}",
            )
            _check_equal(
                eval_symplectic(rat_field, left_sq, right_vec),
                rat_field.zero,
                f"Scrambled basis failed omega(u^[2], v) = 0 over {rat_field.name}",
            )
            for test_scalar in (t_elem, alt_scalar):
                combo = add_vectors(
                    rat_field, left_vec, scale_vector(rat_field, test_scalar, right_vec)
                )
                _check_equal(
                    eval_quad_f(rat_field, combo),
                    rat_field.zero,
                    f"Transcendental combination failed f_r = 0 over {rat_field.name}",
                )
                _check_equal(
                    eval_cubic_h(rat_field, combo),
                    rat_field.zero,
                    f"Transcendental combination failed h_r = 0 over {rat_field.name}",
                )

    recovered_rref, recovered_pivots = rref_over_field(rat_field, scrambled_basis)
    _check_equal(
        len(recovered_pivots),
        rank,
        f"Scrambled matrix was singular over {rat_field.name} at r={rank}",
    )
    for basis_vec in scrambled_basis:
        frob_vec = frobenius_square_vector(rat_field, basis_vec)
        if not is_vector_in_row_span(rat_field, recovered_rref, recovered_pivots, frob_vec):
            raise ValueError(
                f"Frobenius square exited subspace span over {rat_field.name} at r={rank}"
            )
    if not is_rref_defined_over_prime_subfield(rat_field, recovered_rref):
        raise ValueError(
            f"RREF failed to collapse to F_2 entries over {rat_field.name} at r={rank}"
        )
    _check_equal(
        recovered_rref,
        expected_rref,
        f"Collapsed RREF mismatch over {rat_field.name} at r={rank}",
    )
    return recovered_rref


def verify_transcendental_field_identities() -> dict[str, object]:
    """Claim 4: Symbolic identities and Frobenius descent over F_2[t], F_4[t], F_2(t), F_4(t)."""
    alpha = FIELD_FOUR.generator
    ring_bundles: tuple[
        tuple[UnivariatePolyRing, UnivariatePolyRing, tuple[UnivariatePoly, ...]], ...
    ] = (
        (
            POLY_RING_TWO,
            BIVARIATE_POLY_RING_TWO,
            (
                POLY_RING_TWO.var,
                POLY_RING_TWO.from_coeffs((1, 1)),
                POLY_RING_TWO.from_coeffs((1, 0, 1)),
            ),
        ),
        (
            POLY_RING_FOUR,
            BIVARIATE_POLY_RING_FOUR,
            (
                POLY_RING_FOUR.var,
                POLY_RING_FOUR.from_coeffs((alpha, 1)),
                POLY_RING_FOUR.from_coeffs((1, 0, 1)),
            ),
        ),
    )

    polarization_checks = 0
    cubic_bivariate_checks = 0
    cubic_scalar_checks = 0
    involution_checks = 0

    for poly_ring, bivariate_ring, scalar_samples in ring_bundles:
        for rank in (1, 2, 3, 4):
            vec_u = _build_generic_poly_vector(poly_ring, rank, salt=1)
            vec_v = _build_generic_poly_vector(poly_ring, rank, salt=5)
            vec_sum = add_vectors(poly_ring, vec_u, vec_v)
            omega_uv = eval_symplectic(poly_ring, vec_u, vec_v)

            for shift_count in range(rank + 1):
                lhs_pol = eval_quad_g(poly_ring, vec_sum, shift_count)
                rhs_pol = poly_ring.add(
                    poly_ring.add(
                        eval_quad_g(poly_ring, vec_u, shift_count),
                        eval_quad_g(poly_ring, vec_v, shift_count),
                    ),
                    omega_uv,
                )
                _check_equal(
                    lhs_pol,
                    rhs_pol,
                    f"Polarization failed on {poly_ring.name}, r={rank}, k={shift_count}",
                )
                polarization_checks += 1

            _verify_cubic_expansion_in_bivariate_ring(
                poly_ring, bivariate_ring, vec_u, vec_v, f"r={rank}"
            )
            cubic_bivariate_checks += 1

            h_u = eval_cubic_h(poly_ring, vec_u)
            h_v = eval_cubic_h(poly_ring, vec_v)
            omega_u_sq_v = eval_symplectic(
                poly_ring, frobenius_square_vector(poly_ring, vec_u), vec_v
            )
            omega_v_sq_u = eval_symplectic(
                poly_ring, frobenius_square_vector(poly_ring, vec_v), vec_u
            )
            for scalar in scalar_samples:
                shifted = add_vectors(poly_ring, vec_u, scale_vector(poly_ring, scalar, vec_v))
                lhs_cubic = eval_cubic_h(poly_ring, shifted)
                scalar_sq = poly_ring.square(scalar)
                scalar_cu = poly_ring.mul(scalar_sq, scalar)
                rhs_cubic = poly_ring.add(
                    poly_ring.add(h_u, poly_ring.mul(scalar, omega_u_sq_v)),
                    poly_ring.add(
                        poly_ring.mul(scalar_sq, omega_v_sq_u),
                        poly_ring.mul(scalar_cu, h_v),
                    ),
                )
                _check_equal(
                    lhs_cubic,
                    rhs_cubic,
                    f"Cubic expansion failed on {poly_ring.name}, r={rank}, scalar={scalar!r}",
                )
                cubic_scalar_checks += 1

            if rank >= 2:
                for shift_count in range(rank - 1):
                    mapped_v = apply_kao_sun_involution(poly_ring, vec_v, shift_count)
                    mapped_twice = apply_kao_sun_involution(poly_ring, mapped_v, shift_count)
                    mapped_u = apply_kao_sun_involution(poly_ring, vec_u, shift_count)
                    _check_equal(
                        mapped_twice,
                        vec_v,
                        f"Involution phi_k^2 != id on {poly_ring.name}, r={rank}, k={shift_count}",
                    )
                    _check_equal(
                        eval_quad_g(poly_ring, mapped_v, shift_count),
                        eval_quad_g(poly_ring, vec_v, shift_count + 2),
                        f"Involution g_{{r,k}}(phi_k(v)) != g_{{r,k+2}}(v) on {poly_ring.name}, r={rank}, k={shift_count}",
                    )
                    _check_equal(
                        eval_cubic_h(poly_ring, mapped_v),
                        eval_cubic_h(poly_ring, vec_v),
                        f"Involution h_r(phi_k(v)) != h_r(v) on {poly_ring.name}, r={rank}, k={shift_count}",
                    )
                    _check_equal(
                        eval_symplectic(poly_ring, mapped_u, mapped_v),
                        omega_uv,
                        f"Involution failed symplectic preservation on {poly_ring.name}, r={rank}, k={shift_count}",
                    )
                    involution_checks += 1

    descent_checks = 0
    for rat_field in (RAT_FIELD_TWO, RAT_FIELD_FOUR):
        for rank in (1, 2, 3):
            _verify_transcendental_frobenius_descent(rat_field, rank)
            descent_checks += 1

    # Direct genuine-fraction checks in F_4(t) (non-constant denominators) for polarization,
    # cubic expansion, and Kao-Sun involution phi_0 at rank 2.
    t_plus_one = POLY_RING_FOUR.from_coeffs((1, 1))
    t_sq_plus_alpha = POLY_RING_FOUR.from_coeffs((alpha, 0, 1))
    t_sq_plus_t_plus_one = POLY_RING_FOUR.from_coeffs((1, 1, 1))
    t_cu_plus_t_plus_one = POLY_RING_FOUR.from_coeffs((1, 1, 0, 1))
    rat_u = (
        RAT_FIELD_FOUR.from_fraction(POLY_RING_FOUR.var, t_sq_plus_alpha),
        RAT_FIELD_FOUR.from_fraction(t_plus_one, t_sq_plus_t_plus_one),
        RAT_FIELD_FOUR.from_fraction(t_sq_plus_alpha, t_cu_plus_t_plus_one),
        RAT_FIELD_FOUR.from_fraction(POLY_RING_FOUR.from_coeffs((alpha, 1)), t_plus_one),
    )
    rat_v = (
        RAT_FIELD_FOUR.from_fraction(t_sq_plus_t_plus_one, t_cu_plus_t_plus_one),
        RAT_FIELD_FOUR.from_fraction(POLY_RING_FOUR.from_coeffs((1, alpha)), t_sq_plus_alpha),
        RAT_FIELD_FOUR.from_fraction(POLY_RING_FOUR.var, t_plus_one),
        RAT_FIELD_FOUR.from_fraction(t_plus_one, t_sq_plus_alpha),
    )
    rat_scalar = RAT_FIELD_FOUR.from_fraction(POLY_RING_FOUR.from_coeffs((alpha, 1)), t_sq_plus_t_plus_one)
    rat_omega_uv = eval_symplectic(RAT_FIELD_FOUR, rat_u, rat_v)
    rat_sum = add_vectors(RAT_FIELD_FOUR, rat_u, rat_v)
    for shift_count in (0, 1, 2):
        _check_equal(
            eval_quad_g(RAT_FIELD_FOUR, rat_sum, shift_count),
            RAT_FIELD_FOUR.add(
                RAT_FIELD_FOUR.add(
                    eval_quad_g(RAT_FIELD_FOUR, rat_u, shift_count),
                    eval_quad_g(RAT_FIELD_FOUR, rat_v, shift_count),
                ),
                rat_omega_uv,
            ),
            f"Rational-function polarization failed in F_4(t) for k={shift_count}",
        )
    rat_shifted = add_vectors(
        RAT_FIELD_FOUR, rat_u, scale_vector(RAT_FIELD_FOUR, rat_scalar, rat_v)
    )
    rat_scalar_sq = RAT_FIELD_FOUR.square(rat_scalar)
    rat_scalar_cu = RAT_FIELD_FOUR.mul(rat_scalar_sq, rat_scalar)
    _check_equal(
        eval_cubic_h(RAT_FIELD_FOUR, rat_shifted),
        RAT_FIELD_FOUR.add(
            RAT_FIELD_FOUR.add(
                eval_cubic_h(RAT_FIELD_FOUR, rat_u),
                RAT_FIELD_FOUR.mul(
                    rat_scalar,
                    eval_symplectic(
                        RAT_FIELD_FOUR, frobenius_square_vector(RAT_FIELD_FOUR, rat_u), rat_v
                    ),
                ),
            ),
            RAT_FIELD_FOUR.add(
                RAT_FIELD_FOUR.mul(
                    rat_scalar_sq,
                    eval_symplectic(
                        RAT_FIELD_FOUR, frobenius_square_vector(RAT_FIELD_FOUR, rat_v), rat_u
                    ),
                ),
                RAT_FIELD_FOUR.mul(rat_scalar_cu, eval_cubic_h(RAT_FIELD_FOUR, rat_v)),
            ),
        ),
        "Rational-function cubic expansion failed in F_4(t)",
    )
    rat_phi_v = apply_kao_sun_involution(RAT_FIELD_FOUR, rat_v, 0)
    _check_equal(
        apply_kao_sun_involution(RAT_FIELD_FOUR, rat_phi_v, 0),
        rat_v,
        "Rational-function phi_0 involution failed in F_4(t)",
    )
    _check_equal(
        eval_quad_g(RAT_FIELD_FOUR, rat_phi_v, 0),
        eval_quad_g(RAT_FIELD_FOUR, rat_v, 2),
        "Rational-function phi_0 quadratic shift failed in F_4(t)",
    )
    _check_equal(
        eval_cubic_h(RAT_FIELD_FOUR, rat_phi_v),
        eval_cubic_h(RAT_FIELD_FOUR, rat_v),
        "Rational-function phi_0 cubic invariance failed in F_4(t)",
    )

    # Negative control in F_4(t): (alpha * t, t) solves g_1 = 0, but h_1(alpha * t, t) = t^3 != 0.
    alpha_t = RAT_FIELD_FOUR.from_poly(POLY_RING_FOUR.from_coeffs((0, alpha)))
    t_rat = RAT_FIELD_FOUR.var
    t_cubed = RAT_FIELD_FOUR.power(t_rat, 3)
    _check_equal(
        eval_quad_elliptic(RAT_FIELD_FOUR, (alpha_t, t_rat)),
        RAT_FIELD_FOUR.zero,
        "F_4(t) quadratic negative control must satisfy g_1(alpha*t, t) = 0",
    )
    _check_equal(
        eval_cubic_h(RAT_FIELD_FOUR, (alpha_t, t_rat)),
        t_cubed,
        "F_4(t) quadratic negative control must satisfy h_1(alpha*t, t) = t^3",
    )

    return {
        "polarization_checks": polarization_checks,
        "cubic_bivariate_checks": cubic_bivariate_checks,
        "cubic_scalar_checks": cubic_scalar_checks,
        "involution_checks": involution_checks,
        "frobenius_descent_checks": descent_checks,
    }


def run_all_verifications() -> dict[str, object]:
    """Run all four independent verification suites and return their summary report."""
    return {
        "field_two_counts": verify_field_two_zero_counts(),
        "kao_sun_theorem_a": verify_kao_sun_theorem_a_counts(),
        "field_four_subspaces": verify_field_four_subspace_obstruction(),
        "transcendental_identities": verify_transcendental_field_identities(),
    }


def main() -> None:
    report = run_all_verifications()
    field_two_report = report["field_two_counts"]
    ks_report = report["kao_sun_theorem_a"]
    subspace_report = report["field_four_subspaces"]
    trans_report = report["transcendental_identities"]

    print("Modular Isomorphism Varieties (characteristic 2) verification passed:")
    print(f"  1. F_2 exhaustive zero counts: {field_two_report['checked_pairs']} (r, k) pairs verified")
    print(
        f"  2. Kao-Sun Theorem A cross-checks: {ks_report['exhaustive_cases']} exhaustive cases "
        f"+ {ks_report['extended_stratified_cases']} extended stratified cases verified"
    )
    print(
        "  3. F_4 exhaustive r-dimensional subspaces: "
        f"V(g_r, h_r) counts={subspace_report['field_four_elliptic_subspace_counts']}, "
        f"V(f_r, h_r) counts={subspace_report['field_four_hyperbolic_subspace_counts']} "
        "(all Lagrangian, Frobenius-closed, and F_2-defined)"
    )
    print(
        "  4. Transcendental identities over F_2[t], F_4[t], F_2(t), F_4(t): "
        f"{trans_report['polarization_checks']} polarization, "
        f"{trans_report['cubic_bivariate_checks']} bivariate + {trans_report['cubic_scalar_checks']} scalar cubic, "
        f"{trans_report['involution_checks']} involution, "
        f"{trans_report['frobenius_descent_checks']} Frobenius descent checks passed"
    )


if __name__ == "__main__":
    main()
