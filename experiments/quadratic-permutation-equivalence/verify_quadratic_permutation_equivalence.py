#!/usr/bin/env python3
"""Exact finite-field verifier for quadratic permutation equivalence.

Accompanies the Lean 4 formalization in ``TruthMines/QuadraticPermutationEquivalence/``
disproving the Section 4 Conjecture of Xuan Pang, Yangcheng Li, Pingzhi Yuan, and
Yuanpeng Zeng (*Determination of Some Types of Permutations over F_q^2 with
Low-Degree*, ``arXiv:2508.01143``) and establishing the complete classification of
fiberwise-linear quadratic shears ``F_M`` on ``K^3``.

Scope of Python vs Lean:
  - The universal theorems in Lean under ``TruthMines/QuadraticPermutationEquivalence/``
    hold for EVERY odd prime power ``q`` and EVERY dimension ``n >= 3`` (and the
    fiberwise-linear shear equivalence criterion holds over EVERY field ``K``).
  - This Python verifier provides an independent, exact computational verification
    on concrete finite fields and matrices:
      1. **Exact Finite Field Construction & Axiom Verification**:
         Constructs prime fields ``F_p`` (``p in {2, 3, 5, 7, 11, 13}``), odd
         prime-power extension ``F_9 = F_3[u]/(u^2 + 1)``, and even-characteristic
         extension ``F_4 = F_2[u]/(u^2 + u + 1)`` using exact ``int`` arithmetic
         only, and independently verifies all field axioms (associativity,
         commutativity, identities ``0 != 1``, unique additive and multiplicative
         inverses, distributivity, and exact characteristic) directly on the
         explicit addition and multiplication tables.
      2. **Universal Non-Square Quadratic Shear Counterexample Verification**:
         Across ``q in {3, 5, 7, 9, 11, 13}`` and ``n in {3, 4}`` (plus ``n = 5``
         at ``q = 3``; 13 cases total), picks a verified non-square ``delta in F_q*``,
         verifies that
           ``F(x_1, x_2, x_3, x_4, ..., x_n) = (x_1, x_2 + x_1*x_3, x_3 + delta*x_1*x_2, x_4, ..., x_n)``
         induces an exact bijection on ``F_q^n`` (by both exhaustive evaluation
         over all ``q^n`` points whenever ``q^n <= 2401`` AND exact bilateral
         inverse verification ``G(F(x)) == x``, ``F(G(y)) == y`` on all ``q^3``
         points of ``F_q^3``), constructs the quotient algebra
         ``R = F_q[t]/(delta*t^2 - 1)`` explicitly, and verifies the exact
         collision ``F(t, t, -1, 0, ..., 0) == F(t, 0, 0, 0, ..., 0)`` in ``R^n``,
         proving ``F`` is not bijective over ``R^n`` and hence not tame-equivalent
         to ``id``.
      3. **Exhaustive Fiberwise-Linear Quadratic Shear Classification**:
         Exhaustively over ALL ``q^4`` matrices ``M in M_2(F_q)`` for ``q = 2``
         (16 matrices), ``q = 3`` (81 matrices), ``q = 4`` (256 matrices), and
         ``q = 5`` (625 matrices) — 978 matrices total, spanning both odd and
         even characteristic — verifies directly on all ``q^3`` points of ``F_q^3``
         that:
           - ``F_M`` permutes ``F_q^3`` iff ``det(I_2 + t*M) != 0`` for all
             ``t in F_q`` (equivalently ``M`` has no nonzero eigenvalue in ``F_q``);
           - ``M^2 == 0`` iff ``F_M`` is tame-equivalent to ``id``:
             * when ``M^2 == 0``, constructs an explicit invertible matrix
               ``P in GL_2(F_q)`` with ``P^{-1} M P`` equal to ``0`` or
               ``[[0, 1], [0, 0]]`` and verifies ``P^{-1} M P`` directly;
             * when ``M^2 != 0``, constructs ``R = F_q[t]/(Q(t))`` for a monic
               irreducible factor ``Q`` of ``det(I_2 + t*M)`` and verifies an
               explicit collision ``(t, u, v) != (t, 0, 0)`` mapping to
               ``(t, 0, 0)`` in ``R^3``.

All arithmetic uses exact built-in ``int`` only. No floating-point numbers, no
mapping-proxy wrappers, no ``dict`` fields on dataclasses, and no ``assert``
statements appear anywhere in this module.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Optional, Set, Tuple, TypeVar


EXHAUSTIVE_POINT_LIMIT: int = 2401

CONSTRUCTION_KINDS: Tuple[str, ...] = (
    "prime_field",
    "quadratic_extension",
    "cubic_extension",
)

_TYPE_NAME_DESCRIPTOR = type.__dict__["__name__"]

_T = TypeVar("_T")


def _forbid_reinit(cls: type[_T]) -> type[_T]:
    """Prevent calling __init__ on an already-initialized frozen slotted dataclass."""
    slots = cls.__slots__  # type: ignore[attr-defined]
    first_slot = slots if type(slots) is str else slots[0]
    orig_init = cls.__init__
    cls_name = cls.__name__

    def _guarded_init(self: object, *args: object, **kwargs: object) -> None:
        initialized = True
        try:
            object.__getattribute__(self, first_slot)
        except AttributeError:
            initialized = False
        if initialized:
            raise TypeError(
                f"{cls_name} instance is already initialized and immutable"
            )
        orig_init(self, *args, **kwargs)

    _guarded_init.__name__ = orig_init.__name__
    _guarded_init.__qualname__ = orig_init.__qualname__
    _guarded_init.__doc__ = orig_init.__doc__
    cls.__init__ = _guarded_init  # type: ignore[method-assign]
    return cls


def _power_le_limit(base: int, exp: int, limit: int) -> bool:
    """Return True iff base ** exp <= limit using exact int arithmetic without huge powers."""
    if limit < 0:
        return False
    if exp == 0:
        return 1 <= limit
    if base <= 1:
        return base <= limit
    acc = 1
    for _ in range(exp):
        acc *= base
        if acc > limit:
            return False
    return True


def _safe_type_name(obj: object) -> str:
    """Safely read C-level tp_name without triggering metaclass __name__ properties."""
    raw_name = _TYPE_NAME_DESCRIPTOR.__get__(type(obj), type)
    if type(raw_name) is str:
        return raw_name
    return "<untrusted-type>"

Matrix2x2 = Tuple[Tuple[int, int], Tuple[int, int]]
PolyCoeffs = Tuple[int, ...]
QuotientElem = Tuple[int, ...]
QuotientPoint = Tuple[QuotientElem, ...]
QuotientPoint3 = Tuple[QuotientElem, QuotientElem, QuotientElem]

ZERO_MATRIX_2X2: Matrix2x2 = ((0, 0), (0, 0))
JORDAN_NILPOTENT_2X2: Matrix2x2 = ((0, 1), (0, 0))
EMPTY_COLLISION_POINT3: QuotientPoint3 = ((), (), ())


class VerificationFailure(RuntimeError):
    """Raised when an exact mathematical verification check fails."""


def _require_condition(condition: bool, message: str) -> None:
    """Raise VerificationFailure if condition is False (never disabled by -O)."""
    if not condition:
        raise VerificationFailure(message)


def require_strict_int(value: object, label: str) -> int:
    """Validate that value is an exact built-in int (rejecting bool and subclasses)."""
    if type(value) is not int:
        raise ValueError(f"{label} must be an exact int, got {_safe_type_name(value)}")
    return value


def require_strict_bool(value: object, label: str) -> bool:
    """Validate that value is an exact built-in bool."""
    if type(value) is not bool:
        raise ValueError(f"{label} must be an exact bool, got {_safe_type_name(value)}")
    return value


def require_strict_str(value: object, label: str, allow_empty: bool = False) -> str:
    """Validate that value is an exact built-in str (exact type check first)."""
    if type(value) is not str:
        raise ValueError(f"{label} must be an exact str, got {_safe_type_name(value)}")
    if not allow_empty and len(value) == 0:
        raise ValueError(f"{label} must be a nonempty str")
    return value


def require_strict_tuple(raw: object, label: str) -> Tuple[object, ...]:
    """Validate that raw is an exact built-in tuple."""
    if type(raw) is not tuple:
        raise ValueError(f"{label} must be an exact tuple, got {_safe_type_name(raw)}")
    return raw


def is_prime(n: int) -> bool:
    """Exact primality test on an exact int."""
    val = require_strict_int(n, "n")
    if val < 2:
        return False
    if val == 2:
        return True
    if val % 2 == 0:
        return False
    d = 3
    while d * d <= val:
        if val % d == 0:
            return False
        d += 2
    return True


def prime_power_decomposition(q: int) -> Optional[Tuple[int, int]]:
    """Return (p, k) with p prime, k >= 1, q == p ** k, or None if q is not a prime power."""
    val = require_strict_int(q, "q")
    if val < 2:
        return None
    p = 2
    while p * p <= val:
        if val % p == 0:
            k = 0
            rem = val
            while rem % p == 0:
                rem //= p
                k += 1
            if rem == 1:
                return (p, k)
            return None
        p = 3 if p == 2 else p + 2
    return (val, 1)


def _require_prime_power_params(
    q: object,
    characteristic: object,
    degree: object,
    label: str,
) -> Tuple[int, int, int]:
    """Validate exact prime power q == characteristic ** degree with strict int degree."""
    q_val = require_strict_int(q, f"{label}.q")
    p_val = require_strict_int(characteristic, f"{label}.characteristic")
    d_val = require_strict_int(degree, f"{label}.degree")
    if q_val < 2:
        raise ValueError(f"{label}.q must be >= 2, got {q_val}")
    if not is_prime(p_val):
        raise ValueError(f"{label}.characteristic must be prime, got {p_val}")
    if d_val < 1:
        raise ValueError(f"{label}.degree must be >= 1, got {d_val}")
    decomp = prime_power_decomposition(q_val)
    if decomp is None or decomp[0] != p_val:
        raise ValueError(
            f"{label}.q ({q_val}) must be a positive power of prime characteristic {p_val}"
        )
    if d_val != decomp[1]:
        raise ValueError(
            f"{label}.degree ({d_val}) must satisfy {p_val} ** {d_val} == {q_val} (expected {decomp[1]})"
        )
    return q_val, p_val, d_val


def _require_unique_labels(raw: object, expected_len: int, label: str) -> Tuple[str, ...]:
    """Validate an exact tuple of distinct nonempty exact str labels."""
    raw_tuple = require_strict_tuple(raw, label)
    if len(raw_tuple) != expected_len:
        raise ValueError(
            f"{label} must have length {expected_len}, got {len(raw_tuple)}"
        )
    validated: List[str] = []
    seen: Set[str] = set()
    for idx, item in enumerate(raw_tuple):
        text = require_strict_str(item, f"{label}[{idx}]")
        if text in seen:
            raise ValueError(f"{label} contains duplicate label {text!r}")
        seen.add(text)
        validated.append(text)
    return tuple(validated)


def _require_field_elem(raw: object, q: int, label: str) -> int:
    """Validate an exact int representing a field element in [0, q - 1]."""
    val = require_strict_int(raw, label)
    if not (0 <= val < q):
        raise ValueError(f"{label} must be in [0, {q - 1}], got {val}")
    return val


def _require_index_matrix(
    raw: object,
    size: int,
    label: str,
) -> Tuple[Tuple[int, ...], ...]:
    """Validate an exact size x size tuple-of-tuples with entries in [0, size - 1]."""
    raw_rows = require_strict_tuple(raw, label)
    if len(raw_rows) != size:
        raise ValueError(f"{label} must have {size} rows, got {len(raw_rows)}")
    rows: List[Tuple[int, ...]] = []
    for r_idx, raw_row in enumerate(raw_rows):
        if type(raw_row) is not tuple:
            raise ValueError(
                f"{label}[{r_idx}] must be an exact tuple, got {_safe_type_name(raw_row)}"
            )
        if len(raw_row) != size:
            raise ValueError(
                f"{label}[{r_idx}] must have length {size}, got {len(raw_row)}"
            )
        row_items: List[int] = []
        for c_idx, entry in enumerate(raw_row):
            val = _require_field_elem(entry, size, f"{label}[{r_idx}][{c_idx}]")
            row_items.append(val)
        rows.append(tuple(row_items))
    return tuple(rows)


def _require_matrix_2x2(raw: object, q: int, label: str) -> Matrix2x2:
    """Validate an exact 2 x 2 matrix tuple of exact ints in [0, q - 1]."""
    raw_rows = require_strict_tuple(raw, label)
    if len(raw_rows) != 2:
        raise ValueError(f"{label} must have 2 rows, got {len(raw_rows)}")
    row0_raw = require_strict_tuple(raw_rows[0], f"{label}[0]")
    row1_raw = require_strict_tuple(raw_rows[1], f"{label}[1]")
    if len(row0_raw) != 2 or len(row1_raw) != 2:
        raise ValueError(f"{label} rows must each have length 2")
    a = _require_field_elem(row0_raw[0], q, f"{label}[0][0]")
    b = _require_field_elem(row0_raw[1], q, f"{label}[0][1]")
    c = _require_field_elem(row1_raw[0], q, f"{label}[1][0]")
    d = _require_field_elem(row1_raw[1], q, f"{label}[1][1]")
    return ((a, b), (c, d))


def _require_monic_poly(
    raw: object,
    q: int,
    label: str,
    min_degree: int = 1,
    max_degree: Optional[int] = None,
) -> PolyCoeffs:
    """Validate a canonical monic polynomial (c_0, ..., c_{d-1}, 1) over [0, q - 1]."""
    raw_tuple = require_strict_tuple(raw, label)
    deg = len(raw_tuple) - 1
    if deg < min_degree:
        raise ValueError(f"{label} must have degree >= {min_degree}, got {deg}")
    if max_degree is not None and deg > max_degree:
        raise ValueError(f"{label} must have degree <= {max_degree}, got {deg}")
    coeffs: List[int] = []
    for idx, item in enumerate(raw_tuple):
        coeffs.append(_require_field_elem(item, q, f"{label}[{idx}]"))
    if coeffs[-1] != 1:
        raise ValueError(f"{label} must be monic (leading coefficient 1), got {coeffs[-1]}")
    return tuple(coeffs)


def _require_quotient_elem(raw: object, q: int, degree: int, label: str) -> QuotientElem:
    """Validate a quotient algebra element of exact length degree over [0, q - 1]."""
    raw_tuple = require_strict_tuple(raw, label)
    if len(raw_tuple) != degree:
        raise ValueError(
            f"{label} must have length {degree}, got {len(raw_tuple)}"
        )
    return tuple(
        _require_field_elem(item, q, f"{label}[{idx}]")
        for idx, item in enumerate(raw_tuple)
    )


def _require_quotient_point(
    raw: object,
    q: int,
    degree: int,
    dimension: int,
    label: str,
) -> QuotientPoint:
    """Validate an n-tuple of quotient algebra elements."""
    raw_tuple = require_strict_tuple(raw, label)
    if len(raw_tuple) != dimension:
        raise ValueError(
            f"{label} must have length {dimension}, got {len(raw_tuple)}"
        )
    return tuple(
        _require_quotient_elem(item, q, degree, f"{label}[{idx}]")
        for idx, item in enumerate(raw_tuple)
    )


def _prime_poly_eval(coeffs: PolyCoeffs, x: int, p: int) -> int:
    """Evaluate polynomial sum coeffs[i] * x^i modulo prime p."""
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % p
    return acc


def _prime_poly_mul_mod(
    a: QuotientElem,
    b: QuotientElem,
    modulus: PolyCoeffs,
    p: int,
) -> QuotientElem:
    """Multiply two elements in F_p[t]/(modulus) where modulus is monic."""
    d = len(modulus) - 1
    prod = [0] * (2 * d - 1)
    for i in range(d):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(d):
            prod[i + j] = (prod[i + j] + ai * b[j]) % p
    for deg in range(len(prod) - 1, d - 1, -1):
        lead = prod[deg]
        if lead != 0:
            shift = deg - d
            for k in range(d):
                prod[shift + k] = (prod[shift + k] - lead * modulus[k]) % p
            prod[deg] = 0
    return tuple(prod[:d])


def _prime_is_irreducible_low_deg(modulus: PolyCoeffs, p: int) -> bool:
    """Exact irreducibility test over F_p for monic polynomials of degree 1, 2, or 3."""
    d = len(modulus) - 1
    if d == 1:
        return True
    if d in (2, 3):
        return all(_prime_poly_eval(modulus, x, p) != 0 for x in range(p))
    raise ValueError(f"Unsupported degree {d} for low-degree irreducibility test")


def _require_extension_modulus(
    extension_modulus: object,
    p: int,
    degree: int,
    label: str,
) -> PolyCoeffs:
    """Validate canonical extension modulus: () for prime fields, monic irreducible for extensions."""
    if degree == 1:
        raw_mod = require_strict_tuple(extension_modulus, f"{label}.extension_modulus")
        if len(raw_mod) != 0:
            raise ValueError(f"{label}: prime field must have empty extension_modulus")
        return ()
    if degree in (2, 3):
        valid_mod = _require_monic_poly(
            extension_modulus,
            p,
            f"{label}.extension_modulus",
            min_degree=degree,
            max_degree=degree,
        )
        if not _prime_is_irreducible_low_deg(valid_mod, p):
            raise ValueError(
                f"{label}.extension_modulus {valid_mod} is reducible over F_{p}"
            )
        return valid_mod
    raise ValueError(f"{label}: unsupported extension degree {degree}")


def _decode_base_p(x: int, p: int, degree: int) -> QuotientElem:
    """Decode canonical index x in [0, p**degree - 1] into base-p coefficients."""
    coeffs: List[int] = []
    rem = x
    for _ in range(degree):
        coeffs.append(rem % p)
        rem //= p
    return tuple(coeffs)


def _encode_base_p(coeffs: QuotientElem, p: int) -> int:
    """Encode base-p polynomial coefficients into canonical integer index."""
    acc = 0
    for c in reversed(coeffs):
        acc = acc * p + c
    return acc


def _format_quadratic_elem_label(a: int, b: int) -> str:
    """Format a + b*u canonically."""
    if b == 0:
        return str(a)
    u_part = "u" if b == 1 else f"{b}u"
    if a == 0:
        return u_part
    return f"{a}+{u_part}"


def _format_extension_elem_label(coeffs: QuotientElem) -> str:
    """Format extension field element polynomial sum coeffs[i] * u^i canonically."""
    if len(coeffs) == 2:
        return _format_quadratic_elem_label(coeffs[0], coeffs[1])
    terms: List[str] = []
    for deg, coeff in enumerate(coeffs):
        if coeff == 0:
            continue
        if deg == 0:
            terms.append(str(coeff))
        elif deg == 1:
            terms.append("u" if coeff == 1 else f"{coeff}u")
        else:
            terms.append(f"u^{deg}" if coeff == 1 else f"{coeff}u^{deg}")
    return "0" if not terms else "+".join(terms)


def _verify_field_axioms_on_tables(
    q: int,
    p: int,
    valid_add: Tuple[Tuple[int, ...], ...],
    valid_mul: Tuple[Tuple[int, ...], ...],
    valid_neg: Tuple[int, ...],
    valid_inv: Tuple[int, ...],
    label: str = "field",
) -> None:
    """Independently verify all finite-field axioms directly on explicit tables."""
    for a in range(q):
        if valid_add[a][0] != a or valid_add[0][a] != a:
            raise ValueError(f"{label}: additive identity 0 failed at element {a}")
        if valid_mul[a][1] != a or valid_mul[1][a] != a:
            raise ValueError(f"{label}: multiplicative identity 1 failed at element {a}")
        if valid_mul[a][0] != 0 or valid_mul[0][a] != 0:
            raise ValueError(f"{label}: zero annihilation failed at element {a}")
        if valid_add[a][valid_neg[a]] != 0:
            raise ValueError(f"{label}: neg_table[{a}] is not an additive inverse")
        add_zero_solutions = sum(1 for b in range(q) if valid_add[a][b] == 0)
        if add_zero_solutions != 1:
            raise ValueError(
                f"{label}: element {a} has {add_zero_solutions} additive inverses (expected 1)"
            )
        if a == 0:
            if any(valid_mul[0][b] == 1 for b in range(q)):
                raise ValueError(f"{label}: 0 cannot have a multiplicative inverse")
        else:
            if valid_mul[a][valid_inv[a]] != 1:
                raise ValueError(f"{label}: inv_table[{a}] is not a multiplicative inverse")
            mul_one_solutions = sum(1 for b in range(q) if valid_mul[a][b] == 1)
            if mul_one_solutions != 1:
                raise ValueError(
                    f"{label}: element {a} has {mul_one_solutions} multiplicative inverses (expected 1)"
                )

    for a in range(q):
        row_add_a = valid_add[a]
        row_mul_a = valid_mul[a]
        for b in range(q):
            if row_add_a[b] != valid_add[b][a]:
                raise ValueError(f"{label}: addition not commutative at ({a}, {b})")
            if row_mul_a[b] != valid_mul[b][a]:
                raise ValueError(f"{label}: multiplication not commutative at ({a}, {b})")
            ab_add = row_add_a[b]
            ab_mul = row_mul_a[b]
            row_add_b = valid_add[b]
            row_mul_b = valid_mul[b]
            row_add_ab = valid_add[ab_add]
            row_mul_ab = valid_mul[ab_mul]
            row_add_amulb = valid_add[ab_mul]
            for c in range(q):
                if row_add_ab[c] != row_add_a[row_add_b[c]]:
                    raise ValueError(f"{label}: addition not associative at ({a}, {b}, {c})")
                if row_mul_ab[c] != row_mul_a[row_mul_b[c]]:
                    raise ValueError(
                        f"{label}: multiplication not associative at ({a}, {b}, {c})"
                    )
                if row_mul_a[row_add_b[c]] != row_add_amulb[row_mul_a[c]]:
                    raise ValueError(f"{label}: distributivity failed at ({a}, {b}, {c})")

    # Verify exact characteristic equals additive order of 1.
    acc = 0
    for step in range(1, p + 1):
        acc = valid_add[acc][1]
        if step < p and acc == 0:
            raise ValueError(
                f"{label}: additive order of 1 is {step}, does not match characteristic {p}"
            )
    if acc != 0:
        raise ValueError(
            f"{label}: {p} * 1 != 0, does not match characteristic {p}"
        )


def _build_canonical_labels(p: int, degree: int) -> Tuple[str, ...]:
    """Build exact canonical element labels for F_{p^degree}."""
    if degree == 1:
        return tuple(str(i) for i in range(p))
    q = p ** degree
    return tuple(
        _format_extension_elem_label(_decode_base_p(x, p, degree)) for x in range(q)
    )


def _build_canonical_tables(
    p: int,
    degree: int,
    extension_modulus: PolyCoeffs,
) -> Tuple[
    Tuple[str, ...],
    Tuple[Tuple[int, ...], ...],
    Tuple[Tuple[int, ...], ...],
    Tuple[int, ...],
    Tuple[int, ...],
]:
    """Build exact canonical arithmetic tables for F_{p^degree} = F_p[u]/(extension_modulus)."""
    labels = _build_canonical_labels(p, degree)
    if degree == 1:
        add_table = tuple(tuple((a + b) % p for b in range(p)) for a in range(p))
        mul_table = tuple(tuple((a * b) % p for b in range(p)) for a in range(p))
        neg_table = tuple((-a) % p for a in range(p))
        inv_table = (-1,) + tuple(pow(a, -1, p) for a in range(1, p))
        return labels, add_table, mul_table, neg_table, inv_table

    q = p ** degree
    polys = tuple(_decode_base_p(x, p, degree) for x in range(q))
    add_rows: List[Tuple[int, ...]] = []
    mul_rows: List[Tuple[int, ...]] = []
    for x in range(q):
        px = polys[x]
        add_row: List[int] = []
        mul_row: List[int] = []
        for y in range(q):
            py = polys[y]
            sum_poly = tuple((px[i] + py[i]) % p for i in range(degree))
            add_row.append(_encode_base_p(sum_poly, p))
            prod_poly = _prime_poly_mul_mod(px, py, extension_modulus, p)
            mul_row.append(_encode_base_p(prod_poly, p))
        add_rows.append(tuple(add_row))
        mul_rows.append(tuple(mul_row))

    neg_table = tuple(
        _encode_base_p(tuple((-c) % p for c in polys[x]), p) for x in range(q)
    )
    inv_list: List[int] = [-1]
    for x in range(1, q):
        found = -1
        row_x = mul_rows[x]
        for y in range(1, q):
            if row_x[y] == 1:
                found = y
                break
        _require_condition(
            found != -1,
            f"No multiplicative inverse found for element {x} in F_{q}",
        )
        inv_list.append(found)
    return labels, tuple(add_rows), tuple(mul_rows), neg_table, tuple(inv_list)


# ---------------------------------------------------------------------------
# 1. FiniteField: immutable finite field with canonical axiom verification
# ---------------------------------------------------------------------------


def _validate_and_normalize_finite_field_fields(
    name: object,
    order: object,
    characteristic: object,
    degree: object,
    extension_modulus: object,
    element_labels: object,
    add_table: object,
    mul_table: object,
    neg_table: object,
    inv_table: object,
    label: str = "field",
) -> Tuple[
    str,
    int,
    int,
    int,
    PolyCoeffs,
    Tuple[str, ...],
    Tuple[Tuple[int, ...], ...],
    Tuple[Tuple[int, ...], ...],
    Tuple[int, ...],
    Tuple[int, ...],
]:
    valid_name = require_strict_str(name, f"{label}.name")
    q, p, exp = _require_prime_power_params(order, characteristic, degree, label)
    valid_ext_mod = _require_extension_modulus(extension_modulus, p, exp, label)
    valid_labels = _require_unique_labels(element_labels, q, f"{label}.element_labels")
    valid_add = _require_index_matrix(add_table, q, f"{label}.add_table")
    valid_mul = _require_index_matrix(mul_table, q, f"{label}.mul_table")

    raw_neg = require_strict_tuple(neg_table, f"{label}.neg_table")
    if len(raw_neg) != q:
        raise ValueError(f"{label}.neg_table must have length {q}, got {len(raw_neg)}")
    valid_neg = tuple(
        _require_field_elem(item, q, f"{label}.neg_table[{idx}]")
        for idx, item in enumerate(raw_neg)
    )

    raw_inv = require_strict_tuple(inv_table, f"{label}.inv_table")
    if len(raw_inv) != q:
        raise ValueError(f"{label}.inv_table must have length {q}, got {len(raw_inv)}")
    inv0 = require_strict_int(raw_inv[0], f"{label}.inv_table[0]")
    if inv0 != -1:
        raise ValueError(f"{label}.inv_table[0] must be -1 (zero has no inverse), got {inv0}")
    inv_list: List[int] = [-1]
    for idx in range(1, q):
        inv_val = _require_field_elem(raw_inv[idx], q, f"{label}.inv_table[{idx}]")
        if inv_val == 0:
            raise ValueError(f"{label}.inv_table[{idx}] cannot be 0")
        inv_list.append(inv_val)
    valid_inv = tuple(inv_list)

    # Verify ALL field axioms directly on (valid_add, valid_mul, valid_neg, valid_inv).
    _verify_field_axioms_on_tables(q, p, valid_add, valid_mul, valid_neg, valid_inv, label=label)

    # Enforce exact canonical labels and arithmetic numbering (rejecting swapped labels / permuted tables).
    exp_labels, exp_add, exp_mul, exp_neg, exp_inv = _build_canonical_tables(p, exp, valid_ext_mod)
    if valid_labels != exp_labels:
        raise ValueError(
            f"{label}.element_labels does not match canonical labels for F_{q} "
            f"(char={p}, deg={exp})"
        )
    if valid_add != exp_add:
        raise ValueError(
            f"{label}.add_table does not match canonical arithmetic for F_{q} "
            f"(char={p}, deg={exp}, mod={valid_ext_mod})"
        )
    if valid_mul != exp_mul:
        raise ValueError(
            f"{label}.mul_table does not match canonical arithmetic for F_{q} "
            f"(char={p}, deg={exp}, mod={valid_ext_mod})"
        )
    if valid_neg != exp_neg:
        raise ValueError(
            f"{label}.neg_table does not match canonical arithmetic for F_{q}"
        )
    if valid_inv != exp_inv:
        raise ValueError(
            f"{label}.inv_table does not match canonical arithmetic for F_{q}"
        )

    return (
        valid_name,
        q,
        p,
        exp,
        valid_ext_mod,
        valid_labels,
        valid_add,
        valid_mul,
        valid_neg,
        valid_inv,
    )


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class FiniteField:
    """Immutable finite field F_q with independently verified canonical axiom tables."""

    name: str
    order: int
    characteristic: int
    degree: int
    extension_modulus: PolyCoeffs
    element_labels: Tuple[str, ...]
    add_table: Tuple[Tuple[int, ...], ...]
    mul_table: Tuple[Tuple[int, ...], ...]
    neg_table: Tuple[int, ...]
    inv_table: Tuple[int, ...]

    def __setstate__(self, state: object) -> None:
        raise TypeError("FiniteField is immutable and does not support __setstate__")

    def __post_init__(self) -> None:
        raw_name = object.__getattribute__(self, "name")
        raw_order = object.__getattribute__(self, "order")
        raw_characteristic = object.__getattribute__(self, "characteristic")
        raw_degree = object.__getattribute__(self, "degree")
        raw_extension_modulus = object.__getattribute__(self, "extension_modulus")
        raw_element_labels = object.__getattribute__(self, "element_labels")
        raw_add_table = object.__getattribute__(self, "add_table")
        raw_mul_table = object.__getattribute__(self, "mul_table")
        raw_neg_table = object.__getattribute__(self, "neg_table")
        raw_inv_table = object.__getattribute__(self, "inv_table")
        (
            valid_name,
            valid_order,
            valid_char,
            valid_deg,
            valid_ext_mod,
            valid_labels,
            valid_add,
            valid_mul,
            valid_neg,
            valid_inv,
        ) = _validate_and_normalize_finite_field_fields(
            raw_name,
            raw_order,
            raw_characteristic,
            raw_degree,
            raw_extension_modulus,
            raw_element_labels,
            raw_add_table,
            raw_mul_table,
            raw_neg_table,
            raw_inv_table,
        )
        object.__setattr__(self, "name", valid_name)
        object.__setattr__(self, "order", valid_order)
        object.__setattr__(self, "characteristic", valid_char)
        object.__setattr__(self, "degree", valid_deg)
        object.__setattr__(self, "extension_modulus", valid_ext_mod)
        object.__setattr__(self, "element_labels", valid_labels)
        object.__setattr__(self, "add_table", valid_add)
        object.__setattr__(self, "mul_table", valid_mul)
        object.__setattr__(self, "neg_table", valid_neg)
        object.__setattr__(self, "inv_table", valid_inv)

    def add(self, a: int, b: int) -> int:
        ea = _require_field_elem(a, self.order, "a")
        eb = _require_field_elem(b, self.order, "b")
        return self.add_table[ea][eb]

    def neg(self, a: int) -> int:
        ea = _require_field_elem(a, self.order, "a")
        return self.neg_table[ea]

    def sub(self, a: int, b: int) -> int:
        ea = _require_field_elem(a, self.order, "a")
        eb = _require_field_elem(b, self.order, "b")
        return self.add_table[ea][self.neg_table[eb]]

    def mul(self, a: int, b: int) -> int:
        ea = _require_field_elem(a, self.order, "a")
        eb = _require_field_elem(b, self.order, "b")
        return self.mul_table[ea][eb]

    def inv(self, a: int) -> int:
        ea = _require_field_elem(a, self.order, "a")
        if ea == 0:
            raise ZeroDivisionError("0 has no multiplicative inverse in FiniteField")
        return self.inv_table[ea]

    def div(self, a: int, b: int) -> int:
        ea = _require_field_elem(a, self.order, "a")
        eb = _require_field_elem(b, self.order, "b")
        if eb == 0:
            raise ZeroDivisionError("Division by 0 in FiniteField")
        return self.mul_table[ea][self.inv_table[eb]]

    def square(self, a: int) -> int:
        ea = _require_field_elem(a, self.order, "a")
        return self.mul_table[ea][ea]

    def squares(self) -> Tuple[int, ...]:
        seen = sorted({self.mul_table[x][x] for x in range(self.order)})
        return tuple(seen)

    def non_squares(self) -> Tuple[int, ...]:
        sq_set = {self.mul_table[x][x] for x in range(self.order)}
        return tuple(x for x in range(self.order) if x not in sq_set)


def _get_canonical_field(
    name: str,
    q: int,
    p: int,
    degree: int,
    extension_modulus: PolyCoeffs,
    label: str = "field",
) -> FiniteField:
    """Return a freshly allocated FiniteField built from exact canonical arithmetic."""
    labels, add_t, mul_t, neg_t, inv_t = _build_canonical_tables(p, degree, extension_modulus)
    fresh = object.__new__(FiniteField)
    object.__setattr__(fresh, "name", name)
    object.__setattr__(fresh, "order", q)
    object.__setattr__(fresh, "characteristic", p)
    object.__setattr__(fresh, "degree", degree)
    object.__setattr__(fresh, "extension_modulus", extension_modulus)
    object.__setattr__(fresh, "element_labels", labels)
    object.__setattr__(fresh, "add_table", add_t)
    object.__setattr__(fresh, "mul_table", mul_t)
    object.__setattr__(fresh, "neg_table", neg_t)
    object.__setattr__(fresh, "inv_table", inv_t)
    return fresh


def validate_finite_field(raw: object, label: str = "field") -> FiniteField:
    """Validate raw as an exact FiniteField via single-pass detached reconstruction."""
    if type(raw) is not FiniteField:
        raise ValueError(
            f"{label} must be an exact FiniteField, got {_safe_type_name(raw)}"
        )
    try:
        raw_name = object.__getattribute__(raw, "name")
        raw_order = object.__getattribute__(raw, "order")
        raw_characteristic = object.__getattribute__(raw, "characteristic")
        raw_degree = object.__getattribute__(raw, "degree")
        raw_extension_modulus = object.__getattribute__(raw, "extension_modulus")
        raw_element_labels = object.__getattribute__(raw, "element_labels")
        raw_add_table = object.__getattribute__(raw, "add_table")
        raw_mul_table = object.__getattribute__(raw, "mul_table")
        raw_neg_table = object.__getattribute__(raw, "neg_table")
        raw_inv_table = object.__getattribute__(raw, "inv_table")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required FiniteField attribute: {exc}"
        ) from exc
    (
        valid_name,
        valid_order,
        valid_char,
        valid_deg,
        valid_ext_mod,
        valid_labels,
        valid_add,
        valid_mul,
        valid_neg,
        valid_inv,
    ) = _validate_and_normalize_finite_field_fields(
        raw_name,
        raw_order,
        raw_characteristic,
        raw_degree,
        raw_extension_modulus,
        raw_element_labels,
        raw_add_table,
        raw_mul_table,
        raw_neg_table,
        raw_inv_table,
        label=label,
    )
    fresh = object.__new__(FiniteField)
    object.__setattr__(fresh, "name", valid_name)
    object.__setattr__(fresh, "order", valid_order)
    object.__setattr__(fresh, "characteristic", valid_char)
    object.__setattr__(fresh, "degree", valid_deg)
    object.__setattr__(fresh, "extension_modulus", valid_ext_mod)
    object.__setattr__(fresh, "element_labels", valid_labels)
    object.__setattr__(fresh, "add_table", valid_add)
    object.__setattr__(fresh, "mul_table", valid_mul)
    object.__setattr__(fresh, "neg_table", valid_neg)
    object.__setattr__(fresh, "inv_table", valid_inv)
    return fresh


def make_prime_field(p: int, name: Optional[str] = None) -> FiniteField:
    """Construct and axiom-verify the prime field F_p."""
    p_val = require_strict_int(p, "p")
    if not is_prime(p_val):
        raise ValueError(f"p must be prime, got {p_val}")
    out_name = f"F_{p_val}" if name is None else require_strict_str(name, "name")
    labels, add_table, mul_table, neg_table, inv_table = _build_canonical_tables(p_val, 1, ())
    return FiniteField(
        name=out_name,
        order=p_val,
        characteristic=p_val,
        degree=1,
        extension_modulus=(),
        element_labels=labels,
        add_table=add_table,
        mul_table=mul_table,
        neg_table=neg_table,
        inv_table=inv_table,
    )


def make_quadratic_extension_field(
    p: int,
    c1: int,
    c0: int,
    name: Optional[str] = None,
) -> FiniteField:
    """Construct and axiom-verify F_{p^2} = F_p[u]/(u^2 + c1*u + c0).

    Element indexing maps ``a + b*u`` (``0 <= a, b < p``) to ``a + p*b``, so the
    prime subfield ``F_p`` occupies indices ``0, 1, ..., p - 1`` with additive
    identity ``0`` and multiplicative identity ``1``.
    """
    p_val = require_strict_int(p, "p")
    if not is_prime(p_val):
        raise ValueError(f"p must be prime, got {p_val}")
    c1_val = _require_field_elem(c1, p_val, "c1")
    c0_val = _require_field_elem(c0, p_val, "c0")
    for x in range(p_val):
        if (x * x + c1_val * x + c0_val) % p_val == 0:
            raise ValueError(
                f"u^2 + {c1_val}*u + {c0_val} is reducible over F_{p_val} (root {x})"
            )
    q = p_val * p_val
    out_name = f"F_{q}" if name is None else require_strict_str(name, "name")
    ext_mod: PolyCoeffs = (c0_val, c1_val, 1)
    labels, add_table, mul_table, neg_table, inv_table = _build_canonical_tables(p_val, 2, ext_mod)
    return FiniteField(
        name=out_name,
        order=q,
        characteristic=p_val,
        degree=2,
        extension_modulus=ext_mod,
        element_labels=labels,
        add_table=add_table,
        mul_table=mul_table,
        neg_table=neg_table,
        inv_table=inv_table,
    )


# ---------------------------------------------------------------------------
# 2. QuotientAlgebra: exact F_q[t]/(Q(t)) arithmetic
# ---------------------------------------------------------------------------


def _field_poly_eval_fast(f: FiniteField, coeffs: Tuple[int, ...], x: int) -> int:
    """Evaluate sum coeffs[i] * x^i in a pre-validated FiniteField."""
    add_t = f.add_table
    mul_t = f.mul_table
    acc = 0
    for idx in range(len(coeffs) - 1, -1, -1):
        acc = add_t[mul_t[acc][x]][coeffs[idx]]
    return acc


def _field_is_monic_low_deg_irreducible_fast(f: FiniteField, modulus: PolyCoeffs) -> bool:
    """Exact irreducibility test over a pre-validated FiniteField for degree 1..3."""
    deg = len(modulus) - 1
    if deg == 1:
        return True
    if deg in (2, 3):
        return all(_field_poly_eval_fast(f, modulus, x) != 0 for x in range(f.order))
    raise ValueError(f"Unsupported degree {deg} for low-degree irreducibility test")


def _field_poly_divides_fast(
    f: FiniteField,
    divisor: PolyCoeffs,
    dividend: Tuple[int, ...],
) -> bool:
    """Return True iff monic divisor divides dividend in F_q[t] using exact FiniteField arithmetic."""
    add_t = f.add_table
    mul_t = f.mul_table
    neg_t = f.neg_table
    d = len(divisor) - 1
    rem = list(dividend)
    while len(rem) > 0 and rem[-1] == 0:
        rem.pop()
    while len(rem) - 1 >= d:
        lead = rem[-1]
        shift = len(rem) - 1 - d
        for k in range(d + 1):
            term = mul_t[lead][divisor[k]]
            rem[shift + k] = add_t[rem[shift + k]][neg_t[term]]
        while len(rem) > 0 and rem[-1] == 0:
            rem.pop()
    return len(rem) == 0


def eval_poly_over_field(field: FiniteField, coeffs: PolyCoeffs, x: int) -> int:
    """Evaluate sum coeffs[i] * x^i in FiniteField."""
    f = validate_finite_field(field, "field")
    raw_coeffs = require_strict_tuple(coeffs, "coeffs")
    ex = _require_field_elem(x, f.order, "x")
    valid_coeffs = tuple(
        _require_field_elem(raw_coeffs[idx], f.order, f"coeffs[{idx}]")
        for idx in range(len(raw_coeffs))
    )
    return _field_poly_eval_fast(f, valid_coeffs, ex)


def is_monic_low_deg_irreducible_over_field(field: FiniteField, modulus: PolyCoeffs) -> bool:
    """Exact irreducibility test over F_q for monic polynomials of degree 1, 2, or 3."""
    f = validate_finite_field(field, "field")
    mod = _require_monic_poly(modulus, f.order, "modulus", min_degree=1, max_degree=3)
    return _field_is_monic_low_deg_irreducible_fast(f, mod)


def _validate_and_normalize_quotient_algebra_fields(
    base_field: object,
    modulus: object,
    is_modulus_irreducible: object,
    label: str = "quotient_algebra",
) -> Tuple[FiniteField, PolyCoeffs, bool]:
    valid_field = validate_finite_field(base_field, f"{label}.base_field")
    valid_mod = _require_monic_poly(
        modulus, valid_field.order, f"{label}.modulus", min_degree=1, max_degree=3
    )
    valid_irred = require_strict_bool(
        is_modulus_irreducible, f"{label}.is_modulus_irreducible"
    )
    actual_irred = _field_is_monic_low_deg_irreducible_fast(valid_field, valid_mod)
    if valid_irred != actual_irred:
        raise ValueError(
            f"{label}.is_modulus_irreducible ({valid_irred}) disagrees with actual "
            f"irreducibility ({actual_irred}) of {valid_mod} over {valid_field.name}"
        )
    return valid_field, valid_mod, valid_irred


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class QuotientAlgebra:
    """Immutable quotient algebra R = F_q[t]/(Q(t)) with monic Q of degree 1..3."""

    base_field: FiniteField
    modulus: PolyCoeffs
    is_modulus_irreducible: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError("QuotientAlgebra is immutable and does not support __setstate__")

    def __post_init__(self) -> None:
        raw_base_field = object.__getattribute__(self, "base_field")
        raw_modulus = object.__getattribute__(self, "modulus")
        raw_irred = object.__getattribute__(self, "is_modulus_irreducible")
        valid_field, valid_mod, valid_irred = _validate_and_normalize_quotient_algebra_fields(
            raw_base_field, raw_modulus, raw_irred
        )
        object.__setattr__(self, "base_field", valid_field)
        object.__setattr__(self, "modulus", valid_mod)
        object.__setattr__(self, "is_modulus_irreducible", valid_irred)

    @property
    def degree(self) -> int:
        return len(self.modulus) - 1

    def zero(self) -> QuotientElem:
        return (0,) * self.degree

    def one(self) -> QuotientElem:
        return (1,) + (0,) * (self.degree - 1)

    def scalar(self, c: int) -> QuotientElem:
        ec = _require_field_elem(c, self.base_field.order, "c")
        return (ec,) + (0,) * (self.degree - 1)

    def generator_t(self) -> QuotientElem:
        if self.degree == 1:
            return (self.base_field.neg_table[self.modulus[0]],)
        return (0, 1) + (0,) * (self.degree - 2)

    def add(self, a: QuotientElem, b: QuotientElem) -> QuotientElem:
        ea = _require_quotient_elem(a, self.base_field.order, self.degree, "a")
        eb = _require_quotient_elem(b, self.base_field.order, self.degree, "b")
        add_t = self.base_field.add_table
        return tuple(add_t[ea[i]][eb[i]] for i in range(self.degree))

    def neg(self, a: QuotientElem) -> QuotientElem:
        ea = _require_quotient_elem(a, self.base_field.order, self.degree, "a")
        neg_t = self.base_field.neg_table
        return tuple(neg_t[ea[i]] for i in range(self.degree))

    def sub(self, a: QuotientElem, b: QuotientElem) -> QuotientElem:
        ea = _require_quotient_elem(a, self.base_field.order, self.degree, "a")
        eb = _require_quotient_elem(b, self.base_field.order, self.degree, "b")
        add_t = self.base_field.add_table
        neg_t = self.base_field.neg_table
        return tuple(add_t[ea[i]][neg_t[eb[i]]] for i in range(self.degree))

    def scalar_mul(self, c: int, a: QuotientElem) -> QuotientElem:
        ec = _require_field_elem(c, self.base_field.order, "c")
        ea = _require_quotient_elem(a, self.base_field.order, self.degree, "a")
        mul_t = self.base_field.mul_table
        return tuple(mul_t[ec][ea[i]] for i in range(self.degree))

    def mul(self, a: QuotientElem, b: QuotientElem) -> QuotientElem:
        ea = _require_quotient_elem(a, self.base_field.order, self.degree, "a")
        eb = _require_quotient_elem(b, self.base_field.order, self.degree, "b")
        d = self.degree
        add_t = self.base_field.add_table
        mul_t = self.base_field.mul_table
        neg_t = self.base_field.neg_table
        prod = [0] * (2 * d - 1)
        for i in range(d):
            ai = ea[i]
            if ai == 0:
                continue
            row_mul = mul_t[ai]
            for j in range(d):
                term = row_mul[eb[j]]
                if term != 0:
                    prod[i + j] = add_t[prod[i + j]][term]
        for deg in range(len(prod) - 1, d - 1, -1):
            lead = prod[deg]
            if lead != 0:
                shift = deg - d
                for k in range(d):
                    sub_term = mul_t[lead][self.modulus[k]]
                    prod[shift + k] = add_t[prod[shift + k]][neg_t[sub_term]]
                prod[deg] = 0
        return tuple(prod[:d])

    def eval_poly_at_t(self, coeffs: Tuple[int, ...]) -> QuotientElem:
        """Evaluate polynomial sum coeffs[i] * t^i inside R = F_q[t]/(Q(t))."""
        raw_coeffs = require_strict_tuple(coeffs, "coeffs")
        t = self.generator_t()
        acc = self.zero()
        for idx in range(len(raw_coeffs) - 1, -1, -1):
            c = _require_field_elem(raw_coeffs[idx], self.base_field.order, f"coeffs[{idx}]")
            acc = self.add(self.mul(acc, t), self.scalar(c))
        return acc


def _make_quotient_algebra_fast(f: FiniteField, modulus: PolyCoeffs) -> QuotientAlgebra:
    """Internal QuotientAlgebra builder on an already-validated canonical FiniteField."""
    mod = _require_monic_poly(modulus, f.order, "modulus", min_degree=1, max_degree=3)
    irred = _field_is_monic_low_deg_irreducible_fast(f, mod)
    fresh = object.__new__(QuotientAlgebra)
    object.__setattr__(fresh, "base_field", f)
    object.__setattr__(fresh, "modulus", mod)
    object.__setattr__(fresh, "is_modulus_irreducible", irred)
    return fresh


def validate_quotient_algebra(raw: object, label: str = "quotient_algebra") -> QuotientAlgebra:
    """Validate raw as an exact QuotientAlgebra via single-pass detached reconstruction."""
    if type(raw) is not QuotientAlgebra:
        raise ValueError(
            f"{label} must be an exact QuotientAlgebra, got {_safe_type_name(raw)}"
        )
    try:
        raw_base_field = object.__getattribute__(raw, "base_field")
        raw_modulus = object.__getattribute__(raw, "modulus")
        raw_irred = object.__getattribute__(raw, "is_modulus_irreducible")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required QuotientAlgebra attribute: {exc}"
        ) from exc
    valid_field, valid_mod, valid_irred = _validate_and_normalize_quotient_algebra_fields(
        raw_base_field, raw_modulus, raw_irred, label=label
    )
    fresh = object.__new__(QuotientAlgebra)
    object.__setattr__(fresh, "base_field", valid_field)
    object.__setattr__(fresh, "modulus", valid_mod)
    object.__setattr__(fresh, "is_modulus_irreducible", valid_irred)
    return fresh


def make_quotient_algebra(field: FiniteField, modulus: PolyCoeffs) -> QuotientAlgebra:
    """Construct a validated QuotientAlgebra R = F_q[t]/(modulus)."""
    f = validate_finite_field(field, "field")
    mod = _require_monic_poly(modulus, f.order, "modulus", min_degree=1, max_degree=3)
    irred = _field_is_monic_low_deg_irreducible_fast(f, mod)
    return QuotientAlgebra(base_field=f, modulus=mod, is_modulus_irreducible=irred)


# ---------------------------------------------------------------------------
# 3. Result Dataclasses with Tight Generic Mathematical Invariants
# ---------------------------------------------------------------------------


def _eval_non_square_shear_quotient_fast(
    alg: QuotientAlgebra,
    delta: int,
    point: QuotientPoint,
) -> QuotientPoint:
    """Evaluate F on R^n for pre-validated QuotientAlgebra, delta, and point."""
    x1, x2, x3 = point[0], point[1], point[2]
    y2 = alg.add(x2, alg.mul(x1, x3))
    y3 = alg.add(x3, alg.scalar_mul(delta, alg.mul(x1, x2)))
    return (x1, y2, y3) + point[3:]


def _eval_fiberwise_shear_quotient_fast(
    alg: QuotientAlgebra,
    matrix: Matrix2x2,
    point: QuotientPoint3,
) -> QuotientPoint3:
    """Evaluate F_M on R^3 for pre-validated QuotientAlgebra, matrix, and point."""
    x1, x2, x3 = point
    (a, b), (c, d) = matrix
    mx2 = alg.add(alg.scalar_mul(a, x2), alg.scalar_mul(b, x3))
    mx3 = alg.add(alg.scalar_mul(c, x2), alg.scalar_mul(d, x3))
    return (x1, alg.add(x2, alg.mul(x1, mx2)), alg.add(x3, alg.mul(x1, mx3)))


def _mat2_mul_fast(f: FiniteField, mx: Matrix2x2, my: Matrix2x2) -> Matrix2x2:
    """Exact 2x2 matrix multiplication on pre-validated FiniteField and matrices."""
    add_t = f.add_table
    mul_t = f.mul_table
    return (
        (
            add_t[mul_t[mx[0][0]][my[0][0]]][mul_t[mx[0][1]][my[1][0]]],
            add_t[mul_t[mx[0][0]][my[0][1]]][mul_t[mx[0][1]][my[1][1]]],
        ),
        (
            add_t[mul_t[mx[1][0]][my[0][0]]][mul_t[mx[1][1]][my[1][0]]],
            add_t[mul_t[mx[1][0]][my[0][1]]][mul_t[mx[1][1]][my[1][1]]],
        ),
    )


FieldAxiomCanonicalSpec = Tuple[str, int, int, int, str, PolyCoeffs, int, int, bool]


def _validate_and_normalize_field_axiom_result_fields(
    field_name: object,
    q: object,
    characteristic: object,
    degree: object,
    construction_kind: object,
    extension_modulus: object,
    square_count: object,
    non_square_count: object,
    axioms_verified: object,
    label: str = "field_axiom_result",
) -> Tuple[str, int, int, int, str, PolyCoeffs, int, int, bool]:
    valid_name = require_strict_str(field_name, f"{label}.field_name")
    q_val, p_val, deg_val = _require_prime_power_params(q, characteristic, degree, label)
    valid_kind = require_strict_str(construction_kind, f"{label}.construction_kind")
    if valid_kind not in CONSTRUCTION_KINDS:
        raise ValueError(
            f"{label}.construction_kind must be in {CONSTRUCTION_KINDS}, got {valid_kind!r}"
        )
    expected_kind = (
        "prime_field"
        if deg_val == 1
        else ("quadratic_extension" if deg_val == 2 else "cubic_extension")
    )
    if deg_val not in (1, 2, 3):
        raise ValueError(f"{label}: unsupported extension degree {deg_val}")
    if valid_kind != expected_kind:
        raise ValueError(
            f"{label}: degree {deg_val} requires construction_kind {expected_kind!r}, got {valid_kind!r}"
        )
    valid_mod = _require_extension_modulus(extension_modulus, p_val, deg_val, label)

    sq_cnt = require_strict_int(square_count, f"{label}.square_count")
    nsq_cnt = require_strict_int(non_square_count, f"{label}.non_square_count")
    valid_axioms = require_strict_bool(axioms_verified, f"{label}.axioms_verified")
    if not valid_axioms:
        raise ValueError(f"{label}.axioms_verified must be True")

    # Reconstruct the canonical FiniteField and execute full table-level axiom verification.
    field = _get_canonical_field(valid_name, q_val, p_val, deg_val, valid_mod, label=label)
    verified = verify_finite_field_axioms(field, valid_mod)

    expected_sq = q_val if p_val == 2 else (q_val + 1) // 2
    expected_nsq = 0 if p_val == 2 else (q_val - 1) // 2
    if (
        valid_name != verified.field_name
        or q_val != verified.q
        or p_val != verified.characteristic
        or deg_val != verified.degree
        or valid_kind != verified.construction_kind
        or valid_mod != verified.extension_modulus
    ):
        raise ValueError(
            f"{label}: field metadata disagrees with freshly verified {verified.field_name}"
        )
    if sq_cnt != verified.square_count or sq_cnt != expected_sq:
        raise ValueError(
            f"{label}.square_count must be {expected_sq} for F_{q_val}, got {sq_cnt}"
        )
    if nsq_cnt != verified.non_square_count or nsq_cnt != expected_nsq:
        raise ValueError(
            f"{label}.non_square_count must be {expected_nsq} for F_{q_val}, got {nsq_cnt}"
        )
    if valid_axioms != verified.axioms_verified:
        raise ValueError(f"{label}.axioms_verified must be True")
    return (
        valid_name,
        q_val,
        p_val,
        deg_val,
        valid_kind,
        valid_mod,
        sq_cnt,
        nsq_cnt,
        valid_axioms,
    )


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class FieldAxiomVerificationResult:
    """Verified finite field construction and axiom check summary."""

    field_name: str
    q: int
    characteristic: int
    degree: int
    construction_kind: str
    extension_modulus: PolyCoeffs
    square_count: int
    non_square_count: int
    axioms_verified: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "FieldAxiomVerificationResult is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        raw_field_name = object.__getattribute__(self, "field_name")
        raw_q = object.__getattribute__(self, "q")
        raw_characteristic = object.__getattribute__(self, "characteristic")
        raw_degree = object.__getattribute__(self, "degree")
        raw_construction_kind = object.__getattribute__(self, "construction_kind")
        raw_extension_modulus = object.__getattribute__(self, "extension_modulus")
        raw_square_count = object.__getattribute__(self, "square_count")
        raw_non_square_count = object.__getattribute__(self, "non_square_count")
        raw_axioms_verified = object.__getattribute__(self, "axioms_verified")
        (
            v_name,
            v_q,
            v_p,
            v_deg,
            v_kind,
            v_mod,
            v_sq,
            v_nsq,
            v_ax,
        ) = _validate_and_normalize_field_axiom_result_fields(
            raw_field_name,
            raw_q,
            raw_characteristic,
            raw_degree,
            raw_construction_kind,
            raw_extension_modulus,
            raw_square_count,
            raw_non_square_count,
            raw_axioms_verified,
        )
        object.__setattr__(self, "field_name", v_name)
        object.__setattr__(self, "q", v_q)
        object.__setattr__(self, "characteristic", v_p)
        object.__setattr__(self, "degree", v_deg)
        object.__setattr__(self, "construction_kind", v_kind)
        object.__setattr__(self, "extension_modulus", v_mod)
        object.__setattr__(self, "square_count", v_sq)
        object.__setattr__(self, "non_square_count", v_nsq)
        object.__setattr__(self, "axioms_verified", v_ax)

    def canonical_spec(self) -> FieldAxiomCanonicalSpec:
        return (
            self.field_name,
            self.q,
            self.characteristic,
            self.degree,
            self.construction_kind,
            self.extension_modulus,
            self.square_count,
            self.non_square_count,
            self.axioms_verified,
        )


def validate_field_axiom_result(
    raw: object,
    label: str = "field_axiom_result",
) -> FieldAxiomVerificationResult:
    """Validate raw as an exact FieldAxiomVerificationResult (single-pass detached reconstruction)."""
    if type(raw) is not FieldAxiomVerificationResult:
        raise ValueError(
            f"{label} must be an exact FieldAxiomVerificationResult, got {_safe_type_name(raw)}"
        )
    try:
        raw_field_name = object.__getattribute__(raw, "field_name")
        raw_q = object.__getattribute__(raw, "q")
        raw_characteristic = object.__getattribute__(raw, "characteristic")
        raw_degree = object.__getattribute__(raw, "degree")
        raw_construction_kind = object.__getattribute__(raw, "construction_kind")
        raw_extension_modulus = object.__getattribute__(raw, "extension_modulus")
        raw_square_count = object.__getattribute__(raw, "square_count")
        raw_non_square_count = object.__getattribute__(raw, "non_square_count")
        raw_axioms_verified = object.__getattribute__(raw, "axioms_verified")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required FieldAxiomVerificationResult attribute: {exc}"
        ) from exc
    (
        v_name,
        v_q,
        v_p,
        v_deg,
        v_kind,
        v_mod,
        v_sq,
        v_nsq,
        v_ax,
    ) = _validate_and_normalize_field_axiom_result_fields(
        raw_field_name,
        raw_q,
        raw_characteristic,
        raw_degree,
        raw_construction_kind,
        raw_extension_modulus,
        raw_square_count,
        raw_non_square_count,
        raw_axioms_verified,
        label=label,
    )
    fresh = object.__new__(FieldAxiomVerificationResult)
    object.__setattr__(fresh, "field_name", v_name)
    object.__setattr__(fresh, "q", v_q)
    object.__setattr__(fresh, "characteristic", v_p)
    object.__setattr__(fresh, "degree", v_deg)
    object.__setattr__(fresh, "construction_kind", v_kind)
    object.__setattr__(fresh, "extension_modulus", v_mod)
    object.__setattr__(fresh, "square_count", v_sq)
    object.__setattr__(fresh, "non_square_count", v_nsq)
    object.__setattr__(fresh, "axioms_verified", v_ax)
    return fresh


CounterexampleCanonicalSpec = Tuple[
    str,
    int,
    int,
    int,
    PolyCoeffs,
    int,
    int,
    str,
    int,
    int,
    bool,
    bool,
    int,
    bool,
    bool,
    int,
    int,
    PolyCoeffs,
    bool,
    QuotientPoint,
    QuotientPoint,
    QuotientPoint,
    bool,
    bool,
    bool,
]


def _validate_and_normalize_counterexample_fields(
    field_name: object,
    q: object,
    characteristic: object,
    degree: object,
    extension_modulus: object,
    dimension: object,
    delta: object,
    delta_label: object,
    square_count: object,
    non_square_count: object,
    delta_is_non_square: object,
    fiber_determinants_all_nonzero: object,
    inverse_verified_on_f3_count: object,
    inverse_verified_on_f3: object,
    exhaustive_fn_checked: object,
    exhaustive_fn_points_checked: object,
    exhaustive_fn_image_size: object,
    quotient_modulus: object,
    quotient_modulus_irreducible: object,
    collision_point_a: object,
    collision_point_b: object,
    collision_common_image: object,
    collision_points_distinct: object,
    collision_verified_in_quotient: object,
    not_tame_equivalent_to_id: object,
    label: str = "counterexample_result",
) -> CounterexampleCanonicalSpec:
    v_name = require_strict_str(field_name, f"{label}.field_name")
    v_q, v_p, v_deg = _require_prime_power_params(q, characteristic, degree, label)
    v_ext_mod = _require_extension_modulus(extension_modulus, v_p, v_deg, label)
    if v_p == 2 or v_q % 2 == 0:
        raise ValueError(f"{label}: odd prime power q >= 3 required, got q={v_q}, p={v_p}")
    v_dim = require_strict_int(dimension, f"{label}.dimension")
    if v_dim < 3:
        raise ValueError(f"{label}.dimension must be >= 3, got {v_dim}")

    # Validate collision tuple shapes against v_dim FIRST before any power / sweep computation.
    v_pt_a = _require_quotient_point(collision_point_a, v_q, 2, v_dim, f"{label}.collision_point_a")
    v_pt_b = _require_quotient_point(collision_point_b, v_q, 2, v_dim, f"{label}.collision_point_b")
    v_img = _require_quotient_point(
        collision_common_image, v_q, 2, v_dim, f"{label}.collision_common_image"
    )

    f = _get_canonical_field(v_name, v_q, v_p, v_deg, v_ext_mod, label=label)
    add_t = f.add_table
    mul_t = f.mul_table
    neg_t = f.neg_table
    inv_t = f.inv_table

    v_delta = _require_field_elem(delta, v_q, f"{label}.delta")
    v_delta_label = require_strict_str(delta_label, f"{label}.delta_label")
    if v_delta_label != f.element_labels[v_delta]:
        raise ValueError(
            f"{label}.delta_label ({v_delta_label!r}) must match canonical label "
            f"{f.element_labels[v_delta]!r} for element {v_delta} in {v_name}"
        )

    actual_squares = f.squares()
    actual_non_squares = f.non_squares()
    v_sq = require_strict_int(square_count, f"{label}.square_count")
    v_nsq = require_strict_int(non_square_count, f"{label}.non_square_count")
    if v_sq != len(actual_squares) or v_nsq != len(actual_non_squares):
        raise ValueError(
            f"{label}: invalid square/non-square counts ({v_sq}, {v_nsq}) for {v_name}"
        )
    v_is_nsq = require_strict_bool(delta_is_non_square, f"{label}.delta_is_non_square")
    if not v_is_nsq:
        raise ValueError(f"{label}.delta_is_non_square must be True")
    if v_delta not in actual_non_squares:
        raise ValueError(
            f"{label}: delta={v_delta} ({v_delta_label}) is a square in {v_name}"
        )

    v_det_nz = require_strict_bool(
        fiber_determinants_all_nonzero, f"{label}.fiber_determinants_all_nonzero"
    )
    if not v_det_nz:
        raise ValueError(f"{label}.fiber_determinants_all_nonzero must be True")

    # Independently verify fiber determinant 1 - delta*x1^2 != 0 for all x1 in f.
    for x1 in range(v_q):
        det_val = add_t[1][neg_t[mul_t[v_delta][mul_t[x1][x1]]]]
        if det_val == 0:
            raise ValueError(
                f"{label}: fiber determinant 1 - delta*x1^2 vanished at x1={x1} in {v_name}"
            )

    v_inv_cnt = require_strict_int(
        inverse_verified_on_f3_count, f"{label}.inverse_verified_on_f3_count"
    )
    v_inv_ok = require_strict_bool(inverse_verified_on_f3, f"{label}.inverse_verified_on_f3")
    if v_inv_cnt != v_q ** 3 or not v_inv_ok:
        raise ValueError(
            f"{label}: inverse verification on F_q^3 must check all {v_q ** 3} points"
        )

    # Independently re-verify bilateral inverse on ALL q^3 points of f^3.
    for x1 in range(v_q):
        denom = add_t[1][neg_t[mul_t[v_delta][mul_t[x1][x1]]]]
        inv_denom = inv_t[denom]
        for x2 in range(v_q):
            for x3 in range(v_q):
                y2 = add_t[x2][mul_t[x1][x3]]
                y3 = add_t[x3][mul_t[v_delta][mul_t[x1][x2]]]
                rx2 = mul_t[add_t[y2][neg_t[mul_t[x1][y3]]]][inv_denom]
                rx3 = mul_t[add_t[y3][neg_t[mul_t[v_delta][mul_t[x1][y2]]]]][inv_denom]
                if rx2 != x2 or rx3 != x3:
                    raise ValueError(
                        f"{label}: left inverse G(F(x)) failed at ({x1}, {x2}, {x3}) in {v_name}"
                    )
                gx2 = mul_t[add_t[x2][neg_t[mul_t[x1][x3]]]][inv_denom]
                gx3 = mul_t[add_t[x3][neg_t[mul_t[v_delta][mul_t[x1][x2]]]]][inv_denom]
                fy2 = add_t[gx2][mul_t[x1][gx3]]
                fy3 = add_t[gx3][mul_t[v_delta][mul_t[x1][gx2]]]
                if fy2 != x2 or fy3 != x3:
                    raise ValueError(
                        f"{label}: right inverse F(G(y)) failed at ({x1}, {x2}, {x3}) in {v_name}"
                    )

    v_exh_flag = require_strict_bool(exhaustive_fn_checked, f"{label}.exhaustive_fn_checked")
    v_exh_pts = require_strict_int(
        exhaustive_fn_points_checked, f"{label}.exhaustive_fn_points_checked"
    )
    v_exh_img = require_strict_int(
        exhaustive_fn_image_size, f"{label}.exhaustive_fn_image_size"
    )
    expected_exh_flag = _power_le_limit(v_q, v_dim, EXHAUSTIVE_POINT_LIMIT)
    if v_exh_flag != expected_exh_flag:
        raise ValueError(
            f"{label}.exhaustive_fn_checked must be {expected_exh_flag} for {v_q}^{v_dim} "
            f"(EXHAUSTIVE_POINT_LIMIT = {EXHAUSTIVE_POINT_LIMIT}), got {v_exh_flag}"
        )
    if v_exh_flag:
        expected_pts = v_q ** v_dim
        if v_exh_pts != expected_pts or v_exh_img != expected_pts:
            raise ValueError(
                f"{label}: exhaustive F_q^n counts ({v_exh_pts}, {v_exh_img}) must both equal {expected_pts}"
            )
        seen_images: Set[Tuple[int, ...]] = set()
        for idx in range(expected_pts):
            rem = idx
            digits: List[int] = []
            for _ in range(v_dim):
                digits.append(rem % v_q)
                rem //= v_q
            pt = tuple(digits)
            x1, x2, x3 = pt[0], pt[1], pt[2]
            y2 = add_t[x2][mul_t[x1][x3]]
            y3 = add_t[x3][mul_t[v_delta][mul_t[x1][x2]]]
            seen_images.add((x1, y2, y3) + pt[3:])
        if len(seen_images) != expected_pts:
            raise ValueError(
                f"{label}: exhaustive F_q^n evaluation found collision "
                f"({len(seen_images)} != {expected_pts}) in {v_name}^{v_dim}"
            )
    else:
        if v_exh_pts != 0 or v_exh_img != 0:
            raise ValueError(
                f"{label}: exhaustive counts must be 0 when exhaustive_fn_checked is False"
            )

    v_mod = _require_monic_poly(
        quotient_modulus, v_q, f"{label}.quotient_modulus", min_degree=2, max_degree=2
    )
    expected_c0 = neg_t[inv_t[v_delta]]
    if v_mod != (expected_c0, 0, 1):
        raise ValueError(
            f"{label}.quotient_modulus must equal ({expected_c0}, 0, 1) over {v_name}, got {v_mod}"
        )
    v_mod_irred = require_strict_bool(
        quotient_modulus_irreducible, f"{label}.quotient_modulus_irreducible"
    )
    if not v_mod_irred:
        raise ValueError(f"{label}.quotient_modulus_irreducible must be True")

    alg = _make_quotient_algebra_fast(f, v_mod)
    if not alg.is_modulus_irreducible:
        raise ValueError(
            f"{label}.quotient_modulus {v_mod} is reducible over {v_name}"
        )
    if alg.eval_poly_at_t((neg_t[1], 0, v_delta)) != alg.zero():
        raise ValueError(
            f"{label}: delta*t^2 - 1 does not vanish in {v_name}[t]/{v_mod}"
        )

    v_distinct = require_strict_bool(
        collision_points_distinct, f"{label}.collision_points_distinct"
    )
    v_coll_ok = require_strict_bool(
        collision_verified_in_quotient, f"{label}.collision_verified_in_quotient"
    )
    v_not_tame = require_strict_bool(
        not_tame_equivalent_to_id, f"{label}.not_tame_equivalent_to_id"
    )

    if not (v_distinct and v_coll_ok and v_not_tame):
        raise ValueError(f"{label}: all collision and non-tame flags must be True")
    if v_pt_a == v_pt_b:
        raise ValueError(f"{label}: collision points a and b must be distinct")
    zero_elem = alg.zero()
    t_elem = alg.generator_t()
    neg_one_elem = alg.scalar(neg_t[1])
    if v_pt_a[0] != t_elem or v_pt_b[0] != t_elem or v_img[0] != t_elem:
        raise ValueError(f"{label}: collision points and image must all have x_1 = t")
    if v_pt_a[1] != t_elem:
        raise ValueError(f"{label}: collision_point_a[1] must be t = {t_elem}")
    if v_pt_a[2] != neg_one_elem:
        raise ValueError(
            f"{label}: collision_point_a[2] must be -1 = {neg_one_elem} over {v_name}"
        )
    if v_pt_a[3:] != (zero_elem,) * (v_dim - 3):
        raise ValueError(f"{label}: trailing coordinates of collision_point_a must be 0")
    if v_pt_b[1:] != (zero_elem,) * (v_dim - 1):
        raise ValueError(f"{label}: coordinates x_2..x_n of collision_point_b must be 0")
    if v_img[1:] != (zero_elem,) * (v_dim - 1):
        raise ValueError(f"{label}: coordinates y_2..y_n of collision_common_image must be 0")

    # Independently evaluate F(pt_a) and F(pt_b) in R^n using exact FiniteField arithmetic.
    eval_a = _eval_non_square_shear_quotient_fast(alg, v_delta, v_pt_a)
    eval_b = _eval_non_square_shear_quotient_fast(alg, v_delta, v_pt_b)
    if eval_a != v_img or eval_b != v_img:
        raise ValueError(
            f"{label}: independent evaluation of F(pt_a)/F(pt_b) failed in {v_name}[t]/{v_mod}"
        )

    return (
        v_name,
        v_q,
        v_p,
        v_deg,
        v_ext_mod,
        v_dim,
        v_delta,
        v_delta_label,
        v_sq,
        v_nsq,
        v_is_nsq,
        v_det_nz,
        v_inv_cnt,
        v_inv_ok,
        v_exh_flag,
        v_exh_pts,
        v_exh_img,
        v_mod,
        v_mod_irred,
        v_pt_a,
        v_pt_b,
        v_img,
        v_distinct,
        v_coll_ok,
        v_not_tame,
    )


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class NonSquareCounterexampleResult:
    """Verified universal non-square quadratic shear counterexample over F_q^n."""

    field_name: str
    q: int
    characteristic: int
    degree: int
    extension_modulus: PolyCoeffs
    dimension: int
    delta: int
    delta_label: str
    square_count: int
    non_square_count: int
    delta_is_non_square: bool
    fiber_determinants_all_nonzero: bool
    inverse_verified_on_f3_count: int
    inverse_verified_on_f3: bool
    exhaustive_fn_checked: bool
    exhaustive_fn_points_checked: int
    exhaustive_fn_image_size: int
    quotient_modulus: PolyCoeffs
    quotient_modulus_irreducible: bool
    collision_point_a: QuotientPoint
    collision_point_b: QuotientPoint
    collision_common_image: QuotientPoint
    collision_points_distinct: bool
    collision_verified_in_quotient: bool
    not_tame_equivalent_to_id: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "NonSquareCounterexampleResult is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        raw_field_name = object.__getattribute__(self, "field_name")
        raw_q = object.__getattribute__(self, "q")
        raw_characteristic = object.__getattribute__(self, "characteristic")
        raw_degree = object.__getattribute__(self, "degree")
        raw_extension_modulus = object.__getattribute__(self, "extension_modulus")
        raw_dimension = object.__getattribute__(self, "dimension")
        raw_delta = object.__getattribute__(self, "delta")
        raw_delta_label = object.__getattribute__(self, "delta_label")
        raw_square_count = object.__getattribute__(self, "square_count")
        raw_non_square_count = object.__getattribute__(self, "non_square_count")
        raw_delta_is_non_square = object.__getattribute__(self, "delta_is_non_square")
        raw_fiber_det = object.__getattribute__(self, "fiber_determinants_all_nonzero")
        raw_inv_cnt = object.__getattribute__(self, "inverse_verified_on_f3_count")
        raw_inv_ok = object.__getattribute__(self, "inverse_verified_on_f3")
        raw_exh_flag = object.__getattribute__(self, "exhaustive_fn_checked")
        raw_exh_pts = object.__getattribute__(self, "exhaustive_fn_points_checked")
        raw_exh_img = object.__getattribute__(self, "exhaustive_fn_image_size")
        raw_mod = object.__getattribute__(self, "quotient_modulus")
        raw_mod_irred = object.__getattribute__(self, "quotient_modulus_irreducible")
        raw_pt_a = object.__getattribute__(self, "collision_point_a")
        raw_pt_b = object.__getattribute__(self, "collision_point_b")
        raw_img = object.__getattribute__(self, "collision_common_image")
        raw_distinct = object.__getattribute__(self, "collision_points_distinct")
        raw_coll_ok = object.__getattribute__(self, "collision_verified_in_quotient")
        raw_not_tame = object.__getattribute__(self, "not_tame_equivalent_to_id")
        vals = _validate_and_normalize_counterexample_fields(
            raw_field_name,
            raw_q,
            raw_characteristic,
            raw_degree,
            raw_extension_modulus,
            raw_dimension,
            raw_delta,
            raw_delta_label,
            raw_square_count,
            raw_non_square_count,
            raw_delta_is_non_square,
            raw_fiber_det,
            raw_inv_cnt,
            raw_inv_ok,
            raw_exh_flag,
            raw_exh_pts,
            raw_exh_img,
            raw_mod,
            raw_mod_irred,
            raw_pt_a,
            raw_pt_b,
            raw_img,
            raw_distinct,
            raw_coll_ok,
            raw_not_tame,
        )
        field_names = (
            "field_name",
            "q",
            "characteristic",
            "degree",
            "extension_modulus",
            "dimension",
            "delta",
            "delta_label",
            "square_count",
            "non_square_count",
            "delta_is_non_square",
            "fiber_determinants_all_nonzero",
            "inverse_verified_on_f3_count",
            "inverse_verified_on_f3",
            "exhaustive_fn_checked",
            "exhaustive_fn_points_checked",
            "exhaustive_fn_image_size",
            "quotient_modulus",
            "quotient_modulus_irreducible",
            "collision_point_a",
            "collision_point_b",
            "collision_common_image",
            "collision_points_distinct",
            "collision_verified_in_quotient",
            "not_tame_equivalent_to_id",
        )
        for fname, fval in zip(field_names, vals, strict=True):
            object.__setattr__(self, fname, fval)

    def canonical_spec(self) -> CounterexampleCanonicalSpec:
        return (
            self.field_name,
            self.q,
            self.characteristic,
            self.degree,
            self.extension_modulus,
            self.dimension,
            self.delta,
            self.delta_label,
            self.square_count,
            self.non_square_count,
            self.delta_is_non_square,
            self.fiber_determinants_all_nonzero,
            self.inverse_verified_on_f3_count,
            self.inverse_verified_on_f3,
            self.exhaustive_fn_checked,
            self.exhaustive_fn_points_checked,
            self.exhaustive_fn_image_size,
            self.quotient_modulus,
            self.quotient_modulus_irreducible,
            self.collision_point_a,
            self.collision_point_b,
            self.collision_common_image,
            self.collision_points_distinct,
            self.collision_verified_in_quotient,
            self.not_tame_equivalent_to_id,
        )


def validate_non_square_counterexample_result(
    raw: object,
    label: str = "counterexample_result",
) -> NonSquareCounterexampleResult:
    """Validate raw as an exact NonSquareCounterexampleResult (single-pass detached reconstruction)."""
    if type(raw) is not NonSquareCounterexampleResult:
        raise ValueError(
            f"{label} must be an exact NonSquareCounterexampleResult, got {_safe_type_name(raw)}"
        )
    try:
        raw_field_name = object.__getattribute__(raw, "field_name")
        raw_q = object.__getattribute__(raw, "q")
        raw_characteristic = object.__getattribute__(raw, "characteristic")
        raw_degree = object.__getattribute__(raw, "degree")
        raw_extension_modulus = object.__getattribute__(raw, "extension_modulus")
        raw_dimension = object.__getattribute__(raw, "dimension")
        raw_delta = object.__getattribute__(raw, "delta")
        raw_delta_label = object.__getattribute__(raw, "delta_label")
        raw_square_count = object.__getattribute__(raw, "square_count")
        raw_non_square_count = object.__getattribute__(raw, "non_square_count")
        raw_delta_is_non_square = object.__getattribute__(raw, "delta_is_non_square")
        raw_fiber_det = object.__getattribute__(raw, "fiber_determinants_all_nonzero")
        raw_inv_cnt = object.__getattribute__(raw, "inverse_verified_on_f3_count")
        raw_inv_ok = object.__getattribute__(raw, "inverse_verified_on_f3")
        raw_exh_flag = object.__getattribute__(raw, "exhaustive_fn_checked")
        raw_exh_pts = object.__getattribute__(raw, "exhaustive_fn_points_checked")
        raw_exh_img = object.__getattribute__(raw, "exhaustive_fn_image_size")
        raw_mod = object.__getattribute__(raw, "quotient_modulus")
        raw_mod_irred = object.__getattribute__(raw, "quotient_modulus_irreducible")
        raw_pt_a = object.__getattribute__(raw, "collision_point_a")
        raw_pt_b = object.__getattribute__(raw, "collision_point_b")
        raw_img = object.__getattribute__(raw, "collision_common_image")
        raw_distinct = object.__getattribute__(raw, "collision_points_distinct")
        raw_coll_ok = object.__getattribute__(raw, "collision_verified_in_quotient")
        raw_not_tame = object.__getattribute__(raw, "not_tame_equivalent_to_id")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required NonSquareCounterexampleResult attribute: {exc}"
        ) from exc
    vals = _validate_and_normalize_counterexample_fields(
        raw_field_name,
        raw_q,
        raw_characteristic,
        raw_degree,
        raw_extension_modulus,
        raw_dimension,
        raw_delta,
        raw_delta_label,
        raw_square_count,
        raw_non_square_count,
        raw_delta_is_non_square,
        raw_fiber_det,
        raw_inv_cnt,
        raw_inv_ok,
        raw_exh_flag,
        raw_exh_pts,
        raw_exh_img,
        raw_mod,
        raw_mod_irred,
        raw_pt_a,
        raw_pt_b,
        raw_img,
        raw_distinct,
        raw_coll_ok,
        raw_not_tame,
        label=label,
    )
    fresh = object.__new__(NonSquareCounterexampleResult)
    field_names = (
        "field_name",
        "q",
        "characteristic",
        "degree",
        "extension_modulus",
        "dimension",
        "delta",
        "delta_label",
        "square_count",
        "non_square_count",
        "delta_is_non_square",
        "fiber_determinants_all_nonzero",
        "inverse_verified_on_f3_count",
        "inverse_verified_on_f3",
        "exhaustive_fn_checked",
        "exhaustive_fn_points_checked",
        "exhaustive_fn_image_size",
        "quotient_modulus",
        "quotient_modulus_irreducible",
        "collision_point_a",
        "collision_point_b",
        "collision_common_image",
        "collision_points_distinct",
        "collision_verified_in_quotient",
        "not_tame_equivalent_to_id",
    )
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


ShearMatrixCanonicalSpec = Tuple[
    str,
    int,
    int,
    int,
    PolyCoeffs,
    Matrix2x2,
    int,
    int,
    Tuple[int, int, int],
    bool,
    bool,
    int,
    bool,
    bool,
    bool,
    Matrix2x2,
    Matrix2x2,
    Matrix2x2,
    bool,
    PolyCoeffs,
    QuotientPoint3,
    QuotientPoint3,
    bool,
]


def _validate_and_normalize_shear_matrix_fields(
    field_name: object,
    q: object,
    characteristic: object,
    degree: object,
    extension_modulus: object,
    matrix: object,
    trace: object,
    determinant: object,
    det_poly_coeffs: object,
    is_nilpotent: object,
    det_never_vanishes_on_field: object,
    exhaustive_f3_image_size: object,
    is_bijective_on_f3: object,
    bijective_iff_det_nonzero_holds: object,
    is_tame_equivalent_to_id: object,
    conjugation_matrix_p: object,
    conjugation_matrix_p_inv: object,
    conjugated_normal_form: object,
    conjugation_verified: object,
    obstruction_modulus: object,
    obstruction_collision_a: object,
    obstruction_collision_b: object,
    obstruction_verified: object,
    label: str = "shear_matrix_result",
) -> ShearMatrixCanonicalSpec:
    v_name = require_strict_str(field_name, f"{label}.field_name")
    v_q, v_p, v_deg = _require_prime_power_params(q, characteristic, degree, label)
    v_ext_mod = _require_extension_modulus(extension_modulus, v_p, v_deg, label)

    f = _get_canonical_field(v_name, v_q, v_p, v_deg, v_ext_mod, label=label)
    add_t = f.add_table
    mul_t = f.mul_table
    neg_t = f.neg_table

    v_mat = _require_matrix_2x2(matrix, v_q, f"{label}.matrix")
    v_tr = _require_field_elem(trace, v_q, f"{label}.trace")
    v_det = _require_field_elem(determinant, v_q, f"{label}.determinant")

    raw_dpc = require_strict_tuple(det_poly_coeffs, f"{label}.det_poly_coeffs")
    if len(raw_dpc) != 3:
        raise ValueError(
            f"{label}.det_poly_coeffs must have length 3, got {len(raw_dpc)}"
        )
    v_dpc = (
        _require_field_elem(raw_dpc[0], v_q, f"{label}.det_poly_coeffs[0]"),
        _require_field_elem(raw_dpc[1], v_q, f"{label}.det_poly_coeffs[1]"),
        _require_field_elem(raw_dpc[2], v_q, f"{label}.det_poly_coeffs[2]"),
    )

    # Independently recompute trace, determinant, det_poly, M^2 == 0, det_never_vanishes,
    # and exact exhaustive image size on f^3 using exact FiniteField arithmetic!
    (a, b), (c, d) = v_mat
    actual_tr = add_t[a][d]
    actual_det = add_t[mul_t[a][d]][neg_t[mul_t[b][c]]]
    if v_tr != actual_tr:
        raise ValueError(f"{label}: trace mismatch over {v_name} (got {v_tr}, expected {actual_tr})")
    if v_det != actual_det:
        raise ValueError(
            f"{label}: determinant mismatch over {v_name} (got {v_det}, expected {actual_det})"
        )
    if v_dpc != (1, actual_tr, actual_det):
        raise ValueError(
            f"{label}.det_poly_coeffs must equal (1, trace, determinant) = (1, {actual_tr}, {actual_det}), got {v_dpc}"
        )

    v_nilp = require_strict_bool(is_nilpotent, f"{label}.is_nilpotent")
    actual_nilp = (
        add_t[mul_t[a][a]][mul_t[b][c]] == 0
        and add_t[mul_t[a][b]][mul_t[b][d]] == 0
        and add_t[mul_t[c][a]][mul_t[d][c]] == 0
        and add_t[mul_t[c][b]][mul_t[d][d]] == 0
    )
    if v_nilp != actual_nilp:
        raise ValueError(
            f"{label}: is_nilpotent ({v_nilp}) disagrees with M^2 == 0 ({actual_nilp}) over {v_name}"
        )

    v_det_nz = require_strict_bool(
        det_never_vanishes_on_field, f"{label}.det_never_vanishes_on_field"
    )
    actual_det_nz = all(
        add_t[add_t[1][mul_t[actual_tr][t]]][mul_t[actual_det][mul_t[t][t]]] != 0
        for t in range(v_q)
    )
    if v_det_nz != actual_det_nz:
        raise ValueError(
            f"{label}: det_never_vanishes_on_field ({v_det_nz}) disagrees with actual ({actual_det_nz}) over {v_name}"
        )

    v_img_sz = require_strict_int(
        exhaustive_f3_image_size, f"{label}.exhaustive_f3_image_size"
    )
    seen_images: Set[Tuple[int, int, int]] = set()
    for x1 in range(v_q):
        x1_a = mul_t[x1][a]
        x1_b = mul_t[x1][b]
        x1_c = mul_t[x1][c]
        x1_d = mul_t[x1][d]
        for x2 in range(v_q):
            m00_x2 = add_t[x2][mul_t[x1_a][x2]]
            m10_x2 = mul_t[x1_c][x2]
            for x3 in range(v_q):
                y2 = add_t[m00_x2][mul_t[x1_b][x3]]
                y3 = add_t[add_t[x3][m10_x2]][mul_t[x1_d][x3]]
                seen_images.add((x1, y2, y3))
    actual_img_sz = len(seen_images)
    if v_img_sz != actual_img_sz:
        raise ValueError(
            f"{label}.exhaustive_f3_image_size ({v_img_sz}) disagrees with exact image size "
            f"{actual_img_sz} on {v_name}^3"
        )

    v_bij = require_strict_bool(is_bijective_on_f3, f"{label}.is_bijective_on_f3")
    if v_bij != (actual_img_sz == v_q ** 3):
        raise ValueError(
            f"{label}.is_bijective_on_f3 ({v_bij}) inconsistent with image size {actual_img_sz}/{v_q ** 3}"
        )
    v_iff = require_strict_bool(
        bijective_iff_det_nonzero_holds, f"{label}.bijective_iff_det_nonzero_holds"
    )
    if not v_iff or v_bij != actual_det_nz:
        raise ValueError(
            f"{label}: bijective_iff_det_nonzero must hold (bij={v_bij}, det_nz={actual_det_nz})"
        )
    v_tame = require_strict_bool(
        is_tame_equivalent_to_id, f"{label}.is_tame_equivalent_to_id"
    )
    if v_tame != v_nilp:
        raise ValueError(
            f"{label}: is_tame_equivalent_to_id ({v_tame}) must equal is_nilpotent ({v_nilp})"
        )

    v_p_mat = _require_matrix_2x2(conjugation_matrix_p, v_q, f"{label}.conjugation_matrix_p")
    v_pinv_mat = _require_matrix_2x2(
        conjugation_matrix_p_inv, v_q, f"{label}.conjugation_matrix_p_inv"
    )
    v_nf_mat = _require_matrix_2x2(
        conjugated_normal_form, v_q, f"{label}.conjugated_normal_form"
    )
    v_conj_ok = require_strict_bool(conjugation_verified, f"{label}.conjugation_verified")
    v_obs_ok = require_strict_bool(obstruction_verified, f"{label}.obstruction_verified")

    if v_nilp:
        if v_tr != 0 or v_det != 0:
            raise ValueError(
                f"{label}: nilpotent matrix must have trace == 0 and determinant == 0"
            )
        if not v_bij:
            raise ValueError(f"{label}: every nilpotent shear must be bijective on F_q^3")
        if not v_conj_ok or v_obs_ok:
            raise ValueError(
                f"{label}: nilpotent shear must have conjugation_verified=True, obstruction_verified=False"
            )
        expected_nf = ZERO_MATRIX_2X2 if v_mat == ZERO_MATRIX_2X2 else JORDAN_NILPOTENT_2X2
        if v_nf_mat != expected_nf:
            raise ValueError(
                f"{label}.conjugated_normal_form must be {expected_nf}, got {v_nf_mat}"
            )
        if v_p_mat == ZERO_MATRIX_2X2 or v_pinv_mat == ZERO_MATRIX_2X2:
            raise ValueError(f"{label}: conjugation matrices P and P^-1 cannot be zero")

        # Independently verify P * P^-1 == I_2, P^-1 * P == I_2, P^-1 * M * P == normal_form,
        # and pointwise affine conjugacy on all q^3 points of f^3.
        id2: Matrix2x2 = ((1, 0), (0, 1))
        if _mat2_mul_fast(f, v_p_mat, v_pinv_mat) != id2 or _mat2_mul_fast(f, v_pinv_mat, v_p_mat) != id2:
            raise ValueError(f"{label}: P and P^-1 are not mutual inverses over {v_name}")
        if _mat2_mul_fast(f, v_pinv_mat, _mat2_mul_fast(f, v_mat, v_p_mat)) != v_nf_mat:
            raise ValueError(
                f"{label}: P^-1 * M * P != conjugated_normal_form over {v_name}"
            )
        (p00, p01), (p10, p11) = v_p_mat
        (q00, q01), (q10, q11) = v_pinv_mat
        nf_01 = v_nf_mat[0][1]
        for x1 in range(v_q):
            for x2 in range(v_q):
                for x3 in range(v_q):
                    px2 = add_t[mul_t[p00][x2]][mul_t[p01][x3]]
                    px3 = add_t[mul_t[p10][x2]][mul_t[p11][x3]]
                    m_px2 = add_t[mul_t[a][px2]][mul_t[b][px3]]
                    m_px3 = add_t[mul_t[c][px2]][mul_t[d][px3]]
                    fx2 = add_t[px2][mul_t[x1][m_px2]]
                    fx3 = add_t[px3][mul_t[x1][m_px3]]
                    out2 = add_t[mul_t[q00][fx2]][mul_t[q01][fx3]]
                    out3 = add_t[mul_t[q10][fx2]][mul_t[q11][fx3]]
                    exp2 = add_t[x2][mul_t[nf_01][mul_t[x1][x3]]]
                    if out2 != exp2 or out3 != x3:
                        raise ValueError(
                            f"{label}: pointwise affine conjugacy failed at ({x1}, {x2}, {x3}) over {v_name}"
                        )

        raw_obs_mod = require_strict_tuple(obstruction_modulus, f"{label}.obstruction_modulus")
        if len(raw_obs_mod) != 0:
            raise ValueError(f"{label}: nilpotent shear must have empty obstruction_modulus")
        v_obs_mod: PolyCoeffs = ()
        raw_ca = require_strict_tuple(obstruction_collision_a, f"{label}.obstruction_collision_a")
        raw_cb = require_strict_tuple(obstruction_collision_b, f"{label}.obstruction_collision_b")
        if (
            len(raw_ca) != 3
            or any(type(elem) is not tuple or len(elem) != 0 for elem in raw_ca)
            or len(raw_cb) != 3
            or any(type(elem) is not tuple or len(elem) != 0 for elem in raw_cb)
        ):
            raise ValueError(
                f"{label}: nilpotent shear must have empty obstruction collision sentinels"
            )
        v_ca: QuotientPoint3 = EMPTY_COLLISION_POINT3
        v_cb: QuotientPoint3 = EMPTY_COLLISION_POINT3
    else:
        if v_tr == 0 and v_det == 0:
            raise ValueError(
                f"{label}: non-nilpotent 2x2 matrix cannot have both trace == 0 and determinant == 0"
            )
        if v_conj_ok or not v_obs_ok:
            raise ValueError(
                f"{label}: non-nilpotent shear must have conjugation_verified=False, obstruction_verified=True"
            )
        if (
            v_p_mat != ZERO_MATRIX_2X2
            or v_pinv_mat != ZERO_MATRIX_2X2
            or v_nf_mat != ZERO_MATRIX_2X2
        ):
            raise ValueError(
                f"{label}: non-nilpotent shear must use zero conjugation matrix sentinels"
            )
        v_obs_mod = _require_monic_poly(
            obstruction_modulus, v_q, f"{label}.obstruction_modulus", min_degree=1, max_degree=2
        )
        obs_deg = len(v_obs_mod) - 1
        if v_bij and obs_deg != 2:
            raise ValueError(
                f"{label}: bijective non-nilpotent shear requires degree-2 obstruction modulus, got degree {obs_deg}"
            )
        if not v_bij and obs_deg != 1:
            raise ValueError(
                f"{label}: non-bijective shear requires degree-1 obstruction modulus, got degree {obs_deg}"
            )
        if v_bij and v_det == 0:
            raise ValueError(
                f"{label}: bijective non-nilpotent shear must have nonzero determinant"
            )
        if not _field_is_monic_low_deg_irreducible_fast(f, v_obs_mod):
            raise ValueError(
                f"{label}: obstruction_modulus {v_obs_mod} is reducible over {v_name}"
            )
        if not _field_poly_divides_fast(f, v_obs_mod, v_dpc):
            raise ValueError(
                f"{label}: obstruction_modulus {v_obs_mod} does not divide det(I + tM)={v_dpc} over {v_name}"
            )

        alg = _make_quotient_algebra_fast(f, v_obs_mod)
        if alg.eval_poly_at_t(v_dpc) != alg.zero():
            raise ValueError(
                f"{label}: det(I + tM) does not vanish in {v_name}[t]/{v_obs_mod}"
            )

        pt_a_gen = _require_quotient_point(
            obstruction_collision_a, v_q, obs_deg, 3, f"{label}.obstruction_collision_a"
        )
        pt_b_gen = _require_quotient_point(
            obstruction_collision_b, v_q, obs_deg, 3, f"{label}.obstruction_collision_b"
        )
        v_ca = (pt_a_gen[0], pt_a_gen[1], pt_a_gen[2])
        v_cb = (pt_b_gen[0], pt_b_gen[1], pt_b_gen[2])
        if v_ca == v_cb:
            raise ValueError(f"{label}: obstruction collision points must be distinct")
        t_gen = alg.generator_t()
        zero_e = alg.zero()
        if v_ca[0] != t_gen or v_cb != (t_gen, zero_e, zero_e):
            raise ValueError(
                f"{label}: obstruction collision must compare (t, u, v) against (t, 0, 0) "
                f"for exact generator t={t_gen} of {v_name}[t]/{v_obs_mod}"
            )
        eval_a = _eval_fiberwise_shear_quotient_fast(alg, v_mat, v_ca)
        eval_b = _eval_fiberwise_shear_quotient_fast(alg, v_mat, v_cb)
        if eval_a != v_cb or eval_b != v_cb:
            raise ValueError(
                f"{label}: independent evaluation of F_M(obstruction_collision_a) failed "
                f"in {v_name}[t]/{v_obs_mod}"
            )

    return (
        v_name,
        v_q,
        v_p,
        v_deg,
        v_ext_mod,
        v_mat,
        v_tr,
        v_det,
        v_dpc,
        v_nilp,
        v_det_nz,
        v_img_sz,
        v_bij,
        v_iff,
        v_tame,
        v_p_mat,
        v_pinv_mat,
        v_nf_mat,
        v_conj_ok,
        v_obs_mod,
        v_ca,
        v_cb,
        v_obs_ok,
    )


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class ShearMatrixClassificationResult:
    """Verified complete classification witness for a single matrix M in M_2(F_q)."""

    field_name: str
    q: int
    characteristic: int
    degree: int
    extension_modulus: PolyCoeffs
    matrix: Matrix2x2
    trace: int
    determinant: int
    det_poly_coeffs: Tuple[int, int, int]
    is_nilpotent: bool
    det_never_vanishes_on_field: bool
    exhaustive_f3_image_size: int
    is_bijective_on_f3: bool
    bijective_iff_det_nonzero_holds: bool
    is_tame_equivalent_to_id: bool
    conjugation_matrix_p: Matrix2x2
    conjugation_matrix_p_inv: Matrix2x2
    conjugated_normal_form: Matrix2x2
    conjugation_verified: bool
    obstruction_modulus: PolyCoeffs
    obstruction_collision_a: QuotientPoint3
    obstruction_collision_b: QuotientPoint3
    obstruction_verified: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "ShearMatrixClassificationResult is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        raw_field_name = object.__getattribute__(self, "field_name")
        raw_q = object.__getattribute__(self, "q")
        raw_characteristic = object.__getattribute__(self, "characteristic")
        raw_degree = object.__getattribute__(self, "degree")
        raw_extension_modulus = object.__getattribute__(self, "extension_modulus")
        raw_matrix = object.__getattribute__(self, "matrix")
        raw_trace = object.__getattribute__(self, "trace")
        raw_determinant = object.__getattribute__(self, "determinant")
        raw_det_poly_coeffs = object.__getattribute__(self, "det_poly_coeffs")
        raw_is_nilpotent = object.__getattribute__(self, "is_nilpotent")
        raw_det_nz = object.__getattribute__(self, "det_never_vanishes_on_field")
        raw_img_sz = object.__getattribute__(self, "exhaustive_f3_image_size")
        raw_bij = object.__getattribute__(self, "is_bijective_on_f3")
        raw_iff = object.__getattribute__(self, "bijective_iff_det_nonzero_holds")
        raw_tame = object.__getattribute__(self, "is_tame_equivalent_to_id")
        raw_p_mat = object.__getattribute__(self, "conjugation_matrix_p")
        raw_pinv_mat = object.__getattribute__(self, "conjugation_matrix_p_inv")
        raw_nf_mat = object.__getattribute__(self, "conjugated_normal_form")
        raw_conj_ok = object.__getattribute__(self, "conjugation_verified")
        raw_obs_mod = object.__getattribute__(self, "obstruction_modulus")
        raw_ca = object.__getattribute__(self, "obstruction_collision_a")
        raw_cb = object.__getattribute__(self, "obstruction_collision_b")
        raw_obs_ok = object.__getattribute__(self, "obstruction_verified")
        vals = _validate_and_normalize_shear_matrix_fields(
            raw_field_name,
            raw_q,
            raw_characteristic,
            raw_degree,
            raw_extension_modulus,
            raw_matrix,
            raw_trace,
            raw_determinant,
            raw_det_poly_coeffs,
            raw_is_nilpotent,
            raw_det_nz,
            raw_img_sz,
            raw_bij,
            raw_iff,
            raw_tame,
            raw_p_mat,
            raw_pinv_mat,
            raw_nf_mat,
            raw_conj_ok,
            raw_obs_mod,
            raw_ca,
            raw_cb,
            raw_obs_ok,
        )
        field_names = (
            "field_name",
            "q",
            "characteristic",
            "degree",
            "extension_modulus",
            "matrix",
            "trace",
            "determinant",
            "det_poly_coeffs",
            "is_nilpotent",
            "det_never_vanishes_on_field",
            "exhaustive_f3_image_size",
            "is_bijective_on_f3",
            "bijective_iff_det_nonzero_holds",
            "is_tame_equivalent_to_id",
            "conjugation_matrix_p",
            "conjugation_matrix_p_inv",
            "conjugated_normal_form",
            "conjugation_verified",
            "obstruction_modulus",
            "obstruction_collision_a",
            "obstruction_collision_b",
            "obstruction_verified",
        )
        for fname, fval in zip(field_names, vals, strict=True):
            object.__setattr__(self, fname, fval)

    def canonical_spec(self) -> ShearMatrixCanonicalSpec:
        return (
            self.field_name,
            self.q,
            self.characteristic,
            self.degree,
            self.extension_modulus,
            self.matrix,
            self.trace,
            self.determinant,
            self.det_poly_coeffs,
            self.is_nilpotent,
            self.det_never_vanishes_on_field,
            self.exhaustive_f3_image_size,
            self.is_bijective_on_f3,
            self.bijective_iff_det_nonzero_holds,
            self.is_tame_equivalent_to_id,
            self.conjugation_matrix_p,
            self.conjugation_matrix_p_inv,
            self.conjugated_normal_form,
            self.conjugation_verified,
            self.obstruction_modulus,
            self.obstruction_collision_a,
            self.obstruction_collision_b,
            self.obstruction_verified,
        )


def validate_shear_matrix_classification_result(
    raw: object,
    label: str = "shear_matrix_result",
) -> ShearMatrixClassificationResult:
    """Validate raw as an exact ShearMatrixClassificationResult (single-pass detached reconstruction)."""
    if type(raw) is not ShearMatrixClassificationResult:
        raise ValueError(
            f"{label} must be an exact ShearMatrixClassificationResult, got {_safe_type_name(raw)}"
        )
    try:
        raw_field_name = object.__getattribute__(raw, "field_name")
        raw_q = object.__getattribute__(raw, "q")
        raw_characteristic = object.__getattribute__(raw, "characteristic")
        raw_degree = object.__getattribute__(raw, "degree")
        raw_extension_modulus = object.__getattribute__(raw, "extension_modulus")
        raw_matrix = object.__getattribute__(raw, "matrix")
        raw_trace = object.__getattribute__(raw, "trace")
        raw_determinant = object.__getattribute__(raw, "determinant")
        raw_det_poly_coeffs = object.__getattribute__(raw, "det_poly_coeffs")
        raw_is_nilpotent = object.__getattribute__(raw, "is_nilpotent")
        raw_det_nz = object.__getattribute__(raw, "det_never_vanishes_on_field")
        raw_img_sz = object.__getattribute__(raw, "exhaustive_f3_image_size")
        raw_bij = object.__getattribute__(raw, "is_bijective_on_f3")
        raw_iff = object.__getattribute__(raw, "bijective_iff_det_nonzero_holds")
        raw_tame = object.__getattribute__(raw, "is_tame_equivalent_to_id")
        raw_p_mat = object.__getattribute__(raw, "conjugation_matrix_p")
        raw_pinv_mat = object.__getattribute__(raw, "conjugation_matrix_p_inv")
        raw_nf_mat = object.__getattribute__(raw, "conjugated_normal_form")
        raw_conj_ok = object.__getattribute__(raw, "conjugation_verified")
        raw_obs_mod = object.__getattribute__(raw, "obstruction_modulus")
        raw_ca = object.__getattribute__(raw, "obstruction_collision_a")
        raw_cb = object.__getattribute__(raw, "obstruction_collision_b")
        raw_obs_ok = object.__getattribute__(raw, "obstruction_verified")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required ShearMatrixClassificationResult attribute: {exc}"
        ) from exc
    vals = _validate_and_normalize_shear_matrix_fields(
        raw_field_name,
        raw_q,
        raw_characteristic,
        raw_degree,
        raw_extension_modulus,
        raw_matrix,
        raw_trace,
        raw_determinant,
        raw_det_poly_coeffs,
        raw_is_nilpotent,
        raw_det_nz,
        raw_img_sz,
        raw_bij,
        raw_iff,
        raw_tame,
        raw_p_mat,
        raw_pinv_mat,
        raw_nf_mat,
        raw_conj_ok,
        raw_obs_mod,
        raw_ca,
        raw_cb,
        raw_obs_ok,
        label=label,
    )
    fresh = object.__new__(ShearMatrixClassificationResult)
    field_names = (
        "field_name",
        "q",
        "characteristic",
        "degree",
        "extension_modulus",
        "matrix",
        "trace",
        "determinant",
        "det_poly_coeffs",
        "is_nilpotent",
        "det_never_vanishes_on_field",
        "exhaustive_f3_image_size",
        "is_bijective_on_f3",
        "bijective_iff_det_nonzero_holds",
        "is_tame_equivalent_to_id",
        "conjugation_matrix_p",
        "conjugation_matrix_p_inv",
        "conjugated_normal_form",
        "conjugation_verified",
        "obstruction_modulus",
        "obstruction_collision_a",
        "obstruction_collision_b",
        "obstruction_verified",
    )
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


ExhaustiveShearCanonicalSpec = Tuple[
    str,
    int,
    int,
    int,
    PolyCoeffs,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
    bool,
    bool,
    int,
    int,
    ShearMatrixCanonicalSpec,
    ShearMatrixCanonicalSpec,
    ShearMatrixCanonicalSpec,
]


def _validate_and_normalize_exhaustive_shear_fields(
    field_name: object,
    q: object,
    characteristic: object,
    degree: object,
    extension_modulus: object,
    total_matrices: object,
    bijective_count: object,
    non_bijective_count: object,
    nilpotent_count: object,
    zero_matrix_count: object,
    nonzero_nilpotent_count: object,
    non_tame_bijective_count: object,
    bijective_iff_det_nonzero_all_verified: object,
    nilpotent_conjugations_all_verified: object,
    non_nilpotent_obstructions_all_verified: object,
    linear_obstruction_count: object,
    quadratic_obstruction_count: object,
    sample_nonzero_nilpotent_witness: object,
    sample_non_tame_bijective_witness: object,
    sample_non_bijective_witness: object,
    label: str = "exhaustive_shear_result",
) -> Tuple[
    str,
    int,
    int,
    int,
    PolyCoeffs,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
    bool,
    bool,
    int,
    int,
    ShearMatrixClassificationResult,
    ShearMatrixClassificationResult,
    ShearMatrixClassificationResult,
]:
    v_name = require_strict_str(field_name, f"{label}.field_name")
    v_q, v_p, v_deg = _require_prime_power_params(q, characteristic, degree, label)
    v_ext_mod = _require_extension_modulus(extension_modulus, v_p, v_deg, label)
    f = _get_canonical_field(v_name, v_q, v_p, v_deg, v_ext_mod, label=label)

    v_tot = require_strict_int(total_matrices, f"{label}.total_matrices")
    v_bij = require_strict_int(bijective_count, f"{label}.bijective_count")
    v_nbij = require_strict_int(non_bijective_count, f"{label}.non_bijective_count")
    v_nilp = require_strict_int(nilpotent_count, f"{label}.nilpotent_count")
    v_zero = require_strict_int(zero_matrix_count, f"{label}.zero_matrix_count")
    v_nznilp = require_strict_int(nonzero_nilpotent_count, f"{label}.nonzero_nilpotent_count")
    v_ntb = require_strict_int(non_tame_bijective_count, f"{label}.non_tame_bijective_count")
    v_iff_all = require_strict_bool(
        bijective_iff_det_nonzero_all_verified,
        f"{label}.bijective_iff_det_nonzero_all_verified",
    )
    v_conj_all = require_strict_bool(
        nilpotent_conjugations_all_verified, f"{label}.nilpotent_conjugations_all_verified"
    )
    v_obs_all = require_strict_bool(
        non_nilpotent_obstructions_all_verified,
        f"{label}.non_nilpotent_obstructions_all_verified",
    )
    v_lin_obs = require_strict_int(linear_obstruction_count, f"{label}.linear_obstruction_count")
    v_quad_obs = require_strict_int(
        quadratic_obstruction_count, f"{label}.quadratic_obstruction_count"
    )

    expected_total = v_q ** 4
    expected_nilp = v_q * v_q
    expected_ntb = (v_q * v_q * (v_q - 1) * (v_q - 1)) // 2
    expected_bij = expected_nilp + expected_ntb
    expected_nbij = expected_total - expected_bij

    if v_tot != expected_total:
        raise ValueError(f"{label}.total_matrices must be {expected_total}, got {v_tot}")
    if v_nilp != expected_nilp:
        raise ValueError(f"{label}.nilpotent_count must be {expected_nilp}, got {v_nilp}")
    if v_zero != 1 or v_nznilp != expected_nilp - 1:
        raise ValueError(
            f"{label}: zero/nonzero nilpotent split ({v_zero}, {v_nznilp}) invalid for q={v_q}"
        )
    if v_ntb != expected_ntb:
        raise ValueError(
            f"{label}.non_tame_bijective_count must be {expected_ntb}, got {v_ntb}"
        )
    if v_bij != expected_bij or v_bij < v_nilp or v_ntb != v_bij - v_nilp:
        raise ValueError(f"{label}.bijective_count must be {expected_bij}, got {v_bij}")
    if v_nbij != expected_nbij:
        raise ValueError(
            f"{label}.non_bijective_count must be {expected_nbij}, got {v_nbij}"
        )
    if v_lin_obs != v_nbij or v_quad_obs != v_ntb:
        raise ValueError(
            f"{label}: obstruction degree counts ({v_lin_obs}, {v_quad_obs}) must equal ({v_nbij}, {v_ntb})"
        )
    if not (v_iff_all and v_conj_all and v_obs_all):
        raise ValueError(f"{label}: all exhaustive verification flags must be True")

    # Fully re-verify ALL q^4 matrices in M_2(f) for all small fields (q <= 5, i.e., <= 625 matrices):
    # direct F_q^3 evaluation / bijectivity, nilpotent conjugacy + pointwise affine conjugacy on F_q^3,
    # and non-nilpotent irreducible obstruction quotient-algebra collisions.
    if v_q <= 5:
        fresh_exh = verify_exhaustive_shear_classification(f)
        if (
            v_tot != fresh_exh.total_matrices
            or v_bij != fresh_exh.bijective_count
            or v_nbij != fresh_exh.non_bijective_count
            or v_nilp != fresh_exh.nilpotent_count
            or v_zero != fresh_exh.zero_matrix_count
            or v_nznilp != fresh_exh.nonzero_nilpotent_count
            or v_ntb != fresh_exh.non_tame_bijective_count
            or v_lin_obs != fresh_exh.linear_obstruction_count
            or v_quad_obs != fresh_exh.quadratic_obstruction_count
            or v_iff_all != fresh_exh.bijective_iff_det_nonzero_all_verified
            or v_conj_all != fresh_exh.nilpotent_conjugations_all_verified
            or v_obs_all != fresh_exh.non_nilpotent_obstructions_all_verified
        ):
            raise ValueError(
                f"{label}: counts disagree with full exhaustive verification of M_2({v_name})"
            )

    w_nilp = validate_shear_matrix_classification_result(
        sample_nonzero_nilpotent_witness, f"{label}.sample_nonzero_nilpotent_witness"
    )
    w_ntb = validate_shear_matrix_classification_result(
        sample_non_tame_bijective_witness, f"{label}.sample_non_tame_bijective_witness"
    )
    w_nbij = validate_shear_matrix_classification_result(
        sample_non_bijective_witness, f"{label}.sample_non_bijective_witness"
    )
    for w_label, w in (
        ("sample_nonzero_nilpotent_witness", w_nilp),
        ("sample_non_tame_bijective_witness", w_ntb),
        ("sample_non_bijective_witness", w_nbij),
    ):
        if (
            w.field_name != v_name
            or w.q != v_q
            or w.characteristic != v_p
            or w.degree != v_deg
            or w.extension_modulus != v_ext_mod
        ):
            raise ValueError(
                f"{label}.{w_label} field metadata "
                f"({w.field_name}, {w.q}, {w.characteristic}, {w.degree}, {w.extension_modulus}) "
                f"does not match ({v_name}, {v_q}, {v_p}, {v_deg}, {v_ext_mod})"
            )
    if not w_nilp.is_nilpotent or w_nilp.matrix == ZERO_MATRIX_2X2:
        raise ValueError(
            f"{label}.sample_nonzero_nilpotent_witness must be a nonzero nilpotent matrix"
        )
    if not w_ntb.is_bijective_on_f3 or w_ntb.is_nilpotent:
        raise ValueError(
            f"{label}.sample_non_tame_bijective_witness must be bijective and non-nilpotent"
        )
    if w_nbij.is_bijective_on_f3 or w_nbij.is_nilpotent:
        raise ValueError(
            f"{label}.sample_non_bijective_witness must be non-bijective and non-nilpotent"
        )

    return (
        v_name,
        v_q,
        v_p,
        v_deg,
        v_ext_mod,
        v_tot,
        v_bij,
        v_nbij,
        v_nilp,
        v_zero,
        v_nznilp,
        v_ntb,
        v_iff_all,
        v_conj_all,
        v_obs_all,
        v_lin_obs,
        v_quad_obs,
        w_nilp,
        w_ntb,
        w_nbij,
    )


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class ExhaustiveShearClassificationResult:
    """Verified exhaustive classification of all q^4 matrices in M_2(F_q)."""

    field_name: str
    q: int
    characteristic: int
    degree: int
    extension_modulus: PolyCoeffs
    total_matrices: int
    bijective_count: int
    non_bijective_count: int
    nilpotent_count: int
    zero_matrix_count: int
    nonzero_nilpotent_count: int
    non_tame_bijective_count: int
    bijective_iff_det_nonzero_all_verified: bool
    nilpotent_conjugations_all_verified: bool
    non_nilpotent_obstructions_all_verified: bool
    linear_obstruction_count: int
    quadratic_obstruction_count: int
    sample_nonzero_nilpotent_witness: ShearMatrixClassificationResult
    sample_non_tame_bijective_witness: ShearMatrixClassificationResult
    sample_non_bijective_witness: ShearMatrixClassificationResult

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "ExhaustiveShearClassificationResult is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        raw_field_name = object.__getattribute__(self, "field_name")
        raw_q = object.__getattribute__(self, "q")
        raw_characteristic = object.__getattribute__(self, "characteristic")
        raw_degree = object.__getattribute__(self, "degree")
        raw_extension_modulus = object.__getattribute__(self, "extension_modulus")
        raw_total_matrices = object.__getattribute__(self, "total_matrices")
        raw_bijective_count = object.__getattribute__(self, "bijective_count")
        raw_non_bijective_count = object.__getattribute__(self, "non_bijective_count")
        raw_nilpotent_count = object.__getattribute__(self, "nilpotent_count")
        raw_zero_matrix_count = object.__getattribute__(self, "zero_matrix_count")
        raw_nonzero_nilpotent_count = object.__getattribute__(self, "nonzero_nilpotent_count")
        raw_non_tame_bijective_count = object.__getattribute__(self, "non_tame_bijective_count")
        raw_iff_all = object.__getattribute__(self, "bijective_iff_det_nonzero_all_verified")
        raw_conj_all = object.__getattribute__(self, "nilpotent_conjugations_all_verified")
        raw_obs_all = object.__getattribute__(self, "non_nilpotent_obstructions_all_verified")
        raw_lin_obs = object.__getattribute__(self, "linear_obstruction_count")
        raw_quad_obs = object.__getattribute__(self, "quadratic_obstruction_count")
        raw_w_nilp = object.__getattribute__(self, "sample_nonzero_nilpotent_witness")
        raw_w_ntb = object.__getattribute__(self, "sample_non_tame_bijective_witness")
        raw_w_nbij = object.__getattribute__(self, "sample_non_bijective_witness")
        vals = _validate_and_normalize_exhaustive_shear_fields(
            raw_field_name,
            raw_q,
            raw_characteristic,
            raw_degree,
            raw_extension_modulus,
            raw_total_matrices,
            raw_bijective_count,
            raw_non_bijective_count,
            raw_nilpotent_count,
            raw_zero_matrix_count,
            raw_nonzero_nilpotent_count,
            raw_non_tame_bijective_count,
            raw_iff_all,
            raw_conj_all,
            raw_obs_all,
            raw_lin_obs,
            raw_quad_obs,
            raw_w_nilp,
            raw_w_ntb,
            raw_w_nbij,
        )
        field_names = (
            "field_name",
            "q",
            "characteristic",
            "degree",
            "extension_modulus",
            "total_matrices",
            "bijective_count",
            "non_bijective_count",
            "nilpotent_count",
            "zero_matrix_count",
            "nonzero_nilpotent_count",
            "non_tame_bijective_count",
            "bijective_iff_det_nonzero_all_verified",
            "nilpotent_conjugations_all_verified",
            "non_nilpotent_obstructions_all_verified",
            "linear_obstruction_count",
            "quadratic_obstruction_count",
            "sample_nonzero_nilpotent_witness",
            "sample_non_tame_bijective_witness",
            "sample_non_bijective_witness",
        )
        for fname, fval in zip(field_names, vals, strict=True):
            object.__setattr__(self, fname, fval)

    def canonical_spec(self) -> ExhaustiveShearCanonicalSpec:
        return (
            self.field_name,
            self.q,
            self.characteristic,
            self.degree,
            self.extension_modulus,
            self.total_matrices,
            self.bijective_count,
            self.non_bijective_count,
            self.nilpotent_count,
            self.zero_matrix_count,
            self.nonzero_nilpotent_count,
            self.non_tame_bijective_count,
            self.bijective_iff_det_nonzero_all_verified,
            self.nilpotent_conjugations_all_verified,
            self.non_nilpotent_obstructions_all_verified,
            self.linear_obstruction_count,
            self.quadratic_obstruction_count,
            self.sample_nonzero_nilpotent_witness.canonical_spec(),
            self.sample_non_tame_bijective_witness.canonical_spec(),
            self.sample_non_bijective_witness.canonical_spec(),
        )


def validate_exhaustive_shear_classification_result(
    raw: object,
    label: str = "exhaustive_shear_result",
) -> ExhaustiveShearClassificationResult:
    """Validate raw as an exact ExhaustiveShearClassificationResult (single-pass detached reconstruction)."""
    if type(raw) is not ExhaustiveShearClassificationResult:
        raise ValueError(
            f"{label} must be an exact ExhaustiveShearClassificationResult, got {_safe_type_name(raw)}"
        )
    try:
        raw_field_name = object.__getattribute__(raw, "field_name")
        raw_q = object.__getattribute__(raw, "q")
        raw_characteristic = object.__getattribute__(raw, "characteristic")
        raw_degree = object.__getattribute__(raw, "degree")
        raw_extension_modulus = object.__getattribute__(raw, "extension_modulus")
        raw_total_matrices = object.__getattribute__(raw, "total_matrices")
        raw_bijective_count = object.__getattribute__(raw, "bijective_count")
        raw_non_bijective_count = object.__getattribute__(raw, "non_bijective_count")
        raw_nilpotent_count = object.__getattribute__(raw, "nilpotent_count")
        raw_zero_matrix_count = object.__getattribute__(raw, "zero_matrix_count")
        raw_nonzero_nilpotent_count = object.__getattribute__(raw, "nonzero_nilpotent_count")
        raw_non_tame_bijective_count = object.__getattribute__(raw, "non_tame_bijective_count")
        raw_iff_all = object.__getattribute__(raw, "bijective_iff_det_nonzero_all_verified")
        raw_conj_all = object.__getattribute__(raw, "nilpotent_conjugations_all_verified")
        raw_obs_all = object.__getattribute__(raw, "non_nilpotent_obstructions_all_verified")
        raw_lin_obs = object.__getattribute__(raw, "linear_obstruction_count")
        raw_quad_obs = object.__getattribute__(raw, "quadratic_obstruction_count")
        raw_w_nilp = object.__getattribute__(raw, "sample_nonzero_nilpotent_witness")
        raw_w_ntb = object.__getattribute__(raw, "sample_non_tame_bijective_witness")
        raw_w_nbij = object.__getattribute__(raw, "sample_non_bijective_witness")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required ExhaustiveShearClassificationResult attribute: {exc}"
        ) from exc
    vals = _validate_and_normalize_exhaustive_shear_fields(
        raw_field_name,
        raw_q,
        raw_characteristic,
        raw_degree,
        raw_extension_modulus,
        raw_total_matrices,
        raw_bijective_count,
        raw_non_bijective_count,
        raw_nilpotent_count,
        raw_zero_matrix_count,
        raw_nonzero_nilpotent_count,
        raw_non_tame_bijective_count,
        raw_iff_all,
        raw_conj_all,
        raw_obs_all,
        raw_lin_obs,
        raw_quad_obs,
        raw_w_nilp,
        raw_w_ntb,
        raw_w_nbij,
        label=label,
    )
    fresh = object.__new__(ExhaustiveShearClassificationResult)
    field_names = (
        "field_name",
        "q",
        "characteristic",
        "degree",
        "extension_modulus",
        "total_matrices",
        "bijective_count",
        "non_bijective_count",
        "nilpotent_count",
        "zero_matrix_count",
        "nonzero_nilpotent_count",
        "non_tame_bijective_count",
        "bijective_iff_det_nonzero_all_verified",
        "nilpotent_conjugations_all_verified",
        "non_nilpotent_obstructions_all_verified",
        "linear_obstruction_count",
        "quadratic_obstruction_count",
        "sample_nonzero_nilpotent_witness",
        "sample_non_tame_bijective_witness",
        "sample_non_bijective_witness",
    )
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


def _validate_and_normalize_full_report_fields(
    field_axiom_results: object,
    counterexample_results: object,
    shear_classification_results: object,
    total_fields_verified: object,
    total_counterexamples_verified: object,
    total_matrices_classified: object,
    total_bijective_shears: object,
    total_nilpotent_shears: object,
    total_non_tame_bijective_shears: object,
    label: str = "report",
) -> Tuple[
    Tuple[FieldAxiomVerificationResult, ...],
    Tuple[NonSquareCounterexampleResult, ...],
    Tuple[ExhaustiveShearClassificationResult, ...],
    int,
    int,
    int,
    int,
    int,
    int,
]:
    raw_fields = require_strict_tuple(field_axiom_results, f"{label}.field_axiom_results")
    raw_cex = require_strict_tuple(counterexample_results, f"{label}.counterexample_results")
    raw_shear = require_strict_tuple(
        shear_classification_results, f"{label}.shear_classification_results"
    )
    if len(raw_fields) == 0 or len(raw_cex) == 0 or len(raw_shear) == 0:
        raise ValueError(f"{label}: all three result suites must be nonempty")

    v_fields: List[FieldAxiomVerificationResult] = []
    seen_fields_by_name: dict[str, Tuple[int, int, int, PolyCoeffs]] = {}
    for idx, item in enumerate(raw_fields):
        res = validate_field_axiom_result(item, f"{label}.field_axiom_results[{idx}]")
        if res.field_name in seen_fields_by_name:
            raise ValueError(f"{label}: duplicate field_axiom_result {res.field_name!r}")
        seen_fields_by_name[res.field_name] = (
            res.q,
            res.characteristic,
            res.degree,
            res.extension_modulus,
        )
        v_fields.append(res)

    v_cex: List[NonSquareCounterexampleResult] = []
    seen_cex: Set[Tuple[str, int]] = set()
    for idx, item in enumerate(raw_cex):
        res = validate_non_square_counterexample_result(
            item, f"{label}.counterexample_results[{idx}]"
        )
        key = (res.field_name, res.dimension)
        if key in seen_cex:
            raise ValueError(f"{label}: duplicate counterexample_result {key!r}")
        seen_cex.add(key)
        actual_meta = (res.q, res.characteristic, res.degree, res.extension_modulus)
        expected_meta = seen_fields_by_name.get(res.field_name)
        if expected_meta is None:
            seen_fields_by_name[res.field_name] = actual_meta
        elif actual_meta != expected_meta:
            raise ValueError(
                f"{label}.counterexample_results[{idx}] field metadata {actual_meta} "
                f"for {res.field_name!r} disagrees with earlier metadata {expected_meta}"
            )
        v_cex.append(res)

    v_shear: List[ExhaustiveShearClassificationResult] = []
    seen_shear: Set[str] = set()
    for idx, item in enumerate(raw_shear):
        res = validate_exhaustive_shear_classification_result(
            item, f"{label}.shear_classification_results[{idx}]"
        )
        if res.field_name in seen_shear:
            raise ValueError(f"{label}: duplicate shear_classification_result {res.field_name!r}")
        seen_shear.add(res.field_name)
        actual_meta = (res.q, res.characteristic, res.degree, res.extension_modulus)
        expected_meta = seen_fields_by_name.get(res.field_name)
        if expected_meta is None:
            seen_fields_by_name[res.field_name] = actual_meta
        elif actual_meta != expected_meta:
            raise ValueError(
                f"{label}.shear_classification_results[{idx}] field metadata {actual_meta} "
                f"for {res.field_name!r} disagrees with earlier metadata {expected_meta}"
            )
        v_shear.append(res)

    detached_fields = tuple(v_fields)
    detached_cex = tuple(v_cex)
    detached_shear = tuple(v_shear)

    t_fields = require_strict_int(total_fields_verified, f"{label}.total_fields_verified")
    t_cex = require_strict_int(
        total_counterexamples_verified, f"{label}.total_counterexamples_verified"
    )
    t_mat = require_strict_int(total_matrices_classified, f"{label}.total_matrices_classified")
    t_bij = require_strict_int(total_bijective_shears, f"{label}.total_bijective_shears")
    t_nilp = require_strict_int(total_nilpotent_shears, f"{label}.total_nilpotent_shears")
    t_ntb = require_strict_int(
        total_non_tame_bijective_shears, f"{label}.total_non_tame_bijective_shears"
    )

    if t_fields != len(detached_fields):
        raise ValueError(
            f"{label}.total_fields_verified ({t_fields}) != len(field_axiom_results) ({len(detached_fields)})"
        )
    if t_cex != len(detached_cex):
        raise ValueError(
            f"{label}.total_counterexamples_verified ({t_cex}) != len(counterexample_results) ({len(detached_cex)})"
        )
    sum_mat = sum(r.total_matrices for r in detached_shear)
    sum_bij = sum(r.bijective_count for r in detached_shear)
    sum_nilp = sum(r.nilpotent_count for r in detached_shear)
    sum_ntb = sum(r.non_tame_bijective_count for r in detached_shear)
    if t_mat != sum_mat:
        raise ValueError(f"{label}.total_matrices_classified ({t_mat}) != {sum_mat}")
    if t_bij != sum_bij:
        raise ValueError(f"{label}.total_bijective_shears ({t_bij}) != {sum_bij}")
    if t_nilp != sum_nilp:
        raise ValueError(f"{label}.total_nilpotent_shears ({t_nilp}) != {sum_nilp}")
    if t_ntb != sum_ntb:
        raise ValueError(f"{label}.total_non_tame_bijective_shears ({t_ntb}) != {sum_ntb}")

    return (
        detached_fields,
        detached_cex,
        detached_shear,
        t_fields,
        t_cex,
        t_mat,
        t_bij,
        t_nilp,
        t_ntb,
    )


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class FullVerificationReport:
    """Complete validated report for the quadratic permutation equivalence suite."""

    field_axiom_results: Tuple[FieldAxiomVerificationResult, ...]
    counterexample_results: Tuple[NonSquareCounterexampleResult, ...]
    shear_classification_results: Tuple[ExhaustiveShearClassificationResult, ...]
    total_fields_verified: int
    total_counterexamples_verified: int
    total_matrices_classified: int
    total_bijective_shears: int
    total_nilpotent_shears: int
    total_non_tame_bijective_shears: int

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "FullVerificationReport is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        raw_fields = object.__getattribute__(self, "field_axiom_results")
        raw_cex = object.__getattribute__(self, "counterexample_results")
        raw_shear = object.__getattribute__(self, "shear_classification_results")
        raw_t_fields = object.__getattribute__(self, "total_fields_verified")
        raw_t_cex = object.__getattribute__(self, "total_counterexamples_verified")
        raw_t_mat = object.__getattribute__(self, "total_matrices_classified")
        raw_t_bij = object.__getattribute__(self, "total_bijective_shears")
        raw_t_nilp = object.__getattribute__(self, "total_nilpotent_shears")
        raw_t_ntb = object.__getattribute__(self, "total_non_tame_bijective_shears")
        vals = _validate_and_normalize_full_report_fields(
            raw_fields,
            raw_cex,
            raw_shear,
            raw_t_fields,
            raw_t_cex,
            raw_t_mat,
            raw_t_bij,
            raw_t_nilp,
            raw_t_ntb,
        )
        field_names = (
            "field_axiom_results",
            "counterexample_results",
            "shear_classification_results",
            "total_fields_verified",
            "total_counterexamples_verified",
            "total_matrices_classified",
            "total_bijective_shears",
            "total_nilpotent_shears",
            "total_non_tame_bijective_shears",
        )
        for fname, fval in zip(field_names, vals, strict=True):
            object.__setattr__(self, fname, fval)


def validate_full_verification_report(
    raw: object,
    label: str = "report",
) -> FullVerificationReport:
    """Validate raw as an exact FullVerificationReport (single-pass detached reconstruction)."""
    if type(raw) is not FullVerificationReport:
        raise ValueError(
            f"{label} must be an exact FullVerificationReport, got {_safe_type_name(raw)}"
        )
    try:
        raw_fields = object.__getattribute__(raw, "field_axiom_results")
        raw_cex = object.__getattribute__(raw, "counterexample_results")
        raw_shear = object.__getattribute__(raw, "shear_classification_results")
        raw_t_fields = object.__getattribute__(raw, "total_fields_verified")
        raw_t_cex = object.__getattribute__(raw, "total_counterexamples_verified")
        raw_t_mat = object.__getattribute__(raw, "total_matrices_classified")
        raw_t_bij = object.__getattribute__(raw, "total_bijective_shears")
        raw_t_nilp = object.__getattribute__(raw, "total_nilpotent_shears")
        raw_t_ntb = object.__getattribute__(raw, "total_non_tame_bijective_shears")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required FullVerificationReport attribute: {exc}"
        ) from exc
    vals = _validate_and_normalize_full_report_fields(
        raw_fields,
        raw_cex,
        raw_shear,
        raw_t_fields,
        raw_t_cex,
        raw_t_mat,
        raw_t_bij,
        raw_t_nilp,
        raw_t_ntb,
        label=label,
    )
    fresh = object.__new__(FullVerificationReport)
    field_names = (
        "field_axiom_results",
        "counterexample_results",
        "shear_classification_results",
        "total_fields_verified",
        "total_counterexamples_verified",
        "total_matrices_classified",
        "total_bijective_shears",
        "total_nilpotent_shears",
        "total_non_tame_bijective_shears",
    )
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


# ---------------------------------------------------------------------------
# 4. Core Mathematical Verification Routines
# ---------------------------------------------------------------------------


def verify_finite_field_axioms(
    field: FiniteField,
    extension_modulus: PolyCoeffs = (),
) -> FieldAxiomVerificationResult:
    """Independently verify all finite-field axioms and square/non-square counts."""
    f = validate_finite_field(field, "field")
    kind = (
        "prime_field"
        if f.degree == 1
        else ("quadratic_extension" if f.degree == 2 else "cubic_extension")
    )
    raw_mod = require_strict_tuple(extension_modulus, "extension_modulus")
    if f.degree == 1:
        _require_condition(
            len(raw_mod) == 0,
            f"Prime field {f.name} must not have an extension_modulus",
        )
        mod: PolyCoeffs = ()
    else:
        mod = _require_monic_poly(
            raw_mod,
            f.characteristic,
            "extension_modulus",
            min_degree=f.degree,
            max_degree=f.degree,
        )
        _require_condition(
            mod == f.extension_modulus,
            f"extension_modulus {mod} does not match {f.name}.extension_modulus {f.extension_modulus}",
        )
        _require_condition(
            _field_poly_eval_fast(f, mod, f.characteristic) == 0,
            f"Generator u (index {f.characteristic}) of {f.name} does not satisfy extension_modulus {mod}",
        )
    sq = f.squares()
    nsq = f.non_squares()
    expected_sq = f.order if f.characteristic == 2 else (f.order + 1) // 2
    expected_nsq = 0 if f.characteristic == 2 else (f.order - 1) // 2
    _require_condition(
        len(sq) == expected_sq and len(nsq) == expected_nsq and len(sq) + len(nsq) == f.order,
        f"Squares and non-squares do not partition {f.name}",
    )
    fresh = object.__new__(FieldAxiomVerificationResult)
    object.__setattr__(fresh, "field_name", f.name)
    object.__setattr__(fresh, "q", f.order)
    object.__setattr__(fresh, "characteristic", f.characteristic)
    object.__setattr__(fresh, "degree", f.degree)
    object.__setattr__(fresh, "construction_kind", kind)
    object.__setattr__(fresh, "extension_modulus", mod)
    object.__setattr__(fresh, "square_count", len(sq))
    object.__setattr__(fresh, "non_square_count", len(nsq))
    object.__setattr__(fresh, "axioms_verified", True)
    return fresh


def eval_non_square_shear_field(
    field: FiniteField,
    delta: int,
    point: Tuple[int, ...],
) -> Tuple[int, ...]:
    """Evaluate F(x_1, x_2, x_3, x_4, ..., x_n) = (x_1, x_2 + x_1*x_3, x_3 + delta*x_1*x_2, x_4, ..., x_n)."""
    f = validate_finite_field(field, "field")
    d = _require_field_elem(delta, f.order, "delta")
    pt = require_strict_tuple(point, "point")
    if len(pt) < 3:
        raise ValueError(f"point must have dimension >= 3, got {len(pt)}")
    coords = tuple(_require_field_elem(c, f.order, f"point[{i}]") for i, c in enumerate(pt))
    x1, x2, x3 = coords[0], coords[1], coords[2]
    y2 = f.add_table[x2][f.mul_table[x1][x3]]
    y3 = f.add_table[x3][f.mul_table[d][f.mul_table[x1][x2]]]
    return (x1, y2, y3) + coords[3:]


def eval_non_square_shear_inverse_field(
    field: FiniteField,
    delta: int,
    point: Tuple[int, ...],
) -> Tuple[int, ...]:
    """Evaluate exact inverse G(y_1, y_2, y_3, ...) using fiber determinant 1 - delta*y_1^2."""
    f = validate_finite_field(field, "field")
    d = _require_field_elem(delta, f.order, "delta")
    pt = require_strict_tuple(point, "point")
    if len(pt) < 3:
        raise ValueError(f"point must have dimension >= 3, got {len(pt)}")
    coords = tuple(_require_field_elem(c, f.order, f"point[{i}]") for i, c in enumerate(pt))
    y1, y2, y3 = coords[0], coords[1], coords[2]
    y1_sq = f.mul_table[y1][y1]
    denom = f.sub(1, f.mul_table[d][y1_sq])
    _require_condition(denom != 0, f"Fiber determinant 1 - delta*y1^2 vanished at y1={y1}")
    inv_denom = f.inv_table[denom]
    x2 = f.mul_table[f.sub(y2, f.mul_table[y1][y3])][inv_denom]
    x3 = f.mul_table[f.sub(y3, f.mul_table[d][f.mul_table[y1][y2]])][inv_denom]
    return (y1, x2, x3) + coords[3:]


def eval_non_square_shear_quotient(
    algebra: QuotientAlgebra,
    delta: int,
    point: QuotientPoint,
) -> QuotientPoint:
    """Evaluate F on R^n for R = F_q[t]/(Q(t))."""
    alg = validate_quotient_algebra(algebra, "algebra")
    q = alg.base_field.order
    d = _require_field_elem(delta, q, "delta")
    pt = require_strict_tuple(point, "point")
    if len(pt) < 3:
        raise ValueError(f"point must have dimension >= 3, got {len(pt)}")
    coords = tuple(
        _require_quotient_elem(c, q, alg.degree, f"point[{i}]") for i, c in enumerate(pt)
    )
    return _eval_non_square_shear_quotient_fast(alg, d, coords)


def verify_non_square_counterexample(
    field: FiniteField,
    dimension: int,
    delta: Optional[int] = None,
    exhaustive_limit: int = EXHAUSTIVE_POINT_LIMIT,
) -> NonSquareCounterexampleResult:
    """Verify the universal non-square quadratic shear counterexample on F_q^n."""
    f = validate_finite_field(field, "field")
    n = require_strict_int(dimension, "dimension")
    lim = require_strict_int(exhaustive_limit, "exhaustive_limit")
    if f.characteristic == 2 or f.order % 2 == 0:
        raise ValueError(
            f"Non-square quadratic shear requires odd finite field, got {f.name} (q={f.order})"
        )
    if n < 3:
        raise ValueError(f"dimension must be >= 3, got {n}")
    if lim != EXHAUSTIVE_POINT_LIMIT:
        raise ValueError(
            f"exhaustive_limit must equal EXHAUSTIVE_POINT_LIMIT ({EXHAUSTIVE_POINT_LIMIT}), got {lim}"
        )

    squares = f.squares()
    non_squares = f.non_squares()
    _require_condition(
        len(squares) == (f.order + 1) // 2 and len(non_squares) == (f.order - 1) // 2,
        f"Unexpected square/non-square partition for odd field {f.name}",
    )
    if delta is None:
        chosen_delta = non_squares[0]
    else:
        chosen_delta = _require_field_elem(delta, f.order, "delta")
        _require_condition(
            chosen_delta != 0 and chosen_delta not in squares,
            f"delta={chosen_delta} is a square in {f.name}",
        )

    # 1. Verify fiber determinant 1 - delta*x1^2 != 0 for every x1 in F_q.
    add_t = f.add_table
    mul_t = f.mul_table
    neg_t = f.neg_table
    inv_t = f.inv_table
    q = f.order
    for x1 in range(q):
        det_val = add_t[1][neg_t[mul_t[chosen_delta][mul_t[x1][x1]]]]
        _require_condition(
            det_val != 0,
            f"Fiber determinant vanished at x1={x1} for delta={chosen_delta} in {f.name}",
        )

    # 2. Direct bilateral inverse verification on ALL q^3 points of F_q^3.
    f3_count = 0
    for x1 in range(q):
        denom = add_t[1][neg_t[mul_t[chosen_delta][mul_t[x1][x1]]]]
        inv_denom = inv_t[denom]
        for x2 in range(q):
            for x3 in range(q):
                y2 = add_t[x2][mul_t[x1][x3]]
                y3 = add_t[x3][mul_t[chosen_delta][mul_t[x1][x2]]]
                # G(F(x)) == x
                rx2 = mul_t[add_t[y2][neg_t[mul_t[x1][y3]]]][inv_denom]
                rx3 = mul_t[add_t[y3][neg_t[mul_t[chosen_delta][mul_t[x1][y2]]]]][inv_denom]
                _require_condition(
                    rx2 == x2 and rx3 == x3,
                    f"Left inverse G(F(x)) failed at ({x1}, {x2}, {x3}) in {f.name}",
                )
                # F(G(x)) == x
                gx2 = mul_t[add_t[x2][neg_t[mul_t[x1][x3]]]][inv_denom]
                gx3 = mul_t[add_t[x3][neg_t[mul_t[chosen_delta][mul_t[x1][x2]]]]][inv_denom]
                fy2 = add_t[gx2][mul_t[x1][gx3]]
                fy3 = add_t[gx3][mul_t[chosen_delta][mul_t[x1][gx2]]]
                _require_condition(
                    fy2 == x2 and fy3 == x3,
                    f"Right inverse F(G(y)) failed at ({x1}, {x2}, {x3}) in {f.name}",
                )
                f3_count += 1
    _require_condition(f3_count == q ** 3, "Incomplete F_q^3 inverse sweep")

    # 3. Exhaustive bijection verification over ALL q^n points whenever q^n <= EXHAUSTIVE_POINT_LIMIT.
    if _power_le_limit(q, n, lim):
        total_fn_points = q ** n
        seen_images: Set[Tuple[int, ...]] = set()
        # Enumerate all q^n points by base-q digits (exact integer loop, zero recursion).
        for idx in range(total_fn_points):
            rem = idx
            digits: List[int] = []
            for _ in range(n):
                digits.append(rem % q)
                rem //= q
            pt = tuple(digits)
            x1, x2, x3 = pt[0], pt[1], pt[2]
            y2 = add_t[x2][mul_t[x1][x3]]
            y3 = add_t[x3][mul_t[chosen_delta][mul_t[x1][x2]]]
            img = (x1, y2, y3) + pt[3:]
            seen_images.add(img)
        _require_condition(
            len(seen_images) == total_fn_points,
            f"Exhaustive F_q^n evaluation on {f.name}^{n} found collision: "
            f"{len(seen_images)} != {total_fn_points}",
        )
        exh_checked = True
        exh_points = total_fn_points
        exh_img_size = len(seen_images)
    else:
        exh_checked = False
        exh_points = 0
        exh_img_size = 0

    # 4. Construct R = F_q[t]/(delta*t^2 - 1) = F_q[t]/(t^2 - delta^{-1}) and verify collision.
    c0 = neg_t[inv_t[chosen_delta]]
    modulus: PolyCoeffs = (c0, 0, 1)
    algebra = _make_quotient_algebra_fast(f, modulus)
    _require_condition(
        algebra.is_modulus_irreducible,
        f"Modulus t^2 - delta^-1 unexpectedly reducible over {f.name}",
    )
    # Confirm delta * t^2 - 1 == 0 directly in R.
    rel_eval = algebra.eval_poly_at_t((neg_t[1], 0, chosen_delta))
    _require_condition(
        rel_eval == algebra.zero(),
        f"Relation delta*t^2 - 1 did not vanish in quotient algebra over {f.name}",
    )
    t_elem = algebra.generator_t()
    neg_one_elem = algebra.scalar(neg_t[1])
    zero_elem = algebra.zero()
    trailing = (zero_elem,) * (n - 3)
    pt_a: QuotientPoint = (t_elem, t_elem, neg_one_elem) + trailing
    pt_b: QuotientPoint = (t_elem, zero_elem, zero_elem) + trailing
    expected_img: QuotientPoint = (t_elem, zero_elem, zero_elem) + trailing
    _require_condition(pt_a != pt_b, "Collision witness points must be distinct")

    img_a = _eval_non_square_shear_quotient_fast(algebra, chosen_delta, pt_a)
    img_b = _eval_non_square_shear_quotient_fast(algebra, chosen_delta, pt_b)
    _require_condition(
        img_a == expected_img and img_b == expected_img,
        f"Quotient algebra collision failed over {f.name}^{n}: img_a={img_a}, img_b={img_b}",
    )

    return NonSquareCounterexampleResult(
        field_name=f.name,
        q=f.order,
        characteristic=f.characteristic,
        degree=f.degree,
        extension_modulus=f.extension_modulus,
        dimension=n,
        delta=chosen_delta,
        delta_label=f.element_labels[chosen_delta],
        square_count=len(squares),
        non_square_count=len(non_squares),
        delta_is_non_square=True,
        fiber_determinants_all_nonzero=True,
        inverse_verified_on_f3_count=f3_count,
        inverse_verified_on_f3=True,
        exhaustive_fn_checked=exh_checked,
        exhaustive_fn_points_checked=exh_points,
        exhaustive_fn_image_size=exh_img_size,
        quotient_modulus=modulus,
        quotient_modulus_irreducible=algebra.is_modulus_irreducible,
        collision_point_a=pt_a,
        collision_point_b=pt_b,
        collision_common_image=expected_img,
        collision_points_distinct=True,
        collision_verified_in_quotient=True,
        not_tame_equivalent_to_id=True,
    )


def mat2_mul(field: FiniteField, x: Matrix2x2, y: Matrix2x2) -> Matrix2x2:
    """Exact 2x2 matrix multiplication over FiniteField."""
    f = validate_finite_field(field, "field")
    mx = _require_matrix_2x2(x, f.order, "x")
    my = _require_matrix_2x2(y, f.order, "y")
    return _mat2_mul_fast(f, mx, my)


def mat2_det(field: FiniteField, m: Matrix2x2) -> int:
    """Exact determinant a*d - b*c in FiniteField."""
    f = validate_finite_field(field, "field")
    mm = _require_matrix_2x2(m, f.order, "m")
    return f.sub(f.mul_table[mm[0][0]][mm[1][1]], f.mul_table[mm[0][1]][mm[1][0]])


def mat2_inv(field: FiniteField, m: Matrix2x2) -> Matrix2x2:
    """Exact inverse of an invertible 2x2 matrix over FiniteField."""
    f = validate_finite_field(field, "field")
    mm = _require_matrix_2x2(m, f.order, "m")
    det = f.sub(f.mul_table[mm[0][0]][mm[1][1]], f.mul_table[mm[0][1]][mm[1][0]])
    if det == 0:
        raise ValueError("Singular 2x2 matrix has no inverse")
    inv_det = f.inv_table[det]
    mul_t = f.mul_table
    neg_t = f.neg_table
    return (
        (mul_t[inv_det][mm[1][1]], mul_t[inv_det][neg_t[mm[0][1]]]),
        (mul_t[inv_det][neg_t[mm[1][0]]], mul_t[inv_det][mm[0][0]]),
    )


def eval_fiberwise_shear_field(
    field: FiniteField,
    matrix: Matrix2x2,
    point: Tuple[int, int, int],
) -> Tuple[int, int, int]:
    """Evaluate F_M(x_1, x_2, x_3) = (x_1, x_2 + x_1*(a*x_2 + b*x_3), x_3 + x_1*(c*x_2 + d*x_3))."""
    f = validate_finite_field(field, "field")
    mm = _require_matrix_2x2(matrix, f.order, "matrix")
    pt = require_strict_tuple(point, "point")
    if len(pt) != 3:
        raise ValueError(f"point must have length 3, got {len(pt)}")
    x1 = _require_field_elem(pt[0], f.order, "point[0]")
    x2 = _require_field_elem(pt[1], f.order, "point[1]")
    x3 = _require_field_elem(pt[2], f.order, "point[2]")
    add_t = f.add_table
    mul_t = f.mul_table
    (a, b), (c, d) = mm
    m_x2 = add_t[mul_t[a][x2]][mul_t[b][x3]]
    m_x3 = add_t[mul_t[c][x2]][mul_t[d][x3]]
    return (x1, add_t[x2][mul_t[x1][m_x2]], add_t[x3][mul_t[x1][m_x3]])


def eval_fiberwise_shear_quotient(
    algebra: QuotientAlgebra,
    matrix: Matrix2x2,
    point: QuotientPoint3,
) -> QuotientPoint3:
    """Evaluate F_M on R^3 for R = F_q[t]/(Q(t))."""
    alg = validate_quotient_algebra(algebra, "algebra")
    q = alg.base_field.order
    mm = _require_matrix_2x2(matrix, q, "matrix")
    pt = _require_quotient_point(point, q, alg.degree, 3, "point")
    return _eval_fiberwise_shear_quotient_fast(alg, mm, (pt[0], pt[1], pt[2]))


def _classify_single_matrix_fast(
    f: FiniteField,
    matrix: Matrix2x2,
) -> ShearMatrixClassificationResult:
    """Internal core classifier on a pre-validated FiniteField and 2x2 matrix."""
    q = f.order
    add_t = f.add_table
    mul_t = f.mul_table
    neg_t = f.neg_table
    inv_t = f.inv_table
    (a, b), (c, d) = matrix

    tr = add_t[a][d]
    det = add_t[mul_t[a][d]][neg_t[mul_t[b][c]]]
    det_poly = (1, tr, det)

    # Check M^2 == 0 directly by matrix squaring.
    m2_00 = add_t[mul_t[a][a]][mul_t[b][c]]
    m2_01 = add_t[mul_t[a][b]][mul_t[b][d]]
    m2_10 = add_t[mul_t[c][a]][mul_t[d][c]]
    m2_11 = add_t[mul_t[c][b]][mul_t[d][d]]
    is_nilp = m2_00 == 0 and m2_01 == 0 and m2_10 == 0 and m2_11 == 0
    _require_condition(
        is_nilp == (tr == 0 and det == 0),
        f"Cayley-Hamilton nilpotency equivalence failed at M={matrix} in {f.name}",
    )

    # Check det(I_2 + t*M) = 1 + tr*t + det*t^2 over all t in F_q.
    root_t: Optional[int] = None
    for t in range(q):
        val = add_t[add_t[1][mul_t[tr][t]]][mul_t[det][mul_t[t][t]]]
        if val == 0 and root_t is None:
            root_t = t
    det_never_vanishes = root_t is None

    # Exhaustively evaluate F_M on ALL q^3 points of F_q^3.
    seen_images: Set[Tuple[int, int, int]] = set()
    for x1 in range(q):
        x1_a = mul_t[x1][a]
        x1_b = mul_t[x1][b]
        x1_c = mul_t[x1][c]
        x1_d = mul_t[x1][d]
        for x2 in range(q):
            m00_x2 = add_t[x2][mul_t[x1_a][x2]]
            m10_x2 = mul_t[x1_c][x2]
            for x3 in range(q):
                y2 = add_t[m00_x2][mul_t[x1_b][x3]]
                y3 = add_t[add_t[x3][m10_x2]][mul_t[x1_d][x3]]
                seen_images.add((x1, y2, y3))
    image_size = len(seen_images)
    is_bij = image_size == q ** 3
    _require_condition(
        is_bij == det_never_vanishes,
        f"Bijectivity theorem failed for M={matrix} over {f.name}: "
        f"is_bij={is_bij} (img={image_size}), det_never_vanishes={det_never_vanishes}",
    )

    if is_nilp:
        if matrix == ZERO_MATRIX_2X2:
            p_mat: Matrix2x2 = ((1, 0), (0, 1))
            pinv_mat: Matrix2x2 = ((1, 0), (0, 1))
            nf_mat: Matrix2x2 = ZERO_MATRIX_2X2
        else:
            # Pick v_2 in {e_1, e_2} with v_1 = M v_2 != 0; set P = [v_1 | v_2].
            if a != 0 or c != 0:
                v1 = (a, c)
                v2 = (1, 0)
            else:
                v1 = (b, d)
                v2 = (0, 1)
            p_mat = ((v1[0], v2[0]), (v1[1], v2[1]))
            p_det = add_t[mul_t[p_mat[0][0]][p_mat[1][1]]][neg_t[mul_t[p_mat[0][1]][p_mat[1][0]]]]
            _require_condition(
                p_det != 0,
                f"Constructed basis-change matrix P singular for nilpotent M={matrix} in {f.name}",
            )
            inv_p_det = inv_t[p_det]
            pinv_mat = (
                (mul_t[inv_p_det][p_mat[1][1]], mul_t[inv_p_det][neg_t[p_mat[0][1]]]),
                (mul_t[inv_p_det][neg_t[p_mat[1][0]]], mul_t[inv_p_det][p_mat[0][0]]),
            )
            nf_mat = JORDAN_NILPOTENT_2X2

        # Independently verify P * P^-1 == I_2, P^-1 * P == I_2, and P^-1 * M * P == nf_mat.
        id2: Matrix2x2 = ((1, 0), (0, 1))
        _require_condition(
            _mat2_mul_fast(f, p_mat, pinv_mat) == id2 and _mat2_mul_fast(f, pinv_mat, p_mat) == id2,
            f"Matrix inverse check failed for P={p_mat} over {f.name}",
        )
        conj = _mat2_mul_fast(f, pinv_mat, _mat2_mul_fast(f, matrix, p_mat))
        _require_condition(
            conj == nf_mat,
            f"Conjugation P^-1 M P failed for M={matrix} over {f.name}: got {conj}, expected {nf_mat}",
        )
        # Also verify the affine-map conjugation diag(1, P)^-1 o F_M o diag(1, P) == F_{nf_mat}
        # directly on every point of F_q^3.
        (p00, p01), (p10, p11) = p_mat
        (q00, q01), (q10, q11) = pinv_mat
        nf_01 = nf_mat[0][1]
        for x1 in range(q):
            for x2 in range(q):
                for x3 in range(q):
                    px2 = add_t[mul_t[p00][x2]][mul_t[p01][x3]]
                    px3 = add_t[mul_t[p10][x2]][mul_t[p11][x3]]
                    m_px2 = add_t[mul_t[a][px2]][mul_t[b][px3]]
                    m_px3 = add_t[mul_t[c][px2]][mul_t[d][px3]]
                    fx2 = add_t[px2][mul_t[x1][m_px2]]
                    fx3 = add_t[px3][mul_t[x1][m_px3]]
                    out2 = add_t[mul_t[q00][fx2]][mul_t[q01][fx3]]
                    out3 = add_t[mul_t[q10][fx2]][mul_t[q11][fx3]]
                    exp2 = add_t[x2][mul_t[nf_01][mul_t[x1][x3]]]
                    _require_condition(
                        out2 == exp2 and out3 == x3,
                        f"Pointwise affine conjugation failed at ({x1}, {x2}, {x3}) for M={matrix} over {f.name}",
                    )
        fresh_nilp = object.__new__(ShearMatrixClassificationResult)
        object.__setattr__(fresh_nilp, "field_name", f.name)
        object.__setattr__(fresh_nilp, "q", q)
        object.__setattr__(fresh_nilp, "characteristic", f.characteristic)
        object.__setattr__(fresh_nilp, "degree", f.degree)
        object.__setattr__(fresh_nilp, "extension_modulus", f.extension_modulus)
        object.__setattr__(fresh_nilp, "matrix", matrix)
        object.__setattr__(fresh_nilp, "trace", tr)
        object.__setattr__(fresh_nilp, "determinant", det)
        object.__setattr__(fresh_nilp, "det_poly_coeffs", det_poly)
        object.__setattr__(fresh_nilp, "is_nilpotent", True)
        object.__setattr__(fresh_nilp, "det_never_vanishes_on_field", det_never_vanishes)
        object.__setattr__(fresh_nilp, "exhaustive_f3_image_size", image_size)
        object.__setattr__(fresh_nilp, "is_bijective_on_f3", is_bij)
        object.__setattr__(fresh_nilp, "bijective_iff_det_nonzero_holds", True)
        object.__setattr__(fresh_nilp, "is_tame_equivalent_to_id", True)
        object.__setattr__(fresh_nilp, "conjugation_matrix_p", p_mat)
        object.__setattr__(fresh_nilp, "conjugation_matrix_p_inv", pinv_mat)
        object.__setattr__(fresh_nilp, "conjugated_normal_form", nf_mat)
        object.__setattr__(fresh_nilp, "conjugation_verified", True)
        object.__setattr__(fresh_nilp, "obstruction_modulus", ())
        object.__setattr__(fresh_nilp, "obstruction_collision_a", EMPTY_COLLISION_POINT3)
        object.__setattr__(fresh_nilp, "obstruction_collision_b", EMPTY_COLLISION_POINT3)
        object.__setattr__(fresh_nilp, "obstruction_verified", False)
        return fresh_nilp

    # Non-nilpotent case: construct irreducible monic factor Q(t) of det(I_2 + t*M)
    # and verify an explicit collision (t, u, v) != (t, 0, 0) mapping to (t, 0, 0) in R^3.
    if root_t is not None:
        obs_mod: PolyCoeffs = (neg_t[root_t], 1)
    else:
        _require_condition(
            det != 0,
            f"Irreducible det(I_2 + t*M) must have nonzero quadratic coefficient at M={matrix}",
        )
        inv_det = inv_t[det]
        obs_mod = (inv_det, mul_t[tr][inv_det], 1)

    alg = _make_quotient_algebra_fast(f, obs_mod)
    _require_condition(
        alg.is_modulus_irreducible,
        f"Obstruction modulus {obs_mod} is not irreducible over {f.name}",
    )
    _require_condition(
        _field_poly_divides_fast(f, obs_mod, det_poly),
        f"Obstruction modulus {obs_mod} does not divide det(I_2 + t*M)={det_poly} over {f.name}",
    )
    # Verify det(I_2 + t*M) == 0 inside R = F_q[t]/(obs_mod).
    _require_condition(
        alg.eval_poly_at_t(det_poly) == alg.zero(),
        f"det(I_2 + t*M) did not vanish in R = {f.name}[t]/({obs_mod})",
    )

    t_elem = alg.generator_t()
    one_elem = alg.one()
    zero_elem = alg.zero()
    # Adjugate columns of I_2 + t*M: (1 + d*t, -c*t) and (-b*t, 1 + a*t).
    col1_u = alg.add(one_elem, alg.scalar_mul(d, t_elem))
    col1_v = alg.scalar_mul(neg_t[c], t_elem)
    col2_u = alg.scalar_mul(neg_t[b], t_elem)
    col2_v = alg.add(one_elem, alg.scalar_mul(a, t_elem))
    if col1_u != zero_elem or col1_v != zero_elem:
        u_elem, v_elem = col1_u, col1_v
    elif col2_u != zero_elem or col2_v != zero_elem:
        u_elem, v_elem = col2_u, col2_v
    else:
        # Occurs iff I_2 + t*M == 0 in M_2(R) (scalar matrix M = -r^{-1} I_2).
        u_elem, v_elem = one_elem, zero_elem

    pt_a: QuotientPoint3 = (t_elem, u_elem, v_elem)
    pt_b: QuotientPoint3 = (t_elem, zero_elem, zero_elem)
    _require_condition(pt_a != pt_b, f"Degenerate collision witness for M={matrix}")
    img_a = _eval_fiberwise_shear_quotient_fast(alg, matrix, pt_a)
    img_b = _eval_fiberwise_shear_quotient_fast(alg, matrix, pt_b)
    _require_condition(
        img_a == pt_b and img_b == pt_b,
        f"Obstruction collision failed for M={matrix} over {f.name}: img_a={img_a}, expected={pt_b}",
    )

    fresh_non_nilp = object.__new__(ShearMatrixClassificationResult)
    object.__setattr__(fresh_non_nilp, "field_name", f.name)
    object.__setattr__(fresh_non_nilp, "q", q)
    object.__setattr__(fresh_non_nilp, "characteristic", f.characteristic)
    object.__setattr__(fresh_non_nilp, "degree", f.degree)
    object.__setattr__(fresh_non_nilp, "extension_modulus", f.extension_modulus)
    object.__setattr__(fresh_non_nilp, "matrix", matrix)
    object.__setattr__(fresh_non_nilp, "trace", tr)
    object.__setattr__(fresh_non_nilp, "determinant", det)
    object.__setattr__(fresh_non_nilp, "det_poly_coeffs", det_poly)
    object.__setattr__(fresh_non_nilp, "is_nilpotent", False)
    object.__setattr__(fresh_non_nilp, "det_never_vanishes_on_field", det_never_vanishes)
    object.__setattr__(fresh_non_nilp, "exhaustive_f3_image_size", image_size)
    object.__setattr__(fresh_non_nilp, "is_bijective_on_f3", is_bij)
    object.__setattr__(fresh_non_nilp, "bijective_iff_det_nonzero_holds", True)
    object.__setattr__(fresh_non_nilp, "is_tame_equivalent_to_id", False)
    object.__setattr__(fresh_non_nilp, "conjugation_matrix_p", ZERO_MATRIX_2X2)
    object.__setattr__(fresh_non_nilp, "conjugation_matrix_p_inv", ZERO_MATRIX_2X2)
    object.__setattr__(fresh_non_nilp, "conjugated_normal_form", ZERO_MATRIX_2X2)
    object.__setattr__(fresh_non_nilp, "conjugation_verified", False)
    object.__setattr__(fresh_non_nilp, "obstruction_modulus", obs_mod)
    object.__setattr__(fresh_non_nilp, "obstruction_collision_a", pt_a)
    object.__setattr__(fresh_non_nilp, "obstruction_collision_b", pt_b)
    object.__setattr__(fresh_non_nilp, "obstruction_verified", True)
    return fresh_non_nilp


def classify_shear_matrix(
    field: FiniteField,
    matrix: Matrix2x2,
) -> ShearMatrixClassificationResult:
    """Classify and verify a single 2x2 matrix M in M_2(F_q)."""
    f = validate_finite_field(field, "field")
    mm = _require_matrix_2x2(matrix, f.order, "matrix")
    return _classify_single_matrix_fast(f, mm)


def verify_exhaustive_shear_classification(
    field: FiniteField,
) -> ExhaustiveShearClassificationResult:
    """Exhaustively classify and verify ALL q^4 matrices M in M_2(F_q)."""
    f = validate_finite_field(field, "field")
    q = f.order
    total = 0
    bij_count = 0
    nbij_count = 0
    nilp_count = 0
    zero_count = 0
    nznilp_count = 0
    ntb_count = 0
    lin_obs_count = 0
    quad_obs_count = 0
    w_nilp: Optional[ShearMatrixClassificationResult] = None
    w_ntb: Optional[ShearMatrixClassificationResult] = None
    w_nbij: Optional[ShearMatrixClassificationResult] = None

    for a in range(q):
        for b in range(q):
            for c in range(q):
                for d in range(q):
                    mat: Matrix2x2 = ((a, b), (c, d))
                    res = _classify_single_matrix_fast(f, mat)
                    total += 1
                    if res.is_bijective_on_f3:
                        bij_count += 1
                    else:
                        nbij_count += 1
                    if res.is_nilpotent:
                        nilp_count += 1
                        if mat == ZERO_MATRIX_2X2:
                            zero_count += 1
                        else:
                            nznilp_count += 1
                            if w_nilp is None:
                                w_nilp = res
                    else:
                        obs_deg = len(res.obstruction_modulus) - 1
                        if obs_deg == 1:
                            lin_obs_count += 1
                        else:
                            quad_obs_count += 1
                        if res.is_bijective_on_f3:
                            ntb_count += 1
                            if w_ntb is None:
                                w_ntb = res
                        else:
                            if w_nbij is None:
                                w_nbij = res

    expected_total = q ** 4
    expected_nilp = q * q
    expected_ntb = (q * q * (q - 1) * (q - 1)) // 2
    expected_bij = expected_nilp + expected_ntb
    expected_nbij = expected_total - expected_bij
    _require_condition(
        total == expected_total
        and bij_count == expected_bij
        and nbij_count == expected_nbij
        and nilp_count == expected_nilp
        and zero_count == 1
        and nznilp_count == expected_nilp - 1
        and ntb_count == expected_ntb
        and lin_obs_count == nbij_count
        and quad_obs_count == ntb_count,
        f"Exhaustive shear classification counts disagree with closed forms for {f.name}",
    )
    _require_condition(
        w_nilp is not None and w_ntb is not None and w_nbij is not None,
        f"Missing canonical classification witnesses for {f.name}",
    )
    fresh = object.__new__(ExhaustiveShearClassificationResult)
    object.__setattr__(fresh, "field_name", f.name)
    object.__setattr__(fresh, "q", f.order)
    object.__setattr__(fresh, "characteristic", f.characteristic)
    object.__setattr__(fresh, "degree", f.degree)
    object.__setattr__(fresh, "extension_modulus", f.extension_modulus)
    object.__setattr__(fresh, "total_matrices", total)
    object.__setattr__(fresh, "bijective_count", bij_count)
    object.__setattr__(fresh, "non_bijective_count", nbij_count)
    object.__setattr__(fresh, "nilpotent_count", nilp_count)
    object.__setattr__(fresh, "zero_matrix_count", zero_count)
    object.__setattr__(fresh, "nonzero_nilpotent_count", nznilp_count)
    object.__setattr__(fresh, "non_tame_bijective_count", ntb_count)
    object.__setattr__(fresh, "bijective_iff_det_nonzero_all_verified", True)
    object.__setattr__(fresh, "nilpotent_conjugations_all_verified", True)
    object.__setattr__(fresh, "non_nilpotent_obstructions_all_verified", True)
    object.__setattr__(fresh, "linear_obstruction_count", lin_obs_count)
    object.__setattr__(fresh, "quadratic_obstruction_count", quad_obs_count)
    object.__setattr__(fresh, "sample_nonzero_nilpotent_witness", w_nilp)
    object.__setattr__(fresh, "sample_non_tame_bijective_witness", w_ntb)
    object.__setattr__(fresh, "sample_non_bijective_witness", w_nbij)
    return fresh


# ---------------------------------------------------------------------------
# 5. Default Suites, Canonical Expected Specs, and CLI Entrypoint
# ---------------------------------------------------------------------------


def default_finite_fields() -> Tuple[Tuple[FiniteField, PolyCoeffs], ...]:
    """Return the canonical 8-field verification suite with extension moduli."""
    return (
        (make_prime_field(2, "F_2"), ()),
        (make_prime_field(3, "F_3"), ()),
        (make_quadratic_extension_field(2, 1, 1, "F_4"), (1, 1, 1)),
        (make_prime_field(5, "F_5"), ()),
        (make_prime_field(7, "F_7"), ()),
        (make_quadratic_extension_field(3, 0, 1, "F_9"), (1, 0, 1)),
        (make_prime_field(11, "F_11"), ()),
        (make_prime_field(13, "F_13"), ()),
    )


DEFAULT_FIELD_AXIOM_EXPECTED_SPECS: Tuple[FieldAxiomCanonicalSpec, ...] = (
    ("F_2", 2, 2, 1, "prime_field", (), 2, 0, True),
    ("F_3", 3, 3, 1, "prime_field", (), 2, 1, True),
    ("F_4", 4, 2, 2, "quadratic_extension", (1, 1, 1), 4, 0, True),
    ("F_5", 5, 5, 1, "prime_field", (), 3, 2, True),
    ("F_7", 7, 7, 1, "prime_field", (), 4, 3, True),
    ("F_9", 9, 3, 2, "quadratic_extension", (1, 0, 1), 5, 4, True),
    ("F_11", 11, 11, 1, "prime_field", (), 6, 5, True),
    ("F_13", 13, 13, 1, "prime_field", (), 7, 6, True),
)

DEFAULT_COUNTEREXAMPLE_EXPECTED_SPECS: Tuple[CounterexampleCanonicalSpec, ...] = (
    (
        "F_3", 3, 3, 1, (), 3, 2, "2", 2, 1, True, True, 27, True, True, 27, 27,
        (1, 0, 1), True,
        ((0, 1), (0, 1), (2, 0)),
        ((0, 1), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_3", 3, 3, 1, (), 4, 2, "2", 2, 1, True, True, 27, True, True, 81, 81,
        (1, 0, 1), True,
        ((0, 1), (0, 1), (2, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_3", 3, 3, 1, (), 5, 2, "2", 2, 1, True, True, 27, True, True, 243, 243,
        (1, 0, 1), True,
        ((0, 1), (0, 1), (2, 0), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_5", 5, 5, 1, (), 3, 2, "2", 3, 2, True, True, 125, True, True, 125, 125,
        (2, 0, 1), True,
        ((0, 1), (0, 1), (4, 0)),
        ((0, 1), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_5", 5, 5, 1, (), 4, 2, "2", 3, 2, True, True, 125, True, True, 625, 625,
        (2, 0, 1), True,
        ((0, 1), (0, 1), (4, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_7", 7, 7, 1, (), 3, 3, "3", 4, 3, True, True, 343, True, True, 343, 343,
        (2, 0, 1), True,
        ((0, 1), (0, 1), (6, 0)),
        ((0, 1), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_7", 7, 7, 1, (), 4, 3, "3", 4, 3, True, True, 343, True, True, 2401, 2401,
        (2, 0, 1), True,
        ((0, 1), (0, 1), (6, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_9", 9, 3, 2, (1, 0, 1), 3, 4, "1+u", 5, 4, True, True, 729, True, True, 729, 729,
        (7, 0, 1), True,
        ((0, 1), (0, 1), (2, 0)),
        ((0, 1), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_9", 9, 3, 2, (1, 0, 1), 4, 4, "1+u", 5, 4, True, True, 729, True, False, 0, 0,
        (7, 0, 1), True,
        ((0, 1), (0, 1), (2, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_11", 11, 11, 1, (), 3, 2, "2", 6, 5, True, True, 1331, True, True, 1331, 1331,
        (5, 0, 1), True,
        ((0, 1), (0, 1), (10, 0)),
        ((0, 1), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_11", 11, 11, 1, (), 4, 2, "2", 6, 5, True, True, 1331, True, False, 0, 0,
        (5, 0, 1), True,
        ((0, 1), (0, 1), (10, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_13", 13, 13, 1, (), 3, 2, "2", 7, 6, True, True, 2197, True, True, 2197, 2197,
        (6, 0, 1), True,
        ((0, 1), (0, 1), (12, 0)),
        ((0, 1), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0)),
        True, True, True,
    ),
    (
        "F_13", 13, 13, 1, (), 4, 2, "2", 7, 6, True, True, 2197, True, False, 0, 0,
        (6, 0, 1), True,
        ((0, 1), (0, 1), (12, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        ((0, 1), (0, 0), (0, 0), (0, 0)),
        True, True, True,
    ),
)

DEFAULT_SHEAR_CLASSIFICATION_EXPECTED_SPECS: Tuple[ExhaustiveShearCanonicalSpec, ...] = (
    (
        "F_2", 2, 2, 1, (), 16, 6, 10, 4, 1, 3, 2, True, True, True, 10, 2,
        (
            "F_2", 2, 2, 1, (), ((0, 0), (1, 0)), 0, 0, (1, 0, 0), True, True, 8, True, True, True,
            ((0, 1), (1, 0)), ((0, 1), (1, 0)), ((0, 1), (0, 0)), True,
            (), ((), (), ()), ((), (), ()), False,
        ),
        (
            "F_2", 2, 2, 1, (), ((0, 1), (1, 1)), 1, 1, (1, 1, 1), False, True, 8, True, True, False,
            ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), False,
            (1, 1, 1), ((0, 1), (1, 1), (0, 1)), ((0, 1), (0, 0), (0, 0)), True,
        ),
        (
            "F_2", 2, 2, 1, (), ((0, 0), (0, 1)), 1, 0, (1, 1, 0), False, False, 6, False, True, False,
            ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), False,
            (1, 1), ((1,), (0,), (1,)), ((1,), (0,), (0,)), True,
        ),
    ),
    (
        "F_3", 3, 3, 1, (), 81, 27, 54, 9, 1, 8, 18, True, True, True, 54, 18,
        (
            "F_3", 3, 3, 1, (), ((0, 0), (1, 0)), 0, 0, (1, 0, 0), True, True, 27, True, True, True,
            ((0, 1), (1, 0)), ((0, 1), (1, 0)), ((0, 1), (0, 0)), True,
            (), ((), (), ()), ((), (), ()), False,
        ),
        (
            "F_3", 3, 3, 1, (), ((0, 1), (1, 1)), 1, 2, (1, 1, 2), False, True, 27, True, True, False,
            ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), False,
            (2, 2, 1), ((0, 1), (1, 1), (0, 2)), ((0, 1), (0, 0), (0, 0)), True,
        ),
        (
            "F_3", 3, 3, 1, (), ((0, 0), (0, 1)), 1, 0, (1, 1, 0), False, False, 21, False, True, False,
            ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), False,
            (1, 1), ((2,), (0,), (1,)), ((2,), (0,), (0,)), True,
        ),
    ),
    (
        "F_4", 4, 2, 2, (1, 1, 1), 256, 88, 168, 16, 1, 15, 72, True, True, True, 168, 72,
        (
            "F_4", 4, 2, 2, (1, 1, 1), ((0, 0), (1, 0)), 0, 0, (1, 0, 0), True, True, 64, True, True, True,
            ((0, 1), (1, 0)), ((0, 1), (1, 0)), ((0, 1), (0, 0)), True,
            (), ((), (), ()), ((), (), ()), False,
        ),
        (
            "F_4", 4, 2, 2, (1, 1, 1), ((0, 1), (1, 2)), 2, 1, (1, 2, 1), False, True, 64, True, True, False,
            ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), False,
            (1, 2, 1), ((0, 1), (1, 2), (0, 1)), ((0, 1), (0, 0), (0, 0)), True,
        ),
        (
            "F_4", 4, 2, 2, (1, 1, 1), ((0, 0), (0, 1)), 1, 0, (1, 1, 0), False, False, 52, False, True, False,
            ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), False,
            (1, 1), ((1,), (0,), (1,)), ((1,), (0,), (0,)), True,
        ),
    ),
    (
        "F_5", 5, 5, 1, (), 625, 225, 400, 25, 1, 24, 200, True, True, True, 400, 200,
        (
            "F_5", 5, 5, 1, (), ((0, 0), (1, 0)), 0, 0, (1, 0, 0), True, True, 125, True, True, True,
            ((0, 1), (1, 0)), ((0, 1), (1, 0)), ((0, 1), (0, 0)), True,
            (), ((), (), ()), ((), (), ()), False,
        ),
        (
            "F_5", 5, 5, 1, (), ((0, 1), (1, 2)), 2, 4, (1, 2, 4), False, True, 125, True, True, False,
            ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), False,
            (4, 3, 1), ((0, 1), (1, 2), (0, 4)), ((0, 1), (0, 0), (0, 0)), True,
        ),
        (
            "F_5", 5, 5, 1, (), ((0, 0), (0, 1)), 1, 0, (1, 1, 0), False, False, 105, False, True, False,
            ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), False,
            (1, 1), ((4,), (0,), (1,)), ((4,), (0,), (0,)), True,
        ),
    ),
)


def run_full_verification() -> FullVerificationReport:
    """Execute the full verification suite and return a validated report."""
    field_specs = default_finite_fields()
    field_by_name = {}
    field_axiom_results: List[FieldAxiomVerificationResult] = []
    for field, ext_mod in field_specs:
        field_axiom_results.append(verify_finite_field_axioms(field, ext_mod))
        field_by_name[field.name] = field

    cex_targets: Tuple[Tuple[str, int], ...] = (
        ("F_3", 3),
        ("F_3", 4),
        ("F_3", 5),
        ("F_5", 3),
        ("F_5", 4),
        ("F_7", 3),
        ("F_7", 4),
        ("F_9", 3),
        ("F_9", 4),
        ("F_11", 3),
        ("F_11", 4),
        ("F_13", 3),
        ("F_13", 4),
    )
    counterexample_results = tuple(
        verify_non_square_counterexample(field_by_name[fname], dim)
        for fname, dim in cex_targets
    )

    shear_targets: Tuple[str, ...] = ("F_2", "F_3", "F_4", "F_5")
    shear_results = tuple(
        verify_exhaustive_shear_classification(field_by_name[fname])
        for fname in shear_targets
    )

    return FullVerificationReport(
        field_axiom_results=tuple(field_axiom_results),
        counterexample_results=counterexample_results,
        shear_classification_results=shear_results,
        total_fields_verified=len(field_axiom_results),
        total_counterexamples_verified=len(counterexample_results),
        total_matrices_classified=sum(r.total_matrices for r in shear_results),
        total_bijective_shears=sum(r.bijective_count for r in shear_results),
        total_nilpotent_shears=sum(r.nilpotent_count for r in shear_results),
        total_non_tame_bijective_shears=sum(r.non_tame_bijective_count for r in shear_results),
    )


def _validate_default_cli_report(report: object) -> FullVerificationReport:
    """Strictly verify EVERY field of EVERY entry of the default CLI report."""
    rep = validate_full_verification_report(report, "report")

    got_fields = tuple(r.canonical_spec() for r in rep.field_axiom_results)
    _require_condition(
        got_fields == DEFAULT_FIELD_AXIOM_EXPECTED_SPECS,
        "Default CLI report field_axiom_results does not match exact canonical specs",
    )

    got_cex = tuple(r.canonical_spec() for r in rep.counterexample_results)
    _require_condition(
        got_cex == DEFAULT_COUNTEREXAMPLE_EXPECTED_SPECS,
        "Default CLI report counterexample_results does not match exact canonical specs",
    )

    got_shear = tuple(r.canonical_spec() for r in rep.shear_classification_results)
    _require_condition(
        got_shear == DEFAULT_SHEAR_CLASSIFICATION_EXPECTED_SPECS,
        "Default CLI report shear_classification_results does not match exact canonical specs",
    )

    _require_condition(
        rep.total_fields_verified == 8,
        f"Expected 8 verified finite fields, got {rep.total_fields_verified}",
    )
    _require_condition(
        rep.total_counterexamples_verified == 13,
        f"Expected 13 verified counterexample cases, got {rep.total_counterexamples_verified}",
    )
    _require_condition(
        rep.total_matrices_classified == 978,
        f"Expected 978 classified matrices, got {rep.total_matrices_classified}",
    )
    _require_condition(
        rep.total_bijective_shears == 346,
        f"Expected 346 bijective shears, got {rep.total_bijective_shears}",
    )
    _require_condition(
        rep.total_nilpotent_shears == 54,
        f"Expected 54 nilpotent shears, got {rep.total_nilpotent_shears}",
    )
    _require_condition(
        rep.total_non_tame_bijective_shears == 292,
        f"Expected 292 non-tame bijective shears, got {rep.total_non_tame_bijective_shears}",
    )
    return rep


def _format_validated_report(rep: FullVerificationReport) -> str:
    """Format an already-detached FullVerificationReport as an exact plain-text summary."""
    lines: List[str] = [
        "=== Quadratic Permutation Equivalence: Exact Finite-Field Verification ===",
        "",
        f"1. Finite Field Axiom Verification ({rep.total_fields_verified} fields)",
    ]
    for r in rep.field_axiom_results:
        mod_desc = "prime" if r.degree == 1 else f"mod={r.extension_modulus}"
        lines.append(
            f"   {r.field_name:4s} q={r.q:2d} (char={r.characteristic:2d}, deg={r.degree}) "
            f"[{mod_desc:13s}] squares={r.square_count:2d} non_squares={r.non_square_count:2d} OK"
        )

    lines.append("")
    lines.append(
        f"2. Universal Non-Square Quadratic Shear Counterexamples "
        f"({rep.total_counterexamples_verified} cases)"
    )
    for r in rep.counterexample_results:
        exh_str = (
            f"exh={r.exhaustive_fn_points_checked:4d}/{r.exhaustive_fn_image_size:4d}"
            if r.exhaustive_fn_checked
            else f"exh=skipped(>{EXHAUSTIVE_POINT_LIMIT})"
        )
        lines.append(
            f"   {r.field_name:4s}^{r.dimension} delta={r.delta_label:3s} (idx={r.delta}) "
            f"inv_F3={r.inverse_verified_on_f3_count:4d} {exh_str:18s} "
            f"R=F[t]/{r.quotient_modulus} collision=OK (F !~ id)"
        )

    lines.append("")
    lines.append(
        f"3. Exhaustive M_2(F_q) Fiberwise-Linear Shear Classification "
        f"({rep.total_matrices_classified} matrices total: "
        f"{rep.total_bijective_shears} bijective, "
        f"{rep.total_nilpotent_shears} nilpotent/tame, "
        f"{rep.total_non_tame_bijective_shears} non-tame quadratic permutations)"
    )
    for r in rep.shear_classification_results:
        lines.append(
            f"   {r.field_name:4s} (char={r.characteristic}) total={r.total_matrices:3d} "
            f"bij={r.bijective_count:3d} nilp={r.nilpotent_count:2d} "
            f"non_tame_bij={r.non_tame_bijective_count:3d} "
            f"obs_deg(1/2)=({r.linear_obstruction_count:3d}/{r.quadratic_obstruction_count:3d}) OK"
        )

    lines.append("")
    lines.append("ALL QUADRATIC PERMUTATION EQUIVALENCE CHECKS PASSED.")
    return "\n".join(lines)


def format_report(report: FullVerificationReport) -> str:
    """Validate and format a FullVerificationReport from a freshly detached snapshot."""
    rep = validate_full_verification_report(report, "report")
    return _format_validated_report(rep)


def main() -> int:
    verified_report = _validate_default_cli_report(run_full_verification())
    print(_format_validated_report(verified_report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
