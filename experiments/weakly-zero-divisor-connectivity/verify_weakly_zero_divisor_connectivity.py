#!/usr/bin/env python3
"""Exact finite-ring verifier for weakly zero-divisor graph connectivity.

Accompanies the Lean 4 formalization in ``TruthMines/WeaklyZeroDivisorConnectivity/``
resolving Problems 5.1 and 5.2 of Mohd Shariq and Jitender Kumar
(``arXiv:2609.02103``) on the weakly zero-divisor graph ``WGamma(R)`` of a
commutative ring ``R`` with unity.

Scope of Python vs Lean:
  - The universal theorem for arbitrary commutative rings with unity and
    nonempty ``Z(R)*`` (including infinite, non-Artinian rings and rings with
    infinitely many minimal primes, excluding integral domains and the zero
    ring where ``WGamma(R)`` is empty) is proved in Lean under
    ``TruthMines/WeaklyZeroDivisorConnectivity/``.
  - For empty ``Z(R)*`` (integral domains, tested as boundary cases in the unit
    tests), this Python verifier adopts the convention ``kappa = delta = 0``.
  - This Python script provides an independent, exact computational
    verification across a concrete suite of 20 core finite commutative rings
    (modular rings, field products, Boolean rings, non-reduced local rings,
    and mixed Artinian rings) plus 13 finite-truncation sanity checks of
    infinite-ring families (``Z/mZ x F_2``, ``F_2^k``, ``F_2[x]/(x^d)``, and
    ``F_2[x,y]/(x^2,xy,y^3)`` as a finite truncation of the infinite
    non-Artinian embedded-prime ring ``F_2[x,y]/(x^2,xy)``; since every finite
    commutative ring is Artinian of Krull dimension 0, every prime ideal of
    ``F_2[x,y]/(x^2,xy,y^3)`` is minimal).

For each finite commutative ring ``R``, this script:
  1. Validates all commutative-ring-with-unity axioms directly on a freshly
     constructed immutable copy of the addition and multiplication tables.
  2. Constructs ``WGamma(R)`` directly from the multiplication table on the
     vertex set ``Z(R)*`` of nonzero zero-divisors, with ``x ~ y`` iff
     ``x != y`` and there exist ``w in ann(x)*`` and ``z in ann(y)*`` with
     ``w * z = 0``.
  3. Verifies exact transitivity of non-adjacency (complete multipartiteness)
     and non-edgelessness (at least two parts whenever ``|Z(R)*| >= 2``).
  4. Verifies the prime-ideal field-localization correspondence for every
     non-singleton equivalence class ``C`` (``|C| >= 2``): for every ``x in C``,
     ``S_x = ann(x)*`` is multiplicatively closed, ``P_x = {a in R : exists
     r in S_x, a * r = 0}`` is a minimal prime ideal whose localization
     ``R_{P_x}`` is a field (``forall a in P_x, exists u not in P_x, a * u = 0``),
     and ``C = H_{P_x} = {y in Z(R)* : ann(y)* cap P_x = empty}``; furthermore,
     cross-checks the exact bijection against all prime ideals of ``R``.
  5. Verifies minimal vertex cut-sets and exact vertex connectivity
     ``kappa(WGamma(R)) == delta(WGamma(R))``: via exhaustive brute-force
     enumeration over all vertex subsets for every ring with ``|Z(R)*| <= 12``,
     and via direct BFS separation and inclusion-minimality checks on every
     canonical cut-set ``Z(R)* \\ C`` across all rings.

All arithmetic uses exact built-in ``int`` only. No floating-point numbers and
no ``assert`` statements appear anywhere in this module.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import itertools
import math
from typing import Dict, List, Set, Tuple


BRUTE_FORCE_CUT_MAX_VERTICES: int = 12

RING_CATEGORIES: Tuple[str, ...] = (
    "modular",
    "product",
    "boolean",
    "local_nonreduced",
    "mixed_artinian",
    "truncation_zmod_f2",
    "truncation_boolean",
    "truncation_power_series",
    "truncation_embedded_prime",
)

# Exact canonical specification tuples for every ring in the default CLI suites:
# (ring_name, category, ring_order, ring_characteristic, square_zero_count,
#  vertex_count, edge_count, part_sizes, total_prime_ideals,
#  field_localization_primes, non_singleton_prime_records,
#  minimal_cut_set_count, brute_force_cuts_verified, is_complete_graph,
#  min_degree_delta, vertex_connectivity_kappa)
# where each non_singleton_prime_record is the exact 6-tuple
# (part, prime_ideal, annihilator_set_size, localization_is_field,
#  is_minimal_prime, hp_matches_part).
PrimeRecordSpec = Tuple[Tuple[int, ...], Tuple[int, ...], int, bool, bool, bool]

RingCanonicalSpec = Tuple[
    str,
    str,
    int,
    int,
    int,
    int,
    int,
    Tuple[int, ...],
    int,
    int,
    Tuple[PrimeRecordSpec, ...],
    int,
    bool,
    bool,
    int,
    int,
]

DEFAULT_CORE_EXPECTED_SPECS: Tuple[RingCanonicalSpec, ...] = (
    ("Z/4Z", "modular", 4, 4, 1, 1, 0, (1,), 1, 0, (), 0, True, True, 0, 0),
    (
        "Z/6Z",
        "modular",
        6,
        6,
        0,
        3,
        2,
        (2, 1),
        2,
        2,
        (((2, 4), (0, 2, 4), 1, True, True, True),),
        1,
        True,
        False,
        1,
        1,
    ),
    ("Z/8Z", "modular", 8, 8, 1, 3, 3, (1, 1, 1), 1, 0, (), 0, True, True, 2, 2),
    ("Z/9Z", "modular", 9, 9, 2, 2, 1, (1, 1), 1, 0, (), 0, True, True, 1, 1),
    (
        "Z/10Z",
        "modular",
        10,
        10,
        0,
        5,
        4,
        (4, 1),
        2,
        2,
        (((2, 4, 6, 8), (0, 2, 4, 6, 8), 1, True, True, True),),
        1,
        True,
        False,
        1,
        1,
    ),
    (
        "Z/12Z",
        "modular",
        12,
        12,
        1,
        7,
        20,
        (2, 1, 1, 1, 1, 1),
        2,
        1,
        (((3, 9), (0, 3, 6, 9), 2, True, True, True),),
        1,
        True,
        False,
        5,
        5,
    ),
    (
        "Z/15Z",
        "modular",
        15,
        15,
        0,
        6,
        8,
        (4, 2),
        2,
        2,
        (
            ((3, 6, 9, 12), (0, 3, 6, 9, 12), 2, True, True, True),
            ((5, 10), (0, 5, 10), 4, True, True, True),
        ),
        2,
        True,
        False,
        2,
        2,
    ),
    ("Z/16Z", "modular", 16, 16, 3, 7, 21, (1, 1, 1, 1, 1, 1, 1), 1, 0, (), 0, True, True, 6, 6),
    (
        "Z/18Z",
        "modular",
        18,
        18,
        2,
        11,
        40,
        (6, 1, 1, 1, 1, 1),
        2,
        1,
        (((2, 4, 8, 10, 14, 16), (0, 2, 4, 6, 8, 10, 12, 14, 16), 1, True, True, True),),
        1,
        True,
        False,
        5,
        5,
    ),
    (
        "Z/20Z",
        "modular",
        20,
        20,
        1,
        11,
        54,
        (2, 1, 1, 1, 1, 1, 1, 1, 1, 1),
        2,
        1,
        (((5, 15), (0, 5, 10, 15), 4, True, True, True),),
        1,
        True,
        False,
        9,
        9,
    ),
    (
        "Z/24Z",
        "modular",
        24,
        24,
        1,
        15,
        99,
        (4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
        2,
        1,
        (((3, 9, 15, 21), (0, 3, 6, 9, 12, 15, 18, 21), 2, True, True, True),),
        1,
        False,
        False,
        11,
        11,
    ),
    (
        "Z/30Z",
        "modular",
        30,
        30,
        0,
        21,
        175,
        (8, 4, 2, 1, 1, 1, 1, 1, 1, 1),
        3,
        3,
        (
            (
                (2, 4, 8, 14, 16, 22, 26, 28),
                (0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28),
                1,
                True,
                True,
                True,
            ),
            (
                (3, 9, 21, 27),
                (0, 3, 6, 9, 12, 15, 18, 21, 24, 27),
                2,
                True,
                True,
                True,
            ),
            ((5, 25), (0, 5, 10, 15, 20, 25), 4, True, True, True),
        ),
        3,
        False,
        False,
        13,
        13,
    ),
    ("Z/36Z", "modular", 36, 36, 5, 23, 253, (1,) * 23, 2, 0, (), 0, False, True, 22, 22),
    (
        "F_2 x F_5",
        "product",
        10,
        10,
        0,
        5,
        4,
        (4, 1),
        2,
        2,
        (((1, 2, 3, 4), (0, 1, 2, 3, 4), 1, True, True, True),),
        1,
        True,
        False,
        1,
        1,
    ),
    ("F_2^3", "boolean", 8, 2, 0, 6, 15, (1, 1, 1, 1, 1, 1), 3, 3, (), 0, True, True, 5, 5),
    (
        "F_2 x F_3^2",
        "product",
        18,
        6,
        0,
        13,
        70,
        (4, 2, 2, 1, 1, 1, 1, 1),
        3,
        3,
        (
            ((4, 5, 7, 8), (0, 1, 2, 3, 4, 5, 6, 7, 8), 1, True, True, True),
            ((10, 11), (0, 1, 2, 9, 10, 11), 2, True, True, True),
            ((12, 15), (0, 3, 6, 9, 12, 15), 2, True, True, True),
        ),
        3,
        False,
        False,
        9,
        9,
    ),
    (
        "F_3^3",
        "product",
        27,
        3,
        0,
        18,
        135,
        (4, 4, 4, 1, 1, 1, 1, 1, 1),
        3,
        3,
        (
            ((4, 5, 7, 8), (0, 1, 2, 3, 4, 5, 6, 7, 8), 2, True, True, True),
            ((10, 11, 19, 20), (0, 1, 2, 9, 10, 11, 18, 19, 20), 2, True, True, True),
            ((12, 15, 21, 24), (0, 3, 6, 9, 12, 15, 18, 21, 24), 2, True, True, True),
        ),
        3,
        False,
        False,
        14,
        14,
    ),
    ("F_2[x,y]/(x^2,xy,y^2)", "local_nonreduced", 8, 2, 3, 3, 3, (1, 1, 1), 1, 0, (), 0, True, True, 2, 2),
    (
        "F_3 x F_2[x]/(x^2)",
        "mixed_artinian",
        12,
        6,
        1,
        7,
        20,
        (2, 1, 1, 1, 1, 1),
        2,
        1,
        (((2, 3), (0, 1, 2, 3), 2, True, True, True),),
        1,
        True,
        False,
        5,
        5,
    ),
    ("F_2[x,y]/(x^2,y^2)", "local_nonreduced", 16, 2, 7, 7, 21, (1, 1, 1, 1, 1, 1, 1), 1, 0, (), 0, True, True, 6, 6),
)

DEFAULT_TRUNCATION_EXPECTED_SPECS: Tuple[RingCanonicalSpec, ...] = (
    (
        "Z/3Z x F_2",
        "truncation_zmod_f2",
        6,
        6,
        0,
        3,
        2,
        (2, 1),
        2,
        2,
        (((2, 4), (0, 2, 4), 1, True, True, True),),
        1,
        True,
        False,
        1,
        1,
    ),
    (
        "Z/4Z x F_2",
        "truncation_zmod_f2",
        8,
        4,
        1,
        5,
        9,
        (2, 1, 1, 1),
        2,
        1,
        (((2, 6), (0, 2, 4, 6), 1, True, True, True),),
        1,
        True,
        False,
        3,
        3,
    ),
    (
        "Z/5Z x F_2",
        "truncation_zmod_f2",
        10,
        10,
        0,
        5,
        4,
        (4, 1),
        2,
        2,
        (((2, 4, 6, 8), (0, 2, 4, 6, 8), 1, True, True, True),),
        1,
        True,
        False,
        1,
        1,
    ),
    (
        "Z/6Z x F_2",
        "truncation_zmod_f2",
        12,
        6,
        0,
        9,
        34,
        (2, 2, 1, 1, 1, 1, 1),
        3,
        3,
        (
            ((2, 10), (0, 2, 4, 6, 8, 10), 1, True, True, True),
            ((5, 9), (0, 1, 4, 5, 8, 9), 1, True, True, True),
        ),
        2,
        True,
        False,
        7,
        7,
    ),
    (
        "Z/9Z x F_2",
        "truncation_zmod_f2",
        18,
        18,
        2,
        11,
        40,
        (6, 1, 1, 1, 1, 1),
        2,
        1,
        (((2, 4, 8, 10, 14, 16), (0, 2, 4, 6, 8, 10, 12, 14, 16), 1, True, True, True),),
        1,
        True,
        False,
        5,
        5,
    ),
    ("F_2^2", "truncation_boolean", 4, 2, 0, 2, 1, (1, 1), 2, 2, (), 0, True, True, 1, 1),
    ("F_2^4", "truncation_boolean", 16, 2, 0, 14, 91, (1,) * 14, 4, 4, (), 0, False, True, 13, 13),
    ("F_2^5", "truncation_boolean", 32, 2, 0, 30, 435, (1,) * 30, 5, 5, (), 0, False, True, 29, 29),
    ("F_2[x]/(x^2)", "truncation_power_series", 4, 2, 1, 1, 0, (1,), 1, 0, (), 0, True, True, 0, 0),
    ("F_2[x]/(x^3)", "truncation_power_series", 8, 2, 1, 3, 3, (1, 1, 1), 1, 0, (), 0, True, True, 2, 2),
    ("F_2[x]/(x^4)", "truncation_power_series", 16, 2, 3, 7, 21, (1, 1, 1, 1, 1, 1, 1), 1, 0, (), 0, True, True, 6, 6),
    ("F_2[x]/(x^5)", "truncation_power_series", 32, 2, 3, 15, 105, (1,) * 15, 1, 0, (), 0, False, True, 14, 14),
    ("F_2[x,y]/(x^2,xy,y^3)", "truncation_embedded_prime", 16, 2, 3, 7, 21, (1, 1, 1, 1, 1, 1, 1), 1, 0, (), 0, True, True, 6, 6),
)


class VerificationFailure(RuntimeError):
    """Raised when an exact mathematical verification check fails."""


def _require_condition(condition: bool, message: str) -> None:
    """Raise VerificationFailure if condition is False (never disabled by -O)."""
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


def require_strict_str(value: object, label: str, allow_empty: bool = False) -> str:
    """Validate that value is an exact built-in str."""
    if type(value) is not str:
        raise ValueError(f"{label} must be an exact str, got {type(value).__name__}")
    if not allow_empty and len(value) == 0:
        raise ValueError(f"{label} must be a nonempty str")
    return value


def require_strict_tuple(raw: object, label: str) -> Tuple[object, ...]:
    """Validate that raw is an exact built-in tuple (rejecting lists, subclasses, mappings, sets)."""
    if type(raw) is not tuple:
        raise ValueError(f"{label} must be an exact tuple, got {type(raw).__name__}")
    return raw


def is_prime_int(candidate: int) -> bool:
    """Return True iff candidate is an exact rational prime integer."""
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


def _require_sorted_index_tuple(
    raw: object,
    upper_bound: int,
    label: str,
    allow_empty: bool = True,
) -> Tuple[int, ...]:
    """Validate a strictly increasing tuple of exact ints in [0, upper_bound - 1]."""
    bound = require_strict_int(upper_bound, "upper_bound")
    if bound < 0:
        raise ValueError(f"upper_bound must be non-negative, got {bound}")
    if type(raw) is not tuple:
        raise ValueError(f"{label} must be an exact tuple, got {type(raw).__name__}")
    if not allow_empty and len(raw) == 0:
        raise ValueError(f"{label} must be nonempty")
    validated: List[int] = []
    prev = -1
    for idx, item in enumerate(raw):
        val = require_strict_int(item, f"{label}[{idx}]")
        if not (0 <= val < bound):
            raise ValueError(f"{label}[{idx}] must be in [0, {bound - 1}], got {val}")
        if val <= prev:
            raise ValueError(
                f"{label} must be strictly increasing without duplicates at index {idx}"
            )
        validated.append(val)
        prev = val
    return tuple(validated)


def _require_category(raw: object, label: str = "category") -> str:
    """Validate that category is an exact str in RING_CATEGORIES."""
    value = require_strict_str(raw, label)
    if value not in RING_CATEGORIES:
        raise ValueError(f"{label} must be one of {RING_CATEGORIES}, got {value!r}")
    return value


def _is_power_of_int(value: int, base: int) -> bool:
    """Return True iff value == base**k for some integer k >= 1 (exact ints >= 2)."""
    rem = require_strict_int(value, "value")
    factor = require_strict_int(base, "base")
    if rem < 2 or factor < 2:
        return False
    while rem % factor == 0:
        rem //= factor
    return rem == 1


def _all_prime_factors_divide(value: int, target: int) -> bool:
    """Return True iff every prime factor of value divides target (exact ints >= 1)."""
    rem = require_strict_int(value, "value")
    div = require_strict_int(target, "target")
    if rem < 1 or div < 1:
        return False
    while rem > 1:
        common = math.gcd(rem, div)
        if common == 1:
            return False
        rem //= common
    return True


def _require_category_counts_pairs(
    raw: object,
    label: str = "category_counts",
) -> Tuple[Tuple[str, int], ...]:
    """Validate canonical tuple of (category, count) pairs matching RING_CATEGORIES order."""
    raw_tuple = require_strict_tuple(raw, label)
    if len(raw_tuple) != len(RING_CATEGORIES):
        raise ValueError(
            f"{label} must have length {len(RING_CATEGORIES)}, got {len(raw_tuple)}"
        )
    validated: List[Tuple[str, int]] = []
    for idx, entry in enumerate(raw_tuple):
        pair = require_strict_tuple(entry, f"{label}[{idx}]")
        if len(pair) != 2:
            raise ValueError(f"{label}[{idx}] must be a 2-tuple, got length {len(pair)}")
        key = require_strict_str(pair[0], f"{label}[{idx}][0]")
        expected_key = RING_CATEGORIES[idx]
        if key != expected_key:
            raise ValueError(
                f"{label}[{idx}] key must be {expected_key!r} in RING_CATEGORIES order, "
                f"got {key!r}"
            )
        count = require_strict_int(pair[1], f"{label}[{key!r}]")
        if count < 0:
            raise ValueError(f"{label}[{key!r}] must be non-negative, got {count}")
        validated.append((key, count))
    return tuple(validated)


def _require_operation_table(
    raw: object,
    expected_order: int,
    label: str,
) -> Tuple[Tuple[int, ...], ...]:
    """Validate an expected_order x expected_order tuple-of-tuples operation table."""
    order = require_strict_int(expected_order, "expected_order")
    if order < 2:
        raise ValueError(f"expected_order must be >= 2, got {order}")
    rows_raw = require_strict_tuple(raw, label)
    if len(rows_raw) == 0:
        raise ValueError(f"{label} must be nonempty")
    validated_rows: List[Tuple[int, ...]] = []
    for row_idx, row_raw in enumerate(rows_raw):
        row_seq = require_strict_tuple(row_raw, f"{label}[{row_idx}]")
        if len(row_seq) == 0:
            raise ValueError(f"{label}[{row_idx}] must be nonempty")
        row_vals: List[int] = []
        for col_idx, entry in enumerate(row_seq):
            val = require_strict_int(entry, f"{label}[{row_idx}][{col_idx}]")
            if not (0 <= val < order):
                raise ValueError(
                    f"{label}[{row_idx}][{col_idx}] must be in [0, {order - 1}], got {val}"
                )
            row_vals.append(val)
        if len(row_vals) != order:
            raise ValueError(
                f"{label}[{row_idx}] must have length {order}, got {len(row_vals)}"
            )
        validated_rows.append(tuple(row_vals))
    if len(validated_rows) != order:
        raise ValueError(f"{label} must have {order} rows, got {len(validated_rows)}")
    return tuple(validated_rows)


def _verify_comm_ring_axioms(
    add_table: Tuple[Tuple[int, ...], ...],
    mul_table: Tuple[Tuple[int, ...], ...],
    zero: int,
    one: int,
) -> None:
    """Verify all commutative-ring-with-unity axioms directly on validated tables."""
    order = len(add_table)
    if order < 2:
        raise ValueError(f"Ring order must be >= 2, got {order}")
    if zero == one:
        raise ValueError("zero and one must be distinct elements of a nontrivial ring")

    indices = range(order)

    # 1. Additive identity, additive commutativity, and existence/uniqueness of additive inverses.
    for elem_a in indices:
        row_add_a = add_table[elem_a]
        if row_add_a[zero] != elem_a or add_table[zero][elem_a] != elem_a:
            raise ValueError(f"Additive identity failed at element {elem_a}")
        neg_count = 0
        for elem_b in indices:
            if row_add_a[elem_b] != add_table[elem_b][elem_a]:
                raise ValueError(
                    f"Additive commutativity failed for ({elem_a}, {elem_b})"
                )
            if row_add_a[elem_b] == zero:
                neg_count += 1
        if neg_count != 1:
            raise ValueError(
                f"Element {elem_a} must have a unique additive inverse, found {neg_count}"
            )

    # 2. Multiplicative identity, zero absorption, and multiplicative commutativity.
    for elem_a in indices:
        row_mul_a = mul_table[elem_a]
        if row_mul_a[one] != elem_a or mul_table[one][elem_a] != elem_a:
            raise ValueError(f"Multiplicative identity failed at element {elem_a}")
        if row_mul_a[zero] != zero or mul_table[zero][elem_a] != zero:
            raise ValueError(f"Zero absorption failed at element {elem_a}")
        for elem_b in indices:
            if row_mul_a[elem_b] != mul_table[elem_b][elem_a]:
                raise ValueError(
                    f"Multiplicative commutativity failed for ({elem_a}, {elem_b})"
                )

    # 3. Additive associativity, multiplicative associativity, and distributivity.
    for elem_a in indices:
        row_add_a = add_table[elem_a]
        row_mul_a = mul_table[elem_a]
        for elem_b in indices:
            row_add_b = add_table[elem_b]
            row_mul_b = mul_table[elem_b]
            row_add_ab = add_table[row_add_a[elem_b]]
            row_mul_ab = mul_table[row_mul_a[elem_b]]
            a_mul_b = row_mul_a[elem_b]
            row_add_a_mul_b = add_table[a_mul_b]
            for elem_c in indices:
                if row_add_ab[elem_c] != row_add_a[row_add_b[elem_c]]:
                    raise ValueError(
                        f"Additive associativity failed for ({elem_a}, {elem_b}, {elem_c})"
                    )
                if row_mul_ab[elem_c] != row_mul_a[row_mul_b[elem_c]]:
                    raise ValueError(
                        f"Multiplicative associativity failed for ({elem_a}, {elem_b}, {elem_c})"
                    )
                lhs_dist = row_mul_a[row_add_b[elem_c]]
                rhs_dist = row_add_a_mul_b[row_mul_a[elem_c]]
                if lhs_dist != rhs_dist:
                    raise ValueError(
                        f"Distributivity failed for ({elem_a}, {elem_b}, {elem_c})"
                    )


def _validate_and_normalize_ring_fields(
    name: object,
    elements: object,
    add_table: object,
    mul_table: object,
    zero: object,
    one: object,
    label: str = "ring",
) -> Tuple[
    str,
    Tuple[str, ...],
    Tuple[Tuple[int, ...], ...],
    Tuple[Tuple[int, ...], ...],
    int,
    int,
]:
    """Validate and copy all FiniteCommRing fields and verify commutative ring axioms."""
    valid_name = require_strict_str(name, f"{label}.name")
    raw_elems = require_strict_tuple(elements, f"{label}.elements")
    order = len(raw_elems)
    if order < 2:
        raise ValueError(f"{label}.elements must have at least 2 elements, got {order}")
    valid_elems: List[str] = []
    seen_labels: Set[str] = set()
    for idx, elem_label in enumerate(raw_elems):
        checked_label = require_strict_str(elem_label, f"{label}.elements[{idx}]")
        if checked_label in seen_labels:
            raise ValueError(f"{label}.elements contains duplicate label {checked_label!r}")
        seen_labels.add(checked_label)
        valid_elems.append(checked_label)
    valid_zero = require_strict_int(zero, f"{label}.zero")
    valid_one = require_strict_int(one, f"{label}.one")
    if not (0 <= valid_zero < order):
        raise ValueError(f"{label}.zero must be in [0, {order - 1}], got {valid_zero}")
    if not (0 <= valid_one < order):
        raise ValueError(f"{label}.one must be in [0, {order - 1}], got {valid_one}")
    valid_add = _require_operation_table(add_table, order, f"{label}.add_table")
    valid_mul = _require_operation_table(mul_table, order, f"{label}.mul_table")
    _verify_comm_ring_axioms(valid_add, valid_mul, valid_zero, valid_one)
    return valid_name, tuple(valid_elems), valid_add, valid_mul, valid_zero, valid_one


@dataclass(frozen=True, slots=True)
class FiniteCommRing:
    """Immutable finite commutative ring with unity represented by Cayley tables."""

    name: str
    elements: Tuple[str, ...]
    add_table: Tuple[Tuple[int, ...], ...]
    mul_table: Tuple[Tuple[int, ...], ...]
    zero: int
    one: int

    def __post_init__(self) -> None:
        raw_name = object.__getattribute__(self, "name")
        raw_elements = object.__getattribute__(self, "elements")
        raw_add_table = object.__getattribute__(self, "add_table")
        raw_mul_table = object.__getattribute__(self, "mul_table")
        raw_zero = object.__getattribute__(self, "zero")
        raw_one = object.__getattribute__(self, "one")
        (
            valid_name,
            valid_elems,
            valid_add,
            valid_mul,
            valid_zero,
            valid_one,
        ) = _validate_and_normalize_ring_fields(
            raw_name,
            raw_elements,
            raw_add_table,
            raw_mul_table,
            raw_zero,
            raw_one,
        )
        object.__setattr__(self, "name", valid_name)
        object.__setattr__(self, "elements", valid_elems)
        object.__setattr__(self, "add_table", valid_add)
        object.__setattr__(self, "mul_table", valid_mul)
        object.__setattr__(self, "zero", valid_zero)
        object.__setattr__(self, "one", valid_one)

    @property
    def order(self) -> int:
        return len(self.elements)


def validate_finite_comm_ring(raw: object, label: str = "ring") -> FiniteCommRing:
    """Validate raw as an exact FiniteCommRing and return a fresh immutable copy.

    Reads every attribute ONCE via object.__getattribute__ before any type checks,
    never touches raw again, and never trusts instance-level __post_init__,
    providing complete TOCTOU and forgery immunity.
    """
    if type(raw) is not FiniteCommRing:
        raise ValueError(
            f"{label} must be an exact FiniteCommRing, got {type(raw).__name__}"
        )
    try:
        raw_name = object.__getattribute__(raw, "name")
        raw_elements = object.__getattribute__(raw, "elements")
        raw_add_table = object.__getattribute__(raw, "add_table")
        raw_mul_table = object.__getattribute__(raw, "mul_table")
        raw_zero = object.__getattribute__(raw, "zero")
        raw_one = object.__getattribute__(raw, "one")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required FiniteCommRing attribute: {exc}"
        ) from exc

    if type(raw_elements) is not tuple:
        raise ValueError(
            f"{label}.elements must be an exact tuple, got {type(raw_elements).__name__}"
        )
    if type(raw_add_table) is not tuple:
        raise ValueError(
            f"{label}.add_table must be an exact tuple, got {type(raw_add_table).__name__}"
        )
    for idx, row in enumerate(raw_add_table):
        if type(row) is not tuple:
            raise ValueError(
                f"{label}.add_table[{idx}] must be an exact tuple, got {type(row).__name__}"
            )
    if type(raw_mul_table) is not tuple:
        raise ValueError(
            f"{label}.mul_table must be an exact tuple, got {type(raw_mul_table).__name__}"
        )
    for idx, row in enumerate(raw_mul_table):
        if type(row) is not tuple:
            raise ValueError(
                f"{label}.mul_table[{idx}] must be an exact tuple, got {type(row).__name__}"
            )
    (
        valid_name,
        valid_elems,
        valid_add,
        valid_mul,
        valid_zero,
        valid_one,
    ) = _validate_and_normalize_ring_fields(
        raw_name,
        raw_elements,
        raw_add_table,
        raw_mul_table,
        raw_zero,
        raw_one,
        label=label,
    )
    fresh = object.__new__(FiniteCommRing)
    object.__setattr__(fresh, "name", valid_name)
    object.__setattr__(fresh, "elements", valid_elems)
    object.__setattr__(fresh, "add_table", valid_add)
    object.__setattr__(fresh, "mul_table", valid_mul)
    object.__setattr__(fresh, "zero", valid_zero)
    object.__setattr__(fresh, "one", valid_one)
    return fresh


# ---------------------------------------------------------------------------
# Frozen graph and verification report dataclasses
# ---------------------------------------------------------------------------


def _require_index_pairs(
    raw: object,
    expected_keys: Tuple[int, ...],
    value_upper_bound: int,
    label: str,
    allow_empty_values: bool,
    allowed_values: Set[int] | None = None,
) -> Tuple[Tuple[int, Tuple[int, ...]], ...]:
    """Validate canonical sorted tuple of (vertex, sorted tuple[int, ...]) pairs."""
    raw_tuple = require_strict_tuple(raw, label)
    if len(raw_tuple) != len(expected_keys):
        raise ValueError(f"{label} keys must match vertices {expected_keys}")
    validated_pairs: List[Tuple[int, Tuple[int, ...]]] = []
    for idx, entry in enumerate(raw_tuple):
        pair = require_strict_tuple(entry, f"{label}[{idx}]")
        if len(pair) != 2:
            raise ValueError(f"{label}[{idx}] must be a 2-tuple, got length {len(pair)}")
        checked_key = require_strict_int(pair[0], f"{label}[{idx}][0]")
        expected_key = expected_keys[idx]
        if checked_key != expected_key:
            raise ValueError(
                f"{label}[{idx}] key must be {expected_key} matching vertices {expected_keys}, "
                f"got {checked_key}"
            )
        val_tuple = _require_sorted_index_tuple(
            pair[1],
            value_upper_bound,
            f"{label}[{checked_key}]",
            allow_empty=allow_empty_values,
        )
        if allowed_values is not None:
            for item in val_tuple:
                if item not in allowed_values:
                    raise ValueError(
                        f"{label}[{checked_key}] contains element {item} outside vertex set"
                    )
        validated_pairs.append((checked_key, val_tuple))
    return tuple(validated_pairs)


def _validate_wzd_graph_fields(
    ring_name: object,
    ring_order: object,
    vertices: object,
    annihilators: object,
    adjacency: object,
    label: str = "graph",
) -> Tuple[
    str,
    int,
    Tuple[int, ...],
    Tuple[Tuple[int, Tuple[int, ...]], ...],
    Tuple[Tuple[int, Tuple[int, ...]], ...],
]:
    """Validate and copy all WeaklyZeroDivisorGraph fields into pure immutable tuples."""
    valid_name = require_strict_str(ring_name, f"{label}.ring_name")
    order = require_strict_int(ring_order, f"{label}.ring_order")
    if order < 2:
        raise ValueError(f"{label}.ring_order must be >= 2, got {order}")
    verts = _require_sorted_index_tuple(
        vertices,
        order,
        f"{label}.vertices",
        allow_empty=True,
    )
    vert_set = set(verts)
    ann_pairs = _require_index_pairs(
        annihilators,
        verts,
        order,
        f"{label}.annihilators",
        allow_empty_values=False,
    )
    adj_pairs = _require_index_pairs(
        adjacency,
        verts,
        order,
        f"{label}.adjacency",
        allow_empty_values=True,
        allowed_values=vert_set,
    )
    # Verify simple undirected graph axioms: irreflexivity and symmetry.
    adj_lookup: Dict[int, Tuple[int, ...]] = dict(adj_pairs)
    for vertex, neighbors in adj_pairs:
        if vertex in neighbors:
            raise ValueError(f"Graph adjacency must be irreflexive at vertex {vertex}")
        for nbr in neighbors:
            if vertex not in adj_lookup[nbr]:
                raise ValueError(
                    f"Graph adjacency must be symmetric for edge ({vertex}, {nbr})"
                )
    return valid_name, order, verts, ann_pairs, adj_pairs


@dataclass(frozen=True, slots=True)
class WeaklyZeroDivisorGraph:
    """Immutable simple undirected graph WGamma(R) with canonical tuple tables."""

    ring_name: str
    ring_order: int
    vertices: Tuple[int, ...]
    annihilators: Tuple[Tuple[int, Tuple[int, ...]], ...]
    adjacency: Tuple[Tuple[int, Tuple[int, ...]], ...]

    def __post_init__(self) -> None:
        raw_name = object.__getattribute__(self, "ring_name")
        raw_order = object.__getattribute__(self, "ring_order")
        raw_vertices = object.__getattribute__(self, "vertices")
        raw_annihilators = object.__getattribute__(self, "annihilators")
        raw_adjacency = object.__getattribute__(self, "adjacency")
        valid_name, order, verts, ann_pairs, adj_pairs = _validate_wzd_graph_fields(
            raw_name,
            raw_order,
            raw_vertices,
            raw_annihilators,
            raw_adjacency,
        )
        object.__setattr__(self, "ring_name", valid_name)
        object.__setattr__(self, "ring_order", order)
        object.__setattr__(self, "vertices", verts)
        object.__setattr__(self, "annihilators", ann_pairs)
        object.__setattr__(self, "adjacency", adj_pairs)

    def annihilators_of(self, vertex: int) -> Tuple[int, ...]:
        """Return the sorted nonzero annihilators tuple of vertex."""
        v = require_strict_int(vertex, "vertex")
        for key, ann in self.annihilators:
            if key == v:
                return ann
        raise KeyError(v)

    def neighbors_of(self, vertex: int) -> Tuple[int, ...]:
        """Return the sorted neighbors tuple of vertex."""
        v = require_strict_int(vertex, "vertex")
        for key, nbrs in self.adjacency:
            if key == v:
                return nbrs
        raise KeyError(v)


def validate_weakly_zero_divisor_graph(
    raw: object,
    label: str = "graph",
) -> WeaklyZeroDivisorGraph:
    """Validate raw as an exact WeaklyZeroDivisorGraph and return a fresh immutable copy."""
    if type(raw) is not WeaklyZeroDivisorGraph:
        raise ValueError(
            f"{label} must be an exact WeaklyZeroDivisorGraph, got {type(raw).__name__}"
        )
    try:
        raw_name = object.__getattribute__(raw, "ring_name")
        raw_order = object.__getattribute__(raw, "ring_order")
        raw_vertices = object.__getattribute__(raw, "vertices")
        raw_annihilators = object.__getattribute__(raw, "annihilators")
        raw_adjacency = object.__getattribute__(raw, "adjacency")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required WeaklyZeroDivisorGraph attribute: {exc}"
        ) from exc
    valid_name, order, verts, ann_pairs, adj_pairs = _validate_wzd_graph_fields(
        raw_name,
        raw_order,
        raw_vertices,
        raw_annihilators,
        raw_adjacency,
        label=label,
    )
    fresh = object.__new__(WeaklyZeroDivisorGraph)
    object.__setattr__(fresh, "ring_name", valid_name)
    object.__setattr__(fresh, "ring_order", order)
    object.__setattr__(fresh, "vertices", verts)
    object.__setattr__(fresh, "annihilators", ann_pairs)
    object.__setattr__(fresh, "adjacency", adj_pairs)
    return fresh


def _validate_non_singleton_prime_record_fields(
    part: object,
    prime_ideal: object,
    annihilator_set_size: object,
    localization_is_field: object,
    is_minimal_prime: object,
    hp_matches_part: object,
    label: str = "non_singleton_prime",
) -> Tuple[Tuple[int, ...], Tuple[int, ...], int, bool, bool, bool]:
    """Validate all fields of a NonSingletonPrimeRecord and return fresh immutable copies."""
    if type(part) is not tuple or len(part) < 2:
        raise ValueError(f"{label}.part must be an exact tuple of length >= 2")
    if type(prime_ideal) is not tuple or len(prime_ideal) < 3:
        raise ValueError(
            f"{label}.prime_ideal must be an exact tuple of length >= 3 (contains 0 and part)"
        )
    valid_part: List[int] = []
    prev = -1
    for idx, elem in enumerate(part):
        val = require_strict_int(elem, f"{label}.part[{idx}]")
        if val < 0 or val <= prev:
            raise ValueError(
                f"{label}.part must be strictly increasing non-negative ints"
            )
        valid_part.append(val)
        prev = val
    valid_prime: List[int] = []
    prev = -1
    for idx, elem in enumerate(prime_ideal):
        val = require_strict_int(elem, f"{label}.prime_ideal[{idx}]")
        if val < 0 or val <= prev:
            raise ValueError(
                f"{label}.prime_ideal must be strictly increasing non-negative ints"
            )
        valid_prime.append(val)
        prev = val
    if not set(valid_part).issubset(set(valid_prime)):
        raise ValueError("Non-singleton part C must be contained in prime_ideal P_x")
    if len(valid_prime) <= len(valid_part):
        raise ValueError(
            "prime_ideal P_x must strictly contain non-singleton part C (0 is in P_x \\ C)"
        )
    ann_size = require_strict_int(annihilator_set_size, f"{label}.annihilator_set_size")
    if ann_size < 1:
        raise ValueError(f"annihilator_set_size must be >= 1, got {ann_size}")
    loc_field = require_strict_bool(
        localization_is_field,
        f"{label}.localization_is_field",
    )
    min_prime = require_strict_bool(is_minimal_prime, f"{label}.is_minimal_prime")
    hp_match = require_strict_bool(hp_matches_part, f"{label}.hp_matches_part")
    if not loc_field:
        raise ValueError("localization_is_field must be True for a verified record")
    if not min_prime:
        raise ValueError("is_minimal_prime must be True for a verified record")
    if not hp_match:
        raise ValueError("hp_matches_part must be True for a verified record")
    return tuple(valid_part), tuple(valid_prime), ann_size, loc_field, min_prime, hp_match


@dataclass(frozen=True, slots=True)
class NonSingletonPrimeRecord:
    """Verified correspondence between a non-singleton part C and minimal prime P_x."""

    part: Tuple[int, ...]
    prime_ideal: Tuple[int, ...]
    annihilator_set_size: int
    localization_is_field: bool
    is_minimal_prime: bool
    hp_matches_part: bool

    def __post_init__(self) -> None:
        raw_part = object.__getattribute__(self, "part")
        raw_prime = object.__getattribute__(self, "prime_ideal")
        raw_ann_size = object.__getattribute__(self, "annihilator_set_size")
        raw_loc_field = object.__getattribute__(self, "localization_is_field")
        raw_min_prime = object.__getattribute__(self, "is_minimal_prime")
        raw_hp_match = object.__getattribute__(self, "hp_matches_part")
        (
            valid_part,
            valid_prime,
            ann_size,
            loc_field,
            min_prime,
            hp_match,
        ) = _validate_non_singleton_prime_record_fields(
            raw_part,
            raw_prime,
            raw_ann_size,
            raw_loc_field,
            raw_min_prime,
            raw_hp_match,
        )
        object.__setattr__(self, "part", valid_part)
        object.__setattr__(self, "prime_ideal", valid_prime)
        object.__setattr__(self, "annihilator_set_size", ann_size)
        object.__setattr__(self, "localization_is_field", loc_field)
        object.__setattr__(self, "is_minimal_prime", min_prime)
        object.__setattr__(self, "hp_matches_part", hp_match)


def _validate_non_singleton_prime_record(
    raw: object,
    label: str = "non_singleton_prime",
) -> NonSingletonPrimeRecord:
    """Validate raw as an exact NonSingletonPrimeRecord and return a fresh immutable copy."""
    if type(raw) is not NonSingletonPrimeRecord:
        raise ValueError(
            f"{label} must be NonSingletonPrimeRecord, got {type(raw).__name__}"
        )
    try:
        raw_part = object.__getattribute__(raw, "part")
        raw_prime = object.__getattribute__(raw, "prime_ideal")
        raw_ann_size = object.__getattribute__(raw, "annihilator_set_size")
        raw_loc_field = object.__getattribute__(raw, "localization_is_field")
        raw_min_prime = object.__getattribute__(raw, "is_minimal_prime")
        raw_hp_match = object.__getattribute__(raw, "hp_matches_part")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required NonSingletonPrimeRecord attribute: {exc}"
        ) from exc
    (
        valid_part,
        valid_prime,
        ann_size,
        loc_field,
        min_prime,
        hp_match,
    ) = _validate_non_singleton_prime_record_fields(
        raw_part,
        raw_prime,
        raw_ann_size,
        raw_loc_field,
        raw_min_prime,
        raw_hp_match,
        label=label,
    )
    fresh = object.__new__(NonSingletonPrimeRecord)
    object.__setattr__(fresh, "part", valid_part)
    object.__setattr__(fresh, "prime_ideal", valid_prime)
    object.__setattr__(fresh, "annihilator_set_size", ann_size)
    object.__setattr__(fresh, "localization_is_field", loc_field)
    object.__setattr__(fresh, "is_minimal_prime", min_prime)
    object.__setattr__(fresh, "hp_matches_part", hp_match)
    return fresh


def _validate_ring_connectivity_result_fields(
    ring_name: object,
    category: object,
    ring_order: object,
    ring_characteristic: object,
    square_zero_count: object,
    vertex_count: object,
    edge_count: object,
    part_sizes: object,
    non_singleton_primes: object,
    total_prime_ideals: object,
    field_localization_primes: object,
    minimal_cut_set_count: object,
    brute_force_cuts_verified: object,
    is_complete_graph: object,
    min_degree_delta: object,
    vertex_connectivity_kappa: object,
    label: str = "result",
) -> Tuple[
    str,
    str,
    int,
    int,
    int,
    int,
    int,
    Tuple[int, ...],
    Tuple[NonSingletonPrimeRecord, ...],
    int,
    int,
    int,
    bool,
    bool,
    int,
    int,
]:
    """Validate all RingConnectivityResult invariants and return fresh immutable fields."""
    valid_name = require_strict_str(ring_name, f"{label}.ring_name")
    valid_category = _require_category(category, f"{label}.category")
    order = require_strict_int(ring_order, f"{label}.ring_order")
    if order < 2:
        raise ValueError(f"ring_order must be >= 2, got {order}")

    char = require_strict_int(ring_characteristic, f"{label}.ring_characteristic")
    if not (2 <= char <= order) or order % char != 0:
        raise ValueError(
            f"ring_characteristic ({char}) must satisfy 2 <= char <= ring_order ({order}) "
            f"and divide ring_order"
        )
    if not _all_prime_factors_divide(order, char):
        raise ValueError(
            f"Every prime factor of ring_order ({order}) must divide ring_characteristic "
            f"({char}) by Cauchy's theorem on (R, +)"
        )

    v_count = require_strict_int(vertex_count, f"{label}.vertex_count")
    if not (0 <= v_count <= order - 2):
        raise ValueError(
            f"vertex_count must be in [0, {order - 2}] (0 and 1 are never in Z(R)*), "
            f"got {v_count}"
        )
    if is_prime_int(order) and v_count != 0:
        raise ValueError(
            f"A finite commutative ring of prime order {order} is a field and must have "
            f"vertex_count == 0, got {v_count}"
        )

    sq0_count = require_strict_int(square_zero_count, f"{label}.square_zero_count")
    if not (0 <= sq0_count <= v_count):
        raise ValueError(
            f"square_zero_count ({sq0_count}) must be in [0, vertex_count ({v_count})]"
        )

    e_count = require_strict_int(edge_count, f"{label}.edge_count")
    if e_count < 0:
        raise ValueError(f"edge_count must be non-negative, got {e_count}")

    if type(part_sizes) is not tuple:
        raise ValueError(
            f"part_sizes must be an exact tuple, got {type(part_sizes).__name__}"
        )
    valid_part_sizes: List[int] = []
    prev_size: int | None = None
    for idx, size in enumerate(part_sizes):
        checked_size = require_strict_int(size, f"part_sizes[{idx}]")
        if checked_size < 1:
            raise ValueError(f"part_sizes[{idx}] must be >= 1, got {checked_size}")
        if prev_size is not None and checked_size > prev_size:
            raise ValueError("part_sizes must be sorted in non-increasing order")
        valid_part_sizes.append(checked_size)
        prev_size = checked_size
    part_sizes_tuple = tuple(valid_part_sizes)

    if sum(part_sizes_tuple) != v_count:
        raise ValueError(
            f"sum(part_sizes) ({sum(part_sizes_tuple)}) != vertex_count ({v_count})"
        )
    if v_count == 0 and len(part_sizes_tuple) != 0:
        raise ValueError("part_sizes must be empty when vertex_count == 0")
    if v_count >= 2 and len(part_sizes_tuple) < 2:
        raise ValueError(
            "Complete multipartite graph WGamma(R) with >= 2 vertices must have >= 2 parts"
        )

    expected_edges = (
        v_count * v_count - sum(sz * sz for sz in part_sizes_tuple)
    ) // 2
    if e_count != expected_edges:
        raise ValueError(
            f"edge_count ({e_count}) != complete multipartite edge count ({expected_edges})"
        )

    if type(non_singleton_primes) is not tuple:
        raise ValueError("non_singleton_primes must be an exact tuple")
    fresh_records: List[NonSingletonPrimeRecord] = []
    seen_part_vertices: Set[int] = set()
    seen_prime_ideals: Set[Tuple[int, ...]] = set()
    record_part_sizes: List[int] = []
    for idx, raw_rec in enumerate(non_singleton_primes):
        rec = _validate_non_singleton_prime_record(
            raw_rec,
            f"non_singleton_primes[{idx}]",
        )
        if rec.prime_ideal[-1] >= order:
            raise ValueError(
                f"non_singleton_primes[{idx}].prime_ideal has element >= ring_order ({order})"
            )
        if len(rec.prime_ideal) >= order or order % len(rec.prime_ideal) != 0:
            raise ValueError(
                f"non_singleton_primes[{idx}].prime_ideal size ({len(rec.prime_ideal)}) "
                f"must properly divide ring_order ({order})"
            )
        if rec.annihilator_set_size > order - len(rec.prime_ideal):
            raise ValueError(
                f"non_singleton_primes[{idx}].annihilator_set_size ({rec.annihilator_set_size}) "
                f"cannot exceed ring_order - len(prime_ideal) ({order - len(rec.prime_ideal)})"
            )
        if rec.part[-1] >= order:
            raise ValueError(
                f"non_singleton_primes[{idx}].part has element >= ring_order ({order})"
            )
        if rec.prime_ideal in seen_prime_ideals:
            raise ValueError("Duplicate prime_ideal in non_singleton_primes")
        seen_prime_ideals.add(rec.prime_ideal)
        for elem in rec.part:
            if elem in seen_part_vertices:
                raise ValueError("Non-singleton parts must be pairwise disjoint")
            seen_part_vertices.add(elem)
        record_part_sizes.append(len(rec.part))
        fresh_records.append(rec)
    fresh_records_tuple = tuple(fresh_records)

    expected_ns_sizes = tuple(sz for sz in part_sizes_tuple if sz >= 2)
    if tuple(sorted(record_part_sizes, reverse=True)) != expected_ns_sizes:
        raise ValueError(
            f"non_singleton_primes part sizes {tuple(sorted(record_part_sizes, reverse=True))} "
            f"must match non-singleton part_sizes {expected_ns_sizes}"
        )

    total_primes = require_strict_int(total_prime_ideals, "total_prime_ideals")
    field_primes = require_strict_int(
        field_localization_primes,
        "field_localization_primes",
    )
    max_primes = order.bit_length() - 1
    if not (1 <= total_primes <= max_primes):
        raise ValueError(
            f"total_prime_ideals ({total_primes}) must satisfy "
            f"1 <= total_prime_ideals <= {max_primes} (since 2^|Spec(R)| <= |R| = {order})"
        )
    if v_count <= 1 and total_primes != 1:
        raise ValueError(
            f"A finite commutative ring with vertex_count ({v_count}) <= 1 must be local "
            f"(total_prime_ideals == 1), got {total_primes}"
        )
    if v_count == 0:
        if not (is_prime_int(char) and _is_power_of_int(order, char)):
            raise ValueError(
                f"A finite commutative ring with vertex_count == 0 is a finite field, so "
                f"ring_characteristic ({char}) must be prime and ring_order ({order}) must be "
                f"a power of ring_characteristic"
            )
        if field_primes != 1:
            raise ValueError(
                f"A finite field (vertex_count == 0) must have field_localization_primes == 1, "
                f"got {field_primes}"
            )
    if total_primes == 1 and v_count > 0 and field_primes != 0:
        raise ValueError(
            f"A finite local non-field ring (total_prime_ideals == 1, vertex_count == {v_count} > 0) "
            f"cannot have a field localization, got field_localization_primes={field_primes}"
        )
    if not (len(fresh_records_tuple) <= field_primes <= total_primes):
        raise ValueError(
            f"field_localization_primes ({field_primes}) must satisfy "
            f"{len(fresh_records_tuple)} <= field_primes <= {total_primes}"
        )

    min_cuts = require_strict_int(minimal_cut_set_count, "minimal_cut_set_count")
    if min_cuts != len(fresh_records_tuple):
        raise ValueError(
            f"minimal_cut_set_count ({min_cuts}) must equal number of non-singleton parts "
            f"({len(fresh_records_tuple)})"
        )

    bf_checked = require_strict_bool(
        brute_force_cuts_verified,
        "brute_force_cuts_verified",
    )
    if v_count <= BRUTE_FORCE_CUT_MAX_VERTICES and not bf_checked:
        raise ValueError(
            f"brute_force_cuts_verified must be True when vertex_count ({v_count}) <= "
            f"{BRUTE_FORCE_CUT_MAX_VERTICES}"
        )
    if v_count > BRUTE_FORCE_CUT_MAX_VERTICES and bf_checked:
        raise ValueError(
            f"brute_force_cuts_verified must be False when vertex_count ({v_count}) > "
            f"{BRUTE_FORCE_CUT_MAX_VERTICES}"
        )

    is_complete = require_strict_bool(is_complete_graph, "is_complete_graph")
    expected_complete = len(fresh_records_tuple) == 0
    if is_complete != expected_complete:
        raise ValueError(
            f"is_complete_graph ({is_complete}) must equal {expected_complete}"
        )

    delta = require_strict_int(min_degree_delta, "min_degree_delta")
    kappa = require_strict_int(
        vertex_connectivity_kappa,
        "vertex_connectivity_kappa",
    )
    expected_delta = 0 if v_count == 0 else (v_count - part_sizes_tuple[0])
    if delta != expected_delta:
        raise ValueError(
            f"min_degree_delta ({delta}) must equal {expected_delta}"
        )
    if kappa != delta:
        raise ValueError(
            f"vertex_connectivity_kappa ({kappa}) must equal min_degree_delta ({delta})"
        )

    return (
        valid_name,
        valid_category,
        order,
        char,
        sq0_count,
        v_count,
        e_count,
        part_sizes_tuple,
        fresh_records_tuple,
        total_primes,
        field_primes,
        min_cuts,
        bf_checked,
        is_complete,
        delta,
        kappa,
    )


@dataclass(frozen=True, slots=True)
class RingConnectivityResult:
    """Immutable verified structural and connectivity report for one finite commutative ring."""

    ring_name: str
    category: str
    ring_order: int
    ring_characteristic: int
    square_zero_count: int
    vertex_count: int
    edge_count: int
    part_sizes: Tuple[int, ...]
    non_singleton_primes: Tuple[NonSingletonPrimeRecord, ...]
    total_prime_ideals: int
    field_localization_primes: int
    minimal_cut_set_count: int
    brute_force_cuts_verified: bool
    is_complete_graph: bool
    min_degree_delta: int
    vertex_connectivity_kappa: int

    def __post_init__(self) -> None:
        raw_ring_name = object.__getattribute__(self, "ring_name")
        raw_category = object.__getattribute__(self, "category")
        raw_ring_order = object.__getattribute__(self, "ring_order")
        raw_ring_char = object.__getattribute__(self, "ring_characteristic")
        raw_sq0 = object.__getattribute__(self, "square_zero_count")
        raw_vertex_count = object.__getattribute__(self, "vertex_count")
        raw_edge_count = object.__getattribute__(self, "edge_count")
        raw_part_sizes = object.__getattribute__(self, "part_sizes")
        raw_ns_primes = object.__getattribute__(self, "non_singleton_primes")
        raw_total_primes = object.__getattribute__(self, "total_prime_ideals")
        raw_field_primes = object.__getattribute__(self, "field_localization_primes")
        raw_min_cuts = object.__getattribute__(self, "minimal_cut_set_count")
        raw_bf_verified = object.__getattribute__(self, "brute_force_cuts_verified")
        raw_is_complete = object.__getattribute__(self, "is_complete_graph")
        raw_delta = object.__getattribute__(self, "min_degree_delta")
        raw_kappa = object.__getattribute__(self, "vertex_connectivity_kappa")
        (
            valid_name,
            valid_category,
            order,
            char,
            sq0_count,
            v_count,
            e_count,
            part_sizes_tuple,
            fresh_records_tuple,
            total_primes,
            field_primes,
            min_cuts,
            bf_checked,
            is_complete,
            delta,
            kappa,
        ) = _validate_ring_connectivity_result_fields(
            raw_ring_name,
            raw_category,
            raw_ring_order,
            raw_ring_char,
            raw_sq0,
            raw_vertex_count,
            raw_edge_count,
            raw_part_sizes,
            raw_ns_primes,
            raw_total_primes,
            raw_field_primes,
            raw_min_cuts,
            raw_bf_verified,
            raw_is_complete,
            raw_delta,
            raw_kappa,
        )
        object.__setattr__(self, "ring_name", valid_name)
        object.__setattr__(self, "category", valid_category)
        object.__setattr__(self, "ring_order", order)
        object.__setattr__(self, "ring_characteristic", char)
        object.__setattr__(self, "square_zero_count", sq0_count)
        object.__setattr__(self, "vertex_count", v_count)
        object.__setattr__(self, "edge_count", e_count)
        object.__setattr__(self, "part_sizes", part_sizes_tuple)
        object.__setattr__(self, "non_singleton_primes", fresh_records_tuple)
        object.__setattr__(self, "total_prime_ideals", total_primes)
        object.__setattr__(self, "field_localization_primes", field_primes)
        object.__setattr__(self, "minimal_cut_set_count", min_cuts)
        object.__setattr__(self, "brute_force_cuts_verified", bf_checked)
        object.__setattr__(self, "is_complete_graph", is_complete)
        object.__setattr__(self, "min_degree_delta", delta)
        object.__setattr__(self, "vertex_connectivity_kappa", kappa)


def _validate_ring_connectivity_result(
    raw: object,
    label: str = "result",
) -> RingConnectivityResult:
    """Validate raw as an exact RingConnectivityResult and return a fresh immutable copy."""
    if type(raw) is not RingConnectivityResult:
        raise ValueError(
            f"{label} must be RingConnectivityResult, got {type(raw).__name__}"
        )
    try:
        raw_ring_name = object.__getattribute__(raw, "ring_name")
        raw_category = object.__getattribute__(raw, "category")
        raw_ring_order = object.__getattribute__(raw, "ring_order")
        raw_ring_char = object.__getattribute__(raw, "ring_characteristic")
        raw_sq0 = object.__getattribute__(raw, "square_zero_count")
        raw_vertex_count = object.__getattribute__(raw, "vertex_count")
        raw_edge_count = object.__getattribute__(raw, "edge_count")
        raw_part_sizes = object.__getattribute__(raw, "part_sizes")
        raw_ns_primes = object.__getattribute__(raw, "non_singleton_primes")
        raw_total_primes = object.__getattribute__(raw, "total_prime_ideals")
        raw_field_primes = object.__getattribute__(raw, "field_localization_primes")
        raw_min_cuts = object.__getattribute__(raw, "minimal_cut_set_count")
        raw_bf_verified = object.__getattribute__(raw, "brute_force_cuts_verified")
        raw_is_complete = object.__getattribute__(raw, "is_complete_graph")
        raw_delta = object.__getattribute__(raw, "min_degree_delta")
        raw_kappa = object.__getattribute__(raw, "vertex_connectivity_kappa")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required RingConnectivityResult attribute: {exc}"
        ) from exc
    (
        valid_name,
        valid_category,
        order,
        char,
        sq0_count,
        v_count,
        e_count,
        part_sizes_tuple,
        fresh_records_tuple,
        total_primes,
        field_primes,
        min_cuts,
        bf_checked,
        is_complete,
        delta,
        kappa,
    ) = _validate_ring_connectivity_result_fields(
        raw_ring_name,
        raw_category,
        raw_ring_order,
        raw_ring_char,
        raw_sq0,
        raw_vertex_count,
        raw_edge_count,
        raw_part_sizes,
        raw_ns_primes,
        raw_total_primes,
        raw_field_primes,
        raw_min_cuts,
        raw_bf_verified,
        raw_is_complete,
        raw_delta,
        raw_kappa,
        label=label,
    )
    fresh = object.__new__(RingConnectivityResult)
    object.__setattr__(fresh, "ring_name", valid_name)
    object.__setattr__(fresh, "category", valid_category)
    object.__setattr__(fresh, "ring_order", order)
    object.__setattr__(fresh, "ring_characteristic", char)
    object.__setattr__(fresh, "square_zero_count", sq0_count)
    object.__setattr__(fresh, "vertex_count", v_count)
    object.__setattr__(fresh, "edge_count", e_count)
    object.__setattr__(fresh, "part_sizes", part_sizes_tuple)
    object.__setattr__(fresh, "non_singleton_primes", fresh_records_tuple)
    object.__setattr__(fresh, "total_prime_ideals", total_primes)
    object.__setattr__(fresh, "field_localization_primes", field_primes)
    object.__setattr__(fresh, "minimal_cut_set_count", min_cuts)
    object.__setattr__(fresh, "brute_force_cuts_verified", bf_checked)
    object.__setattr__(fresh, "is_complete_graph", is_complete)
    object.__setattr__(fresh, "min_degree_delta", delta)
    object.__setattr__(fresh, "vertex_connectivity_kappa", kappa)
    return fresh


def _validate_suite_report_fields(
    suite_name: object,
    results: object,
    rings_verified: object,
    brute_force_rings_verified: object,
    complete_graphs_count: object,
    non_complete_graphs_count: object,
    total_non_singleton_primes: object,
    label: str = "suite",
) -> Tuple[str, Tuple[RingConnectivityResult, ...], int, int, int, int, int]:
    """Validate all FiniteRingSuiteReport fields and return fresh immutable copies."""
    valid_suite_name = require_strict_str(suite_name, f"{label}.suite_name")
    if type(results) is not tuple or len(results) == 0:
        raise ValueError("results must be a nonempty exact tuple")
    fresh_results: List[RingConnectivityResult] = []
    seen_names: Set[str] = set()
    bf_count = 0
    comp_count = 0
    non_comp_count = 0
    ns_primes = 0
    for idx, raw_item in enumerate(results):
        item = _validate_ring_connectivity_result(raw_item, f"results[{idx}]")
        if item.ring_name in seen_names:
            raise ValueError(f"Duplicate ring_name {item.ring_name!r} in suite")
        seen_names.add(item.ring_name)
        if item.brute_force_cuts_verified:
            bf_count += 1
        if item.is_complete_graph:
            comp_count += 1
        else:
            non_comp_count += 1
        ns_primes += len(item.non_singleton_primes)
        fresh_results.append(item)
    fresh_results_tuple = tuple(fresh_results)

    rings_cnt = require_strict_int(rings_verified, "rings_verified")
    bf_cnt = require_strict_int(
        brute_force_rings_verified,
        "brute_force_rings_verified",
    )
    c_cnt = require_strict_int(complete_graphs_count, "complete_graphs_count")
    nc_cnt = require_strict_int(
        non_complete_graphs_count,
        "non_complete_graphs_count",
    )
    nsp_cnt = require_strict_int(
        total_non_singleton_primes,
        "total_non_singleton_primes",
    )
    if rings_cnt != len(fresh_results_tuple):
        raise ValueError(
            f"rings_verified ({rings_cnt}) != len(results) ({len(fresh_results_tuple)})"
        )
    if bf_cnt != bf_count:
        raise ValueError(
            f"brute_force_rings_verified ({bf_cnt}) != {bf_count}"
        )
    if c_cnt != comp_count:
        raise ValueError(f"complete_graphs_count ({c_cnt}) != {comp_count}")
    if nc_cnt != non_comp_count:
        raise ValueError(
            f"non_complete_graphs_count ({nc_cnt}) != {non_comp_count}"
        )
    if c_cnt + nc_cnt != rings_cnt:
        raise ValueError("complete + non_complete counts must equal rings_verified")
    if nsp_cnt != ns_primes:
        raise ValueError(
            f"total_non_singleton_primes ({nsp_cnt}) != {ns_primes}"
        )
    return valid_suite_name, fresh_results_tuple, rings_cnt, bf_cnt, c_cnt, nc_cnt, nsp_cnt


@dataclass(frozen=True, slots=True)
class FiniteRingSuiteReport:
    """Immutable aggregated report for a suite of finite commutative rings."""

    suite_name: str
    results: Tuple[RingConnectivityResult, ...]
    rings_verified: int
    brute_force_rings_verified: int
    complete_graphs_count: int
    non_complete_graphs_count: int
    total_non_singleton_primes: int

    def __post_init__(self) -> None:
        raw_suite_name = object.__getattribute__(self, "suite_name")
        raw_results = object.__getattribute__(self, "results")
        raw_rings_verified = object.__getattribute__(self, "rings_verified")
        raw_bf_verified = object.__getattribute__(self, "brute_force_rings_verified")
        raw_complete = object.__getattribute__(self, "complete_graphs_count")
        raw_non_complete = object.__getattribute__(self, "non_complete_graphs_count")
        raw_ns_primes = object.__getattribute__(self, "total_non_singleton_primes")
        (
            valid_suite_name,
            fresh_results_tuple,
            rings_cnt,
            bf_cnt,
            c_cnt,
            nc_cnt,
            nsp_cnt,
        ) = _validate_suite_report_fields(
            raw_suite_name,
            raw_results,
            raw_rings_verified,
            raw_bf_verified,
            raw_complete,
            raw_non_complete,
            raw_ns_primes,
        )
        object.__setattr__(self, "suite_name", valid_suite_name)
        object.__setattr__(self, "results", fresh_results_tuple)
        object.__setattr__(self, "rings_verified", rings_cnt)
        object.__setattr__(self, "brute_force_rings_verified", bf_cnt)
        object.__setattr__(self, "complete_graphs_count", c_cnt)
        object.__setattr__(self, "non_complete_graphs_count", nc_cnt)
        object.__setattr__(self, "total_non_singleton_primes", nsp_cnt)


def _validate_suite_report(
    raw: object,
    label: str = "suite",
) -> FiniteRingSuiteReport:
    """Validate raw as an exact FiniteRingSuiteReport and return a fresh immutable copy."""
    if type(raw) is not FiniteRingSuiteReport:
        raise ValueError(
            f"{label} must be an exact FiniteRingSuiteReport, got {type(raw).__name__}"
        )
    try:
        raw_suite_name = object.__getattribute__(raw, "suite_name")
        raw_results = object.__getattribute__(raw, "results")
        raw_rings_verified = object.__getattribute__(raw, "rings_verified")
        raw_bf_verified = object.__getattribute__(raw, "brute_force_rings_verified")
        raw_complete = object.__getattribute__(raw, "complete_graphs_count")
        raw_non_complete = object.__getattribute__(raw, "non_complete_graphs_count")
        raw_ns_primes = object.__getattribute__(raw, "total_non_singleton_primes")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required FiniteRingSuiteReport attribute: {exc}"
        ) from exc
    (
        valid_suite_name,
        fresh_results_tuple,
        rings_cnt,
        bf_cnt,
        c_cnt,
        nc_cnt,
        nsp_cnt,
    ) = _validate_suite_report_fields(
        raw_suite_name,
        raw_results,
        raw_rings_verified,
        raw_bf_verified,
        raw_complete,
        raw_non_complete,
        raw_ns_primes,
        label=label,
    )
    fresh = object.__new__(FiniteRingSuiteReport)
    object.__setattr__(fresh, "suite_name", valid_suite_name)
    object.__setattr__(fresh, "results", fresh_results_tuple)
    object.__setattr__(fresh, "rings_verified", rings_cnt)
    object.__setattr__(fresh, "brute_force_rings_verified", bf_cnt)
    object.__setattr__(fresh, "complete_graphs_count", c_cnt)
    object.__setattr__(fresh, "non_complete_graphs_count", nc_cnt)
    object.__setattr__(fresh, "total_non_singleton_primes", nsp_cnt)
    return fresh


def _validate_full_report_fields(
    core_finite_rings: object,
    infinite_family_truncations: object,
    category_counts: object,
) -> Tuple[FiniteRingSuiteReport, FiniteRingSuiteReport, Tuple[Tuple[str, int], ...]]:
    """Validate FullVerificationReport fields and return fresh pure-tuple immutable copies."""
    fresh_core = _validate_suite_report(core_finite_rings, "core_finite_rings")
    fresh_trunc = _validate_suite_report(
        infinite_family_truncations,
        "infinite_family_truncations",
    )

    core_names = {r.ring_name for r in fresh_core.results}
    trunc_names = {r.ring_name for r in fresh_trunc.results}
    overlap = core_names & trunc_names
    if overlap:
        raise ValueError(
            f"core_finite_rings and infinite_family_truncations must have disjoint ring names, "
            f"overlap={sorted(overlap)}"
        )

    fresh_cat_pairs = _require_category_counts_pairs(category_counts, "category_counts")

    expected_counts: Dict[str, int] = {cat: 0 for cat in RING_CATEGORIES}
    for res in fresh_core.results:
        expected_counts[res.category] += 1
    for res in fresh_trunc.results:
        expected_counts[res.category] += 1
    expected_pairs = tuple((cat, expected_counts[cat]) for cat in RING_CATEGORIES)
    if fresh_cat_pairs != expected_pairs:
        raise ValueError(
            f"category_counts {fresh_cat_pairs} != actual suite counts {expected_pairs}"
        )
    return fresh_core, fresh_trunc, fresh_cat_pairs


@dataclass(frozen=True, slots=True)
class FullVerificationReport:
    """Immutable top-level verification report across core and truncation suites."""

    core_finite_rings: FiniteRingSuiteReport
    infinite_family_truncations: FiniteRingSuiteReport
    category_counts: Tuple[Tuple[str, int], ...]

    def __post_init__(self) -> None:
        raw_core = object.__getattribute__(self, "core_finite_rings")
        raw_trunc = object.__getattribute__(self, "infinite_family_truncations")
        raw_cats = object.__getattribute__(self, "category_counts")
        fresh_core, fresh_trunc, fresh_cat_pairs = _validate_full_report_fields(
            raw_core,
            raw_trunc,
            raw_cats,
        )
        object.__setattr__(self, "core_finite_rings", fresh_core)
        object.__setattr__(self, "infinite_family_truncations", fresh_trunc)
        object.__setattr__(self, "category_counts", fresh_cat_pairs)


def _validate_full_verification_report(report: object) -> FullVerificationReport:
    """Validate FullVerificationReport and return a brand-new detached immutable copy.

    Never mutates or returns the caller's object; holds only pure immutable tuples
    and slotted frozen dataclasses with zero mutable backing containers.
    """
    if type(report) is not FullVerificationReport:
        raise ValueError(
            f"report must be an exact FullVerificationReport, got {type(report).__name__}"
        )
    try:
        raw_core = object.__getattribute__(report, "core_finite_rings")
        raw_trunc = object.__getattribute__(report, "infinite_family_truncations")
        raw_cats = object.__getattribute__(report, "category_counts")
    except AttributeError as exc:
        raise ValueError(
            f"report is missing required FullVerificationReport attribute: {exc}"
        ) from exc
    fresh_core, fresh_trunc, fresh_cat_pairs = _validate_full_report_fields(
        raw_core,
        raw_trunc,
        raw_cats,
    )
    fresh = object.__new__(FullVerificationReport)
    object.__setattr__(fresh, "core_finite_rings", fresh_core)
    object.__setattr__(fresh, "infinite_family_truncations", fresh_trunc)
    object.__setattr__(fresh, "category_counts", fresh_cat_pairs)
    return fresh


# ---------------------------------------------------------------------------
# Exact finite commutative ring constructors
# ---------------------------------------------------------------------------


def make_zmod_ring(modulus: int, name: str | None = None) -> FiniteCommRing:
    """Construct the ring Z/mZ for an exact integer modulus >= 2."""
    mod = require_strict_int(modulus, "modulus")
    if mod < 2:
        raise ValueError(f"modulus must be >= 2, got {mod}")
    ring_name = f"Z/{mod}Z" if name is None else require_strict_str(name, "name")
    elements = tuple(str(i) for i in range(mod))
    add_table = tuple(
        tuple((a + b) % mod for b in range(mod))
        for a in range(mod)
    )
    mul_table = tuple(
        tuple((a * b) % mod for b in range(mod))
        for a in range(mod)
    )
    return FiniteCommRing(
        name=ring_name,
        elements=elements,
        add_table=add_table,
        mul_table=mul_table,
        zero=0,
        one=1,
    )


def make_direct_product_ring(
    factors: Tuple[FiniteCommRing, ...],
    name: str | None = None,
) -> FiniteCommRing:
    """Construct the exact Cartesian direct product R_1 x ... x R_k of finite commutative rings."""
    raw_factors = require_strict_tuple(factors, "factors")
    if len(raw_factors) == 0:
        raise ValueError("factors must be nonempty")
    validated_factors = tuple(
        validate_finite_comm_ring(factor, f"factors[{idx}]")
        for idx, factor in enumerate(raw_factors)
    )
    ring_name = (
        " x ".join(f.name for f in validated_factors)
        if name is None
        else require_strict_str(name, "name")
    )
    tuples = list(itertools.product(*(range(f.order) for f in validated_factors)))
    index_of = {coord: idx for idx, coord in enumerate(tuples)}
    num_factors = len(validated_factors)
    candidate_elements = tuple(
        "(" + ",".join(validated_factors[k].elements[coord[k]] for k in range(num_factors)) + ")"
        for coord in tuples
    )
    if len(set(candidate_elements)) == len(candidate_elements):
        elements = candidate_elements
    else:
        # Fallback to tuple repr whenever raw comma-joined labels collide (provably injective).
        elements = tuple(
            repr(
                tuple(
                    validated_factors[k].elements[coord[k]]
                    for k in range(num_factors)
                )
            )
            for coord in tuples
        )
    zero_coord = tuple(f.zero for f in validated_factors)
    one_coord = tuple(f.one for f in validated_factors)
    order = len(tuples)
    add_rows: List[Tuple[int, ...]] = []
    mul_rows: List[Tuple[int, ...]] = []
    for i in range(order):
        ci = tuples[i]
        add_row: List[int] = []
        mul_row: List[int] = []
        for j in range(order):
            cj = tuples[j]
            sum_coord = tuple(
                validated_factors[k].add_table[ci[k]][cj[k]]
                for k in range(num_factors)
            )
            prod_coord = tuple(
                validated_factors[k].mul_table[ci[k]][cj[k]]
                for k in range(num_factors)
            )
            add_row.append(index_of[sum_coord])
            mul_row.append(index_of[prod_coord])
        add_rows.append(tuple(add_row))
        mul_rows.append(tuple(mul_row))
    return FiniteCommRing(
        name=ring_name,
        elements=elements,
        add_table=tuple(add_rows),
        mul_table=tuple(mul_rows),
        zero=index_of[zero_coord],
        one=index_of[one_coord],
    )


def make_monomial_ideal_quotient_ring(
    prime: int,
    basis_exponents: Tuple[Tuple[int, ...], ...],
    name: str,
) -> FiniteCommRing:
    """Construct F_p[x_1, ..., x_k] / I where basis_exponents is a finite monomial downset."""
    valid_prime = require_prime(prime, "prime")
    ring_name = require_strict_str(name, "name")
    raw_basis = require_strict_tuple(basis_exponents, "basis_exponents")
    if len(raw_basis) == 0:
        raise ValueError("basis_exponents must be nonempty")
    basis_list: List[Tuple[int, ...]] = []
    seen_exp: Set[Tuple[int, ...]] = set()
    num_vars: int | None = None
    for idx, exp_raw in enumerate(raw_basis):
        exp_seq = require_strict_tuple(exp_raw, f"basis_exponents[{idx}]")
        if len(exp_seq) == 0:
            raise ValueError(f"basis_exponents[{idx}] must be nonempty")
        if num_vars is None:
            num_vars = len(exp_seq)
        elif len(exp_seq) != num_vars:
            raise ValueError(
                f"basis_exponents[{idx}] must have length {num_vars}, got {len(exp_seq)}"
            )
        exp_tuple = tuple(
            require_strict_int(coord, f"basis_exponents[{idx}][{c_idx}]")
            for c_idx, coord in enumerate(exp_seq)
        )
        for coord in exp_tuple:
            if coord < 0:
                raise ValueError(
                    f"basis_exponents[{idx}] must have non-negative exponents, got {exp_tuple}"
                )
        if exp_tuple in seen_exp:
            raise ValueError(f"Duplicate exponent tuple {exp_tuple} in basis_exponents")
        seen_exp.add(exp_tuple)
        basis_list.append(exp_tuple)

    assert_num_vars = num_vars if num_vars is not None else 0
    zero_exp = (0,) * assert_num_vars
    if zero_exp not in seen_exp:
        raise ValueError("basis_exponents must contain the constant monomial (0, ..., 0)")

    # Verify downset (order ideal) property so the complement is a monomial ideal.
    for exp_tuple in basis_list:
        for coord_idx in range(assert_num_vars):
            if exp_tuple[coord_idx] > 0:
                pred = (
                    exp_tuple[:coord_idx]
                    + (exp_tuple[coord_idx] - 1,)
                    + exp_tuple[coord_idx + 1 :]
                )
                if pred not in seen_exp:
                    raise ValueError(
                        f"basis_exponents is not a downset: {exp_tuple} present without {pred}"
                    )

    # Order basis with constant monomial first.
    ordered_basis = [zero_exp] + [e for e in basis_list if e != zero_exp]
    basis_index = {exp: idx for idx, exp in enumerate(ordered_basis)}
    dim = len(ordered_basis)

    # Precompute multiplication pairs (i, j) -> target basis index (or None if in ideal).
    monomial_mul: List[Tuple[int, int, int]] = []
    for i in range(dim):
        ei = ordered_basis[i]
        for j in range(dim):
            ej = ordered_basis[j]
            summed = tuple(ei[k] + ej[k] for k in range(assert_num_vars))
            target = basis_index.get(summed)
            if target is not None:
                monomial_mul.append((i, j, target))

    coeffs_list = list(itertools.product(range(valid_prime), repeat=dim))
    index_of = {coeffs: idx for idx, coeffs in enumerate(coeffs_list)}
    elements = tuple(str(coeffs) for coeffs in coeffs_list)
    zero_coeffs = (0,) * dim
    one_coeffs = (1,) + (0,) * (dim - 1)
    order = len(coeffs_list)

    add_rows: List[Tuple[int, ...]] = []
    mul_rows: List[Tuple[int, ...]] = []
    for i in range(order):
        ci = coeffs_list[i]
        add_row: List[int] = []
        mul_row: List[int] = []
        for j in range(order):
            cj = coeffs_list[j]
            sum_c = tuple((ci[k] + cj[k]) % valid_prime for k in range(dim))
            prod_acc = [0] * dim
            for bi, bj, target in monomial_mul:
                prod_acc[target] = (prod_acc[target] + ci[bi] * cj[bj]) % valid_prime
            add_row.append(index_of[sum_c])
            mul_row.append(index_of[tuple(prod_acc)])
        add_rows.append(tuple(add_row))
        mul_rows.append(tuple(mul_row))

    return FiniteCommRing(
        name=ring_name,
        elements=elements,
        add_table=tuple(add_rows),
        mul_table=tuple(mul_rows),
        zero=index_of[zero_coeffs],
        one=index_of[one_coeffs],
    )


def make_truncated_poly_ring(
    prime: int,
    degree: int,
    name: str | None = None,
) -> FiniteCommRing:
    """Construct the truncated power-series ring F_p[x]/(x^degree) for degree >= 2."""
    valid_prime = require_prime(prime, "prime")
    valid_deg = require_strict_int(degree, "degree")
    if valid_deg < 2:
        raise ValueError(f"degree must be >= 2, got {valid_deg}")
    ring_name = (
        f"F_{valid_prime}[x]/(x^{valid_deg})"
        if name is None
        else require_strict_str(name, "name")
    )
    basis = tuple((exp,) for exp in range(valid_deg))
    return make_monomial_ideal_quotient_ring(valid_prime, basis, ring_name)


# ---------------------------------------------------------------------------
# Independent graph construction, ideal enumeration, and verification logic
# ---------------------------------------------------------------------------


def compute_ring_characteristic(ring: FiniteCommRing) -> int:
    """Compute the exact characteristic (additive order of 1) of a finite commutative ring."""
    checked = validate_finite_comm_ring(ring)
    add = checked.add_table
    zero = checked.zero
    one = checked.one
    acc = one
    for step in range(1, checked.order + 1):
        if acc == zero:
            return step
        acc = add[acc][one]
    raise VerificationFailure(
        f"Additive order of 1 did not terminate within ring order {checked.order} for {checked.name}"
    )


def compute_square_zero_count(ring: FiniteCommRing) -> int:
    """Count exact nonzero elements a in R with a * a == 0."""
    checked = validate_finite_comm_ring(ring)
    zero = checked.zero
    mul = checked.mul_table
    return sum(
        1
        for elem in range(checked.order)
        if elem != zero and mul[elem][elem] == zero
    )


def build_weakly_zero_divisor_graph(ring: FiniteCommRing) -> WeaklyZeroDivisorGraph:
    """Build WGamma(R) directly from the multiplication table of a validated ring."""
    checked = validate_finite_comm_ring(ring)
    order = checked.order
    zero = checked.zero
    mul = checked.mul_table

    ann_dict: Dict[int, Tuple[int, ...]] = {}
    vertices: List[int] = []
    for elem in range(order):
        if elem == zero:
            continue
        row = mul[elem]
        ann_elems = tuple(
            cand for cand in range(order) if cand != zero and row[cand] == zero
        )
        if ann_elems:
            vertices.append(elem)
            ann_dict[elem] = ann_elems

    adj_sets: Dict[int, Set[int]] = {v: set() for v in vertices}
    v_count = len(vertices)
    for i in range(v_count):
        vx = vertices[i]
        ann_x = ann_dict[vx]
        for j in range(i + 1, v_count):
            vy = vertices[j]
            ann_y = ann_dict[vy]
            connected = False
            for witness_w in ann_x:
                row_w = mul[witness_w]
                for witness_z in ann_y:
                    if row_w[witness_z] == zero:
                        connected = True
                        break
                if connected:
                    break
            if connected:
                adj_sets[vx].add(vy)
                adj_sets[vy].add(vx)

    ann_pairs = tuple((v, ann_dict[v]) for v in vertices)
    adj_pairs = tuple((v, tuple(sorted(adj_sets[v]))) for v in vertices)
    return WeaklyZeroDivisorGraph(
        ring_name=checked.name,
        ring_order=order,
        vertices=tuple(vertices),
        annihilators=ann_pairs,
        adjacency=adj_pairs,
    )


def extract_complete_multipartite_parts(
    graph: WeaklyZeroDivisorGraph,
) -> Tuple[Tuple[int, ...], ...]:
    """Verify exact complete-multipartite structure and return parts sorted by (-size, min)."""
    checked = validate_weakly_zero_divisor_graph(graph)
    verts = checked.vertices
    adj_sets = {v: set(nbrs) for v, nbrs in checked.adjacency}

    # 1. Verify exact transitivity of non-adjacency (x == y or y not in adj[x]).
    non_adj: Dict[int, Set[int]] = {
        vx: {vy for vy in verts if vy == vx or vy not in adj_sets[vx]}
        for vx in verts
    }
    for vx in verts:
        cls_x = non_adj[vx]
        for vy in cls_x:
            _require_condition(
                non_adj[vy] == cls_x,
                f"Non-adjacency transitivity failed in {checked.ring_name} for vertices "
                f"{vx} and {vy}",
            )

    # 2. Extract disjoint equivalence classes.
    parts: List[Tuple[int, ...]] = []
    seen: Set[int] = set()
    for vx in verts:
        if vx in seen:
            continue
        cls = tuple(sorted(non_adj[vx]))
        parts.append(cls)
        seen.update(cls)

    # 3. Independently verify every intra-part pair is non-adjacent and every inter-part pair is adjacent.
    part_of: Dict[int, int] = {}
    for p_idx, part in enumerate(parts):
        for vx in part:
            part_of[vx] = p_idx
    for idx_i, vx in enumerate(verts):
        for vy in verts[idx_i + 1 :]:
            same_part = part_of[vx] == part_of[vy]
            is_adj = vy in adj_sets[vx]
            _require_condition(
                is_adj == (not same_part),
                f"Complete-multipartite edge condition failed in {checked.ring_name} for "
                f"({vx}, {vy}): same_part={same_part}, is_adj={is_adj}",
            )

    parts.sort(key=lambda part: (-len(part), part[0]))
    return tuple(parts)


def find_all_prime_ideals(ring: FiniteCommRing) -> Tuple[Tuple[int, ...], ...]:
    """Enumerate all prime ideals of a finite commutative ring via exact ideal closure."""
    checked = validate_finite_comm_ring(ring)
    order = checked.order
    zero = checked.zero
    one = checked.one
    add = checked.add_table
    mul = checked.mul_table

    # Principal ideal (x) = {r * x : r in R} as sorted tuple of elements.
    principal_ideals: List[Tuple[int, ...]] = [
        tuple(sorted({mul[r][x] for r in range(order)}))
        for x in range(order)
    ]

    zero_mask = 1 << zero
    one_bit = 1 << one
    seen_proper_ideals: Set[int] = {zero_mask}
    queue: deque[int] = deque([zero_mask])

    while queue:
        cur_mask = queue.popleft()
        cur_elems = [e for e in range(order) if (cur_mask >> e) & 1]
        for gen in range(order):
            if (cur_mask >> gen) & 1:
                continue
            new_mask = cur_mask
            for a in cur_elems:
                row_a = add[a]
                for b in principal_ideals[gen]:
                    new_mask |= 1 << row_a[b]
            if new_mask & one_bit:
                continue
            if new_mask not in seen_proper_ideals:
                seen_proper_ideals.add(new_mask)
                queue.append(new_mask)

    prime_ideals: List[Tuple[int, ...]] = []
    for mask in seen_proper_ideals:
        ideal_elems = tuple(e for e in range(order) if (mask >> e) & 1)
        complement = [e for e in range(order) if not ((mask >> e) & 1)]
        is_prime = True
        for a in complement:
            row_mul_a = mul[a]
            for b in complement:
                if (mask >> row_mul_a[b]) & 1:
                    is_prime = False
                    break
            if not is_prime:
                break
        if is_prime:
            prime_ideals.append(ideal_elems)

    prime_ideals.sort()
    return tuple(prime_ideals)


def _verify_prime_ideal_directly(
    ring: FiniteCommRing,
    candidate: Tuple[int, ...],
    label: str,
) -> None:
    """Independently verify proper ideal and primality axioms for candidate in ring."""
    order = ring.order
    zero = ring.zero
    one = ring.one
    add = ring.add_table
    mul = ring.mul_table
    cand_set = set(candidate)

    _require_condition(zero in cand_set, f"{label} does not contain 0")
    _require_condition(one not in cand_set, f"{label} is not a proper ideal (contains 1)")
    _require_condition(len(cand_set) < order, f"{label} is not a proper ideal")

    for a in candidate:
        row_add_a = add[a]
        row_mul_a = mul[a]
        for b in candidate:
            _require_condition(
                row_add_a[b] in cand_set,
                f"{label} is not closed under addition for ({a}, {b})",
            )
        for r in range(order):
            _require_condition(
                row_mul_a[r] in cand_set,
                f"{label} does not absorb multiplication for ({a}, {r})",
            )

    complement = [e for e in range(order) if e not in cand_set]
    for a in complement:
        row_mul_a = mul[a]
        for b in complement:
            _require_condition(
                row_mul_a[b] not in cand_set,
                f"{label} fails primality for ({a}, {b})",
            )


def is_field_localization_prime(
    ring: FiniteCommRing,
    prime_ideal: Tuple[int, ...],
) -> bool:
    """Return True iff the localization R_P of ring at prime_ideal P is a field.

    In any commutative ring R and prime ideal P, R_P is a field iff P R_P = 0,
    equivalently forall a in P, exists u in R \\ P with a * u = 0.
    """
    checked = validate_finite_comm_ring(ring)
    raw_prime = require_strict_tuple(prime_ideal, "prime_ideal")
    prime_tuple = _require_sorted_index_tuple(
        raw_prime,
        checked.order,
        "prime_ideal",
        allow_empty=False,
    )
    _verify_prime_ideal_directly(checked, prime_tuple, "prime_ideal")
    prime_set = set(prime_tuple)
    complement = [e for e in range(checked.order) if e not in prime_set]
    zero = checked.zero
    mul = checked.mul_table
    for elem_a in prime_tuple:
        row_a = mul[elem_a]
        if not any(row_a[u] == zero for u in complement):
            return False
    return True


def _verify_graph_matches_ring(
    ring: FiniteCommRing,
    graph: WeaklyZeroDivisorGraph,
) -> WeaklyZeroDivisorGraph:
    """Verify that graph exactly equals build_weakly_zero_divisor_graph(ring) and return it."""
    expected_graph = build_weakly_zero_divisor_graph(ring)
    _require_condition(
        graph.ring_name == expected_graph.ring_name,
        f"Graph ring_name ({graph.ring_name!r}) does not match ring.name "
        f"({expected_graph.ring_name!r})",
    )
    _require_condition(
        graph.ring_order == expected_graph.ring_order,
        f"Graph ring_order ({graph.ring_order}) does not match ring.order "
        f"({expected_graph.ring_order})",
    )
    _require_condition(
        graph.vertices == expected_graph.vertices,
        f"Graph vertices {graph.vertices} do not match Z({ring.name})* "
        f"{expected_graph.vertices}",
    )
    _require_condition(
        graph.annihilators == expected_graph.annihilators,
        f"Graph annihilators do not match ring {ring.name}",
    )
    _require_condition(
        graph.adjacency == expected_graph.adjacency,
        f"Graph adjacency does not match WGamma({ring.name})",
    )
    _require_condition(
        graph == expected_graph,
        f"Graph does not match WGamma({ring.name})",
    )
    return expected_graph


def compute_hp_set(
    ring: FiniteCommRing,
    graph: WeaklyZeroDivisorGraph,
    prime_ideal: Tuple[int, ...],
) -> Tuple[int, ...]:
    """Compute H_P = {y in Z(R)* : ann(y)* cap P = empty}."""
    checked_ring = validate_finite_comm_ring(ring)
    checked_graph = validate_weakly_zero_divisor_graph(graph)
    expected_graph = _verify_graph_matches_ring(checked_ring, checked_graph)
    raw_prime = require_strict_tuple(prime_ideal, "prime_ideal")
    prime_tuple = _require_sorted_index_tuple(
        raw_prime,
        checked_ring.order,
        "prime_ideal",
        allow_empty=False,
    )
    prime_set = set(prime_tuple)
    return tuple(
        vy
        for vy, ann_y in expected_graph.annihilators
        if prime_set.isdisjoint(ann_y)
    )


def verify_prime_ideal_correspondence(
    ring: FiniteCommRing,
    graph: WeaklyZeroDivisorGraph,
    parts: Tuple[Tuple[int, ...], ...],
) -> Tuple[Tuple[NonSingletonPrimeRecord, ...], int, int]:
    """Verify the prime-ideal field-localization correspondence C = H_{P_x} and bijection."""
    checked_ring = validate_finite_comm_ring(ring)
    checked_graph = validate_weakly_zero_divisor_graph(graph)
    expected_graph = _verify_graph_matches_ring(checked_ring, checked_graph)
    expected_parts = extract_complete_multipartite_parts(expected_graph)

    raw_parts = require_strict_tuple(parts, "parts")
    validated_parts: List[Tuple[int, ...]] = []
    for idx, part_raw in enumerate(raw_parts):
        part_tuple = require_strict_tuple(part_raw, f"parts[{idx}]")
        validated_parts.append(
            _require_sorted_index_tuple(
                part_tuple,
                checked_ring.order,
                f"parts[{idx}]",
                allow_empty=False,
            )
        )

    # Verify that validated_parts is an exact partition of expected_graph.vertices
    # (no non-vertex elements, no overlapping/duplicate parts, no dropped singleton parts)
    # matching expected_parts as a set / canonical tuple.
    expected_vertex_set = set(expected_graph.vertices)
    seen_vertices: Set[int] = set()
    for part in validated_parts:
        for elem in part:
            _require_condition(
                elem in expected_vertex_set,
                f"Part {part} contains non-vertex element {elem} not in Z({checked_ring.name})*",
            )
            _require_condition(
                elem not in seen_vertices,
                f"Vertex {elem} appears in multiple parts of {checked_ring.name}",
            )
            seen_vertices.add(elem)
    _require_condition(
        seen_vertices == expected_vertex_set,
        f"Parts cover {sorted(seen_vertices)} instead of Z({checked_ring.name})* "
        f"{list(expected_graph.vertices)}",
    )
    canonical_parts = tuple(
        sorted(validated_parts, key=lambda part: (-len(part), part[0]))
    )
    _require_condition(
        canonical_parts == expected_parts,
        f"Parts {canonical_parts} do not match complete-multipartite partition "
        f"{expected_parts} of WGamma({checked_ring.name})",
    )

    order = checked_ring.order
    zero = checked_ring.zero
    mul = checked_ring.mul_table
    ann_lookup: Dict[int, Tuple[int, ...]] = dict(expected_graph.annihilators)

    all_primes = find_all_prime_ideals(checked_ring)
    all_prime_sets = [set(p) for p in all_primes]

    records: List[NonSingletonPrimeRecord] = []
    derived_primes: Set[Tuple[int, ...]] = set()

    for part in canonical_parts:
        if len(part) < 2:
            continue
        canonical_prime: Tuple[int, ...] | None = None
        rep_ann_size: int | None = None
        for elem_x in part:
            _require_condition(
                elem_x in ann_lookup,
                f"Part element {elem_x} is not a vertex of WGamma({checked_ring.name})",
            )
            sx = ann_lookup[elem_x]
            sx_set = set(sx)
            if rep_ann_size is None:
                rep_ann_size = len(sx)
            # 1. Verify S_x = ann(x)* is multiplicatively closed (and contains no 0).
            for left_ann in sx:
                row_left = mul[left_ann]
                for right_ann in sx:
                    prod = row_left[right_ann]
                    _require_condition(
                        prod != zero and prod in sx_set,
                        f"S_x = ann({elem_x})* is not multiplicatively closed in {checked_ring.name}",
                    )
            # 2. Construct P_x = {a in R : exists r in S_x, a * r = 0}.
            px = tuple(
                a
                for a in range(order)
                if any(mul[a][r] == zero for r in sx)
            )
            if canonical_prime is None:
                canonical_prime = px
            else:
                _require_condition(
                    px == canonical_prime,
                    f"Prime ideal P_x depends on representative within part {part} of {checked_ring.name}",
                )

        _require_condition(canonical_prime is not None and rep_ann_size is not None, "Empty part")
        assert_px = canonical_prime  # type: ignore[assignment]
        assert_ann_size = rep_ann_size  # type: ignore[assignment]

        # 3. Verify P_x is a proper prime ideal.
        _verify_prime_ideal_directly(
            checked_ring,
            assert_px,  # type: ignore[arg-type]
            f"P_x for part {part} in {checked_ring.name}",
        )
        _require_condition(
            assert_px in all_primes,
            f"Derived prime ideal {assert_px} missing from Spec({checked_ring.name})",
        )

        # 4. Verify R_{P_x} is a field (forall a in P_x, exists u not in P_x, a * u = 0).
        loc_field = is_field_localization_prime(checked_ring, assert_px)  # type: ignore[arg-type]
        _require_condition(
            loc_field,
            f"Localization R_{{P_x}} is not a field for part {part} in {checked_ring.name}",
        )

        # 5. Verify P_x is a minimal prime ideal directly against Spec(R).
        px_set = set(assert_px)  # type: ignore[arg-type]
        is_minimal = not any(q_set < px_set for q_set in all_prime_sets)
        _require_condition(
            is_minimal,
            f"Derived prime ideal P_x is not minimal in {checked_ring.name}",
        )

        # 6. Verify exact set equality C == H_{P_x}.
        hp = compute_hp_set(checked_ring, expected_graph, assert_px)  # type: ignore[arg-type]
        _require_condition(
            hp == part,
            f"H_{{P_x}} ({hp}) != part ({part}) in {checked_ring.name}",
        )

        _require_condition(
            assert_px not in derived_primes,
            f"Two distinct non-singleton parts produced the same prime ideal in {checked_ring.name}",
        )
        derived_primes.add(assert_px)  # type: ignore[arg-type]

        records.append(
            NonSingletonPrimeRecord(
                part=part,
                prime_ideal=assert_px,  # type: ignore[arg-type]
                annihilator_set_size=assert_ann_size,  # type: ignore[arg-type]
                localization_is_field=True,
                is_minimal_prime=True,
                hp_matches_part=True,
            )
        )

    # 7. Verify converse bijection across ALL prime ideals in Spec(R):
    #    - Every prime P with H_P != empty has R_P a field.
    #    - {P in Spec(R) : R_P is a field and |H_P| >= 2} == {P_C : |C| >= 2}.
    field_loc_count = 0
    spec_non_singleton_primes: Set[Tuple[int, ...]] = set()
    for prime_ideal in all_primes:
        loc_field = is_field_localization_prime(checked_ring, prime_ideal)
        hp = compute_hp_set(checked_ring, expected_graph, prime_ideal)
        if loc_field:
            field_loc_count += 1
        if len(hp) > 0:
            _require_condition(
                loc_field,
                f"Prime ideal {prime_ideal} in {checked_ring.name} has nonempty H_P but non-field localization",
            )
        if loc_field and len(hp) >= 2:
            spec_non_singleton_primes.add(prime_ideal)

    _require_condition(
        spec_non_singleton_primes == derived_primes,
        f"Prime-ideal bijection mismatch in {checked_ring.name}: "
        f"Spec side={spec_non_singleton_primes}, part side={derived_primes}",
    )

    return tuple(records), len(all_primes), field_loc_count


def _is_induced_subgraph_connected(
    vertices: Tuple[int, ...],
    adjacency: Dict[int, Tuple[int, ...]],
    removed: Set[int],
) -> bool:
    """Return True iff the subgraph induced on vertices \\ removed is connected (requires >= 1 remaining)."""
    remaining = [v for v in vertices if v not in removed]
    if len(remaining) <= 1:
        return True
    remaining_set = set(remaining)
    visited: Set[int] = {remaining[0]}
    queue: deque[int] = deque([remaining[0]])
    while queue:
        cur = queue.popleft()
        for nbr in adjacency[cur]:
            if nbr in remaining_set and nbr not in visited:
                visited.add(nbr)
                queue.append(nbr)
    return len(visited) == len(remaining)


def verify_cut_set_inclusion_minimality(
    graph: WeaklyZeroDivisorGraph,
    cut_set: Tuple[int, ...],
) -> None:
    """Independently verify via BFS that cut_set is an inclusion-minimal vertex cut-set of graph."""
    checked = validate_weakly_zero_divisor_graph(graph)
    raw_cut = require_strict_tuple(cut_set, "cut_set")
    cut_tuple = _require_sorted_index_tuple(
        raw_cut,
        checked.ring_order,
        "cut_set",
        allow_empty=True,
    )
    vert_set = set(checked.vertices)
    for elem in cut_tuple:
        if elem not in vert_set:
            raise ValueError(f"cut_set element {elem} is not in graph.vertices")
    cut_s = set(cut_tuple)
    remaining_count = len(checked.vertices) - len(cut_s)
    _require_condition(
        remaining_count >= 2,
        f"cut_set must leave at least 2 vertices, left {remaining_count}",
    )
    adj_lookup: Dict[int, Tuple[int, ...]] = dict(checked.adjacency)
    _require_condition(
        not _is_induced_subgraph_connected(checked.vertices, adj_lookup, cut_s),
        f"cut_set {cut_tuple} does not disconnect WGamma({checked.ring_name})",
    )
    for elem in cut_tuple:
        smaller = cut_s - {elem}
        _require_condition(
            _is_induced_subgraph_connected(checked.vertices, adj_lookup, smaller),
            f"cut_set {cut_tuple} is not inclusion-minimal: removing {elem} still disconnects",
        )


def find_minimal_vertex_cut_sets_bruteforce(
    graph: WeaklyZeroDivisorGraph,
) -> Tuple[Tuple[Tuple[int, ...], ...], int]:
    """Exhaustively find all inclusion-minimal vertex cut-sets and exact kappa(graph)."""
    checked = validate_weakly_zero_divisor_graph(graph)
    verts = checked.vertices
    n_verts = len(verts)
    if n_verts == 0:
        return (), 0
    if n_verts > BRUTE_FORCE_CUT_MAX_VERTICES:
        raise ValueError(
            f"Brute-force cut enumeration requires <= {BRUTE_FORCE_CUT_MAX_VERTICES} vertices, "
            f"got {n_verts}"
        )

    adj_lookup: Dict[int, Tuple[int, ...]] = dict(checked.adjacency)
    disconnecting_masks: List[int] = []
    # A vertex cut-set leaves at least 2 vertices and disconnects the remaining induced subgraph.
    for size in range(0, n_verts - 1):
        for subset_indices in itertools.combinations(range(n_verts), size):
            removed = {verts[idx] for idx in subset_indices}
            if not _is_induced_subgraph_connected(verts, adj_lookup, removed):
                mask = 0
                for idx in subset_indices:
                    mask |= 1 << idx
                disconnecting_masks.append(mask)

    if not disconnecting_masks:
        # Complete graph K_n (including K_1 with kappa = 0): no disconnecting subset exists.
        return (), n_verts - 1

    # Extract inclusion-minimal disconnecting masks (sorted by cardinality first).
    minimal_masks: List[int] = []
    for cand_mask in disconnecting_masks:
        if any((prev_mask & cand_mask) == prev_mask for prev_mask in minimal_masks):
            continue
        minimal_masks.append(cand_mask)

    minimal_cuts = tuple(
        sorted(
            tuple(verts[idx] for idx in range(n_verts) if (mask >> idx) & 1)
            for mask in minimal_masks
        )
    )
    kappa = min(len(cut) for cut in minimal_cuts)
    return minimal_cuts, kappa


def analyze_finite_comm_ring(
    ring: FiniteCommRing,
    category: str = "modular",
) -> RingConnectivityResult:
    """Run full independent verification of WGamma(R) structure, primes, cuts, and kappa == delta."""
    checked = validate_finite_comm_ring(ring)
    valid_category = _require_category(category, "category")

    graph = build_weakly_zero_divisor_graph(checked)
    verts = graph.vertices
    v_count = len(verts)
    edge_count = sum(len(nbrs) for _, nbrs in graph.adjacency) // 2

    parts = extract_complete_multipartite_parts(graph)
    part_sizes = tuple(len(part) for part in parts)

    # Non-edgelessness whenever |Z(R)*| >= 2.
    if v_count >= 2:
        _require_condition(
            len(parts) >= 2,
            f"WGamma({checked.name}) is edgeless despite |Z(R)*| = {v_count} >= 2",
        )

    # Prime-ideal field-localization correspondence C = H_{P_x} and bijection with Spec(R).
    prime_records, total_primes, field_primes = verify_prime_ideal_correspondence(
        checked,
        graph,
        parts,
    )

    # Minimum degree delta(WGamma(R)) computed directly from vertex degrees.
    if v_count == 0:
        delta = 0
    else:
        delta = min(len(nbrs) for _, nbrs in graph.adjacency)

    # Expected inclusion-minimal vertex cut-sets: {V \ C : C in parts, |C| >= 2}.
    vert_set = set(verts)
    expected_minimal_cuts = tuple(
        sorted(tuple(sorted(vert_set - set(part))) for part in parts if len(part) >= 2)
    )

    # Directly verify via BFS that EVERY canonical cut-set V \ C is an inclusion-minimal cut-set.
    for cut in expected_minimal_cuts:
        verify_cut_set_inclusion_minimality(graph, cut)

    is_complete = len(expected_minimal_cuts) == 0
    if v_count == 0:
        kappa_formula = 0
    elif is_complete:
        kappa_formula = v_count - 1
    else:
        kappa_formula = min(len(cut) for cut in expected_minimal_cuts)

    # Exhaustive brute-force cut-set & kappa verification for |Z(R)*| <= 12.
    brute_force_verified = False
    if v_count <= BRUTE_FORCE_CUT_MAX_VERTICES:
        bf_cuts, bf_kappa = find_minimal_vertex_cut_sets_bruteforce(graph)
        _require_condition(
            bf_cuts == expected_minimal_cuts,
            f"Brute-force minimal cut-sets {bf_cuts} != predicted {expected_minimal_cuts} "
            f"in {checked.name}",
        )
        _require_condition(
            bf_kappa == kappa_formula,
            f"Brute-force kappa ({bf_kappa}) != formula kappa ({kappa_formula}) in {checked.name}",
        )
        brute_force_verified = True

    _require_condition(
        kappa_formula == delta,
        f"kappa ({kappa_formula}) != delta ({delta}) in {checked.name}",
    )

    ring_char = compute_ring_characteristic(checked)
    sq0_count = compute_square_zero_count(checked)

    return RingConnectivityResult(
        ring_name=checked.name,
        category=valid_category,
        ring_order=checked.order,
        ring_characteristic=ring_char,
        square_zero_count=sq0_count,
        vertex_count=v_count,
        edge_count=edge_count,
        part_sizes=part_sizes,
        non_singleton_primes=prime_records,
        total_prime_ideals=total_primes,
        field_localization_primes=field_primes,
        minimal_cut_set_count=len(expected_minimal_cuts),
        brute_force_cuts_verified=brute_force_verified,
        is_complete_graph=is_complete,
        min_degree_delta=delta,
        vertex_connectivity_kappa=kappa_formula,
    )


# ---------------------------------------------------------------------------
# Default verification suites
# ---------------------------------------------------------------------------


def build_core_finite_ring_suite() -> Tuple[Tuple[FiniteCommRing, str], ...]:
    """Build the 20-ring core finite commutative ring suite spanning all structural regimes."""
    entries: List[Tuple[FiniteCommRing, str]] = []

    for mod in (4, 6, 8, 9, 10, 12, 15, 16, 18, 20, 24, 30, 36):
        entries.append((make_zmod_ring(mod), "modular"))

    f2 = make_zmod_ring(2, name="F_2")
    f3 = make_zmod_ring(3, name="F_3")
    f5 = make_zmod_ring(5, name="F_5")

    entries.append((make_direct_product_ring((f2, f5), name="F_2 x F_5"), "product"))
    entries.append((make_direct_product_ring((f2, f2, f2), name="F_2^3"), "boolean"))
    entries.append((make_direct_product_ring((f2, f3, f3), name="F_2 x F_3^2"), "product"))
    entries.append((make_direct_product_ring((f3, f3, f3), name="F_3^3"), "product"))

    entries.append(
        (
            make_monomial_ideal_quotient_ring(
                2,
                ((0, 0), (1, 0), (0, 1)),
                name="F_2[x,y]/(x^2,xy,y^2)",
            ),
            "local_nonreduced",
        )
    )
    entries.append(
        (
            make_direct_product_ring(
                (f3, make_truncated_poly_ring(2, 2)),
                name="F_3 x F_2[x]/(x^2)",
            ),
            "mixed_artinian",
        )
    )
    entries.append(
        (
            make_monomial_ideal_quotient_ring(
                2,
                ((0, 0), (1, 0), (0, 1), (1, 1)),
                name="F_2[x,y]/(x^2,y^2)",
            ),
            "local_nonreduced",
        )
    )

    return tuple(entries)


def build_infinite_family_truncation_suite() -> Tuple[Tuple[FiniteCommRing, str], ...]:
    """Build finite-truncation sanity checks for infinite-ring families (13 rings)."""
    entries: List[Tuple[FiniteCommRing, str]] = []
    f2 = make_zmod_ring(2, name="F_2")

    # Finite truncations of Z x F_2.
    for mod in (3, 4, 5, 6, 9):
        zmod = make_zmod_ring(mod)
        entries.append(
            (
                make_direct_product_ring((zmod, f2), name=f"Z/{mod}Z x F_2"),
                "truncation_zmod_f2",
            )
        )

    # Finite truncations of the infinite Boolean product F_2^N (F_2^3 is in the core suite).
    for power in (2, 4, 5):
        entries.append(
            (
                make_direct_product_ring((f2,) * power, name=f"F_2^{power}"),
                "truncation_boolean",
            )
        )

    # Finite truncations of F_2[[x]].
    for degree in (2, 3, 4, 5):
        entries.append(
            (
                make_truncated_poly_ring(2, degree),
                "truncation_power_series",
            )
        )

    # Finite truncation of the infinite non-Artinian embedded-prime ring F_2[x,y]/(x^2, xy):
    # because every finite commutative ring is Artinian (Krull dim 0), the unique prime
    # ideal (x, y) of this finite quotient is minimal rather than embedded.
    entries.append(
        (
            make_monomial_ideal_quotient_ring(
                2,
                ((0, 0), (1, 0), (0, 1), (0, 2)),
                name="F_2[x,y]/(x^2,xy,y^3)",
            ),
            "truncation_embedded_prime",
        )
    )

    return tuple(entries)


def _run_suite(
    suite_name: str,
    ring_entries: Tuple[Tuple[FiniteCommRing, str], ...],
) -> FiniteRingSuiteReport:
    raw_entries = require_strict_tuple(ring_entries, "ring_entries")
    results = tuple(
        analyze_finite_comm_ring(ring, category=cat)
        for ring, cat in raw_entries  # type: ignore[misc]
    )
    bf_count = sum(1 for r in results if r.brute_force_cuts_verified)
    comp_count = sum(1 for r in results if r.is_complete_graph)
    non_comp_count = sum(1 for r in results if not r.is_complete_graph)
    ns_primes = sum(len(r.non_singleton_primes) for r in results)
    return FiniteRingSuiteReport(
        suite_name=suite_name,
        results=results,
        rings_verified=len(results),
        brute_force_rings_verified=bf_count,
        complete_graphs_count=comp_count,
        non_complete_graphs_count=non_comp_count,
        total_non_singleton_primes=ns_primes,
    )


def run_all_verifications() -> FullVerificationReport:
    """Run both finite-ring verification suites and return a validated frozen report."""
    core_report = _run_suite("core_finite_rings", build_core_finite_ring_suite())
    trunc_report = _run_suite(
        "infinite_family_truncations",
        build_infinite_family_truncation_suite(),
    )
    cat_counts: Dict[str, int] = {cat: 0 for cat in RING_CATEGORIES}
    for res in core_report.results:
        cat_counts[res.category] += 1
    for res in trunc_report.results:
        cat_counts[res.category] += 1
    cat_pairs = tuple((cat, cat_counts[cat]) for cat in RING_CATEGORIES)
    return FullVerificationReport(
        core_finite_rings=core_report,
        infinite_family_truncations=trunc_report,
        category_counts=cat_pairs,
    )


def _ring_canonical_spec(result: RingConnectivityResult) -> RingCanonicalSpec:
    """Extract the full 16-field exact canonical signature tuple for a RingConnectivityResult."""
    return (
        result.ring_name,
        result.category,
        result.ring_order,
        result.ring_characteristic,
        result.square_zero_count,
        result.vertex_count,
        result.edge_count,
        result.part_sizes,
        result.total_prime_ideals,
        result.field_localization_primes,
        tuple(
            (
                rec.part,
                rec.prime_ideal,
                rec.annihilator_set_size,
                rec.localization_is_field,
                rec.is_minimal_prime,
                rec.hp_matches_part,
            )
            for rec in result.non_singleton_primes
        ),
        result.minimal_cut_set_count,
        result.brute_force_cuts_verified,
        result.is_complete_graph,
        result.min_degree_delta,
        result.vertex_connectivity_kappa,
    )


def _validate_default_cli_report(report: object) -> FullVerificationReport:
    """Validate that report is sound and matches every canonical field of the default CLI suites."""
    checked = _validate_full_verification_report(report)

    if checked.core_finite_rings.suite_name != "core_finite_rings":
        raise ValueError(
            f"CLI report core_finite_rings.suite_name must be 'core_finite_rings', "
            f"got {checked.core_finite_rings.suite_name!r}"
        )
    if checked.infinite_family_truncations.suite_name != "infinite_family_truncations":
        raise ValueError(
            f"CLI report infinite_family_truncations.suite_name must be "
            f"'infinite_family_truncations', got {checked.infinite_family_truncations.suite_name!r}"
        )

    actual_core = tuple(
        _ring_canonical_spec(r) for r in checked.core_finite_rings.results
    )
    if actual_core != DEFAULT_CORE_EXPECTED_SPECS:
        raise ValueError(
            "CLI report core_finite_rings does not match DEFAULT_CORE_EXPECTED_SPECS"
        )

    actual_trunc = tuple(
        _ring_canonical_spec(r) for r in checked.infinite_family_truncations.results
    )
    if actual_trunc != DEFAULT_TRUNCATION_EXPECTED_SPECS:
        raise ValueError(
            "CLI report infinite_family_truncations does not match "
            "DEFAULT_TRUNCATION_EXPECTED_SPECS"
        )

    return checked


def main() -> int:
    report = _validate_default_cli_report(run_all_verifications())
    core = report.core_finite_rings
    trunc = report.infinite_family_truncations

    print(
        f"1. Core finite commutative rings ({core.rings_verified} rings, "
        f"{core.brute_force_rings_verified} brute-force cut-verified): OK"
    )
    for res in core.results:
        cut_mode = "brute-force" if res.brute_force_cuts_verified else "BFS-minimal"
        print(
            f"   - {res.ring_name:22s} [|R|={res.ring_order:2d}, char={res.ring_characteristic:2d}, "
            f"sq0={res.square_zero_count:2d}, |Z*|={res.vertex_count:2d}, "
            f"parts={len(res.part_sizes):2d}, non-sing-primes={len(res.non_singleton_primes)}, "
            f"kappa=delta={res.vertex_connectivity_kappa:2d}, cuts={cut_mode}]"
        )
    print(
        f"   - summary: complete={core.complete_graphs_count}, "
        f"non-complete={core.non_complete_graphs_count}, "
        f"non-singleton primes={core.total_non_singleton_primes}"
    )

    print(
        f"2. Infinite-ring family finite truncations ({trunc.rings_verified} rings, "
        f"{trunc.brute_force_rings_verified} brute-force cut-verified): OK"
    )
    for res in trunc.results:
        cut_mode = "brute-force" if res.brute_force_cuts_verified else "BFS-minimal"
        print(
            f"   - {res.ring_name:22s} [|R|={res.ring_order:2d}, char={res.ring_characteristic:2d}, "
            f"sq0={res.square_zero_count:2d}, |Z*|={res.vertex_count:2d}, "
            f"parts={len(res.part_sizes):2d}, non-sing-primes={len(res.non_singleton_primes)}, "
            f"kappa=delta={res.vertex_connectivity_kappa:2d}, cuts={cut_mode}]"
        )
    print(
        f"   - summary: complete={trunc.complete_graphs_count}, "
        f"non-complete={trunc.non_complete_graphs_count}, "
        f"non-singleton primes={trunc.total_non_singleton_primes}"
    )
    print(f"3. Category totals: {dict(report.category_counts)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
