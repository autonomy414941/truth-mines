#!/usr/bin/env python3
"""Exact finite-group verifier for the sharp bi-twisted conjugacy upper bound.

Accompanies the Lean 4 formalization in ``TruthMines/BiTwistedConjugacyUpperBound/``
resolving Question 3.12 of Pieter Senden and Sam Tertooy
(``arXiv:2603.01679v2``, *Math. Nachr.* 2026) on finite groups attaining the sharp
bi-twisted conjugacy upper bound

    R(phi, psi) = ((p + q - 1) / (p * q)) * |G|.

Scope of Python vs Lean:
  - The universal classification theorem for all finite groups (arbitrary order)
    is formalized and proved in Lean under
    ``TruthMines/BiTwistedConjugacyUpperBound/``.
  - This Python verifier provides an independent, exact computational
    verification across a concrete suite of 28 finite groups (4 abelian controls
    and 24 non-abelian groups spanning ``p^3 | |G|`` and ``p^3 ∤ |G|``,
    attaining and non-attaining cases, ``Q_8`` from Example 3.11 of
    ``arXiv:2603.01679v2``, higher prime-power witnesses in ``Dic_3`` and
    ``Q_8 x C_4``, the ``p^2 < q`` regime in ``F_20``, odd-order ``C_7 : C_3``,
    dual-branch ``S_3 x C_3``, and exclusive ``(q, p)``-branch attainment in
    ``D_18 x C_3`` contrasted with non-attaining ``D_18``).

For each finite group ``G``, this script independently:
  1. Validates all finite group axioms (closure, identity, unique left/right
     inverses, associativity) directly on a freshly detached immutable
     multiplication table.
  2. Computes exact group invariants directly from the table: order, center
     ``Z(G)``, commutator subgroup ``G'``, abelianization order ``|G/G'|`` and
     exponent ``exp(G/G')``, the prime pair ``(p, q)`` of Proposition 3.9
     (``prop:upperboundBiTwistedConjugacyNumbers``), and the exact reduced integer
     fraction ``(target_bound_num, target_bound_den)`` for
     ``((p + q - 1) / (p * q)) * |G|``.
  3. Evaluates **Side A (Algebraic Classification Criterion)**: searches all
     ``x in G \\ Z(G)`` and ``(r, s) in {(p, q), (q, p)}`` for an ``r``-element
     ``x`` with ``x^r in Z(G)``, ``[G : C_G(x)] = s``, and
     ``ord(x) | exp(G/G')``.
  4. Evaluates **Side B (Exhaustive Endomorphism & Bi-Twisted Orbit Counting)**:
     enumerates the complete endomorphism monoid ``End(G)`` via a verified
     generating set (checking every candidate on the full ``|G| x |G|``
     multiplication table) and computes ``R(phi, psi)`` by TWO independent
     direct methods — Union-Find orbit counting on
     ``y = phi(g) * x * psi(g)^(-1)`` and direct Burnside fixed-point counting
     ``(1/|G|) * sum_{g, x} [phi(g) * x == x * psi(g)]``:
       - On every group with ``|End(G)| <= 64`` (18 groups, including all 4
         abelian controls): exhaustively checks ALL ``|End(G)|^2`` ordered
         pairs ``(phi, psi)``, verifying ``R(phi, psi) <= min(R(phi, phi),
         R(psi, psi))``, Proposition 3.9
         (``prop:upperboundBiTwistedConjugacyNumbers``), and exact equivalence
         with Side A.
       - On the remaining 10 larger-``End(G)`` non-abelian groups: exhaustively
         checks ALL ``|End(G)|`` diagonal pairs ``(phi, phi)`` (which suffice
         for non-abelian upper-bound attainment because off-diagonal pairs
         satisfy ``R(phi, psi) <= min(R(phi, phi), R(psi, psi))`` and central
         non-equal pairs satisfy ``R(phi, psi) <= |G|/p < ((p+q-1)/(pq))|G|``).
  5. Whenever Side A holds, independently constructs an explicit cyclic-image
     endomorphism ``phi_x`` with ``im(phi_x) = <x>`` via Baer homomorphism
     extension on ``G/G'``, verifies ``phi_x in End(G)`` and
     ``im(phi_x) == <x>``, and verifies ``R(phi_x, phi_x) == target_bound``
     directly via both Union-Find and Burnside counting.

All arithmetic uses exact built-in ``int`` only. No floating-point numbers, no
``MappingProxyType``, and no ``assert`` statements appear anywhere in this
module.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import itertools
import math
from typing import Dict, List, Set, Tuple


EXHAUSTIVE_PAIR_MAX_ENDOMORPHISMS: int = 64

GROUP_CATEGORIES: Tuple[str, ...] = (
    "abelian_control",
    "nonabelian_p3_attaining",
    "nonabelian_p3_non_attaining",
    "nonabelian_non_p3_attaining",
    "nonabelian_non_p3_non_attaining",
)

WITNESS_BRANCH_LABELS: Tuple[str, ...] = ("(p,p)", "(p,q)", "(q,p)")

WitnessEndoSpec = Tuple[
    int,
    int,
    int,
    int,
    Tuple[int, ...],
    Tuple[int, ...],
    int,
    int,
]

GroupCanonicalSpec = Tuple[
    str,
    str,
    int,
    bool,
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
    int,
    int,
    int,
    int,
    bool,
    int,
    int,
    int,
    bool,
    bool,
    int,
    int,
    Tuple[WitnessEndoSpec, ...],
]

DEFAULT_CORE_EXPECTED_SPECS: Tuple[GroupCanonicalSpec, ...] = (
    ("C_4", "abelian_control", 4, True, 4, 1, 4, 4, 2, 2, False, 3, 1, 4, 4, True, 16, 0, 2, False, False, 0, 0, ()),
    ("C_2 x C_2", "abelian_control", 4, True, 4, 1, 4, 2, 2, 2, False, 3, 1, 16, 16, True, 256, 0, 2, False, False, 0, 0, ()),
    ("C_6", "abelian_control", 6, True, 6, 1, 6, 6, 2, 3, False, 4, 1, 6, 6, True, 36, 0, 3, False, False, 0, 0, ()),
    ("C_8", "abelian_control", 8, True, 8, 1, 8, 8, 2, 2, True, 6, 1, 8, 8, True, 64, 0, 4, False, False, 0, 0, ()),
    (
        "D_8",
        "nonabelian_p3_attaining",
        8,
        False,
        2,
        2,
        4,
        2,
        2,
        2,
        True,
        6,
        1,
        36,
        4,
        True,
        1296,
        6,
        6,
        True,
        True,
        4,
        4,
        ((4, 2, 2, 2, (0, 4), (0, 4, 0, 4, 0, 4, 0, 4), 6, 6),),
    ),
    (
        "M_16",
        "nonabelian_p3_attaining",
        16,
        False,
        4,
        2,
        8,
        4,
        2,
        2,
        True,
        12,
        1,
        48,
        8,
        True,
        2304,
        12,
        12,
        True,
        True,
        4,
        4,
        ((8, 2, 2, 2, (0, 8), (0, 8, 0, 8, 0, 8, 0, 8, 0, 8, 0, 8, 0, 8, 0, 8), 12, 12),),
    ),
    (
        "D_8 x C_2",
        "nonabelian_p3_attaining",
        16,
        False,
        4,
        2,
        8,
        2,
        2,
        2,
        True,
        12,
        1,
        1088,
        64,
        False,
        1088,
        12,
        -1,
        True,
        True,
        8,
        8,
        ((8, 2, 2, 2, (0, 8), (0, 8, 0, 8, 0, 8, 0, 8, 0, 8, 0, 8, 0, 8, 0, 8), 12, 12),),
    ),
    (
        "Heis_3",
        "nonabelian_p3_attaining",
        27,
        False,
        3,
        3,
        9,
        3,
        3,
        3,
        True,
        15,
        1,
        729,
        9,
        False,
        729,
        15,
        -1,
        True,
        True,
        24,
        24,
        (
            (
                3,
                3,
                3,
                3,
                (0, 3, 6),
                (0, 0, 0, 3, 3, 3, 6, 6, 6, 0, 0, 0, 3, 3, 3, 6, 6, 6, 0, 0, 0, 3, 3, 3, 6, 6, 6),
                15,
                15,
            ),
        ),
    ),
    (
        "M_27",
        "nonabelian_p3_attaining",
        27,
        False,
        3,
        3,
        9,
        3,
        3,
        3,
        True,
        15,
        1,
        135,
        9,
        False,
        135,
        15,
        -1,
        True,
        True,
        6,
        6,
        (
            (
                9,
                3,
                3,
                3,
                (0, 9, 18),
                (0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18),
                15,
                15,
            ),
        ),
    ),
    (
        "Q_8 x C_4",
        "nonabelian_p3_attaining",
        32,
        False,
        8,
        2,
        16,
        4,
        2,
        2,
        True,
        24,
        1,
        1280,
        128,
        False,
        1280,
        24,
        -1,
        True,
        True,
        24,
        24,
        (
            (
                4,
                4,
                2,
                2,
                (0, 4, 8, 12),
                (
                    0, 4, 8, 12, 0, 4, 8, 12, 0, 4, 8, 12, 0, 4, 8, 12,
                    0, 4, 8, 12, 0, 4, 8, 12, 0, 4, 8, 12, 0, 4, 8, 12,
                ),
                24,
                24,
            ),
        ),
    ),
    ("Q_8", "nonabelian_p3_non_attaining", 8, False, 2, 2, 4, 2, 2, 2, True, 6, 1, 28, 4, True, 784, 5, 5, False, False, 0, 0, ()),
    ("D_16", "nonabelian_p3_non_attaining", 16, False, 2, 4, 4, 2, 2, 2, True, 12, 1, 100, 4, False, 100, 10, -1, False, False, 0, 0, ()),
    ("Q_16", "nonabelian_p3_non_attaining", 16, False, 2, 4, 4, 2, 2, 2, True, 12, 1, 36, 4, True, 1296, 7, 8, False, False, 0, 0, ()),
    ("SD_16", "nonabelian_p3_non_attaining", 16, False, 2, 4, 4, 2, 2, 2, True, 12, 1, 52, 4, True, 2704, 10, 10, False, False, 0, 0, ()),
    ("Q_8 x C_2", "nonabelian_p3_non_attaining", 16, False, 4, 2, 8, 2, 2, 2, True, 12, 1, 448, 64, False, 448, 10, -1, False, False, 0, 0, ()),
    ("A_4 x C_2", "nonabelian_p3_non_attaining", 24, False, 2, 4, 6, 6, 2, 2, True, 18, 1, 72, 2, False, 72, 16, -1, False, False, 0, 0, ()),
    (
        "S_3",
        "nonabelian_non_p3_attaining",
        6,
        False,
        1,
        3,
        2,
        2,
        2,
        3,
        False,
        4,
        1,
        10,
        1,
        True,
        100,
        4,
        4,
        True,
        True,
        3,
        0,
        ((3, 2, 2, 3, (0, 3), (0, 0, 0, 3, 3, 3), 4, 4),),
    ),
    (
        "D_10",
        "nonabelian_non_p3_attaining",
        10,
        False,
        1,
        5,
        2,
        2,
        2,
        5,
        False,
        6,
        1,
        26,
        1,
        True,
        676,
        6,
        6,
        True,
        True,
        5,
        0,
        ((5, 2, 2, 5, (0, 5), (0, 0, 0, 0, 0, 5, 5, 5, 5, 5), 6, 6),),
    ),
    (
        "D_12",
        "nonabelian_non_p3_attaining",
        12,
        False,
        2,
        3,
        4,
        2,
        2,
        3,
        False,
        8,
        1,
        64,
        4,
        True,
        4096,
        8,
        8,
        True,
        True,
        6,
        0,
        ((6, 2, 2, 3, (0, 6), (0, 6, 0, 6, 0, 6, 0, 6, 0, 6, 0, 6), 8, 8),),
    ),
    (
        "Dic_3",
        "nonabelian_non_p3_attaining",
        12,
        False,
        2,
        3,
        4,
        4,
        2,
        3,
        False,
        8,
        1,
        20,
        2,
        True,
        400,
        8,
        8,
        True,
        True,
        6,
        0,
        ((6, 4, 2, 3, (0, 3, 6, 9), (0, 3, 0, 3, 0, 3, 6, 9, 6, 9, 6, 9), 8, 8),),
    ),
    (
        "D_14",
        "nonabelian_non_p3_attaining",
        14,
        False,
        1,
        7,
        2,
        2,
        2,
        7,
        False,
        8,
        1,
        50,
        1,
        True,
        2500,
        8,
        8,
        True,
        True,
        7,
        0,
        ((7, 2, 2, 7, (0, 7), (0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7), 8, 8),),
    ),
    (
        "S_3 x C_3",
        "nonabelian_non_p3_attaining",
        18,
        False,
        3,
        3,
        6,
        6,
        2,
        3,
        False,
        12,
        1,
        36,
        3,
        True,
        1296,
        12,
        12,
        True,
        True,
        3,
        6,
        ((9, 2, 2, 3, (0, 9), (0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9), 12, 12),),
    ),
    (
        "F_20",
        "nonabelian_non_p3_attaining",
        20,
        False,
        1,
        5,
        4,
        4,
        2,
        5,
        False,
        12,
        1,
        36,
        1,
        True,
        1296,
        12,
        12,
        True,
        True,
        5,
        0,
        ((10, 2, 2, 5, (0, 10), (0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10), 12, 12),),
    ),
    (
        "C_7 : C_3",
        "nonabelian_non_p3_attaining",
        21,
        False,
        1,
        7,
        3,
        3,
        3,
        7,
        False,
        9,
        1,
        57,
        1,
        True,
        3249,
        9,
        9,
        True,
        True,
        14,
        0,
        (
            (
                7,
                3,
                3,
                7,
                (0, 7, 14),
                (0, 0, 0, 0, 0, 0, 0, 7, 7, 7, 7, 7, 7, 7, 14, 14, 14, 14, 14, 14, 14),
                9,
                9,
            ),
        ),
    ),
    (
        "D_18 x C_3",
        "nonabelian_non_p3_attaining",
        54,
        False,
        3,
        9,
        6,
        6,
        2,
        3,
        False,
        36,
        1,
        252,
        3,
        False,
        252,
        36,
        -1,
        True,
        True,
        0,
        6,
        (
            (
                9,
                3,
                3,
                2,
                (0, 9, 18),
                (
                    0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18,
                    0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18,
                    0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18, 0, 9, 18,
                ),
                36,
                36,
            ),
        ),
    ),
    ("A_4", "nonabelian_non_p3_non_attaining", 12, False, 1, 4, 3, 3, 2, 3, False, 8, 1, 33, 1, True, 1089, 6, 6, False, False, 0, 0, ()),
    ("D_18", "nonabelian_non_p3_non_attaining", 18, False, 1, 9, 2, 2, 2, 3, False, 12, 1, 82, 1, False, 82, 10, -1, False, False, 0, 0, ()),
    ("A_4 x C_3", "nonabelian_non_p3_non_attaining", 36, False, 3, 4, 9, 3, 2, 3, False, 24, 1, 513, 9, False, 513, 18, -1, False, False, 0, 0, ()),
)


class VerificationFailure(RuntimeError):
    """Raised when any mathematical claim fails verification (active even under -O)."""


def _require_condition(condition: bool, message: str) -> None:
    """Enforce a verification invariant unconditionally (never stripped by python -O)."""
    if type(condition) is not bool:
        raise ValueError(f"condition must be exact bool, got {type(condition).__name__}")
    if not condition:
        raise VerificationFailure(message)


def require_strict_int(value: object, label: str = "value") -> int:
    """Validate that value is an exact built-in int (rejects bool, IntEnum, int subclasses)."""
    if type(value) is not int:
        raise ValueError(f"{label} must be an exact int, got {type(value).__name__}")
    return value


def require_strict_bool(value: object, label: str = "value") -> bool:
    """Validate that value is an exact built-in bool."""
    if type(value) is not bool:
        raise ValueError(f"{label} must be an exact bool, got {type(value).__name__}")
    return value


def require_strict_str(value: object, label: str = "value") -> str:
    """Validate that value is an exact built-in str (rejects str subclasses)."""
    if type(value) is not str:
        raise ValueError(f"{label} must be an exact str, got {type(value).__name__}")
    return value


def require_nonempty_str(value: object, label: str = "value") -> str:
    """Validate that value is a non-empty exact built-in str."""
    text = require_strict_str(value, label)
    if len(text) == 0:
        raise ValueError(f"{label} must be a non-empty str")
    return text


def require_strict_tuple(value: object, label: str = "value") -> Tuple[object, ...]:
    """Validate that value is an exact built-in tuple (rejects list, tuple subclasses)."""
    if type(value) is not tuple:
        raise ValueError(f"{label} must be an exact tuple, got {type(value).__name__}")
    return value


def is_prime_int(n: object) -> bool:
    """Return True iff n is a rational prime integer (exact int)."""
    value = require_strict_int(n, "n")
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


def _distinct_prime_factors(n: int) -> Tuple[int, ...]:
    """Return the sorted tuple of distinct prime divisors of exact int n >= 1."""
    rem = require_strict_int(n, "n")
    if rem < 1:
        raise ValueError(f"n must be >= 1, got {rem}")
    primes: List[int] = []
    divisor = 2
    while divisor * divisor <= rem:
        if rem % divisor == 0:
            primes.append(divisor)
            while rem % divisor == 0:
                rem //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if rem > 1:
        primes.append(rem)
    return tuple(primes)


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


def _require_sorted_index_tuple(
    raw: object,
    upper_bound: int,
    label: str,
    allow_empty: bool = False,
) -> Tuple[int, ...]:
    """Validate a strictly increasing exact tuple of exact ints in [0, upper_bound - 1]."""
    bound = require_strict_int(upper_bound, "upper_bound")
    if bound < 0:
        raise ValueError(f"upper_bound must be non-negative, got {bound}")
    raw_tuple = require_strict_tuple(raw, label)
    if not allow_empty and len(raw_tuple) == 0:
        raise ValueError(f"{label} must be nonempty")
    validated: List[int] = []
    prev = -1
    for idx, item in enumerate(raw_tuple):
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
    """Validate that category is an exact str in GROUP_CATEGORIES."""
    value = require_strict_str(raw, label)
    if value not in GROUP_CATEGORIES:
        raise ValueError(f"{label} must be one of {GROUP_CATEGORIES}, got {value!r}")
    return value


def _require_category_counts_pairs(
    raw: object,
    label: str = "category_counts",
) -> Tuple[Tuple[str, int], ...]:
    """Validate canonical tuple of (category, count) pairs matching GROUP_CATEGORIES order."""
    raw_tuple = require_strict_tuple(raw, label)
    if len(raw_tuple) != len(GROUP_CATEGORIES):
        raise ValueError(
            f"{label} must have length {len(GROUP_CATEGORIES)}, got {len(raw_tuple)}"
        )
    validated: List[Tuple[str, int]] = []
    for idx, entry in enumerate(raw_tuple):
        pair = require_strict_tuple(entry, f"{label}[{idx}]")
        if len(pair) != 2:
            raise ValueError(f"{label}[{idx}] must be a 2-tuple, got length {len(pair)}")
        key = require_strict_str(pair[0], f"{label}[{idx}][0]")
        expected_key = GROUP_CATEGORIES[idx]
        if key != expected_key:
            raise ValueError(
                f"{label}[{idx}] key must be {expected_key!r} in GROUP_CATEGORIES order, "
                f"got {key!r}"
            )
        count = require_strict_int(pair[1], f"{label}[{key!r}]")
        if count < 0:
            raise ValueError(f"{label}[{key!r}] must be non-negative, got {count}")
        validated.append((key, count))
    return tuple(validated)


def _validate_group_slots(
    name: object,
    elements: object,
    identity_index: object,
    mul_table: object,
) -> Tuple[str, Tuple[str, ...], int, Tuple[Tuple[int, ...], ...]]:
    """Validate all finite group axioms directly on raw fields and return fresh immutable copies."""
    clean_name = require_nonempty_str(name, "name")
    raw_elements = require_strict_tuple(elements, "elements")
    n = len(raw_elements)
    if n < 1:
        raise ValueError("elements must be nonempty")
    clean_elements: List[str] = []
    seen_labels: Set[str] = set()
    for idx, label in enumerate(raw_elements):
        el_str = require_nonempty_str(label, f"elements[{idx}]")
        if el_str in seen_labels:
            raise ValueError(f"duplicate element label {el_str!r} at elements[{idx}]")
        seen_labels.add(el_str)
        clean_elements.append(el_str)

    clean_identity = require_strict_int(identity_index, "identity_index")
    if not (0 <= clean_identity < n):
        raise ValueError(f"identity_index must be in [0, {n - 1}], got {clean_identity}")

    raw_table = require_strict_tuple(mul_table, "mul_table")
    if len(raw_table) != n:
        raise ValueError(f"mul_table must have {n} rows, got {len(raw_table)}")

    clean_rows: List[Tuple[int, ...]] = []
    for i, raw_row in enumerate(raw_table):
        row_tuple = require_strict_tuple(raw_row, f"mul_table[{i}]")
        if len(row_tuple) != n:
            raise ValueError(f"mul_table[{i}] must have length {n}, got {len(row_tuple)}")
        clean_row: List[int] = []
        for j, entry in enumerate(row_tuple):
            val = require_strict_int(entry, f"mul_table[{i}][{j}]")
            if not (0 <= val < n):
                raise ValueError(
                    f"mul_table[{i}][{j}] violates closure: expected in [0, {n - 1}], got {val}"
                )
            clean_row.append(val)
        clean_rows.append(tuple(clean_row))
    table = tuple(clean_rows)

    # Axiom 1: Two-sided identity.
    e = clean_identity
    for a in range(n):
        if table[e][a] != a or table[a][e] != a:
            raise ValueError(
                f"identity axiom failed for element {a}: "
                f"e*a={table[e][a]}, a*e={table[a][e]}, expected {a}"
            )

    # Axiom 2: Unique left and right inverses.
    for a in range(n):
        right_invs = [b for b in range(n) if table[a][b] == e]
        left_invs = [b for b in range(n) if table[b][a] == e]
        if len(right_invs) != 1 or len(left_invs) != 1 or right_invs[0] != left_invs[0]:
            raise ValueError(
                f"unique two-sided inverse axiom failed for element {a}: "
                f"right_invs={right_invs}, left_invs={left_invs}"
            )

    # Axiom 3: Associativity for all triples (a, b, c).
    for a in range(n):
        row_a = table[a]
        for b in range(n):
            ab = row_a[b]
            row_ab = table[ab]
            row_b = table[b]
            for c in range(n):
                if row_ab[c] != row_a[row_b[c]]:
                    raise ValueError(
                        f"associativity failed for ({a}, {b}, {c}): "
                        f"(a*b)*c={row_ab[c]} != a*(b*c)={row_a[row_b[c]]}"
                    )

    return clean_name, tuple(clean_elements), clean_identity, table


@dataclass(frozen=True, slots=True)
class FiniteGroup:
    """Exact immutable finite group represented by its Cayley multiplication table."""

    name: str
    elements: Tuple[str, ...]
    identity_index: int
    mul_table: Tuple[Tuple[int, ...], ...]

    def __post_init__(self) -> None:
        name = object.__getattribute__(self, "name")
        elements = object.__getattribute__(self, "elements")
        identity_index = object.__getattribute__(self, "identity_index")
        mul_table = object.__getattribute__(self, "mul_table")
        clean_name, clean_elements, clean_identity, clean_table = _validate_group_slots(
            name, elements, identity_index, mul_table
        )
        object.__setattr__(self, "name", clean_name)
        object.__setattr__(self, "elements", clean_elements)
        object.__setattr__(self, "identity_index", clean_identity)
        object.__setattr__(self, "mul_table", clean_table)

    @property
    def order(self) -> int:
        return len(object.__getattribute__(self, "elements"))


def validate_finite_group(group: object) -> FiniteGroup:
    """Validate group from a single consecutive C-slot snapshot and return a detached copy."""
    if type(group) is not FiniteGroup:
        raise ValueError(f"group must be an exact FiniteGroup, got {type(group).__name__}")
    name = object.__getattribute__(group, "name")
    elements = object.__getattribute__(group, "elements")
    identity_index = object.__getattribute__(group, "identity_index")
    mul_table = object.__getattribute__(group, "mul_table")
    clean_name, clean_elements, clean_identity, clean_table = _validate_group_slots(
        name, elements, identity_index, mul_table
    )
    return FiniteGroup(
        name=clean_name,
        elements=clean_elements,
        identity_index=clean_identity,
        mul_table=clean_table,
    )


def _validate_algebraic_witness_slots(
    element_index: object,
    element_label: object,
    element_order: object,
    prime_r: object,
    prime_s: object,
    centralizer_size: object,
    centralizer_index: object,
    branch_label: object,
) -> Tuple[int, str, int, int, int, int, int, str]:
    idx = require_strict_int(element_index, "element_index")
    if idx < 0:
        raise ValueError(f"element_index must be >= 0, got {idx}")
    label = require_nonempty_str(element_label, "element_label")
    ord_x = require_strict_int(element_order, "element_order")
    r = require_prime(prime_r, "prime_r")
    s = require_prime(prime_s, "prime_s")
    if not _is_power_of_int(ord_x, r):
        raise ValueError(f"element_order {ord_x} must be a positive power of prime_r={r}")
    c_size = require_strict_int(centralizer_size, "centralizer_size")
    c_idx = require_strict_int(centralizer_index, "centralizer_index")
    if c_size < ord_x or c_size % ord_x != 0:
        raise ValueError(
            f"centralizer_size {c_size} must be a positive multiple of element_order {ord_x}"
        )
    if c_idx != s:
        raise ValueError(f"centralizer_index {c_idx} must equal prime_s={s}")
    branch = require_strict_str(branch_label, "branch_label")
    if branch not in WITNESS_BRANCH_LABELS:
        raise ValueError(f"branch_label must be in {WITNESS_BRANCH_LABELS}, got {branch!r}")
    if r == s and branch != "(p,p)":
        raise ValueError(f"branch_label must be '(p,p)' when prime_r == prime_s, got {branch!r}")
    if r != s and branch == "(p,p)":
        raise ValueError("branch_label cannot be '(p,p)' when prime_r != prime_s")
    return idx, label, ord_x, r, s, c_size, c_idx, branch


@dataclass(frozen=True, slots=True)
class AlgebraicWitness:
    """Exact non-central element witness satisfying the Side A classification criterion."""

    element_index: int
    element_label: str
    element_order: int
    prime_r: int
    prime_s: int
    centralizer_size: int
    centralizer_index: int
    branch_label: str

    def __post_init__(self) -> None:
        element_index = object.__getattribute__(self, "element_index")
        element_label = object.__getattribute__(self, "element_label")
        element_order = object.__getattribute__(self, "element_order")
        prime_r = object.__getattribute__(self, "prime_r")
        prime_s = object.__getattribute__(self, "prime_s")
        centralizer_size = object.__getattribute__(self, "centralizer_size")
        centralizer_index = object.__getattribute__(self, "centralizer_index")
        branch_label = object.__getattribute__(self, "branch_label")
        _validate_algebraic_witness_slots(
            element_index,
            element_label,
            element_order,
            prime_r,
            prime_s,
            centralizer_size,
            centralizer_index,
            branch_label,
        )


def _validate_algebraic_witness(obj: object) -> AlgebraicWitness:
    """Validate witness from a single consecutive C-slot snapshot and return a detached copy."""
    if type(obj) is not AlgebraicWitness:
        raise ValueError(f"expected exact AlgebraicWitness, got {type(obj).__name__}")
    element_index = object.__getattribute__(obj, "element_index")
    element_label = object.__getattribute__(obj, "element_label")
    element_order = object.__getattribute__(obj, "element_order")
    prime_r = object.__getattribute__(obj, "prime_r")
    prime_s = object.__getattribute__(obj, "prime_s")
    centralizer_size = object.__getattribute__(obj, "centralizer_size")
    centralizer_index = object.__getattribute__(obj, "centralizer_index")
    branch_label = object.__getattribute__(obj, "branch_label")
    vals = _validate_algebraic_witness_slots(
        element_index,
        element_label,
        element_order,
        prime_r,
        prime_s,
        centralizer_size,
        centralizer_index,
        branch_label,
    )
    return AlgebraicWitness(*vals)


def _validate_cyclic_witness_endo_slots(
    witness_index: object,
    witness_order: object,
    prime_r: object,
    prime_s: object,
    image_elements: object,
    hom_map: object,
    reidemeister_union_find: object,
    reidemeister_burnside: object,
) -> Tuple[int, int, int, int, Tuple[int, ...], Tuple[int, ...], int, int]:
    raw_hom = require_strict_tuple(hom_map, "hom_map")
    n = len(raw_hom)
    if n < 2:
        raise ValueError(f"hom_map must have length >= 2, got {n}")
    clean_hom: List[int] = []
    for i, item in enumerate(raw_hom):
        v = require_strict_int(item, f"hom_map[{i}]")
        if not (0 <= v < n):
            raise ValueError(f"hom_map[{i}] must be in [0, {n - 1}], got {v}")
        clean_hom.append(v)
    hom_tuple = tuple(clean_hom)

    w_idx = require_strict_int(witness_index, "witness_index")
    if not (0 <= w_idx < n):
        raise ValueError(f"witness_index must be in [0, {n - 1}], got {w_idx}")
    w_ord = require_strict_int(witness_order, "witness_order")
    r = require_prime(prime_r, "prime_r")
    s = require_prime(prime_s, "prime_s")
    if not _is_power_of_int(w_ord, r):
        raise ValueError(f"witness_order {w_ord} must be a positive power of prime_r={r}")
    if n % w_ord != 0:
        raise ValueError(f"group order {n} must be divisible by witness_order {w_ord}")

    img = _require_sorted_index_tuple(image_elements, n, "image_elements", allow_empty=False)
    if len(img) != w_ord:
        raise ValueError(
            f"image_elements must have length witness_order={w_ord}, got {len(img)}"
        )
    if w_idx not in img:
        raise ValueError(f"witness_index {w_idx} must belong to image_elements")
    if tuple(sorted(set(hom_tuple))) != img:
        raise ValueError("image of hom_map must equal image_elements")
    expected_fiber_size = n // w_ord
    for y in img:
        fiber_size = hom_tuple.count(y)
        if fiber_size != expected_fiber_size:
            raise ValueError(
                f"hom_map must have uniform fiber size {expected_fiber_size} over image element "
                f"{y}, got {fiber_size}"
            )

    r_uf = require_strict_int(reidemeister_union_find, "reidemeister_union_find")
    r_bs = require_strict_int(reidemeister_burnside, "reidemeister_burnside")
    if r_uf != r_bs:
        raise ValueError(
            f"reidemeister_union_find ({r_uf}) != reidemeister_burnside ({r_bs})"
        )
    if r_uf * r * s != (r + s - 1) * n:
        raise ValueError(
            f"witness Reidemeister number {r_uf} does not equal "
            f"(({r}+{s}-1)/({r}*{s})) * {n}"
        )
    return w_idx, w_ord, r, s, img, hom_tuple, r_uf, r_bs


@dataclass(frozen=True, slots=True)
class CyclicWitnessEndomorphism:
    """Explicit cyclic-image endomorphism attaining R(phi, phi) = ((p+q-1)/(pq))|G|."""

    witness_index: int
    witness_order: int
    prime_r: int
    prime_s: int
    image_elements: Tuple[int, ...]
    hom_map: Tuple[int, ...]
    reidemeister_union_find: int
    reidemeister_burnside: int

    def __post_init__(self) -> None:
        witness_index = object.__getattribute__(self, "witness_index")
        witness_order = object.__getattribute__(self, "witness_order")
        prime_r = object.__getattribute__(self, "prime_r")
        prime_s = object.__getattribute__(self, "prime_s")
        image_elements = object.__getattribute__(self, "image_elements")
        hom_map = object.__getattribute__(self, "hom_map")
        reidemeister_union_find = object.__getattribute__(self, "reidemeister_union_find")
        reidemeister_burnside = object.__getattribute__(self, "reidemeister_burnside")
        validated = _validate_cyclic_witness_endo_slots(
            witness_index,
            witness_order,
            prime_r,
            prime_s,
            image_elements,
            hom_map,
            reidemeister_union_find,
            reidemeister_burnside,
        )
        object.__setattr__(self, "image_elements", validated[4])
        object.__setattr__(self, "hom_map", validated[5])


def _validate_cyclic_witness_endo(obj: object) -> CyclicWitnessEndomorphism:
    if type(obj) is not CyclicWitnessEndomorphism:
        raise ValueError(
            f"expected exact CyclicWitnessEndomorphism, got {type(obj).__name__}"
        )
    witness_index = object.__getattribute__(obj, "witness_index")
    witness_order = object.__getattribute__(obj, "witness_order")
    prime_r = object.__getattribute__(obj, "prime_r")
    prime_s = object.__getattribute__(obj, "prime_s")
    image_elements = object.__getattribute__(obj, "image_elements")
    hom_map = object.__getattribute__(obj, "hom_map")
    reidemeister_union_find = object.__getattribute__(obj, "reidemeister_union_find")
    reidemeister_burnside = object.__getattribute__(obj, "reidemeister_burnside")
    vals = _validate_cyclic_witness_endo_slots(
        witness_index,
        witness_order,
        prime_r,
        prime_s,
        image_elements,
        hom_map,
        reidemeister_union_find,
        reidemeister_burnside,
    )
    return CyclicWitnessEndomorphism(*vals)


def compute_prime_pair_for_order(order: int) -> Tuple[int, int, bool]:
    """Compute (p, q, p_cubed_divides_order) for exact int order >= 2."""
    n = require_strict_int(order, "order")
    if n < 2:
        raise ValueError(f"order must be >= 2, got {n}")
    primes = _distinct_prime_factors(n)
    p = primes[0]
    p3_div = (n % (p * p * p)) == 0
    if p3_div:
        q = p
    elif len(primes) >= 2:
        q = primes[1]
    else:
        q = p
    return p, q, p3_div


def compute_target_bound_fraction(order: int, prime_p: int, prime_q: int) -> Tuple[int, int]:
    """Return reduced exact (numerator, denominator) for ((p + q - 1) / (p * q)) * order."""
    n = require_strict_int(order, "order")
    p = require_prime(prime_p, "prime_p")
    q = require_prime(prime_q, "prime_q")
    if n < 2:
        raise ValueError(f"order must be >= 2, got {n}")
    raw_num = (p + q - 1) * n
    raw_den = p * q
    divisor = math.gcd(raw_num, raw_den)
    return raw_num // divisor, raw_den // divisor


def _validate_group_result_slots(
    group_name: object,
    category: object,
    order: object,
    is_abelian: object,
    center_size: object,
    commutator_size: object,
    abelianization_order: object,
    abelianization_exponent: object,
    prime_p: object,
    prime_q: object,
    p_cubed_divides_order: object,
    target_bound_num: object,
    target_bound_den: object,
    endomorphism_count: object,
    central_endomorphism_count: object,
    exhaustive_pairs_verified: object,
    pairs_checked_count: object,
    max_noncentral_diagonal_r: object,
    max_nontrivial_pair_r: object,
    algebraic_criterion_holds: object,
    attains_upper_bound: object,
    pq_witness_count: object,
    qp_witness_count: object,
    witness_endomorphism: object,
) -> Tuple[
    str,
    str,
    int,
    bool,
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
    int,
    int,
    int,
    int,
    bool,
    int,
    int,
    int,
    bool,
    bool,
    int,
    int,
    Tuple[CyclicWitnessEndomorphism, ...],
]:
    g_name = require_nonempty_str(group_name, "group_name")
    cat = _require_category(category, "category")
    n = require_strict_int(order, "order")
    if n < 2:
        raise ValueError(f"order must be >= 2, got {n}")
    ab = require_strict_bool(is_abelian, "is_abelian")
    z_size = require_strict_int(center_size, "center_size")
    c_size = require_strict_int(commutator_size, "commutator_size")
    ab_ord = require_strict_int(abelianization_order, "abelianization_order")
    ab_exp = require_strict_int(abelianization_exponent, "abelianization_exponent")
    p = require_prime(prime_p, "prime_p")
    q = require_prime(prime_q, "prime_q")
    p3_div = require_strict_bool(p_cubed_divides_order, "p_cubed_divides_order")
    b_num = require_strict_int(target_bound_num, "target_bound_num")
    b_den = require_strict_int(target_bound_den, "target_bound_den")
    end_cnt = require_strict_int(endomorphism_count, "endomorphism_count")
    cend_cnt = require_strict_int(central_endomorphism_count, "central_endomorphism_count")
    ex_pairs = require_strict_bool(exhaustive_pairs_verified, "exhaustive_pairs_verified")
    p_checked = require_strict_int(pairs_checked_count, "pairs_checked_count")
    max_diag = require_strict_int(max_noncentral_diagonal_r, "max_noncentral_diagonal_r")
    max_pair = require_strict_int(max_nontrivial_pair_r, "max_nontrivial_pair_r")
    alg_holds = require_strict_bool(algebraic_criterion_holds, "algebraic_criterion_holds")
    attains = require_strict_bool(attains_upper_bound, "attains_upper_bound")
    pq_cnt = require_strict_int(pq_witness_count, "pq_witness_count")
    qp_cnt = require_strict_int(qp_witness_count, "qp_witness_count")
    raw_witnesses = require_strict_tuple(witness_endomorphism, "witness_endomorphism")

    # Prime pair invariants from order.
    exp_p, exp_q, exp_p3 = compute_prime_pair_for_order(n)
    if p != exp_p or q != exp_q or p3_div != exp_p3:
        raise ValueError(
            f"prime pair ({p}, {q}, p^3|n={p3_div}) inconsistent with order {n}; "
            f"expected ({exp_p}, {exp_q}, p^3|n={exp_p3})"
        )
    primes = _distinct_prime_factors(n)
    if len(primes) == 1 and not p3_div and not ab:
        raise ValueError(f"group of order {n} = p or p^2 must be abelian")

    # Exact reduced fraction for ((p+q-1)/(pq)) * order.
    exp_num, exp_den = compute_target_bound_fraction(n, p, q)
    if b_num != exp_num or b_den != exp_den:
        raise ValueError(
            f"target bound ({b_num}/{b_den}) inconsistent with expected ({exp_num}/{exp_den})"
        )
    if not ab and b_den != 1:
        raise ValueError(f"non-abelian group must have integer target bound, got den={b_den}")

    # Subgroup / quotient divisibility invariants.
    if not (1 <= z_size <= n) or n % z_size != 0:
        raise ValueError(f"center_size {z_size} must divide order {n}")
    if ab != (z_size == n):
        raise ValueError(f"is_abelian={ab} inconsistent with center_size={z_size}, order={n}")
    if not (1 <= c_size <= n) or n % c_size != 0:
        raise ValueError(f"commutator_size {c_size} must divide order {n}")
    if ab != (c_size == 1):
        raise ValueError(f"is_abelian={ab} inconsistent with commutator_size={c_size}")
    if not ab:
        central_quot = n // z_size
        if central_quot < 4 or is_prime_int(central_quot):
            raise ValueError(
                f"non-abelian group cannot have cyclic G/Z(G) of order {central_quot}"
            )
    if ab_ord != n // c_size:
        raise ValueError(
            f"abelianization_order {ab_ord} must equal order // commutator_size = {n // c_size}"
        )
    if not (1 <= ab_exp <= ab_ord) or ab_ord % ab_exp != 0:
        raise ValueError(
            f"abelianization_exponent {ab_exp} must divide abelianization_order {ab_ord}"
        )
    if not _all_prime_factors_divide(ab_ord, ab_exp):
        raise ValueError(
            f"every prime dividing abelianization_order {ab_ord} must divide "
            f"abelianization_exponent {ab_exp}"
        )

    # Endomorphism count invariants.
    # Every finite group of order n >= 2 is generated by at most floor(log2(n)) = n.bit_length() - 1
    # elements (each added generator at least doubles the subgroup order), so |End(G)| <= n**d(n).
    max_endomorphisms = n ** (n.bit_length() - 1)
    if end_cnt < 2 or end_cnt > max_endomorphisms:
        raise ValueError(
            f"endomorphism_count {end_cnt} must lie in [2, {max_endomorphisms}] for order {n}"
        )
    if not (1 <= cend_cnt <= end_cnt):
        raise ValueError(
            f"central_endomorphism_count {cend_cnt} must be in [1, {end_cnt}]"
        )
    if ab and cend_cnt != end_cnt:
        raise ValueError(
            f"abelian group must have central_endomorphism_count == endomorphism_count"
        )
    if not ab and cend_cnt == end_cnt:
        raise ValueError(
            f"non-abelian group must have at least one non-central endomorphism (identity)"
        )
    expected_checked = end_cnt * end_cnt if ex_pairs else end_cnt
    if p_checked != expected_checked:
        raise ValueError(
            f"pairs_checked_count {p_checked} != expected {expected_checked}"
        )

    # Classification & bound invariants.
    if alg_holds != attains:
        raise ValueError(
            f"algebraic_criterion_holds ({alg_holds}) must equal attains_upper_bound ({attains})"
        )
    if pq_cnt < 0 or qp_cnt < 0:
        raise ValueError(f"witness counts must be non-negative, got ({pq_cnt}, {qp_cnt})")
    non_central_count = n - z_size
    if pq_cnt > non_central_count or qp_cnt > non_central_count:
        raise ValueError(
            f"witness counts ({pq_cnt}, {qp_cnt}) cannot exceed |G \\ Z(G)| = {non_central_count}"
        )
    if p == q and pq_cnt != qp_cnt:
        raise ValueError(
            f"when p == q, pq_witness_count ({pq_cnt}) must equal qp_witness_count ({qp_cnt})"
        )
    if alg_holds != (pq_cnt > 0 or qp_cnt > 0):
        raise ValueError(
            f"algebraic_criterion_holds={alg_holds} inconsistent with witness counts ({pq_cnt}, {qp_cnt})"
        )

    if ab:
        if alg_holds or attains or max_diag != 0:
            raise ValueError(
                "abelian group cannot attain bound or have non-central diagonal R > 0"
            )
        if ex_pairs:
            if max_pair != n // p:
                raise ValueError(
                    f"abelian exhaustive max_nontrivial_pair_r must equal |G|/p = {n // p}, "
                    f"got {max_pair}"
                )
        else:
            if max_pair != -1:
                raise ValueError(
                    f"max_nontrivial_pair_r must be -1 when exhaustive_pairs_verified is False, "
                    f"got {max_pair}"
                )
    else:
        if max_diag < 1 or max_diag * b_den > b_num:
            raise ValueError(
                f"non-abelian max_noncentral_diagonal_r ({max_diag}) must lie in [1, {b_num}/{b_den}]"
            )
        if (max_diag * b_den == b_num) != attains:
            raise ValueError(
                f"max_noncentral_diagonal_r ({max_diag}) vs target ({b_num}/{b_den}) "
                f"inconsistent with attains_upper_bound={attains}"
            )
        if ex_pairs:
            if max_pair < max_diag or max_pair * b_den > b_num:
                raise ValueError(
                    f"max_nontrivial_pair_r ({max_pair}) must lie in [{max_diag}, {b_num}/{b_den}]"
                )
            if (max_pair * b_den == b_num) != attains:
                raise ValueError(
                    f"max_nontrivial_pair_r ({max_pair}) vs target ({b_num}/{b_den}) "
                    f"inconsistent with attains_upper_bound={attains}"
                )
        else:
            if max_pair != -1:
                raise ValueError(
                    f"max_nontrivial_pair_r must be -1 when exhaustive_pairs_verified is False, "
                    f"got {max_pair}"
                )

    # Witness endomorphism tuple validation.
    clean_witnesses: List[CyclicWitnessEndomorphism] = []
    if attains:
        if len(raw_witnesses) != 1:
            raise ValueError(
                f"attaining group must carry exactly 1 CyclicWitnessEndomorphism, "
                f"got {len(raw_witnesses)}"
            )
        w = _validate_cyclic_witness_endo(raw_witnesses[0])
        if len(w.hom_map) != n:
            raise ValueError(
                f"witness hom_map length {len(w.hom_map)} must equal group order {n}"
            )
        if (w.prime_r, w.prime_s) not in ((p, q), (q, p)):
            raise ValueError(
                f"witness (prime_r, prime_s)=({w.prime_r}, {w.prime_s}) incompatible with (p, q)=({p}, {q})"
            )
        if (w.prime_r, w.prime_s) == (p, q) and pq_cnt < 1:
            raise ValueError(
                f"witness has (p, q)=({p}, {q}) branch, so pq_witness_count must be >= 1, "
                f"got {pq_cnt}"
            )
        if (w.prime_r, w.prime_s) == (q, p) and qp_cnt < 1:
            raise ValueError(
                f"witness has (q, p)=({q}, {p}) branch, so qp_witness_count must be >= 1, "
                f"got {qp_cnt}"
            )
        if ab_exp % w.witness_order != 0:
            raise ValueError(
                f"witness_order {w.witness_order} must divide abelianization_exponent {ab_exp}"
            )
        if w.reidemeister_union_find != b_num or b_den != 1:
            raise ValueError(
                f"witness Reidemeister number {w.reidemeister_union_find} != target {b_num}/{b_den}"
            )
        clean_witnesses.append(w)
    else:
        if len(raw_witnesses) != 0:
            raise ValueError(
                f"non-attaining group must carry 0 CyclicWitnessEndomorphism entries, "
                f"got {len(raw_witnesses)}"
            )

    # Category consistency.
    if cat == "abelian_control":
        if not ab or attains:
            raise ValueError("category 'abelian_control' requires abelian non-attaining group")
    elif cat == "nonabelian_p3_attaining":
        if ab or not p3_div or not attains:
            raise ValueError(
                "category 'nonabelian_p3_attaining' requires non-abelian p^3|n attaining group"
            )
    elif cat == "nonabelian_p3_non_attaining":
        if ab or not p3_div or attains:
            raise ValueError(
                "category 'nonabelian_p3_non_attaining' requires non-abelian p^3|n non-attaining group"
            )
    elif cat == "nonabelian_non_p3_attaining":
        if ab or p3_div or not attains:
            raise ValueError(
                "category 'nonabelian_non_p3_attaining' requires non-abelian p^3∤n attaining group"
            )
    elif cat == "nonabelian_non_p3_non_attaining":
        if ab or p3_div or attains:
            raise ValueError(
                "category 'nonabelian_non_p3_non_attaining' requires non-abelian p^3∤n non-attaining group"
            )

    return (
        g_name,
        cat,
        n,
        ab,
        z_size,
        c_size,
        ab_ord,
        ab_exp,
        p,
        q,
        p3_div,
        b_num,
        b_den,
        end_cnt,
        cend_cnt,
        ex_pairs,
        p_checked,
        max_diag,
        max_pair,
        alg_holds,
        attains,
        pq_cnt,
        qp_cnt,
        tuple(clean_witnesses),
    )


@dataclass(frozen=True, slots=True)
class GroupBiTwistedResult:
    """Exact verified classification and bi-twisted conjugacy report for one finite group."""

    group_name: str
    category: str
    order: int
    is_abelian: bool
    center_size: int
    commutator_size: int
    abelianization_order: int
    abelianization_exponent: int
    prime_p: int
    prime_q: int
    p_cubed_divides_order: bool
    target_bound_num: int
    target_bound_den: int
    endomorphism_count: int
    central_endomorphism_count: int
    exhaustive_pairs_verified: bool
    pairs_checked_count: int
    max_noncentral_diagonal_r: int
    max_nontrivial_pair_r: int
    algebraic_criterion_holds: bool
    attains_upper_bound: bool
    pq_witness_count: int
    qp_witness_count: int
    witness_endomorphism: Tuple[CyclicWitnessEndomorphism, ...]

    def __post_init__(self) -> None:
        group_name = object.__getattribute__(self, "group_name")
        category = object.__getattribute__(self, "category")
        order = object.__getattribute__(self, "order")
        is_abelian = object.__getattribute__(self, "is_abelian")
        center_size = object.__getattribute__(self, "center_size")
        commutator_size = object.__getattribute__(self, "commutator_size")
        abelianization_order = object.__getattribute__(self, "abelianization_order")
        abelianization_exponent = object.__getattribute__(self, "abelianization_exponent")
        prime_p = object.__getattribute__(self, "prime_p")
        prime_q = object.__getattribute__(self, "prime_q")
        p_cubed_divides_order = object.__getattribute__(self, "p_cubed_divides_order")
        target_bound_num = object.__getattribute__(self, "target_bound_num")
        target_bound_den = object.__getattribute__(self, "target_bound_den")
        endomorphism_count = object.__getattribute__(self, "endomorphism_count")
        central_endomorphism_count = object.__getattribute__(self, "central_endomorphism_count")
        exhaustive_pairs_verified = object.__getattribute__(self, "exhaustive_pairs_verified")
        pairs_checked_count = object.__getattribute__(self, "pairs_checked_count")
        max_noncentral_diagonal_r = object.__getattribute__(self, "max_noncentral_diagonal_r")
        max_nontrivial_pair_r = object.__getattribute__(self, "max_nontrivial_pair_r")
        algebraic_criterion_holds = object.__getattribute__(self, "algebraic_criterion_holds")
        attains_upper_bound = object.__getattribute__(self, "attains_upper_bound")
        pq_witness_count = object.__getattribute__(self, "pq_witness_count")
        qp_witness_count = object.__getattribute__(self, "qp_witness_count")
        witness_endomorphism = object.__getattribute__(self, "witness_endomorphism")
        validated = _validate_group_result_slots(
            group_name,
            category,
            order,
            is_abelian,
            center_size,
            commutator_size,
            abelianization_order,
            abelianization_exponent,
            prime_p,
            prime_q,
            p_cubed_divides_order,
            target_bound_num,
            target_bound_den,
            endomorphism_count,
            central_endomorphism_count,
            exhaustive_pairs_verified,
            pairs_checked_count,
            max_noncentral_diagonal_r,
            max_nontrivial_pair_r,
            algebraic_criterion_holds,
            attains_upper_bound,
            pq_witness_count,
            qp_witness_count,
            witness_endomorphism,
        )
        object.__setattr__(self, "witness_endomorphism", validated[23])


def _validate_group_result(obj: object) -> GroupBiTwistedResult:
    if type(obj) is not GroupBiTwistedResult:
        raise ValueError(f"expected exact GroupBiTwistedResult, got {type(obj).__name__}")
    group_name = object.__getattribute__(obj, "group_name")
    category = object.__getattribute__(obj, "category")
    order = object.__getattribute__(obj, "order")
    is_abelian = object.__getattribute__(obj, "is_abelian")
    center_size = object.__getattribute__(obj, "center_size")
    commutator_size = object.__getattribute__(obj, "commutator_size")
    abelianization_order = object.__getattribute__(obj, "abelianization_order")
    abelianization_exponent = object.__getattribute__(obj, "abelianization_exponent")
    prime_p = object.__getattribute__(obj, "prime_p")
    prime_q = object.__getattribute__(obj, "prime_q")
    p_cubed_divides_order = object.__getattribute__(obj, "p_cubed_divides_order")
    target_bound_num = object.__getattribute__(obj, "target_bound_num")
    target_bound_den = object.__getattribute__(obj, "target_bound_den")
    endomorphism_count = object.__getattribute__(obj, "endomorphism_count")
    central_endomorphism_count = object.__getattribute__(obj, "central_endomorphism_count")
    exhaustive_pairs_verified = object.__getattribute__(obj, "exhaustive_pairs_verified")
    pairs_checked_count = object.__getattribute__(obj, "pairs_checked_count")
    max_noncentral_diagonal_r = object.__getattribute__(obj, "max_noncentral_diagonal_r")
    max_nontrivial_pair_r = object.__getattribute__(obj, "max_nontrivial_pair_r")
    algebraic_criterion_holds = object.__getattribute__(obj, "algebraic_criterion_holds")
    attains_upper_bound = object.__getattribute__(obj, "attains_upper_bound")
    pq_witness_count = object.__getattribute__(obj, "pq_witness_count")
    qp_witness_count = object.__getattribute__(obj, "qp_witness_count")
    witness_endomorphism = object.__getattribute__(obj, "witness_endomorphism")
    vals = _validate_group_result_slots(
        group_name,
        category,
        order,
        is_abelian,
        center_size,
        commutator_size,
        abelianization_order,
        abelianization_exponent,
        prime_p,
        prime_q,
        p_cubed_divides_order,
        target_bound_num,
        target_bound_den,
        endomorphism_count,
        central_endomorphism_count,
        exhaustive_pairs_verified,
        pairs_checked_count,
        max_noncentral_diagonal_r,
        max_nontrivial_pair_r,
        algebraic_criterion_holds,
        attains_upper_bound,
        pq_witness_count,
        qp_witness_count,
        witness_endomorphism,
    )
    return GroupBiTwistedResult(*vals)


def _validate_suite_report_slots(
    suite_name: object,
    results: object,
    groups_verified: object,
    exhaustive_pairs_groups: object,
    exhaustive_diagonal_groups: object,
    attaining_groups: object,
    non_attaining_groups: object,
    total_endomorphisms_verified: object,
    total_pairs_verified: object,
    category_counts: object,
) -> Tuple[
    str,
    Tuple[GroupBiTwistedResult, ...],
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    Tuple[Tuple[str, int], ...],
]:
    s_name = require_nonempty_str(suite_name, "suite_name")
    raw_results = require_strict_tuple(results, "results")
    if len(raw_results) == 0:
        raise ValueError("results must be nonempty")
    clean_results: List[GroupBiTwistedResult] = []
    seen_names: Set[str] = set()
    for idx, entry in enumerate(raw_results):
        res = _validate_group_result(entry)
        if res.group_name in seen_names:
            raise ValueError(f"duplicate group_name {res.group_name!r} at results[{idx}]")
        seen_names.add(res.group_name)
        clean_results.append(res)
    res_tuple = tuple(clean_results)

    g_ver = require_strict_int(groups_verified, "groups_verified")
    ex_p = require_strict_int(exhaustive_pairs_groups, "exhaustive_pairs_groups")
    ex_d = require_strict_int(exhaustive_diagonal_groups, "exhaustive_diagonal_groups")
    att = require_strict_int(attaining_groups, "attaining_groups")
    non_att = require_strict_int(non_attaining_groups, "non_attaining_groups")
    tot_ends = require_strict_int(total_endomorphisms_verified, "total_endomorphisms_verified")
    tot_pairs = require_strict_int(total_pairs_verified, "total_pairs_verified")
    cat_pairs = _require_category_counts_pairs(category_counts, "category_counts")

    exp_g_ver = len(res_tuple)
    exp_ex_p = sum(1 for r in res_tuple if r.exhaustive_pairs_verified)
    exp_ex_d = sum(1 for r in res_tuple if not r.exhaustive_pairs_verified)
    exp_att = sum(1 for r in res_tuple if r.attains_upper_bound)
    exp_non_att = sum(1 for r in res_tuple if not r.attains_upper_bound)
    exp_tot_ends = sum(r.endomorphism_count for r in res_tuple)
    exp_tot_pairs = sum(r.pairs_checked_count for r in res_tuple)

    if g_ver != exp_g_ver:
        raise ValueError(f"groups_verified {g_ver} != expected {exp_g_ver}")
    if ex_p != exp_ex_p:
        raise ValueError(f"exhaustive_pairs_groups {ex_p} != expected {exp_ex_p}")
    if ex_d != exp_ex_d:
        raise ValueError(f"exhaustive_diagonal_groups {ex_d} != expected {exp_ex_d}")
    if att != exp_att:
        raise ValueError(f"attaining_groups {att} != expected {exp_att}")
    if non_att != exp_non_att:
        raise ValueError(f"non_attaining_groups {non_att} != expected {exp_non_att}")
    if tot_ends != exp_tot_ends:
        raise ValueError(f"total_endomorphisms_verified {tot_ends} != expected {exp_tot_ends}")
    if tot_pairs != exp_tot_pairs:
        raise ValueError(f"total_pairs_verified {tot_pairs} != expected {exp_tot_pairs}")

    cat_map: Dict[str, int] = {cat: 0 for cat in GROUP_CATEGORIES}
    for r in res_tuple:
        cat_map[r.category] += 1
    expected_cat_pairs = tuple((cat, cat_map[cat]) for cat in GROUP_CATEGORIES)
    if cat_pairs != expected_cat_pairs:
        raise ValueError(f"category_counts {cat_pairs} != expected {expected_cat_pairs}")

    return (
        s_name,
        res_tuple,
        g_ver,
        ex_p,
        ex_d,
        att,
        non_att,
        tot_ends,
        tot_pairs,
        cat_pairs,
    )


@dataclass(frozen=True, slots=True)
class BiTwistedSuiteReport:
    """Exact validated summary report across a suite of finite groups."""

    suite_name: str
    results: Tuple[GroupBiTwistedResult, ...]
    groups_verified: int
    exhaustive_pairs_groups: int
    exhaustive_diagonal_groups: int
    attaining_groups: int
    non_attaining_groups: int
    total_endomorphisms_verified: int
    total_pairs_verified: int
    category_counts: Tuple[Tuple[str, int], ...]

    def __post_init__(self) -> None:
        suite_name = object.__getattribute__(self, "suite_name")
        results = object.__getattribute__(self, "results")
        groups_verified = object.__getattribute__(self, "groups_verified")
        exhaustive_pairs_groups = object.__getattribute__(self, "exhaustive_pairs_groups")
        exhaustive_diagonal_groups = object.__getattribute__(self, "exhaustive_diagonal_groups")
        attaining_groups = object.__getattribute__(self, "attaining_groups")
        non_attaining_groups = object.__getattribute__(self, "non_attaining_groups")
        total_endomorphisms_verified = object.__getattribute__(
            self, "total_endomorphisms_verified"
        )
        total_pairs_verified = object.__getattribute__(self, "total_pairs_verified")
        category_counts = object.__getattribute__(self, "category_counts")
        validated = _validate_suite_report_slots(
            suite_name,
            results,
            groups_verified,
            exhaustive_pairs_groups,
            exhaustive_diagonal_groups,
            attaining_groups,
            non_attaining_groups,
            total_endomorphisms_verified,
            total_pairs_verified,
            category_counts,
        )
        object.__setattr__(self, "results", validated[1])
        object.__setattr__(self, "category_counts", validated[9])


def _validate_suite_report(report: object) -> BiTwistedSuiteReport:
    if type(report) is not BiTwistedSuiteReport:
        raise ValueError(f"expected exact BiTwistedSuiteReport, got {type(report).__name__}")
    suite_name = object.__getattribute__(report, "suite_name")
    results = object.__getattribute__(report, "results")
    groups_verified = object.__getattribute__(report, "groups_verified")
    exhaustive_pairs_groups = object.__getattribute__(report, "exhaustive_pairs_groups")
    exhaustive_diagonal_groups = object.__getattribute__(report, "exhaustive_diagonal_groups")
    attaining_groups = object.__getattribute__(report, "attaining_groups")
    non_attaining_groups = object.__getattribute__(report, "non_attaining_groups")
    total_endomorphisms_verified = object.__getattribute__(
        report, "total_endomorphisms_verified"
    )
    total_pairs_verified = object.__getattribute__(report, "total_pairs_verified")
    category_counts = object.__getattribute__(report, "category_counts")
    vals = _validate_suite_report_slots(
        suite_name,
        results,
        groups_verified,
        exhaustive_pairs_groups,
        exhaustive_diagonal_groups,
        attaining_groups,
        non_attaining_groups,
        total_endomorphisms_verified,
        total_pairs_verified,
        category_counts,
    )
    return BiTwistedSuiteReport(*vals)


# ---------------------------------------------------------------------------
# Group Constructors
# ---------------------------------------------------------------------------


def make_cyclic_group(order: int, name: str = "") -> FiniteGroup:
    """Construct the cyclic group C_n of exact order n >= 1."""
    n = require_strict_int(order, "order")
    if n < 1:
        raise ValueError(f"order must be >= 1, got {n}")
    clean_name = require_strict_str(name, "name")
    label = clean_name if clean_name != "" else f"C_{n}"
    elements = tuple(str(i) for i in range(n))
    table = tuple(tuple((i + j) % n for j in range(n)) for i in range(n))
    return FiniteGroup(name=label, elements=elements, identity_index=0, mul_table=table)


def make_dihedral_group(n_rotations: int, name: str = "") -> FiniteGroup:
    """Construct the dihedral group D_{2m} of order 2m (m = n_rotations >= 2)."""
    m = require_strict_int(n_rotations, "n_rotations")
    if m < 2:
        raise ValueError(f"n_rotations must be >= 2, got {m}")
    clean_name = require_strict_str(name, "name")
    label = clean_name if clean_name != "" else f"D_{2 * m}"
    pairs = [(a, b) for b in range(2) for a in range(m)]
    idx_map = {pair: idx for idx, pair in enumerate(pairs)}
    elements = tuple(
        "1"
        if (a == 0 and b == 0)
        else (f"r^{a}" if b == 0 else ("s" if a == 0 else f"r^{a}s"))
        for a, b in pairs
    )
    table = tuple(
        tuple(
            idx_map[((a + (c if b == 0 else -c)) % m, (b + d) % 2)]
            for c, d in pairs
        )
        for a, b in pairs
    )
    return FiniteGroup(name=label, elements=elements, identity_index=0, mul_table=table)


def make_dicyclic_group(half_rot: int, name: str = "") -> FiniteGroup:
    """Construct the dicyclic group Dic_n of order 4n (Q_8 for n=2, Q_16 for n=4)."""
    n = require_strict_int(half_rot, "half_rot")
    if n < 2:
        raise ValueError(f"half_rot must be >= 2, got {n}")
    clean_name = require_strict_str(name, "name")
    label = clean_name if clean_name != "" else f"Dic_{n}"
    pairs = [(i, j) for j in range(2) for i in range(2 * n)]
    idx_map = {pair: idx for idx, pair in enumerate(pairs)}
    elements = tuple(
        "1"
        if (i == 0 and j == 0)
        else (f"a^{i}" if j == 0 else ("b" if i == 0 else f"a^{i}b"))
        for i, j in pairs
    )
    rows: List[Tuple[int, ...]] = []
    for i, j in pairs:
        row: List[int] = []
        for k, l in pairs:
            if j == 0:
                ni, nj = (i + k) % (2 * n), l
            else:
                ni, nj = (i - k + n * l) % (2 * n), (1 + l) % 2
            row.append(idx_map[(ni, nj)])
        rows.append(tuple(row))
    return FiniteGroup(
        name=label,
        elements=elements,
        identity_index=0,
        mul_table=tuple(rows),
    )


def make_semidirect_cyclic(
    normal_order: int,
    acting_order: int,
    multiplier: int,
    name: str = "",
) -> FiniteGroup:
    """Construct C_m : C_k with relation b a b^(-1) = a^r (r^k == 1 mod m)."""
    m = require_strict_int(normal_order, "normal_order")
    k = require_strict_int(acting_order, "acting_order")
    r = require_strict_int(multiplier, "multiplier")
    if m < 2 or k < 2:
        raise ValueError(f"normal_order and acting_order must be >= 2, got ({m}, {k})")
    if math.gcd(r % m, m) != 1 or pow(r % m, k, m) != 1:
        raise ValueError(
            f"multiplier {r} must define an automorphism of C_{m} of order dividing {k}"
        )
    clean_name = require_strict_str(name, "name")
    label = clean_name if clean_name != "" else f"C_{m}:C_{k}"
    pairs = [(i, j) for j in range(k) for i in range(m)]
    idx_map = {pair: idx for idx, pair in enumerate(pairs)}
    elements = tuple(
        "1"
        if (i == 0 and j == 0)
        else (f"a^{i}" if j == 0 else (f"b^{j}" if i == 0 else f"a^{i}b^{j}"))
        for i, j in pairs
    )
    r_mod = r % m
    table = tuple(
        tuple(
            idx_map[((i + pow(r_mod, j, m) * a) % m, (j + b) % k)]
            for a, b in pairs
        )
        for i, j in pairs
    )
    return FiniteGroup(name=label, elements=elements, identity_index=0, mul_table=table)


def make_alternating_4(name: str = "A_4") -> FiniteGroup:
    """Construct the alternating group A_4 of order 12."""
    label = require_nonempty_str(name, "name")
    perms: List[Tuple[int, ...]] = []
    for perm in itertools.permutations(range(4)):
        inv_count = sum(
            1 for i in range(4) for j in range(i + 1, 4) if perm[i] > perm[j]
        )
        if inv_count % 2 == 0:
            perms.append(perm)
    idx_map = {perm: idx for idx, perm in enumerate(perms)}
    elements = tuple("".join(str(x + 1) for x in perm) for perm in perms)
    table = tuple(
        tuple(idx_map[tuple(p[q[k]] for k in range(4))] for q in perms)
        for p in perms
    )
    return FiniteGroup(name=label, elements=elements, identity_index=0, mul_table=table)


def make_heisenberg_mod_p(prime: int, name: str = "") -> FiniteGroup:
    """Construct the Heisenberg group UT_3(F_p) of order p^3."""
    p = require_prime(prime, "prime")
    clean_name = require_strict_str(name, "name")
    label = clean_name if clean_name != "" else f"Heis_{p}"
    triples = [(a, b, c) for a in range(p) for b in range(p) for c in range(p)]
    idx_map = {t: idx for idx, t in enumerate(triples)}
    elements = tuple(f"({a},{b},{c})" for a, b, c in triples)
    table = tuple(
        tuple(
            idx_map[((a1 + a2) % p, (b1 + b2) % p, (c1 + c2 + a1 * b2) % p)]
            for a2, b2, c2 in triples
        )
        for a1, b1, c1 in triples
    )
    return FiniteGroup(name=label, elements=elements, identity_index=0, mul_table=table)


def make_direct_product(
    left: FiniteGroup,
    right: FiniteGroup,
    name: str = "",
) -> FiniteGroup:
    """Construct the direct product G x H of two validated finite groups."""
    g1 = validate_finite_group(left)
    g2 = validate_finite_group(right)
    clean_name = require_strict_str(name, "name")
    label = clean_name if clean_name != "" else f"{g1.name} x {g2.name}"
    n1, n2 = g1.order, g2.order
    simple_labels = [f"({a},{b})" for a in g1.elements for b in g2.elements]
    if len(set(simple_labels)) == len(simple_labels):
        elements = tuple(simple_labels)
    else:
        elements = tuple(
            f"({len(a)}:{a},{len(b)}:{b})"
            for a in g1.elements
            for b in g2.elements
        )
    identity_index = g1.identity_index * n2 + g2.identity_index
    t1, t2 = g1.mul_table, g2.mul_table
    table = tuple(
        tuple(
            t1[i1][j1] * n2 + t2[i2][j2]
            for j1 in range(n1)
            for j2 in range(n2)
        )
        for i1 in range(n1)
        for i2 in range(n2)
    )
    return FiniteGroup(
        name=label,
        elements=elements,
        identity_index=identity_index,
        mul_table=table,
    )


# ---------------------------------------------------------------------------
# Core Group-Theoretic Computations (Direct from Cayley Table)
# ---------------------------------------------------------------------------


def _inverses_from_table(group: FiniteGroup) -> Tuple[int, ...]:
    n = group.order
    e = group.identity_index
    table = group.mul_table
    invs: List[int] = [0] * n
    for i in range(n):
        row = table[i]
        for j in range(n):
            if row[j] == e:
                invs[i] = j
                break
    return tuple(invs)


def _element_power(group: FiniteGroup, x: int, exponent: int) -> int:
    res = group.identity_index
    base = x
    exp = exponent
    table = group.mul_table
    while exp > 0:
        if exp & 1:
            res = table[res][base]
        exp >>= 1
        if exp > 0:
            base = table[base][base]
    return res


def _element_orders(group: FiniteGroup) -> Tuple[int, ...]:
    n = group.order
    e = group.identity_index
    table = group.mul_table
    orders: List[int] = []
    for x in range(n):
        cur = x
        k = 1
        while cur != e:
            cur = table[cur][x]
            k += 1
        orders.append(k)
    return tuple(orders)


def _centralizer_sizes(group: FiniteGroup) -> Tuple[int, ...]:
    n = group.order
    table = group.mul_table
    sizes: List[int] = []
    for x in range(n):
        row_x = table[x]
        sizes.append(sum(1 for y in range(n) if row_x[y] == table[y][x]))
    return tuple(sizes)


def _subgroup_closure(group: FiniteGroup, generators: Tuple[int, ...]) -> Set[int]:
    e = group.identity_index
    table = group.mul_table
    sub: Set[int] = {e}
    queue: deque[int] = deque(generators)
    while queue:
        u = queue.popleft()
        if u not in sub:
            sub.add(u)
            for v in list(sub):
                p1 = table[u][v]
                if p1 not in sub:
                    queue.append(p1)
                p2 = table[v][u]
                if p2 not in sub:
                    queue.append(p2)
    return sub


def compute_center(group: FiniteGroup) -> Tuple[int, ...]:
    """Return the sorted tuple of element indices in Z(G)."""
    g = validate_finite_group(group)
    n = g.order
    table = g.mul_table
    return tuple(
        x for x in range(n) if all(table[x][y] == table[y][x] for y in range(n))
    )


def compute_commutator_subgroup(group: FiniteGroup) -> Tuple[int, ...]:
    """Return the sorted tuple of element indices in G' = [G, G]."""
    g = validate_finite_group(group)
    n = g.order
    table = g.mul_table
    inv = _inverses_from_table(g)
    comm_gens: Set[int] = set()
    for x in range(n):
        for y in range(n):
            comm_gens.add(table[table[table[x][y]][inv[x]]][inv[y]])
    sub = _subgroup_closure(g, tuple(sorted(comm_gens)))
    return tuple(sorted(sub))


def compute_abelianization_quotient(
    group: FiniteGroup,
) -> Tuple[FiniteGroup, Tuple[int, ...], int]:
    """Construct G/G' as a validated FiniteGroup, the projection G -> G/G', and exp(G/G')."""
    g = validate_finite_group(group)
    n = g.order
    table = g.mul_table
    comm = set(compute_commutator_subgroup(g))
    cosets: List[Tuple[int, ...]] = []
    elem_to_coset: List[int] = [-1] * n
    # Place G' itself at coset index 0 (identity of G/G').
    id_coset = tuple(sorted(comm))
    cosets.append(id_coset)
    for x in id_coset:
        elem_to_coset[x] = 0
    for x in range(n):
        if elem_to_coset[x] != -1:
            continue
        coset = tuple(sorted(table[x][c] for c in id_coset))
        c_idx = len(cosets)
        cosets.append(coset)
        for y in coset:
            elem_to_coset[y] = c_idx
    m = len(cosets)
    _require_condition(
        m * len(id_coset) == n,
        f"coset partition size mismatch for {g.name}: {m} * {len(id_coset)} != {n}",
    )
    q_rows: List[Tuple[int, ...]] = []
    for i in range(m):
        rep_i = cosets[i][0]
        row: List[int] = []
        for j in range(m):
            rep_j = cosets[j][0]
            prod_coset = elem_to_coset[table[rep_i][rep_j]]
            row.append(prod_coset)
        q_rows.append(tuple(row))
    ab_group = FiniteGroup(
        name=f"({g.name})_ab",
        elements=tuple(f"c{i}" for i in range(m)),
        identity_index=0,
        mul_table=tuple(q_rows),
    )
    proj = tuple(elem_to_coset)
    # Verify projection is a genuine surjective homomorphism G -> G/G'.
    q_table = ab_group.mul_table
    for a in range(n):
        pa = proj[a]
        for b in range(n):
            _require_condition(
                proj[table[a][b]] == q_table[pa][proj[b]],
                f"abelianization projection failed homomorphism law on ({a}, {b})",
            )
    ab_orders = _element_orders(ab_group)
    ab_exp = 1
    for ord_c in ab_orders:
        ab_exp = math.lcm(ab_exp, ord_c)
    return ab_group, proj, ab_exp


# ---------------------------------------------------------------------------
# Side A: Algebraic Classification Criterion & Explicit Cyclic Witness
# ---------------------------------------------------------------------------


def find_algebraic_witnesses(
    group: FiniteGroup,
) -> Tuple[Tuple[AlgebraicWitness, ...], Tuple[AlgebraicWitness, ...]]:
    """Return (pq_witnesses, qp_witnesses) satisfying Side A directly from the table."""
    g = validate_finite_group(group)
    n = g.order
    if n < 2:
        raise ValueError(f"group order must be >= 2, got {n}")
    center = set(compute_center(g))
    orders = _element_orders(g)
    cent_sizes = _centralizer_sizes(g)
    _, _, ab_exp = compute_abelianization_quotient(g)
    p, q, _ = compute_prime_pair_for_order(n)

    pq_list: List[AlgebraicWitness] = []
    qp_list: List[AlgebraicWitness] = []
    for x in range(n):
        if x in center:
            continue
        ord_x = orders[x]
        c_size = cent_sizes[x]
        _require_condition(n % c_size == 0, f"Lagrange failed for C_G({x})")
        c_idx = n // c_size
        if (
            _is_power_of_int(ord_x, p)
            and _element_power(g, x, p) in center
            and c_idx == q
            and ab_exp % ord_x == 0
        ):
            pq_list.append(
                AlgebraicWitness(
                    element_index=x,
                    element_label=g.elements[x],
                    element_order=ord_x,
                    prime_r=p,
                    prime_s=q,
                    centralizer_size=c_size,
                    centralizer_index=c_idx,
                    branch_label="(p,p)" if p == q else "(p,q)",
                )
            )
        if (
            _is_power_of_int(ord_x, q)
            and _element_power(g, x, q) in center
            and c_idx == p
            and ab_exp % ord_x == 0
        ):
            qp_list.append(
                AlgebraicWitness(
                    element_index=x,
                    element_label=g.elements[x],
                    element_order=ord_x,
                    prime_r=q,
                    prime_s=p,
                    centralizer_size=c_size,
                    centralizer_index=c_idx,
                    branch_label="(p,p)" if p == q else "(q,p)",
                )
            )
    return tuple(pq_list), tuple(qp_list)


def _surjection_abelian_to_cyclic(ab_group: FiniteGroup, target_order: int) -> Tuple[int, ...]:
    """Construct a surjective homomorphism A -> Z/dZ for finite abelian A and d | exp(A).

    Uses Baer extension from a cyclic subgroup <a> of order exp(A), which is
    always a direct summand of A.
    """
    a_grp = validate_finite_group(ab_group)
    d = require_strict_int(target_order, "target_order")
    if d < 2:
        raise ValueError(f"target_order must be >= 2, got {d}")
    n = a_grp.order
    table = a_grp.mul_table
    # Verify A is abelian.
    for i in range(n):
        for j in range(i + 1, n):
            _require_condition(
                table[i][j] == table[j][i],
                f"expected abelian group for Baer extension, got non-commuting ({i}, {j})",
            )
    orders = _element_orders(a_grp)
    exp_a = 1
    for ord_u in orders:
        exp_a = math.lcm(exp_a, ord_u)
    _require_condition(
        exp_a % d == 0,
        f"target_order {d} does not divide abelian exponent {exp_a}",
    )
    # In any finite abelian group there exists an element of order exp(A).
    gen = -1
    for idx, ord_u in enumerate(orders):
        if ord_u == exp_a:
            gen = idx
            break
    _require_condition(gen != -1, f"no element of order exp(A)={exp_a} found in abelian group")

    # Initialize pi on H = <gen> -> Z/exp_a Z.
    pi: Dict[int, int] = {}
    cur = a_grp.identity_index
    for k in range(exp_a):
        pi[cur] = k
        cur = table[cur][gen]

    # Extend pi to all of A one element at a time.
    while len(pi) < n:
        b = next(u for u in range(n) if u not in pi)
        # Smallest t >= 2 with b^t in H.
        cur = b
        t = 1
        while cur not in pi:
            cur = table[cur][b]
            t += 1
        val_bt = pi[cur]
        _require_condition(
            exp_a % t == 0 and val_bt % t == 0,
            f"Baer divisibility failed: exp_a={exp_a}, t={t}, pi(b^t)={val_bt}",
        )
        u_val = val_bt // t
        existing_items = list(pi.items())
        b_pow = a_grp.identity_index
        for j in range(1, t):
            b_pow = table[b_pow][b]
            shift = (j * u_val) % exp_a
            for h, h_val in existing_items:
                pi[table[h][b_pow]] = (h_val + shift) % exp_a

    # Reduce mod d and verify homomorphism + surjectivity.
    result = tuple(pi[i] % d for i in range(n))
    for i in range(n):
        for j in range(n):
            _require_condition(
                result[table[i][j]] == (result[i] + result[j]) % d,
                f"Baer projection failed homomorphism check on ({i}, {j})",
            )
    _require_condition(
        len(set(result)) == d,
        f"Baer projection failed surjectivity onto Z/{d}Z",
    )
    return result


# ---------------------------------------------------------------------------
# Side B: Endomorphism Validation, Enumeration, & Bi-Twisted Orbit Counting
# ---------------------------------------------------------------------------


def verify_group_endomorphism(group: FiniteGroup, hom_map: object) -> Tuple[int, ...]:
    """Validate that hom_map is a genuine group endomorphism of group on the full table."""
    g = validate_finite_group(group)
    n = g.order
    raw_map = require_strict_tuple(hom_map, "hom_map")
    if len(raw_map) != n:
        raise ValueError(f"hom_map must have length {n}, got {len(raw_map)}")
    clean: List[int] = []
    for idx, val in enumerate(raw_map):
        target = require_strict_int(val, f"hom_map[{idx}]")
        if not (0 <= target < n):
            raise ValueError(f"hom_map[{idx}] must be in [0, {n - 1}], got {target}")
        clean.append(target)
    f = tuple(clean)
    if f[g.identity_index] != g.identity_index:
        raise VerificationFailure(
            f"endomorphism must preserve identity {g.identity_index}, got {f[g.identity_index]}"
        )
    table = g.mul_table
    for a in range(n):
        fa = f[a]
        row_a = table[a]
        row_fa = table[fa]
        for b in range(n):
            if f[row_a[b]] != row_fa[f[b]]:
                raise VerificationFailure(
                    f"endomorphism law failed on ({a}, {b}): "
                    f"f(a*b)={f[row_a[b]]} != f(a)*f(b)={row_fa[f[b]]}"
                )
    return f


def _count_orbits_union_find_unchecked(
    table: Tuple[Tuple[int, ...], ...],
    inv: Tuple[int, ...],
    phi: Tuple[int, ...],
    psi: Tuple[int, ...],
) -> int:
    n = len(table)
    parent = list(range(n))
    for g in range(n):
        row_pg = table[phi[g]]
        qgi = inv[psi[g]]
        for x in range(n):
            y = table[row_pg[x]][qgi]
            rx = x
            while parent[rx] != rx:
                parent[rx] = parent[parent[rx]]
                rx = parent[rx]
            ry = y
            while parent[ry] != ry:
                parent[ry] = parent[parent[ry]]
                ry = parent[ry]
            if rx != ry:
                parent[ry] = rx
    return sum(1 for i in range(n) if parent[i] == i)


def _count_orbits_burnside_unchecked(
    table: Tuple[Tuple[int, ...], ...],
    phi: Tuple[int, ...],
    psi: Tuple[int, ...],
) -> int:
    n = len(table)
    total_fixed = 0
    for g in range(n):
        row_pg = table[phi[g]]
        qg = psi[g]
        for x in range(n):
            if row_pg[x] == table[x][qg]:
                total_fixed += 1
    _require_condition(
        total_fixed % n == 0,
        f"Burnside sum {total_fixed} is not divisible by group order {n}",
    )
    return total_fixed // n


def count_bi_twisted_orbits_union_find(
    group: FiniteGroup,
    phi: object,
    psi: object,
) -> int:
    """Compute R(phi, psi) directly by Union-Find on y = phi(g) * x * psi(g)^(-1)."""
    g = validate_finite_group(group)
    f = verify_group_endomorphism(g, phi)
    h = verify_group_endomorphism(g, psi)
    inv = _inverses_from_table(g)
    return _count_orbits_union_find_unchecked(g.mul_table, inv, f, h)


def count_bi_twisted_orbits_burnside(
    group: FiniteGroup,
    phi: object,
    psi: object,
) -> int:
    """Compute R(phi, psi) directly by Burnside's lemma: (1/|G|) sum_{g, x} [phi(g)x = x psi(g)]."""
    g = validate_finite_group(group)
    f = verify_group_endomorphism(g, phi)
    h = verify_group_endomorphism(g, psi)
    return _count_orbits_burnside_unchecked(g.mul_table, f, h)


def verify_bi_twisted_reidemeister_number(
    group: FiniteGroup,
    phi: object,
    psi: object,
) -> int:
    """Compute R(phi, psi) via both Union-Find and Burnside and verify exact agreement."""
    g = validate_finite_group(group)
    f = verify_group_endomorphism(g, phi)
    h = verify_group_endomorphism(g, psi)
    inv = _inverses_from_table(g)
    r_uf = _count_orbits_union_find_unchecked(g.mul_table, inv, f, h)
    r_bs = _count_orbits_burnside_unchecked(g.mul_table, f, h)
    _require_condition(
        r_uf == r_bs,
        f"Union-Find ({r_uf}) != Burnside ({r_bs}) on {g.name}",
    )
    return r_uf


def _find_small_generating_set(group: FiniteGroup) -> Tuple[int, ...]:
    """Find a small verified generating set of group (size 1 or 2 whenever possible)."""
    n = group.order
    e = group.identity_index
    if n == 1:
        return (e,)
    # Check cyclic (1 generator).
    for x in range(n):
        if x == e:
            continue
        if len(_subgroup_closure(group, (x,))) == n:
            return (x,)
    # Check 2-generated.
    for x in range(n):
        if x == e:
            continue
        sub_x = _subgroup_closure(group, (x,))
        for y in range(x + 1, n):
            if y in sub_x:
                continue
            if len(_subgroup_closure(group, (x, y))) == n:
                return (x, y)
    # Greedy fallback for 3+ generators.
    gens: List[int] = []
    covered: Set[int] = {e}
    while len(covered) < n:
        best_g = -1
        best_cov = covered
        for x in range(n):
            if x in covered:
                continue
            cand = _subgroup_closure(group, tuple(gens + [x]))
            if len(cand) > len(best_cov):
                best_g = x
                best_cov = cand
        _require_condition(best_g != -1, f"failed to extend generating set of {group.name}")
        gens.append(best_g)
        covered = best_cov
    return tuple(gens)


def enumerate_endomorphisms(group: FiniteGroup) -> Tuple[Tuple[int, ...], ...]:
    """Enumerate ALL endomorphisms of group via a verified generating set.

    Every returned map is verified against the complete |G| x |G| multiplication
    table, and completeness is guaranteed because every element is expressed as
    a word in the generating set and every order-dividing generator image tuple
    is checked.
    """
    g = validate_finite_group(group)
    n = g.order
    e = g.identity_index
    table = g.mul_table
    if n == 1:
        return ((0,),)

    gens = _find_small_generating_set(g)
    _require_condition(
        len(_subgroup_closure(g, gens)) == n,
        f"generating set {gens} does not generate {g.name}",
    )

    # BFS spanning tree from identity along right-multiplication by gens.
    parent: Dict[int, Tuple[int, int]] = {}
    bfs: List[int] = [e]
    visited: Set[int] = {e}
    for u in bfs:
        row_u = table[u]
        for gi, gen_el in enumerate(gens):
            v = row_u[gen_el]
            if v not in visited:
                visited.add(v)
                parent[v] = (u, gi)
                bfs.append(v)
    _require_condition(
        len(bfs) == n,
        f"BFS spanning tree missed elements of {g.name}",
    )
    steps = tuple((v, parent[v][0], parent[v][1]) for v in bfs[1:])

    # Sound early-pruning Cayley edges (every homomorphism MUST satisfy these).
    quick_checks = tuple(
        (u, gi, table[u][gen_el])
        for u in bfs[: min(n, 10)]
        for gi, gen_el in enumerate(gens)
    )

    orders = _element_orders(g)
    cand_lists = tuple(
        tuple(y for y in range(n) if orders[gen_el] % orders[y] == 0)
        for gen_el in gens
    )

    found: List[Tuple[int, ...]] = []
    for imgs in itertools.product(*cand_lists):
        f = [e] * n
        for v, u, gi in steps:
            f[v] = table[f[u]][imgs[gi]]
        ok = True
        for u, gi, v in quick_checks:
            if f[v] != table[f[u]][imgs[gi]]:
                ok = False
                break
        if not ok:
            continue
        # Full |G| x |G| homomorphism verification.
        for a in range(n):
            fa = f[a]
            row_a = table[a]
            row_fa = table[fa]
            for b in range(n):
                if f[row_a[b]] != row_fa[f[b]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            found.append(tuple(f))

    unique_sorted = tuple(sorted(set(found)))
    _require_condition(
        len(unique_sorted) == len(found),
        f"duplicate endomorphisms generated on {g.name}",
    )
    # Sanity: identity map and trivial map must both be present.
    id_map = tuple(range(n))
    triv_map = tuple(e for _ in range(n))
    _require_condition(
        id_map in unique_sorted and triv_map in unique_sorted,
        f"End({g.name}) missing identity or trivial endomorphism",
    )
    return unique_sorted


def construct_cyclic_witness_endomorphism(
    group: FiniteGroup,
    witness: AlgebraicWitness,
) -> CyclicWitnessEndomorphism:
    """Explicitly construct phi in End(G) with im(phi) = <x> and verify R(phi, phi)."""
    g = validate_finite_group(group)
    w = _validate_algebraic_witness(witness)
    n = g.order
    if n < 2:
        raise ValueError(f"group order must be >= 2, got {n}")
    if not (0 <= w.element_index < n):
        raise VerificationFailure(
            f"witness element_index {w.element_index} out of range for {g.name} (order {n})"
        )
    if g.elements[w.element_index] != w.element_label:
        raise VerificationFailure(
            f"witness label {w.element_label!r} mismatches group element {g.elements[w.element_index]!r}"
        )
    center = set(compute_center(g))
    _require_condition(
        w.element_index not in center,
        f"witness element {w.element_index} must be non-central in {g.name}",
    )
    orders = _element_orders(g)
    _require_condition(
        orders[w.element_index] == w.element_order,
        f"witness order {w.element_order} mismatches actual order {orders[w.element_index]} in {g.name}",
    )
    _require_condition(
        _element_power(g, w.element_index, w.prime_r) in center,
        f"witness x^r is not central in {g.name}",
    )
    cent_sizes = _centralizer_sizes(g)
    _require_condition(
        cent_sizes[w.element_index] == w.centralizer_size
        and n // cent_sizes[w.element_index] == w.centralizer_index,
        f"witness centralizer ({w.centralizer_size}, idx {w.centralizer_index}) mismatches {g.name}",
    )
    p, q, _ = compute_prime_pair_for_order(n)
    _require_condition(
        (w.prime_r, w.prime_s) in ((p, q), (q, p)),
        f"witness prime pair ({w.prime_r}, {w.prime_s}) incompatible with (p, q)=({p}, {q}) of {g.name}",
    )

    ab_group, proj, ab_exp = compute_abelianization_quotient(g)
    _require_condition(
        ab_exp % w.element_order == 0,
        f"witness order {w.element_order} does not divide exp(G/G')={ab_exp}",
    )
    surj_ab = _surjection_abelian_to_cyclic(ab_group, w.element_order)
    powers_of_x = tuple(_element_power(g, w.element_index, k) for k in range(w.element_order))
    hom_map = tuple(powers_of_x[surj_ab[proj[el]]] for el in range(n))

    # Independently verify hom_map is a genuine endomorphism with im(phi) == <x>.
    verified_hom = verify_group_endomorphism(g, hom_map)
    expected_img = tuple(sorted(set(powers_of_x)))
    actual_img = tuple(sorted(set(verified_hom)))
    _require_condition(
        len(expected_img) == w.element_order and actual_img == expected_img,
        f"constructed witness image mismatch: expected {expected_img}, got {actual_img}",
    )

    inv = _inverses_from_table(g)
    r_uf = _count_orbits_union_find_unchecked(g.mul_table, inv, verified_hom, verified_hom)
    r_bs = _count_orbits_burnside_unchecked(g.mul_table, verified_hom, verified_hom)
    _require_condition(
        r_uf == r_bs,
        f"witness Union-Find ({r_uf}) != Burnside ({r_bs}) on {g.name}",
    )
    return CyclicWitnessEndomorphism(
        witness_index=w.element_index,
        witness_order=w.element_order,
        prime_r=w.prime_r,
        prime_s=w.prime_s,
        image_elements=actual_img,
        hom_map=verified_hom,
        reidemeister_union_find=r_uf,
        reidemeister_burnside=r_bs,
    )


def analyze_finite_group(
    group: FiniteGroup,
    category: str,
    exhaustive_pair_limit: int = EXHAUSTIVE_PAIR_MAX_ENDOMORPHISMS,
) -> GroupBiTwistedResult:
    """Run full two-way classification and bi-twisted conjugacy verification on one group."""
    g = validate_finite_group(group)
    cat = _require_category(category, "category")
    pair_limit = require_strict_int(exhaustive_pair_limit, "exhaustive_pair_limit")
    if pair_limit < 0:
        raise ValueError(f"exhaustive_pair_limit must be >= 0, got {pair_limit}")

    n = g.order
    if n < 2:
        raise ValueError(f"group order must be >= 2, got {n}")
    table = g.mul_table
    inv = _inverses_from_table(g)

    # Exact group invariants.
    center_tuple = compute_center(g)
    center_set = set(center_tuple)
    center_size = len(center_tuple)
    is_ab = center_size == n

    comm_tuple = compute_commutator_subgroup(g)
    comm_size = len(comm_tuple)
    ab_group, _, ab_exp = compute_abelianization_quotient(g)
    ab_ord = ab_group.order

    p, q, p3_div = compute_prime_pair_for_order(n)
    b_num, b_den = compute_target_bound_fraction(n, p, q)

    # Side A: Algebraic classification criterion.
    pq_witnesses, qp_witnesses = find_algebraic_witnesses(g)
    alg_holds = len(pq_witnesses) > 0 or len(qp_witnesses) > 0

    # Side B: Exhaustive End(G) enumeration & bi-twisted orbit counting.
    ends = enumerate_endomorphisms(g)
    end_cnt = len(ends)
    is_central_end = tuple(all(y in center_set for y in f) for f in ends)
    cend_cnt = sum(1 for flag in is_central_end if flag)

    # First verify every diagonal pair (phi, phi) via BOTH Union-Find and Burnside.
    diag_r: List[int] = []
    max_noncentral_diag = 0
    for idx, f in enumerate(ends):
        r_uf = _count_orbits_union_find_unchecked(table, inv, f, f)
        r_bs = _count_orbits_burnside_unchecked(table, f, f)
        _require_condition(
            r_uf == r_bs,
            f"diagonal Union-Find ({r_uf}) != Burnside ({r_bs}) on {g.name}",
        )
        diag_r.append(r_uf)
        if is_central_end[idx]:
            _require_condition(
                r_uf == n,
                f"central diagonal endomorphism on {g.name} must have R(phi, phi)={n}, got {r_uf}",
            )
        else:
            _require_condition(
                r_uf * b_den <= b_num,
                f"Proposition upper bound violated on {g.name}: R(phi, phi)={r_uf} > {b_num}/{b_den}",
            )
            if r_uf > max_noncentral_diag:
                max_noncentral_diag = r_uf

    exhaustive_pairs = end_cnt <= pair_limit
    if exhaustive_pairs:
        pairs_checked = end_cnt * end_cnt
        max_nontrivial_pair = 0
        for i, f in enumerate(ends):
            for j, h in enumerate(ends):
                if i == j:
                    r_val = diag_r[i]
                else:
                    r_uf = _count_orbits_union_find_unchecked(table, inv, f, h)
                    r_bs = _count_orbits_burnside_unchecked(table, f, h)
                    _require_condition(
                        r_uf == r_bs,
                        f"pair Union-Find ({r_uf}) != Burnside ({r_bs}) on {g.name}",
                    )
                    r_val = r_uf
                # Verify proved inequality R(phi, psi) <= min(R(phi, phi), R(psi, psi)).
                _require_condition(
                    r_val <= diag_r[i] and r_val <= diag_r[j],
                    f"diagonal bound R(phi, psi) <= min(R(phi,phi), R(psi,psi)) failed on {g.name}",
                )
                is_trivial_central_diag = (i == j) and is_central_end[i]
                if is_trivial_central_diag:
                    _require_condition(
                        r_val == n and r_val * b_den > b_num,
                        f"trivial central diagonal pair must satisfy R == |G| > bound on {g.name}",
                    )
                else:
                    _require_condition(
                        r_val * b_den <= b_num and r_val < n,
                        f"Proposition upper bound violated on non-trivial pair of {g.name}: "
                        f"R={r_val}, bound={b_num}/{b_den}",
                    )
                    if r_val > max_nontrivial_pair:
                        max_nontrivial_pair = r_val
        if is_ab:
            _require_condition(
                max_nontrivial_pair == n // p,
                f"abelian group {g.name} must have max non-trivial R == |G|/p = {n // p}, "
                f"got {max_nontrivial_pair}",
            )
        attains = max_nontrivial_pair * b_den == b_num
        if not is_ab:
            _require_condition(
                (max_noncentral_diag * b_den == b_num) == attains,
                f"diagonal vs full-pair attainment mismatch on {g.name}",
            )
    else:
        _require_condition(
            not is_ab,
            f"abelian group {g.name} requires exhaustive pair verification",
        )
        pairs_checked = end_cnt
        max_nontrivial_pair = -1
        attains = max_noncentral_diag * b_den == b_num

    # Two-way equivalence check: Side A iff Side B.
    _require_condition(
        alg_holds == attains,
        f"Classification theorem mismatch on {g.name}: Side A={alg_holds}, Side B={attains}",
    )

    # Explicit cyclic-image witness endomorphism construction whenever Side A holds.
    witness_tuple: Tuple[CyclicWitnessEndomorphism, ...]
    if alg_holds:
        chosen = pq_witnesses[0] if len(pq_witnesses) > 0 else qp_witnesses[0]
        w_endo = construct_cyclic_witness_endomorphism(g, chosen)
        _require_condition(
            w_endo.hom_map in ends,
            f"constructed witness endomorphism not found in End({g.name})",
        )
        _require_condition(
            w_endo.reidemeister_union_find * b_den == b_num,
            f"witness endomorphism R={w_endo.reidemeister_union_find} != target {b_num}/{b_den}",
        )
        witness_tuple = (w_endo,)
    else:
        witness_tuple = ()

    return GroupBiTwistedResult(
        group_name=g.name,
        category=cat,
        order=n,
        is_abelian=is_ab,
        center_size=center_size,
        commutator_size=comm_size,
        abelianization_order=ab_ord,
        abelianization_exponent=ab_exp,
        prime_p=p,
        prime_q=q,
        p_cubed_divides_order=p3_div,
        target_bound_num=b_num,
        target_bound_den=b_den,
        endomorphism_count=end_cnt,
        central_endomorphism_count=cend_cnt,
        exhaustive_pairs_verified=exhaustive_pairs,
        pairs_checked_count=pairs_checked,
        max_noncentral_diagonal_r=max_noncentral_diag,
        max_nontrivial_pair_r=max_nontrivial_pair,
        algebraic_criterion_holds=alg_holds,
        attains_upper_bound=attains,
        pq_witness_count=len(pq_witnesses),
        qp_witness_count=len(qp_witnesses),
        witness_endomorphism=witness_tuple,
    )


# ---------------------------------------------------------------------------
# Default Verification Suite
# ---------------------------------------------------------------------------


def build_core_finite_group_suite() -> Tuple[Tuple[FiniteGroup, str], ...]:
    """Construct the canonical 28-group verification suite across all 5 categories."""
    c2 = make_cyclic_group(2, "C_2")
    c3 = make_cyclic_group(3, "C_3")
    c4 = make_cyclic_group(4, "C_4")
    c6 = make_cyclic_group(6, "C_6")
    c8 = make_cyclic_group(8, "C_8")
    v4 = make_direct_product(c2, c2, "C_2 x C_2")

    s3 = make_dihedral_group(3, "S_3")
    d8 = make_dihedral_group(4, "D_8")
    q8 = make_dicyclic_group(2, "Q_8")
    d10 = make_dihedral_group(5, "D_10")
    a4 = make_alternating_4("A_4")
    d12 = make_dihedral_group(6, "D_12")
    dic3 = make_dicyclic_group(3, "Dic_3")
    d14 = make_dihedral_group(7, "D_14")
    d16 = make_dihedral_group(8, "D_16")
    q16 = make_dicyclic_group(4, "Q_16")
    sd16 = make_semidirect_cyclic(8, 2, 3, "SD_16")
    m16 = make_semidirect_cyclic(8, 2, 5, "M_16")
    d8_c2 = make_direct_product(d8, c2, "D_8 x C_2")
    q8_c2 = make_direct_product(q8, c2, "Q_8 x C_2")
    d18 = make_dihedral_group(9, "D_18")
    s3_c3 = make_direct_product(s3, c3, "S_3 x C_3")
    f20 = make_semidirect_cyclic(5, 4, 2, "F_20")
    c7_c3 = make_semidirect_cyclic(7, 3, 2, "C_7 : C_3")
    a4_c2 = make_direct_product(a4, c2, "A_4 x C_2")
    heis3 = make_heisenberg_mod_p(3, "Heis_3")
    m27 = make_semidirect_cyclic(9, 3, 4, "M_27")
    q8_c4 = make_direct_product(q8, c4, "Q_8 x C_4")
    a4_c3 = make_direct_product(a4, c3, "A_4 x C_3")
    d18_c3 = make_direct_product(d18, c3, "D_18 x C_3")

    return (
        # 1. Abelian controls (4)
        (c4, "abelian_control"),
        (v4, "abelian_control"),
        (c6, "abelian_control"),
        (c8, "abelian_control"),
        # 2. Non-abelian p^3 | |G| attaining (6)
        (d8, "nonabelian_p3_attaining"),
        (m16, "nonabelian_p3_attaining"),
        (d8_c2, "nonabelian_p3_attaining"),
        (heis3, "nonabelian_p3_attaining"),
        (m27, "nonabelian_p3_attaining"),
        (q8_c4, "nonabelian_p3_attaining"),
        # 3. Non-abelian p^3 | |G| non-attaining (6)
        (q8, "nonabelian_p3_non_attaining"),
        (d16, "nonabelian_p3_non_attaining"),
        (q16, "nonabelian_p3_non_attaining"),
        (sd16, "nonabelian_p3_non_attaining"),
        (q8_c2, "nonabelian_p3_non_attaining"),
        (a4_c2, "nonabelian_p3_non_attaining"),
        # 4. Non-abelian p^3 ∤ |G| attaining (9)
        (s3, "nonabelian_non_p3_attaining"),
        (d10, "nonabelian_non_p3_attaining"),
        (d12, "nonabelian_non_p3_attaining"),
        (dic3, "nonabelian_non_p3_attaining"),
        (d14, "nonabelian_non_p3_attaining"),
        (s3_c3, "nonabelian_non_p3_attaining"),
        (f20, "nonabelian_non_p3_attaining"),
        (c7_c3, "nonabelian_non_p3_attaining"),
        (d18_c3, "nonabelian_non_p3_attaining"),
        # 5. Non-abelian p^3 ∤ |G| non-attaining (3)
        (a4, "nonabelian_non_p3_non_attaining"),
        (d18, "nonabelian_non_p3_non_attaining"),
        (a4_c3, "nonabelian_non_p3_non_attaining"),
    )


def run_all_verifications() -> BiTwistedSuiteReport:
    """Run full two-way verification across all 28 finite groups and return a frozen report."""
    suite = build_core_finite_group_suite()
    results = tuple(analyze_finite_group(group, category) for group, category in suite)
    cat_counts: Dict[str, int] = {cat: 0 for cat in GROUP_CATEGORIES}
    for res in results:
        cat_counts[res.category] += 1
    return BiTwistedSuiteReport(
        suite_name="bi_twisted_conjugacy_upper_bound_core",
        results=results,
        groups_verified=len(results),
        exhaustive_pairs_groups=sum(1 for r in results if r.exhaustive_pairs_verified),
        exhaustive_diagonal_groups=sum(1 for r in results if not r.exhaustive_pairs_verified),
        attaining_groups=sum(1 for r in results if r.attains_upper_bound),
        non_attaining_groups=sum(1 for r in results if not r.attains_upper_bound),
        total_endomorphisms_verified=sum(r.endomorphism_count for r in results),
        total_pairs_verified=sum(r.pairs_checked_count for r in results),
        category_counts=tuple((cat, cat_counts[cat]) for cat in GROUP_CATEGORIES),
    )


def _group_canonical_spec(result: GroupBiTwistedResult) -> GroupCanonicalSpec:
    """Extract the full 24-field exact canonical signature tuple for a GroupBiTwistedResult."""
    return (
        result.group_name,
        result.category,
        result.order,
        result.is_abelian,
        result.center_size,
        result.commutator_size,
        result.abelianization_order,
        result.abelianization_exponent,
        result.prime_p,
        result.prime_q,
        result.p_cubed_divides_order,
        result.target_bound_num,
        result.target_bound_den,
        result.endomorphism_count,
        result.central_endomorphism_count,
        result.exhaustive_pairs_verified,
        result.pairs_checked_count,
        result.max_noncentral_diagonal_r,
        result.max_nontrivial_pair_r,
        result.algebraic_criterion_holds,
        result.attains_upper_bound,
        result.pq_witness_count,
        result.qp_witness_count,
        tuple(
            (
                w.witness_index,
                w.witness_order,
                w.prime_r,
                w.prime_s,
                w.image_elements,
                w.hom_map,
                w.reidemeister_union_find,
                w.reidemeister_burnside,
            )
            for w in result.witness_endomorphism
        ),
    )


def _validate_default_cli_report(report: object) -> BiTwistedSuiteReport:
    """Validate that report is sound and matches every canonical field of the default CLI suite."""
    checked = _validate_suite_report(report)
    if checked.suite_name != "bi_twisted_conjugacy_upper_bound_core":
        raise ValueError(
            "CLI report suite_name must be 'bi_twisted_conjugacy_upper_bound_core', "
            f"got {checked.suite_name!r}"
        )
    actual_specs = tuple(_group_canonical_spec(r) for r in checked.results)
    if actual_specs != DEFAULT_CORE_EXPECTED_SPECS:
        raise ValueError(
            "CLI report results do not match DEFAULT_CORE_EXPECTED_SPECS"
        )
    return checked


def main() -> int:
    report = _validate_default_cli_report(run_all_verifications())
    print(
        f"Bi-twisted conjugacy sharp upper bound verification "
        f"({report.groups_verified} groups, {report.exhaustive_pairs_groups} exhaustive-pairs, "
        f"{report.exhaustive_diagonal_groups} exhaustive-diagonal): OK"
    )
    for res in report.results:
        mode = "all-pairs" if res.exhaustive_pairs_verified else "all-diag "
        status = "ATTAINS" if res.attains_upper_bound else "NO     "
        bound_str = (
            f"{res.target_bound_num}"
            if res.target_bound_den == 1
            else f"{res.target_bound_num}/{res.target_bound_den}"
        )
        max_str = (
            f"pair={res.max_nontrivial_pair_r:2d}"
            if res.exhaustive_pairs_verified
            else f"diag={res.max_noncentral_diagonal_r:2d}"
        )
        print(
            f"  - {res.group_name:11s} [|G|={res.order:2d}, (p,q)=({res.prime_p},{res.prime_q}), "
            f"bnd={bound_str:2s}, |End|={res.endomorphism_count:4d}, {mode}, "
            f"{max_str}, pq={res.pq_witness_count:2d}, qp={res.qp_witness_count:2d}, {status}]"
        )
    print(
        f"Summary: attaining={report.attaining_groups}, "
        f"non-attaining={report.non_attaining_groups}, "
        f"endomorphisms={report.total_endomorphisms_verified}, "
        f"pairs_checked={report.total_pairs_verified}"
    )
    print(f"Category totals: {dict(report.category_counts)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
