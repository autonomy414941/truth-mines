#!/usr/bin/env python3
"""Exact finite-field and combinatorial verifier for Baek-Kim Problem 1(2).

Independently verifies the three pillars of TruthMines/OddNearMdsPglCodes
(Jae-Hyun Baek and Jon-Lark Kim, arXiv:2611.39596, Problem 1(2)):

1. Exhaustive base-p combinatorial classification across all odd prime powers
   q = p^h with 7 <= q <= 1000, confirming that (q, d, S) = (9, 4, {0,1,2,3,4,6})
   is the unique valid triple, together with explicit obstruction diagnostics
   at q = 7, (q = 9, d = 2), (q = 25, d = 6), and (q = 27, d = 4).
2. Exact F_9 = F_3[i]/(i^2 + 1) linear algebra for C_9 and C_9^perp on
   P^1(F_9), exact PGL(2, 9)-invariance under the det^2-twisted GL(2, 9)
   generators (trivial on scalars), exact 4-subset orbit split (30 Baer vs
   180 non-Baer), and Frobenius-twist self-equivalence.
3. Exhaustive projective enumeration of all 66,430 nonzero projective codewords
   of C_9 and all 820 nonzero projective codewords of C_9^perp, confirming
   exact weight-shell sizes, the near-MDS parameters [10, 6, 4] and [10, 4, 6],
   explicit 4-set incidence splits on Baer {0, 1, 2, inf} vs non-Baer
   {0, 1, i, inf}, an explicit weight-5 witness containing {0, 1, i, inf},
   the 3-(10, 4, 1) design property of the weight-4 shell, and the absence of
   any nontrivial 4-design in any weight shell of C_9 or C_9^perp.

All arithmetic is exact integer arithmetic with zero floating-point values
and zero assert statements, so python3 -B and python3 -O -B execute identically.
"""

from __future__ import annotations

from collections import deque
from collections.abc import Sequence
from dataclasses import dataclass
import itertools
import math
from typing import Dict, FrozenSet, List, Optional, Set, Tuple


LINE_LENGTH = 10
FIELD_ORDER = 9
INFINITY_INDEX = 9
DEFAULT_DEGREE = 4
DEFAULT_TARGET_DIM = 6
DEFAULT_MAX_ORDER = 1000

CODE_EXPONENTS: Tuple[int, ...] = (0, 1, 2, 3, 4, 6)
DUAL_EXPONENTS: Tuple[int, ...] = (0, 1, 3, 4)

BAER_QUAD: Tuple[int, ...] = (0, 1, 2, INFINITY_INDEX)
NONBAER_QUAD: Tuple[int, ...] = (0, 1, 3, INFINITY_INDEX)

EXPECTED_CODE_SHELL_SIZES: Dict[int, int] = {
    4: 30,
    5: 72,
    6: 210,
    7: 120,
    8: 45,
    9: 10,
    10: 1,
}
EXPECTED_DUAL_SHELL_SIZES: Dict[int, int] = {
    6: 30,
    8: 45,
    9: 10,
    10: 1,
}

POINT_LABELS: Tuple[str, ...] = (
    "0",
    "1",
    "2",
    "i",
    "1+i",
    "2+i",
    "2i",
    "1+2i",
    "2+2i",
    "inf",
)


def validate_int(
    value: object,
    name: str,
    minimum: Optional[int] = None,
    maximum: Optional[int] = None,
) -> int:
    """Validate that value is an exact int (never bool or int subclass) within optional bounds."""
    if type(value) is not int:
        raise ValueError(f"{name} must be an exact int, got {type(value).__name__}")
    if minimum is not None:
        if type(minimum) is not int:
            raise ValueError("minimum bound must be an exact int")
        if value < minimum:
            raise ValueError(f"{name} must be >= {minimum}, got {value}")
    if maximum is not None:
        if type(maximum) is not int:
            raise ValueError("maximum bound must be an exact int")
        if value > maximum:
            raise ValueError(f"{name} must be <= {maximum}, got {value}")
    return value


def validate_sequence(value: object, name: str) -> Tuple[object, ...]:
    """Validate a concrete sequence, rejecting strings, binary buffers, and broken iterables."""
    if isinstance(value, (str, bytes, bytearray, memoryview)):
        raise ValueError(f"{name} must be a sequence of items, not {type(value).__name__}")
    if not isinstance(value, Sequence):
        raise ValueError(f"{name} must be a sequence, got {type(value).__name__}")
    try:
        items = tuple(value)
    except (TypeError, NotImplementedError) as exc:
        raise ValueError(f"{name} could not be iterated as a sequence") from exc
    return items


def validate_int_sequence(
    value: object,
    name: str,
    minimum: Optional[int] = None,
    maximum: Optional[int] = None,
    exact_length: Optional[int] = None,
) -> Tuple[int, ...]:
    """Validate a sequence of exact ints with optional value and length bounds."""
    if minimum is not None:
        validate_int(minimum, "minimum")
    if maximum is not None:
        validate_int(maximum, "maximum")
    if minimum is not None and maximum is not None and minimum > maximum:
        raise ValueError(f"minimum ({minimum}) must be <= maximum ({maximum})")
    checked_exact_length: Optional[int] = None
    if exact_length is not None:
        checked_exact_length = validate_int(exact_length, "exact_length", minimum=0)
    raw_items = validate_sequence(value, name)
    if checked_exact_length is not None and len(raw_items) != checked_exact_length:
        raise ValueError(
            f"{name} must have length {checked_exact_length}, got {len(raw_items)}"
        )
    result: List[int] = []
    for idx, item in enumerate(raw_items):
        result.append(validate_int(item, f"{name}[{idx}]", minimum=minimum, maximum=maximum))
    return tuple(result)


def is_prime(number: int) -> bool:
    """Return True iff number is a prime integer."""
    checked = validate_int(number, "number")
    if checked < 2:
        return False
    if checked == 2:
        return True
    if checked % 2 == 0:
        return False
    divisor = 3
    while divisor * divisor <= checked:
        if checked % divisor == 0:
            return False
        divisor += 2
    return True


def odd_prime_power_decomposition(order: int) -> Optional[Tuple[int, int]]:
    """Return (p, h) if order = p^h for an odd prime p and h >= 1, else None."""
    checked = validate_int(order, "order", minimum=1)
    if checked < 3 or checked % 2 == 0:
        return None
    divisor = 3
    prime_factor: Optional[int] = None
    while divisor * divisor <= checked:
        if checked % divisor == 0:
            prime_factor = divisor
            break
        divisor += 2
    if prime_factor is None:
        return (checked, 1)
    remaining = checked
    exponent = 0
    while remaining % prime_factor == 0:
        remaining //= prime_factor
        exponent += 1
    if remaining != 1:
        return None
    return (prime_factor, exponent)


def list_odd_prime_powers(
    min_order: int = 7,
    max_order: int = DEFAULT_MAX_ORDER,
) -> Tuple[Tuple[int, int, int], ...]:
    """Return all triples (q, p, h) with odd prime power q = p^h in [min_order, max_order]."""
    low = validate_int(min_order, "min_order", minimum=3)
    high = validate_int(max_order, "max_order", minimum=low)
    result: List[Tuple[int, int, int]] = []
    for candidate in range(low, high + 1):
        decomp = odd_prime_power_decomposition(candidate)
        if decomp is not None:
            prime, exponent = decomp
            result.append((candidate, prime, exponent))
    return tuple(result)


def base_p_digits(value: int, prime: int, length: Optional[int] = None) -> Tuple[int, ...]:
    """Return least-significant-first base-p digits of a nonnegative integer."""
    checked_val = validate_int(value, "value", minimum=0)
    checked_prime = validate_int(prime, "prime", minimum=2)
    if not is_prime(checked_prime):
        raise ValueError(f"prime must be prime, got {checked_prime}")
    digits: List[int] = []
    remaining = checked_val
    while remaining > 0:
        digits.append(remaining % checked_prime)
        remaining //= checked_prime
    if length is not None:
        checked_len = validate_int(length, "length", minimum=1)
        if len(digits) > checked_len:
            raise ValueError(
                f"value {checked_val} needs more than {checked_len} base-{checked_prime} digits"
            )
        while len(digits) < checked_len:
            digits.append(0)
    elif not digits:
        digits.append(0)
    return tuple(digits)


def digitwise_leq(left_val: int, right_val: int, prime: int) -> bool:
    """Return True iff every base-p digit of left_val is <= the corresponding digit of right_val."""
    checked_left = validate_int(left_val, "left_val", minimum=0)
    checked_right = validate_int(right_val, "right_val", minimum=0)
    checked_prime = validate_int(prime, "prime", minimum=2)
    if not is_prime(checked_prime):
        raise ValueError(f"prime must be prime, got {checked_prime}")
    rem_left = checked_left
    rem_right = checked_right
    while rem_left > 0 or rem_right > 0:
        if (rem_left % checked_prime) > (rem_right % checked_prime):
            return False
        rem_left //= checked_prime
        rem_right //= checked_prime
    return True


def lucas_binom_nonzero(top_val: int, bot_val: int, prime: int) -> bool:
    """Return True iff C(top_val, bot_val) is nonzero modulo prime."""
    checked_top = validate_int(top_val, "top_val", minimum=0)
    checked_bot = validate_int(bot_val, "bot_val", minimum=0)
    checked_prime = validate_int(prime, "prime", minimum=2)
    if not is_prime(checked_prime):
        raise ValueError(f"prime must be prime, got {checked_prime}")
    if checked_bot > checked_top:
        return False
    return (math.comb(checked_top, checked_bot) % checked_prime) != 0


def involution_image(elem: int, degree: int, order: int) -> int:
    """Return c_d(elem) = (degree - elem) mod (order - 1) on {0, ..., order - 2}."""
    decomp = odd_prime_power_decomposition(order)
    if decomp is None or order < 3:
        raise ValueError(f"order must be an odd prime power >= 3, got {order}")
    checked_deg = validate_int(degree, "degree", minimum=0, maximum=order - 2)
    if checked_deg % 2 != 0:
        raise ValueError(f"degree must be even, got {checked_deg}")
    checked_elem = validate_int(elem, "elem", minimum=0, maximum=order - 2)
    return (checked_deg - checked_elem) % (order - 1)


def _downset_fast(elem: int, prime: int, exponent: int) -> FrozenSet[int]:
    """Internal helper returning the base-p downset of elem in {0, ..., p^h - 2}."""
    digits: List[int] = []
    remaining = elem
    for _ in range(exponent):
        digits.append(remaining % prime)
        remaining //= prime
    place_values: List[int] = []
    place = 1
    for _ in range(exponent):
        place_values.append(place)
        place *= prime
    items = [0]
    for digit, weight in zip(digits, place_values):
        if digit == 0:
            continue
        expanded: List[int] = []
        for base_item in items:
            for step in range(digit + 1):
                expanded.append(base_item + step * weight)
        items = expanded
    return frozenset(items)


def _digitwise_leq_fast(left_val: int, right_val: int, prime: int) -> bool:
    """Internal unchecked digitwise comparison."""
    rem_left = left_val
    rem_right = right_val
    while rem_left > 0:
        if (rem_left % prime) > (rem_right % prime):
            return False
        rem_left //= prime
        rem_right //= prime
    return True


def downset_base_p(elem: int, prime: int, exponent: int) -> FrozenSet[int]:
    """Return {b >= 0 : b <=_p elem} for elem in {0, ..., p^exponent - 1}."""
    checked_prime = validate_int(prime, "prime", minimum=2)
    if not is_prime(checked_prime):
        raise ValueError(f"prime must be prime, got {checked_prime}")
    checked_exp = validate_int(exponent, "exponent", minimum=1)
    order = checked_prime**checked_exp
    checked_elem = validate_int(elem, "elem", minimum=0, maximum=order - 1)
    return _downset_fast(checked_elem, checked_prime, checked_exp)


def is_valid_exponent_set(
    order: int,
    degree: int,
    subset: Sequence[int],
    target_dim: int = DEFAULT_TARGET_DIM,
) -> bool:
    """Check directly whether (order, degree, subset) satisfies all combinatorial axioms."""
    decomp = odd_prime_power_decomposition(order)
    if decomp is None or order < 5:
        raise ValueError(f"order must be an odd prime power >= 5, got {order}")
    prime, exponent = decomp
    checked_dim = validate_int(target_dim, "target_dim", minimum=1, maximum=order - 1)
    checked_deg = validate_int(degree, "degree", minimum=0, maximum=order - 2)
    if checked_deg % 2 != 0:
        raise ValueError(f"degree must be even, got {checked_deg}")
    elems = validate_int_sequence(subset, "subset", minimum=0, maximum=order - 2)
    elem_set = frozenset(elems)
    if len(elem_set) != checked_dim or len(elems) != checked_dim:
        return False
    if 0 not in elem_set or checked_deg not in elem_set:
        return False
    modulus = order - 1
    for item in elem_set:
        if item != checked_deg and _digitwise_leq_fast(checked_deg, item, prime):
            return False
        if ((checked_deg - item) % modulus) not in elem_set:
            return False
        if not _downset_fast(item, prime, exponent).issubset(elem_set):
            return False
    return True


def find_valid_exponent_sets(
    order: int,
    degree: int,
    target_dim: int = DEFAULT_TARGET_DIM,
) -> Tuple[Tuple[int, ...], ...]:
    """Provably exhaustively find all valid target_dim-subsets S for (order, degree).

    Every valid S contains D(degree) and is downward-closed and c_d-closed.
    Any proper downward-closed subset A of S omits a <=_p-minimal element x of
    S \\ A, which necessarily lies in the upper cover frontier {a + p^j : a in A}.
    Branching over frontier elements and closing under downsets and c_d is
    therefore mathematically exhaustive.
    """
    decomp = odd_prime_power_decomposition(order)
    if decomp is None or order < 5:
        raise ValueError(f"order must be an odd prime power >= 5, got {order}")
    prime, exponent = decomp
    checked_dim = validate_int(target_dim, "target_dim", minimum=1, maximum=order - 1)
    checked_deg = validate_int(degree, "degree", minimum=0, maximum=order - 2)
    if checked_deg % 2 != 0:
        raise ValueError(f"degree must be even, got {checked_deg}")

    modulus = order - 1
    place_values = tuple(prime**pos for pos in range(exponent))

    # Fast exact size check on D(degree): prod_j (d_j + 1).
    downset_size = 1
    rem = checked_deg
    for _ in range(exponent):
        downset_size *= (rem % prime) + 1
        rem //= prime
    if downset_size > checked_dim:
        return ()

    base_set = _downset_fast(checked_deg, prime, exponent)
    if len(base_set) > checked_dim:
        return ()

    def close_with_element(current: FrozenSet[int], extra: int) -> Optional[FrozenSet[int]]:
        """Return smallest downward- and involution-closed superset, or None if invalid."""
        grown = set(current)
        queue = deque([extra])
        while queue:
            item = queue.popleft()
            if item in grown:
                continue
            if item >= modulus:
                return None
            if item != checked_deg and _digitwise_leq_fast(checked_deg, item, prime):
                return None
            item_down = _downset_fast(item, prime, exponent)
            for sub in item_down:
                if sub not in grown:
                    if sub != checked_deg and _digitwise_leq_fast(checked_deg, sub, prime):
                        return None
                    grown.add(sub)
                    if len(grown) > checked_dim:
                        return None
                    mirror = (checked_deg - sub) % modulus
                    if mirror not in grown:
                        queue.append(mirror)
        return frozenset(grown)

    found: Set[Tuple[int, ...]] = set()
    visited: Set[FrozenSet[int]] = set()

    def search(current: FrozenSet[int]) -> None:
        if current in visited:
            return
        visited.add(current)
        if len(current) == checked_dim:
            found.add(tuple(sorted(current)))
            return
        frontier: Set[int] = set()
        for elem in current:
            rem_elem = elem
            for place in place_values:
                digit = rem_elem % prime
                rem_elem //= prime
                if digit + 1 < prime:
                    cand = elem + place
                    if cand < modulus and cand not in current:
                        frontier.add(cand)
        for cand in sorted(frontier):
            if cand != checked_deg and _digitwise_leq_fast(checked_deg, cand, prime):
                continue
            closed = close_with_element(current, cand)
            if closed is not None and len(closed) <= checked_dim:
                search(closed)

    search(base_set)
    verified = tuple(sorted(found))
    for candidate in verified:
        if not is_valid_exponent_set(order, checked_deg, candidate, target_dim=checked_dim):
            raise ValueError(f"Internal mismatch on candidate {candidate} at q={order}, d={checked_deg}")
    return verified


@dataclass(frozen=True)
class ObstructionDiagnostics:
    prime_seven_two_fails_maximality: bool
    prime_seven_four_fails_maximality: bool
    nine_degree_two_fails_maximality: bool
    twentyfive_degree_six_missing_image: int
    twentyseven_degree_four_high_fixed_point: int
    twentyseven_degree_four_high_downset: Tuple[int, ...]
    twentyseven_degree_four_union_size: int


@dataclass(frozen=True)
class CombinatorialClassification:
    min_order: int
    max_order: int
    checked_prime_powers: int
    valid_triples: Tuple[Tuple[int, int, Tuple[int, ...]], ...]
    obstructions: ObstructionDiagnostics


def verify_obstruction_cases() -> ObstructionDiagnostics:
    """Explicitly verify the four key small-q combinatorial obstructions."""
    # q = 7: the unique downward-closed 6-subset is {0, 1, 2, 3, 4, 5}.
    # For d = 2, 2 <=_7 4 violates maximality; for d = 4, 4 <=_7 5 violates maximality.
    seven_two_violates = digitwise_leq(2, 4, 7)
    seven_four_violates = digitwise_leq(4, 5, 7)
    if not seven_two_violates or not seven_four_violates:
        raise ValueError("Expected maximality violations at q = 7 for d in {2, 4}")
    for deg in (0, 2, 4):
        if find_valid_exponent_sets(7, deg):
            raise ValueError(f"Unexpected valid set at q = 7, d = {deg}")

    # q = 9, d = 2: fixed points of c_2 are z_low = 1 and z_high = 5, with 2 <=_3 5.
    nine_two_violates = (
        involution_image(1, 2, 9) == 1
        and involution_image(5, 2, 9) == 5
        and digitwise_leq(1, 2, 3)
        and digitwise_leq(2, 5, 3)
    )
    if not nine_two_violates or find_valid_exponent_sets(9, 2):
        raise ValueError("Expected q = 9, d = 2 obstruction via 2 <=_3 5")

    # q = 25, d = 6: S = {0, 1, 2, 3, 5, 6} is downward-closed with d = 6 maximal,
    # yet c_6(2) = 4 not in S.
    candidate_twentyfive = (0, 1, 2, 3, 5, 6)
    cand_set = frozenset(candidate_twentyfive)
    for item in candidate_twentyfive:
        if not downset_base_p(item, 5, 2).issubset(cand_set):
            raise ValueError("Expected {0, 1, 2, 3, 5, 6} to be downward-closed at p = 5")
        if item != 6 and digitwise_leq(6, item, 5):
            raise ValueError("Expected 6 to be maximal in {0, 1, 2, 3, 5, 6} at p = 5")
    missing_image = involution_image(2, 6, 25)
    if missing_image != 4 or missing_image in cand_set:
        raise ValueError("Expected c_6(2) = 4 not in {0, 1, 2, 3, 5, 6} at q = 25")
    if is_valid_exponent_set(25, 6, candidate_twentyfive) or find_valid_exponent_sets(25, 6):
        raise ValueError("Unexpected valid set at q = 25, d = 6")

    # q = 27, d = 4: z_high = 2 + 13 = 15 has downset {0, 3, 6, 9, 12, 15} of size 6,
    # whose union with D(4) = {0, 1, 3, 4} has size 8 > 6.
    high_fixed = 4 // 2 + (27 - 1) // 2
    if high_fixed != 15 or involution_image(high_fixed, 4, 27) != high_fixed:
        raise ValueError("Expected high fixed point z_high = 15 at q = 27, d = 4")
    high_downset = downset_base_p(high_fixed, 3, 3)
    deg_downset = downset_base_p(4, 3, 3)
    union_size = len(high_downset | deg_downset)
    if high_downset != frozenset({0, 3, 6, 9, 12, 15}) or union_size != 8:
        raise ValueError("Expected z_high = 15 downset union with D(4) to have size 8 at q = 27")
    if find_valid_exponent_sets(27, 4):
        raise ValueError("Unexpected valid set at q = 27, d = 4")

    return ObstructionDiagnostics(
        prime_seven_two_fails_maximality=seven_two_violates,
        prime_seven_four_fails_maximality=seven_four_violates,
        nine_degree_two_fails_maximality=nine_two_violates,
        twentyfive_degree_six_missing_image=missing_image,
        twentyseven_degree_four_high_fixed_point=high_fixed,
        twentyseven_degree_four_high_downset=tuple(sorted(high_downset)),
        twentyseven_degree_four_union_size=union_size,
    )


def classify_odd_prime_powers(
    max_order: int = DEFAULT_MAX_ORDER,
    min_order: int = 7,
    target_dim: int = DEFAULT_TARGET_DIM,
) -> CombinatorialClassification:
    """Exhaustively classify all valid (q, d, S) across odd prime powers in [min_order, max_order]."""
    low = validate_int(min_order, "min_order", minimum=7)
    high = validate_int(max_order, "max_order", minimum=low)
    checked_dim = validate_int(target_dim, "target_dim", minimum=1, maximum=low - 1)

    prime_powers = list_odd_prime_powers(min_order=low, max_order=high)
    valid_triples: List[Tuple[int, int, Tuple[int, ...]]] = []
    for order, _prime, _exponent in prime_powers:
        for degree in range(0, order - 1, 2):
            solutions = find_valid_exponent_sets(order, degree, target_dim=checked_dim)
            for sol in solutions:
                valid_triples.append((order, degree, sol))

    obstructions = verify_obstruction_cases()
    return CombinatorialClassification(
        min_order=low,
        max_order=high,
        checked_prime_powers=len(prime_powers),
        valid_triples=tuple(valid_triples),
        obstructions=obstructions,
    )


class FieldNine:
    """Exact arithmetic for F_9 = F_3[i]/(i^2 + 1) encoded as real_part + 3 * imag_part."""

    ZERO = 0
    ONE = 1
    TWO = 2
    IMAG = 3
    PRIMITIVE = 4  # 1 + i has multiplicative order 8 in F_9^x.

    def __init__(self) -> None:
        add_rows: List[Tuple[int, ...]] = []
        sub_rows: List[Tuple[int, ...]] = []
        mul_rows: List[Tuple[int, ...]] = []
        neg_list: List[int] = []
        for left_elem in range(FIELD_ORDER):
            left_real = left_elem % 3
            left_imag = left_elem // 3
            neg_list.append(((-left_real) % 3) + 3 * ((-left_imag) % 3))
            add_row: List[int] = []
            sub_row: List[int] = []
            mul_row: List[int] = []
            for right_elem in range(FIELD_ORDER):
                right_real = right_elem % 3
                right_imag = right_elem // 3
                add_row.append(
                    ((left_real + right_real) % 3) + 3 * ((left_imag + right_imag) % 3)
                )
                sub_row.append(
                    ((left_real - right_real) % 3) + 3 * ((left_imag - right_imag) % 3)
                )
                # (a + b*i)(c + d*i) = (ac - bd) + (ad + bc)*i because i^2 = -1.
                prod_real = (left_real * right_real - left_imag * right_imag) % 3
                prod_imag = (left_real * right_imag + left_imag * right_real) % 3
                mul_row.append(prod_real + 3 * prod_imag)
            add_rows.append(tuple(add_row))
            sub_rows.append(tuple(sub_row))
            mul_rows.append(tuple(mul_row))

        self.add_table: Tuple[Tuple[int, ...], ...] = tuple(add_rows)
        self.sub_table: Tuple[Tuple[int, ...], ...] = tuple(sub_rows)
        self.mul_table: Tuple[Tuple[int, ...], ...] = tuple(mul_rows)
        self.neg_table: Tuple[int, ...] = tuple(neg_list)

        inv_list = [-1] * FIELD_ORDER
        for elem in range(1, FIELD_ORDER):
            for cand in range(1, FIELD_ORDER):
                if self.mul_table[elem][cand] == self.ONE:
                    inv_list[elem] = cand
                    break
            if inv_list[elem] == -1:
                raise ValueError(f"Element {elem} has no multiplicative inverse in F_9")
        self.inv_table: Tuple[int, ...] = tuple(inv_list)

        pow_rows: List[Tuple[int, ...]] = []
        for elem in range(FIELD_ORDER):
            row: List[int] = [self.ONE]
            cur = self.ONE
            for _ in range(1, FIELD_ORDER):
                cur = self.mul_table[cur][elem]
                row.append(cur)
            pow_rows.append(tuple(row))
        self.pow_table: Tuple[Tuple[int, ...], ...] = tuple(pow_rows)
        self.frob_table: Tuple[int, ...] = tuple(
            self.pow_table[elem][3] for elem in range(FIELD_ORDER)
        )

    def _check_elem(self, elem: object, name: str) -> int:
        return validate_int(elem, name, minimum=0, maximum=FIELD_ORDER - 1)

    def add(self, left_elem: int, right_elem: int) -> int:
        return self.add_table[self._check_elem(left_elem, "left_elem")][
            self._check_elem(right_elem, "right_elem")
        ]

    def sub(self, left_elem: int, right_elem: int) -> int:
        return self.sub_table[self._check_elem(left_elem, "left_elem")][
            self._check_elem(right_elem, "right_elem")
        ]

    def neg(self, elem: int) -> int:
        return self.neg_table[self._check_elem(elem, "elem")]

    def mul(self, left_elem: int, right_elem: int) -> int:
        return self.mul_table[self._check_elem(left_elem, "left_elem")][
            self._check_elem(right_elem, "right_elem")
        ]

    def inv(self, elem: int) -> int:
        checked = self._check_elem(elem, "elem")
        if checked == self.ZERO:
            raise ValueError("Zero has no multiplicative inverse in F_9")
        return self.inv_table[checked]

    def div(self, numerator: int, denominator: int) -> int:
        return self.mul(numerator, self.inv(denominator))

    def power(self, elem: int, exponent: int) -> int:
        checked_elem = self._check_elem(elem, "elem")
        checked_exp = validate_int(exponent, "exponent")
        if checked_exp == 0:
            return self.ONE
        if checked_elem == self.ZERO:
            if checked_exp < 0:
                raise ValueError("Cannot raise zero to a negative power in F_9")
            return self.ZERO
        reduced = checked_exp % (FIELD_ORDER - 1)
        return self.pow_table[checked_elem][reduced]

    def frobenius(self, elem: int) -> int:
        return self.frob_table[self._check_elem(elem, "elem")]

    def format_element(self, elem: int) -> str:
        return POINT_LABELS[self._check_elem(elem, "elem")]

    def verify_axioms(self) -> None:
        """Exhaustively verify all field axioms and primitive-root order in F_9."""
        if self.mul_table[self.IMAG][self.IMAG] != self.TWO:
            raise ValueError("Expected i^2 = -1 = 2 in F_9")
        for alpha in range(FIELD_ORDER):
            if self.add_table[alpha][self.ZERO] != alpha:
                raise ValueError(f"Additive identity failed at {alpha}")
            if self.mul_table[alpha][self.ONE] != alpha:
                raise ValueError(f"Multiplicative identity failed at {alpha}")
            if self.add_table[alpha][self.neg_table[alpha]] != self.ZERO:
                raise ValueError(f"Additive inverse failed at {alpha}")
            if alpha != self.ZERO:
                if self.mul_table[alpha][self.inv_table[alpha]] != self.ONE:
                    raise ValueError(f"Multiplicative inverse failed at {alpha}")
                if self.pow_table[alpha][FIELD_ORDER - 1] != self.ONE:
                    raise ValueError(f"Fermat order failed at {alpha}")
            for beta in range(FIELD_ORDER):
                if self.add_table[alpha][beta] != self.add_table[beta][alpha]:
                    raise ValueError(f"Addition commutativity failed at ({alpha}, {beta})")
                if self.mul_table[alpha][beta] != self.mul_table[beta][alpha]:
                    raise ValueError(f"Multiplication commutativity failed at ({alpha}, {beta})")
                for gamma in range(FIELD_ORDER):
                    if (
                        self.add_table[self.add_table[alpha][beta]][gamma]
                        != self.add_table[alpha][self.add_table[beta][gamma]]
                    ):
                        raise ValueError("Addition associativity failed")
                    if (
                        self.mul_table[self.mul_table[alpha][beta]][gamma]
                        != self.mul_table[alpha][self.mul_table[beta][gamma]]
                    ):
                        raise ValueError("Multiplication associativity failed")
                    if self.mul_table[alpha][self.add_table[beta][gamma]] != self.add_table[
                        self.mul_table[alpha][beta]
                    ][self.mul_table[alpha][gamma]]:
                        raise ValueError("Distributivity failed")
        # Verify 1 + i generates all 8 nonzero elements of F_9^x.
        seen: Set[int] = set()
        cur = self.ONE
        for step in range(1, FIELD_ORDER):
            cur = self.mul_table[cur][self.PRIMITIVE]
            seen.add(cur)
            if step < FIELD_ORDER - 1 and cur == self.ONE:
                raise ValueError("Primitive root candidate has order < 8")
        if len(seen) != FIELD_ORDER - 1 or cur != self.ONE:
            raise ValueError("Primitive root candidate failed to generate F_9^x")


FIELD_NINE = FieldNine()


def build_monomial_vector(
    exponent: int,
    degree: int = DEFAULT_DEGREE,
) -> Tuple[int, ...]:
    """Return the evaluation vector m_a on P^1(F_9) = F_9 union {inf}.

    For x in F_9, m_a(x) = x^a (with 0^0 = 1). At infinity, m_a(inf) = 1 if
    a == degree and 0 otherwise.
    """
    checked_exp = validate_int(exponent, "exponent", minimum=0, maximum=FIELD_ORDER - 2)
    checked_deg = validate_int(degree, "degree", minimum=0, maximum=FIELD_ORDER - 2)
    if checked_deg % 2 != 0:
        raise ValueError(f"degree must be even, got {checked_deg}")
    entries = [FIELD_NINE.power(point, checked_exp) for point in range(FIELD_ORDER)]
    entries.append(FIELD_NINE.ONE if checked_exp == checked_deg else FIELD_NINE.ZERO)
    return tuple(entries)


def build_monomial_basis(
    exponents: Sequence[int],
    degree: int = DEFAULT_DEGREE,
) -> Tuple[Tuple[int, ...], ...]:
    """Build the matrix of evaluation vectors for a sequence of exponents."""
    checked_exps = validate_int_sequence(
        exponents, "exponents", minimum=0, maximum=FIELD_ORDER - 2
    )
    if not checked_exps:
        raise ValueError("exponents must be nonempty")
    return tuple(build_monomial_vector(exp, degree=degree) for exp in checked_exps)


def _validate_matrix_over_field(
    rows: object,
    name: str,
    expected_cols: Optional[int] = None,
) -> Tuple[Tuple[int, ...], ...]:
    raw_rows = validate_sequence(rows, name)
    if not raw_rows:
        raise ValueError(f"{name} must be nonempty")
    parsed: List[Tuple[int, ...]] = []
    width = expected_cols
    for idx, row in enumerate(raw_rows):
        parsed_row = validate_int_sequence(
            row, f"{name}[{idx}]", minimum=0, maximum=FIELD_ORDER - 1
        )
        if width is None:
            if not parsed_row:
                raise ValueError(f"{name}[{idx}] must be nonempty")
            width = len(parsed_row)
        elif len(parsed_row) != width:
            raise ValueError(f"{name}[{idx}] has length {len(parsed_row)}, expected {width}")
        parsed.append(parsed_row)
    return tuple(parsed)


def rref_field_nine(
    rows: Sequence[Sequence[int]],
) -> Tuple[Tuple[Tuple[int, ...], ...], Tuple[int, ...]]:
    """Compute exact reduced row echelon form over F_9, returning (rref_rows, pivot_cols)."""
    parsed = _validate_matrix_over_field(rows, "rows")
    num_rows = len(parsed)
    num_cols = len(parsed[0])
    work = [list(row) for row in parsed]
    mul_table = FIELD_NINE.mul_table
    sub_table = FIELD_NINE.sub_table
    inv_table = FIELD_NINE.inv_table

    pivot_row = 0
    pivot_cols: List[int] = []
    for col_idx in range(num_cols):
        if pivot_row >= num_rows:
            break
        found_row = -1
        for cand_row in range(pivot_row, num_rows):
            if work[cand_row][col_idx] != 0:
                found_row = cand_row
                break
        if found_row == -1:
            continue
        if found_row != pivot_row:
            work[pivot_row], work[found_row] = work[found_row], work[pivot_row]
        inv_pivot = inv_table[work[pivot_row][col_idx]]
        if inv_pivot != FIELD_NINE.ONE:
            row_ref = work[pivot_row]
            for inner_col in range(col_idx, num_cols):
                row_ref[inner_col] = mul_table[row_ref[inner_col]][inv_pivot]
        piv_ref = work[pivot_row]
        for other_row in range(num_rows):
            if other_row == pivot_row:
                continue
            factor = work[other_row][col_idx]
            if factor == 0:
                continue
            other_ref = work[other_row]
            for inner_col in range(col_idx, num_cols):
                other_ref[inner_col] = sub_table[other_ref[inner_col]][
                    mul_table[factor][piv_ref[inner_col]]
                ]
        pivot_cols.append(col_idx)
        pivot_row += 1

    nonzero_rows = tuple(tuple(work[idx]) for idx in range(len(pivot_cols)))
    return (nonzero_rows, tuple(pivot_cols))


def vector_in_row_span(
    vector: Sequence[int],
    rref_rows: Sequence[Sequence[int]],
    pivot_cols: Sequence[int],
) -> bool:
    """Return True iff vector lies in the F_9 row span represented by (rref_rows, pivot_cols)."""
    raw_rref = validate_sequence(rref_rows, "rref_rows")
    if not raw_rref:
        parsed_pivots = validate_int_sequence(pivot_cols, "pivot_cols", exact_length=0)
        parsed_vec = validate_int_sequence(
            vector, "vector", minimum=0, maximum=FIELD_ORDER - 1
        )
        if not parsed_vec:
            raise ValueError("vector must be nonempty")
        return all(entry == FIELD_NINE.ZERO for entry in parsed_vec)
    parsed_rref = _validate_matrix_over_field(raw_rref, "rref_rows")
    width = len(parsed_rref[0])
    parsed_vec = validate_int_sequence(
        vector, "vector", minimum=0, maximum=FIELD_ORDER - 1, exact_length=width
    )
    parsed_pivots = validate_int_sequence(
        pivot_cols,
        "pivot_cols",
        minimum=0,
        maximum=width - 1,
        exact_length=len(parsed_rref),
    )
    if len(set(parsed_pivots)) != len(parsed_pivots):
        raise ValueError("pivot_cols must not contain duplicate columns")
    for row_idx, row in enumerate(parsed_rref):
        for piv_idx, pivot_col in enumerate(parsed_pivots):
            expected_entry = FIELD_NINE.ONE if row_idx == piv_idx else FIELD_NINE.ZERO
            if row[pivot_col] != expected_entry:
                raise ValueError(
                    f"rref_rows fails RREF pivot invariant at row {row_idx}, col {pivot_col}"
                )
    mul_table = FIELD_NINE.mul_table
    sub_table = FIELD_NINE.sub_table
    residual = list(parsed_vec)
    for row, pivot_col in zip(parsed_rref, parsed_pivots):
        coeff = residual[pivot_col]
        if coeff == 0:
            continue
        for col_idx in range(width):
            residual[col_idx] = sub_table[residual[col_idx]][mul_table[coeff][row[col_idx]]]
    return all(entry == 0 for entry in residual)


def dot_product_field_nine(left_vec: Sequence[int], right_vec: Sequence[int]) -> int:
    """Return the exact Euclidean inner product of two equal-length F_9 vectors."""
    left_parsed = validate_int_sequence(
        left_vec, "left_vec", minimum=0, maximum=FIELD_ORDER - 1
    )
    right_parsed = validate_int_sequence(
        right_vec,
        "right_vec",
        minimum=0,
        maximum=FIELD_ORDER - 1,
        exact_length=len(left_parsed),
    )
    add_table = FIELD_NINE.add_table
    mul_table = FIELD_NINE.mul_table
    acc = FIELD_NINE.ZERO
    for left_val, right_val in zip(left_parsed, right_parsed):
        acc = add_table[acc][mul_table[left_val][right_val]]
    return acc


def validate_gl_matrix(matrix: Sequence[Sequence[int]]) -> Tuple[Tuple[int, int], Tuple[int, int], int]:
    """Validate an invertible 2x2 matrix over F_9 and return ((a, b), (c, d), det)."""
    parsed = _validate_matrix_over_field(matrix, "matrix", expected_cols=2)
    if len(parsed) != 2:
        raise ValueError(f"matrix must be 2x2, got {len(parsed)} rows")
    entry_a, entry_b = parsed[0]
    entry_c, entry_d = parsed[1]
    det = FIELD_NINE.sub(
        FIELD_NINE.mul(entry_a, entry_d),
        FIELD_NINE.mul(entry_b, entry_c),
    )
    if det == FIELD_NINE.ZERO:
        raise ValueError("matrix must be invertible over F_9 (determinant is 0)")
    return ((entry_a, entry_b), (entry_c, entry_d), det)


def matmul_gl(
    left_mat: Sequence[Sequence[int]],
    right_mat: Sequence[Sequence[int]],
) -> Tuple[Tuple[int, int], Tuple[int, int]]:
    """Multiply two invertible 2x2 matrices over F_9."""
    (la, lb), (lc, ld), _ = validate_gl_matrix(left_mat)
    (ra, rb), (rc, rd), _ = validate_gl_matrix(right_mat)
    add_t = FIELD_NINE.add_table
    mul_t = FIELD_NINE.mul_table
    top_left = add_t[mul_t[la][ra]][mul_t[lb][rc]]
    top_right = add_t[mul_t[la][rb]][mul_t[lb][rd]]
    bot_left = add_t[mul_t[lc][ra]][mul_t[ld][rc]]
    bot_right = add_t[mul_t[lc][rb]][mul_t[ld][rd]]
    return ((top_left, top_right), (bot_left, bot_right))


def apply_gl_action(
    matrix: Sequence[Sequence[int]],
    vector: Sequence[int],
    degree: int = DEFAULT_DEGREE,
) -> Tuple[int, ...]:
    """Apply the det^(degree/2)-twisted left GL(2, 9) action to vector on P^1(F_9).

    Viewing vector as the homogeneous degree-d function F on F_9^2 \\ {0}
    with F(x, 1) = vector[x] and F(1, 0) = vector[inf], we compute
        (g . F)(X, Y) = (det g)^(d/2) * F(g^(-1) (X, Y)).
    For even d, every scalar matrix lambda*I acts trivially, so this defines
    an exact monomial representation of PGL(2, 9).
    """
    (entry_a, entry_b), (entry_c, entry_d), det = validate_gl_matrix(matrix)
    parsed_vec = validate_int_sequence(
        vector, "vector", minimum=0, maximum=FIELD_ORDER - 1, exact_length=LINE_LENGTH
    )
    checked_deg = validate_int(degree, "degree", minimum=0, maximum=FIELD_ORDER - 2)
    if checked_deg % 2 != 0:
        raise ValueError(f"degree must be even for PGL(2, 9) descent, got {checked_deg}")
    half_deg = checked_deg // 2

    inv_det = FIELD_NINE.inv(det)
    # g^(-1) = inv_det * [[d, -b], [-c, a]]
    inv_a = FIELD_NINE.mul(inv_det, entry_d)
    inv_b = FIELD_NINE.mul(inv_det, FIELD_NINE.neg(entry_b))
    inv_c = FIELD_NINE.mul(inv_det, FIELD_NINE.neg(entry_c))
    inv_d = FIELD_NINE.mul(inv_det, entry_a)
    det_twist = FIELD_NINE.power(det, half_deg)

    add_t = FIELD_NINE.add_table
    mul_t = FIELD_NINE.mul_table

    def eval_homogeneous(coord_x: int, coord_y: int) -> int:
        if coord_y != FIELD_NINE.ZERO:
            ratio = FIELD_NINE.div(coord_x, coord_y)
            scale = FIELD_NINE.power(coord_y, checked_deg)
            return mul_t[scale][parsed_vec[ratio]]
        scale = FIELD_NINE.power(coord_x, checked_deg)
        return mul_t[scale][parsed_vec[INFINITY_INDEX]]

    out: List[int] = []
    for point in range(FIELD_ORDER):
        mapped_x = add_t[mul_t[inv_a][point]][inv_b]
        mapped_y = add_t[mul_t[inv_c][point]][inv_d]
        out.append(mul_t[det_twist][eval_homogeneous(mapped_x, mapped_y)])
    inf_x = inv_a
    inf_y = inv_c
    out.append(mul_t[det_twist][eval_homogeneous(inf_x, inf_y)])
    return tuple(out)


def apply_gl_point_permutation(matrix: Sequence[Sequence[int]]) -> Tuple[int, ...]:
    """Return the permutation of P^1(F_9) induced by left Möbius action g(X:Y)."""
    (entry_a, entry_b), (entry_c, entry_d), _ = validate_gl_matrix(matrix)
    add_t = FIELD_NINE.add_table
    mul_t = FIELD_NINE.mul_table
    perm: List[int] = []
    for point in range(FIELD_ORDER):
        num = add_t[mul_t[entry_a][point]][entry_b]
        den = add_t[mul_t[entry_c][point]][entry_d]
        perm.append(INFINITY_INDEX if den == FIELD_NINE.ZERO else FIELD_NINE.div(num, den))
    perm.append(INFINITY_INDEX if entry_c == FIELD_NINE.ZERO else FIELD_NINE.div(entry_a, entry_c))
    return tuple(perm)


def apply_frobenius_vector(vector: Sequence[int]) -> Tuple[int, ...]:
    """Apply entrywise Frobenius x -> x^3 to an F_9 vector."""
    parsed_vec = validate_int_sequence(
        vector, "vector", minimum=0, maximum=FIELD_ORDER - 1
    )
    frob_t = FIELD_NINE.frob_table
    return tuple(frob_t[entry] for entry in parsed_vec)


@dataclass(frozen=True)
class GroupStructureReport:
    code_dim: int
    dual_dim: int
    orthogonal_pairs_checked: int
    scalar_matrices_checked: int
    generators_checked: int
    pgl_group_order: int
    baer_orbit_size: int
    nonbaer_orbit_size: int
    frobenius_preserves_exponents: bool
    frobenius_preserves_codes: bool


def verify_linear_and_group_structure() -> GroupStructureReport:
    """Verify F_9 axioms, C_9 / C_9^perp duality, PGL(2, 9) invariance, and Frobenius symmetry."""
    FIELD_NINE.verify_axioms()

    code_basis = build_monomial_basis(CODE_EXPONENTS, degree=DEFAULT_DEGREE)
    dual_basis = build_monomial_basis(DUAL_EXPONENTS, degree=DEFAULT_DEGREE)

    code_rref, code_pivots = rref_field_nine(code_basis)
    dual_rref, dual_pivots = rref_field_nine(dual_basis)
    if len(code_pivots) != len(CODE_EXPONENTS):
        raise ValueError(f"Expected dim(C_9) = 6, got {len(code_pivots)}")
    if len(dual_pivots) != len(DUAL_EXPONENTS):
        raise ValueError(f"Expected dim(C_9^perp) = 4, got {len(dual_pivots)}")

    # Exact orthogonality of every basis pair (6 * 4 = 24 pairs).
    orthogonal_pairs = 0
    for code_vec in code_basis:
        for dual_vec in dual_basis:
            if dot_product_field_nine(code_vec, dual_vec) != FIELD_NINE.ZERO:
                raise ValueError("C_9 and C_9^perp failed orthogonality")
            orthogonal_pairs += 1

    # Verify triviality on all 8 scalar matrices lambda*I.
    scalar_count = 0
    for lam in range(1, FIELD_ORDER):
        scalar_mat = ((lam, 0), (0, lam))
        for basis_vec in code_basis:
            if apply_gl_action(scalar_mat, basis_vec) != basis_vec:
                raise ValueError(f"Scalar matrix {lam}*I failed to act trivially on C_9")
        scalar_count += 1

    # Assemble all generators of GL(2, 9): diag(alpha, 1), u_lambda, and w.
    generators: List[Tuple[Tuple[int, int], Tuple[int, int]]] = []
    for alpha in range(1, FIELD_ORDER):
        generators.append(((alpha, 0), (0, 1)))
    for shift in range(FIELD_ORDER):
        generators.append(((1, shift), (0, 1)))
    swap_mat = ((0, 1), (1, 0))
    generators.append(swap_mat)

    for gen in generators:
        for basis_vec in code_basis:
            image = apply_gl_action(gen, basis_vec)
            if not vector_in_row_span(image, code_rref, code_pivots):
                raise ValueError(f"C_9 not invariant under generator {gen}")
        for basis_vec in dual_basis:
            image = apply_gl_action(gen, basis_vec)
            if not vector_in_row_span(image, dual_rref, dual_pivots):
                raise ValueError(f"C_9^perp not invariant under generator {gen}")

    # Verify left group-action law on representative generator pairs.
    rep_gens = (
        ((FIELD_NINE.PRIMITIVE, 0), (0, 1)),
        ((1, 1), (0, 1)),
        ((1, FIELD_NINE.IMAG), (0, 1)),
        swap_mat,
    )
    for left_gen in rep_gens:
        for right_gen in rep_gens:
            prod_gen = matmul_gl(left_gen, right_gen)
            for basis_vec in code_basis:
                composed = apply_gl_action(left_gen, apply_gl_action(right_gen, basis_vec))
                direct = apply_gl_action(prod_gen, basis_vec)
                if composed != direct:
                    raise ValueError("GL(2, 9) left action failed homomorphism axiom")

    # Generate the full PGL(2, 9) permutation group on P^1(F_9) and verify its 2 quad orbits.
    gen_perms = tuple(apply_gl_point_permutation(gen) for gen in rep_gens)
    identity_perm = tuple(range(LINE_LENGTH))
    group_perms: Set[Tuple[int, ...]] = {identity_perm}
    queue = deque([identity_perm])
    while queue:
        cur_perm = queue.popleft()
        for g_perm in gen_perms:
            next_perm = tuple(g_perm[idx] for idx in cur_perm)
            if next_perm not in group_perms:
                group_perms.add(next_perm)
                queue.append(next_perm)
    if len(group_perms) != 720:
        raise ValueError(f"Expected |PGL(2, 9)| = 720, got {len(group_perms)}")

    baer_orbit = {tuple(sorted(perm[idx] for idx in BAER_QUAD)) for perm in group_perms}
    nonbaer_orbit = {tuple(sorted(perm[idx] for idx in NONBAER_QUAD)) for perm in group_perms}
    if len(baer_orbit) != 30 or len(nonbaer_orbit) != 180 or (baer_orbit & nonbaer_orbit):
        raise ValueError("Expected PGL(2, 9) quad orbits of sizes 30 (Baer) and 180 (non-Baer)")
    if len(baer_orbit) + len(nonbaer_orbit) != math.comb(LINE_LENGTH, 4):
        raise ValueError("Baer and non-Baer orbits failed to partition all 4-subsets")

    # Verify Frobenius-twist self-equivalence combinatorially and algebraically.
    code_frob_exps = frozenset((3 * exp) % (FIELD_ORDER - 1) for exp in CODE_EXPONENTS)
    dual_frob_exps = frozenset((3 * exp) % (FIELD_ORDER - 1) for exp in DUAL_EXPONENTS)
    frob_exp_ok = code_frob_exps == frozenset(CODE_EXPONENTS) and dual_frob_exps == frozenset(
        DUAL_EXPONENTS
    )
    if not frob_exp_ok:
        raise ValueError("Frobenius map a -> 3a mod 8 failed to preserve exponent sets")

    for exp in range(FIELD_ORDER - 1):
        base_vec = build_monomial_vector(exp, degree=DEFAULT_DEGREE)
        target_vec = build_monomial_vector((3 * exp) % (FIELD_ORDER - 1), degree=DEFAULT_DEGREE)
        if apply_frobenius_vector(base_vec) != target_vec:
            raise ValueError(f"Entrywise Frobenius failed m_{exp} -> m_{(3 * exp) % 8}")

    frob_codes_ok = all(
        vector_in_row_span(apply_frobenius_vector(vec), code_rref, code_pivots)
        for vec in code_basis
    ) and all(
        vector_in_row_span(apply_frobenius_vector(vec), dual_rref, dual_pivots)
        for vec in dual_basis
    )
    if not frob_codes_ok:
        raise ValueError("Entrywise Frobenius failed to preserve C_9 and C_9^perp")

    return GroupStructureReport(
        code_dim=len(code_pivots),
        dual_dim=len(dual_pivots),
        orthogonal_pairs_checked=orthogonal_pairs,
        scalar_matrices_checked=scalar_count,
        generators_checked=len(generators),
        pgl_group_order=len(group_perms),
        baer_orbit_size=len(baer_orbit),
        nonbaer_orbit_size=len(nonbaer_orbit),
        frobenius_preserves_exponents=frob_exp_ok,
        frobenius_preserves_codes=frob_codes_ok,
    )


@dataclass(frozen=True)
class CodeWeightReport:
    dimension: int
    projective_count: int
    min_distance: int
    codeword_counts_by_weight: Dict[int, int]
    support_counts_by_weight: Dict[int, int]
    supports_by_weight: Dict[int, FrozenSet[int]]


def enumerate_projective_code(basis: Sequence[Sequence[int]]) -> CodeWeightReport:
    """Exhaustively enumerate all projective nonzero codewords of an F_9 linear code of length 10."""
    parsed_basis = _validate_matrix_over_field(basis, "basis", expected_cols=LINE_LENGTH)
    rref_rows, pivot_cols = rref_field_nine(parsed_basis)
    dim = len(pivot_cols)
    if dim != len(parsed_basis):
        raise ValueError(
            f"basis rows must be linearly independent (got {len(parsed_basis)} rows, rank {dim})"
        )

    add_t = FIELD_NINE.add_table
    mul_t = FIELD_NINE.mul_table

    # Precompute scalar multiples for every basis vector.
    scaled_basis: Tuple[Tuple[Tuple[int, ...], ...], ...] = tuple(
        tuple(tuple(mul_t[scalar][entry] for entry in row) for scalar in range(FIELD_ORDER))
        for row in parsed_basis
    )

    codeword_counts: List[int] = [0] * (LINE_LENGTH + 1)
    supports_by_wt: List[Set[int]] = [set() for _ in range(LINE_LENGTH + 1)]
    bit_count_table = tuple(mask.bit_count() for mask in range(1 << LINE_LENGTH))
    total_projective = 0

    def record_vector(vec: Tuple[int, ...]) -> None:
        nonlocal total_projective
        mask = 0
        for pos, val in enumerate(vec):
            if val:
                mask |= 1 << pos
        weight = bit_count_table[mask]
        codeword_counts[weight] += 1
        supports_by_wt[weight].add(mask)
        total_projective += 1

    # Enumerate projective lines by leading nonzero coefficient position = 1.
    for lead_idx in range(dim):
        remaining_count = dim - 1 - lead_idx
        if remaining_count == 0:
            record_vector(parsed_basis[lead_idx])
            continue

        # Collect all partial sums over intermediate rows lead_idx + 1 .. dim - 2.
        partials: List[Tuple[int, ...]] = [parsed_basis[lead_idx]]
        for row_idx in range(lead_idx + 1, dim - 1):
            row_multiples = scaled_basis[row_idx]
            next_partials: List[Tuple[int, ...]] = []
            for base_vec in partials:
                p_zero, p_one, p_two, p_imag, p_oi, p_ti, p_twoi, p_otwoi, p_ttwoi, p_inf = (
                    base_vec
                )
                a_zero = add_t[p_zero]
                a_one = add_t[p_one]
                a_two = add_t[p_two]
                a_imag = add_t[p_imag]
                a_oi = add_t[p_oi]
                a_ti = add_t[p_ti]
                a_twoi = add_t[p_twoi]
                a_otwoi = add_t[p_otwoi]
                a_ttwoi = add_t[p_ttwoi]
                a_inf = add_t[p_inf]
                for add_vec in row_multiples:
                    next_partials.append(
                        (
                            a_zero[add_vec[0]],
                            a_one[add_vec[1]],
                            a_two[add_vec[2]],
                            a_imag[add_vec[3]],
                            a_oi[add_vec[4]],
                            a_ti[add_vec[5]],
                            a_twoi[add_vec[6]],
                            a_otwoi[add_vec[7]],
                            a_ttwoi[add_vec[8]],
                            a_inf[add_vec[9]],
                        )
                    )
            partials = next_partials

        # Innermost loop over the final basis row.
        last_multiples = scaled_basis[dim - 1]
        for base_vec in partials:
            p_zero, p_one, p_two, p_imag, p_oi, p_ti, p_twoi, p_otwoi, p_ttwoi, p_inf = base_vec
            a_zero = add_t[p_zero]
            a_one = add_t[p_one]
            a_two = add_t[p_two]
            a_imag = add_t[p_imag]
            a_oi = add_t[p_oi]
            a_ti = add_t[p_ti]
            a_twoi = add_t[p_twoi]
            a_otwoi = add_t[p_otwoi]
            a_ttwoi = add_t[p_ttwoi]
            a_inf = add_t[p_inf]
            for add_vec in last_multiples:
                mask = 0
                if a_zero[add_vec[0]]:
                    mask |= 1
                if a_one[add_vec[1]]:
                    mask |= 2
                if a_two[add_vec[2]]:
                    mask |= 4
                if a_imag[add_vec[3]]:
                    mask |= 8
                if a_oi[add_vec[4]]:
                    mask |= 16
                if a_ti[add_vec[5]]:
                    mask |= 32
                if a_twoi[add_vec[6]]:
                    mask |= 64
                if a_otwoi[add_vec[7]]:
                    mask |= 128
                if a_ttwoi[add_vec[8]]:
                    mask |= 256
                if a_inf[add_vec[9]]:
                    mask |= 512
                weight = bit_count_table[mask]
                codeword_counts[weight] += 1
                supports_by_wt[weight].add(mask)
                total_projective += 1

    expected_projective = (FIELD_ORDER**dim - 1) // (FIELD_ORDER - 1)
    if total_projective != expected_projective:
        raise ValueError(
            f"Enumerated {total_projective} projective codewords, expected {expected_projective}"
        )
    if codeword_counts[0] != 0:
        raise ValueError("Zero codeword appeared during nonzero projective enumeration")

    nonzero_codeword_counts = {
        wt: count for wt, count in enumerate(codeword_counts) if count > 0
    }
    nonzero_support_counts = {
        wt: len(masks) for wt, masks in enumerate(supports_by_wt) if masks
    }
    frozen_supports = {
        wt: frozenset(masks) for wt, masks in enumerate(supports_by_wt) if masks
    }
    min_distance = min(nonzero_codeword_counts)

    return CodeWeightReport(
        dimension=dim,
        projective_count=total_projective,
        min_distance=min_distance,
        codeword_counts_by_weight=nonzero_codeword_counts,
        support_counts_by_weight=nonzero_support_counts,
        supports_by_weight=frozen_supports,
    )


def subset_to_mask(indices: Sequence[int]) -> int:
    """Convert a sequence of distinct coordinates in 0..9 into a 10-bit integer mask."""
    parsed = validate_int_sequence(indices, "indices", minimum=0, maximum=LINE_LENGTH - 1)
    if len(set(parsed)) != len(parsed):
        raise ValueError("indices must not contain duplicates")
    mask = 0
    for idx in parsed:
        mask |= 1 << idx
    return mask


def mask_to_indices(mask: int) -> Tuple[int, ...]:
    """Convert a 10-bit mask into a sorted tuple of coordinate indices."""
    checked = validate_int(mask, "mask", minimum=0, maximum=(1 << LINE_LENGTH) - 1)
    return tuple(idx for idx in range(LINE_LENGTH) if (checked >> idx) & 1)


def _validate_mask_set(support_masks: object, name: str) -> Tuple[int, ...]:
    if not isinstance(support_masks, (frozenset, set)):
        raise ValueError(f"{name} must be a set or frozenset of bitmasks")
    try:
        raw_masks = tuple(support_masks)
    except (TypeError, NotImplementedError) as exc:
        raise ValueError(f"{name} could not be iterated") from exc
    return tuple(
        validate_int(mask, f"{name}[{idx}]", minimum=0, maximum=(1 << LINE_LENGTH) - 1)
        for idx, mask in enumerate(raw_masks)
    )


def count_subset_incidences(support_masks: FrozenSet[int], subset: Sequence[int]) -> int:
    """Count how many support masks contain every coordinate of subset."""
    validated_masks = _validate_mask_set(support_masks, "support_masks")
    target_mask = subset_to_mask(subset)
    return sum(1 for mask in validated_masks if (mask & target_mask) == target_mask)


def check_three_design(support_masks: FrozenSet[int], block_size: int) -> Tuple[bool, int]:
    """Exhaustively check whether support_masks forms a 3-(10, block_size, lambda) design."""
    validated_masks = _validate_mask_set(support_masks, "support_masks")
    checked_size = validate_int(block_size, "block_size", minimum=3, maximum=LINE_LENGTH)
    for mask in validated_masks:
        if mask.bit_count() != checked_size:
            raise ValueError(f"Support mask {mask} does not have weight {checked_size}")
    incidences: Set[int] = set()
    for triple in itertools.combinations(range(LINE_LENGTH), 3):
        triple_mask = (1 << triple[0]) | (1 << triple[1]) | (1 << triple[2])
        count = sum(1 for mask in validated_masks if (mask & triple_mask) == triple_mask)
        incidences.add(count)
    if len(incidences) == 1:
        return (True, next(iter(incidences)))
    return (False, -1)


def _validate_code_weight_report(
    report: object,
    name: str,
    field_order: int,
    length: int,
) -> Tuple[int, List[int]]:
    if type(report) is not CodeWeightReport:
        raise ValueError(f"{name} must be a CodeWeightReport instance")
    dim = validate_int(report.dimension, f"{name}.dimension", minimum=0, maximum=length)
    proj_count = validate_int(report.projective_count, f"{name}.projective_count", minimum=0)
    expected_proj = 0 if dim == 0 else (field_order**dim - 1) // (field_order - 1)
    if proj_count != expected_proj:
        raise ValueError(
            f"{name}.projective_count must equal {expected_proj} for dimension {dim}, got {proj_count}"
        )
    min_dist = validate_int(report.min_distance, f"{name}.min_distance", minimum=0, maximum=length)
    if dim == 0 and min_dist != 0:
        raise ValueError(f"{name}.min_distance must be 0 for dimension 0, got {min_dist}")
    if dim > 0 and min_dist < 1:
        raise ValueError(f"{name}.min_distance must be >= 1 for positive dimension, got {min_dist}")

    if type(report.codeword_counts_by_weight) is not dict:
        raise ValueError(f"{name}.codeword_counts_by_weight must be a dict")
    if type(report.support_counts_by_weight) is not dict:
        raise ValueError(f"{name}.support_counts_by_weight must be a dict")
    if type(report.supports_by_weight) is not dict:
        raise ValueError(f"{name}.supports_by_weight must be a dict")

    full_counts = [0] * (length + 1)
    full_counts[0] = 1
    total_proj = 0
    nonzero_weights: Set[int] = set()
    for wt, count in report.codeword_counts_by_weight.items():
        wt_checked = validate_int(wt, f"{name}.codeword_counts_by_weight key", minimum=1, maximum=length)
        count_checked = validate_int(
            count, f"{name}.codeword_counts_by_weight[{wt_checked}]", minimum=0
        )
        if count_checked > 0:
            nonzero_weights.add(wt_checked)
        total_proj += count_checked
        full_counts[wt_checked] = (field_order - 1) * count_checked

    if total_proj != proj_count:
        raise ValueError(
            f"{name}.codeword_counts_by_weight sums to {total_proj}, expected {proj_count}"
        )
    if nonzero_weights:
        if min(nonzero_weights) != min_dist:
            raise ValueError(
                f"{name}.min_distance is {min_dist}, expected {min(nonzero_weights)}"
            )
    elif min_dist != 0:
        raise ValueError(f"{name}.min_distance must be 0 when there are no nonzero codewords")

    support_count_map: Dict[int, int] = {}
    for wt, s_count in report.support_counts_by_weight.items():
        wt_checked = validate_int(wt, f"{name}.support_counts_by_weight key", minimum=1, maximum=length)
        sc_checked = validate_int(
            s_count, f"{name}.support_counts_by_weight[{wt_checked}]", minimum=0
        )
        support_count_map[wt_checked] = sc_checked

    supports_map: Dict[int, Tuple[int, ...]] = {}
    max_mask = (1 << length) - 1
    for wt, raw_masks in report.supports_by_weight.items():
        wt_checked = validate_int(wt, f"{name}.supports_by_weight key", minimum=1, maximum=length)
        if type(raw_masks) not in (frozenset, set):
            raise ValueError(f"{name}.supports_by_weight[{wt_checked}] must be a set or frozenset")
        validated_masks = tuple(
            validate_int(
                mask,
                f"{name}.supports_by_weight[{wt_checked}][{idx}]",
                minimum=0,
                maximum=max_mask,
            )
            for idx, mask in enumerate(raw_masks)
        )
        for mask in validated_masks:
            if mask.bit_count() != wt_checked:
                raise ValueError(
                    f"{name}.supports_by_weight[{wt_checked}] contains mask {mask} of weight {mask.bit_count()}"
                )
        supports_map[wt_checked] = validated_masks

    if set(support_count_map.keys()) != nonzero_weights or set(supports_map.keys()) != nonzero_weights:
        raise ValueError(f"{name} support maps do not match nonzero codeword weights")
    for wt in nonzero_weights:
        code_c = report.codeword_counts_by_weight[wt]
        if support_count_map[wt] != len(supports_map[wt]):
            raise ValueError(f"{name} support count mismatch at weight {wt}")
        if support_count_map[wt] < 1 or support_count_map[wt] > code_c:
            raise ValueError(f"{name} support count out of range at weight {wt}")
        if wt == min_dist and support_count_map[wt] != code_c:
            raise ValueError(
                f"{name} minimum-weight support count ({support_count_map[wt]}) "
                f"must equal projective codeword count ({code_c})"
            )

    return (dim, full_counts)


def verify_macwilliams_identity(
    code_report: CodeWeightReport,
    dual_report: CodeWeightReport,
    field_order: int = FIELD_ORDER,
    length: int = LINE_LENGTH,
) -> bool:
    """Verify the exact integer MacWilliams identity between two dual linear codes."""
    q_val = validate_int(field_order, "field_order", minimum=2)
    n_val = validate_int(length, "length", minimum=1)
    code_dim, full_code = _validate_code_weight_report(code_report, "code_report", q_val, n_val)
    dual_dim, full_dual = _validate_code_weight_report(dual_report, "dual_report", q_val, n_val)
    if code_dim + dual_dim != n_val:
        raise ValueError("Dual dimensions do not sum to code length")

    scale = q_val**code_dim
    for dual_wt in range(n_val + 1):
        rhs = 0
        for code_wt in range(n_val + 1):
            count_val = full_code[code_wt]
            if count_val == 0:
                continue
            krawtchouk = 0
            for idx in range(dual_wt + 1):
                if idx > code_wt or (dual_wt - idx) > (n_val - code_wt):
                    continue
                term = (
                    ((q_val - 1) ** (dual_wt - idx))
                    * math.comb(code_wt, idx)
                    * math.comb(n_val - code_wt, dual_wt - idx)
                )
                krawtchouk += -term if (idx % 2 == 1) else term
            rhs += count_val * krawtchouk
        if scale * full_dual[dual_wt] != rhs:
            return False
    return True


@dataclass(frozen=True)
class WeightFiveWitness:
    exponents: Tuple[int, ...]
    coefficients: Tuple[int, ...]
    codeword: Tuple[int, ...]
    support_indices: Tuple[int, ...]
    support_labels: Tuple[str, ...]


def find_weight_five_witness(
    exponents: Sequence[int] = CODE_EXPONENTS,
    target_quad: Sequence[int] = NONBAER_QUAD,
) -> WeightFiveWitness:
    """Find an explicit projective weight-5 codeword in the F_9 monomial code spanned by exponents (defaulting to C_9) whose support contains target_quad."""
    checked_exps = validate_int_sequence(
        exponents, "exponents", minimum=0, maximum=FIELD_ORDER - 2
    )
    if not checked_exps:
        raise ValueError("exponents must be nonempty")
    if len(set(checked_exps)) != len(checked_exps):
        raise ValueError("exponents must not contain duplicates")
    basis = build_monomial_basis(checked_exps, degree=DEFAULT_DEGREE)
    target_mask = subset_to_mask(target_quad)
    if target_mask.bit_count() != 4:
        raise ValueError("target_quad must contain 4 distinct points of P^1(F_9)")

    dim = len(basis)
    add_t = FIELD_NINE.add_table
    mul_t = FIELD_NINE.mul_table

    # Search projective coefficient tuples in canonical order for a weight-5 witness.
    for lead_idx in range(dim):
        tail_ranges = [range(FIELD_ORDER) for _ in range(dim - 1 - lead_idx)]
        for tail_coeffs in itertools.product(*tail_ranges):
            coeffs = (0,) * lead_idx + (FIELD_NINE.ONE,) + tail_coeffs
            vec: List[int] = [FIELD_NINE.ZERO] * LINE_LENGTH
            for coeff, basis_vec in zip(coeffs, basis):
                if coeff == 0:
                    continue
                for pos in range(LINE_LENGTH):
                    vec[pos] = add_t[vec[pos]][mul_t[coeff][basis_vec[pos]]]
            mask = 0
            for pos, val in enumerate(vec):
                if val:
                    mask |= 1 << pos
            if mask.bit_count() == 5 and (mask & target_mask) == target_mask:
                support_indices = mask_to_indices(mask)
                return WeightFiveWitness(
                    exponents=checked_exps,
                    coefficients=coeffs,
                    codeword=tuple(vec),
                    support_indices=support_indices,
                    support_labels=tuple(POINT_LABELS[idx] for idx in support_indices),
                )
    raise ValueError("No weight-5 codeword found containing target_quad")


@dataclass(frozen=True)
class DesignRefutationReport:
    code_report: CodeWeightReport
    dual_report: CodeWeightReport
    is_near_mds: bool
    code_weight_four_baer: int
    code_weight_four_nonbaer: int
    code_weight_four_is_three_design: bool
    code_weight_four_three_design_lambda: int
    code_weight_five_baer: int
    code_weight_five_nonbaer: int
    code_weight_five_is_three_design: bool
    code_weight_five_three_design_lambda: int
    dual_weight_six_baer: int
    dual_weight_six_nonbaer: int
    dual_weight_six_is_three_design: bool
    dual_weight_six_three_design_lambda: int
    dual_weight_six_equals_baer_complements: bool
    weight_five_witness: WeightFiveWitness
    nontrivial_four_design_count: int


def verify_weight_shells_and_designs() -> DesignRefutationReport:
    """Enumerate all weight shells of C_9 and C_9^perp and refute all nontrivial 4-designs."""
    code_basis = build_monomial_basis(CODE_EXPONENTS, degree=DEFAULT_DEGREE)
    dual_basis = build_monomial_basis(DUAL_EXPONENTS, degree=DEFAULT_DEGREE)

    code_report = enumerate_projective_code(code_basis)
    dual_report = enumerate_projective_code(dual_basis)

    if code_report.projective_count != 66430:
        raise ValueError(f"Expected 66,430 projective codewords in C_9, got {code_report.projective_count}")
    if dual_report.projective_count != 820:
        raise ValueError(f"Expected 820 projective codewords in C_9^perp, got {dual_report.projective_count}")

    if code_report.support_counts_by_weight != EXPECTED_CODE_SHELL_SIZES:
        raise ValueError(
            f"C_9 support shells mismatch: got {code_report.support_counts_by_weight}"
        )
    if dual_report.support_counts_by_weight != EXPECTED_DUAL_SHELL_SIZES:
        raise ValueError(
            f"C_9^perp support shells mismatch: got {dual_report.support_counts_by_weight}"
        )
    if not verify_macwilliams_identity(code_report, dual_report):
        raise ValueError("MacWilliams identity failed between C_9 and C_9^perp")

    is_near_mds = (
        code_report.min_distance == LINE_LENGTH - code_report.dimension
        and dual_report.min_distance == code_report.dimension
        and 7 not in dual_report.support_counts_by_weight
    )
    if not is_near_mds:
        raise ValueError("C_9 and C_9^perp failed near-MDS parameter verification")

    # Verify completeness of every shell outside {4, 5} for C_9 and {6} for C_9^perp.
    for weight in range(6, LINE_LENGTH + 1):
        if code_report.support_counts_by_weight[weight] != math.comb(LINE_LENGTH, weight):
            raise ValueError(f"Expected complete C_9 shell at weight {weight}")
    for weight in range(8, LINE_LENGTH + 1):
        if dual_report.support_counts_by_weight[weight] != math.comb(LINE_LENGTH, weight):
            raise ValueError(f"Expected complete C_9^perp shell at weight {weight}")

    # Exact 4-set incidence splits and 3-design checks on every non-complete nonempty shell.
    code_wt_four_shells = code_report.supports_by_weight[4]
    code_wt_five_shells = code_report.supports_by_weight[5]
    dual_wt_six_shells = dual_report.supports_by_weight[6]

    c_four_baer = count_subset_incidences(code_wt_four_shells, BAER_QUAD)
    c_four_nonbaer = count_subset_incidences(code_wt_four_shells, NONBAER_QUAD)
    c_four_three_ok, c_four_three_lam = check_three_design(code_wt_four_shells, 4)

    c_five_baer = count_subset_incidences(code_wt_five_shells, BAER_QUAD)
    c_five_nonbaer = count_subset_incidences(code_wt_five_shells, NONBAER_QUAD)
    c_five_three_ok, c_five_three_lam = check_three_design(code_wt_five_shells, 5)

    d_six_baer = count_subset_incidences(dual_wt_six_shells, BAER_QUAD)
    d_six_nonbaer = count_subset_incidences(dual_wt_six_shells, NONBAER_QUAD)
    d_six_three_ok, d_six_three_lam = check_three_design(dual_wt_six_shells, 6)

    if (c_four_baer, c_four_nonbaer) != (1, 0):
        raise ValueError(f"Expected C_9 w=4 incidences (1, 0), got {(c_four_baer, c_four_nonbaer)}")
    if not c_four_three_ok or c_four_three_lam != 1:
        raise ValueError(f"Expected C_9 w=4 to be a 3-(10, 4, 1) design, got {(c_four_three_ok, c_four_three_lam)}")

    if (c_five_baer, c_five_nonbaer) != (0, 2):
        raise ValueError(f"Expected C_9 w=5 incidences (0, 2), got {(c_five_baer, c_five_nonbaer)}")
    if not c_five_three_ok or c_five_three_lam != 6:
        raise ValueError(f"Expected C_9 w=5 to be a 3-(10, 5, 6) design, got {(c_five_three_ok, c_five_three_lam)}")

    if (d_six_baer, d_six_nonbaer) != (3, 2):
        raise ValueError(f"Expected C_9^perp w=6 incidences (3, 2), got {(d_six_baer, d_six_nonbaer)}")
    if not d_six_three_ok or d_six_three_lam != 5:
        raise ValueError(f"Expected C_9^perp w=6 to be a 3-(10, 6, 5) design, got {(d_six_three_ok, d_six_three_lam)}")

    full_mask = (1 << LINE_LENGTH) - 1
    baer_complements = frozenset(full_mask ^ mask for mask in code_wt_four_shells)
    dual_six_is_complements = dual_wt_six_shells == baer_complements
    if not dual_six_is_complements:
        raise ValueError("Expected C_9^perp w=6 supports to equal Baer-subline complements")

    witness = find_weight_five_witness(CODE_EXPONENTS, NONBAER_QUAD)
    # Double-check witness independently against C_9^perp and weight/support claims.
    for dual_vec in dual_basis:
        if dot_product_field_nine(witness.codeword, dual_vec) != FIELD_NINE.ZERO:
            raise ValueError("Weight-5 witness failed orthogonality against C_9^perp")
    if len(witness.support_indices) != 5 or not set(NONBAER_QUAD).issubset(set(witness.support_indices)):
        raise ValueError("Weight-5 witness does not have weight 5 containing {0, 1, i, inf}")

    nontrivial_four_designs = 0
    for shell_report in (code_report, dual_report):
        for weight, masks in shell_report.supports_by_weight.items():
            if len(masks) == math.comb(LINE_LENGTH, weight):
                continue
            baer_hits = count_subset_incidences(masks, BAER_QUAD)
            nonbaer_hits = count_subset_incidences(masks, NONBAER_QUAD)
            if baer_hits == nonbaer_hits:
                nontrivial_four_designs += 1
    if nontrivial_four_designs != 0:
        raise ValueError(f"Unexpected nontrivial 4-design count: {nontrivial_four_designs}")

    return DesignRefutationReport(
        code_report=code_report,
        dual_report=dual_report,
        is_near_mds=is_near_mds,
        code_weight_four_baer=c_four_baer,
        code_weight_four_nonbaer=c_four_nonbaer,
        code_weight_four_is_three_design=c_four_three_ok,
        code_weight_four_three_design_lambda=c_four_three_lam,
        code_weight_five_baer=c_five_baer,
        code_weight_five_nonbaer=c_five_nonbaer,
        code_weight_five_is_three_design=c_five_three_ok,
        code_weight_five_three_design_lambda=c_five_three_lam,
        dual_weight_six_baer=d_six_baer,
        dual_weight_six_nonbaer=d_six_nonbaer,
        dual_weight_six_is_three_design=d_six_three_ok,
        dual_weight_six_three_design_lambda=d_six_three_lam,
        dual_weight_six_equals_baer_complements=dual_six_is_complements,
        weight_five_witness=witness,
        nontrivial_four_design_count=nontrivial_four_designs,
    )


@dataclass(frozen=True)
class VerificationSummary:
    classification: CombinatorialClassification
    group_structure: GroupStructureReport
    design_refutation: DesignRefutationReport


def verify_all(max_order: int = DEFAULT_MAX_ORDER) -> VerificationSummary:
    """Run all three independent verification pillars and validate every mathematical claim."""
    checked_max = validate_int(max_order, "max_order", minimum=9)
    classification = classify_odd_prime_powers(max_order=checked_max)
    expected_unique = ((9, 4, CODE_EXPONENTS),)
    if classification.valid_triples != expected_unique:
        raise ValueError(
            f"Expected unique valid triple {expected_unique}, got {classification.valid_triples}"
        )
    group_structure = verify_linear_and_group_structure()
    design_refutation = verify_weight_shells_and_designs()
    return VerificationSummary(
        classification=classification,
        group_structure=group_structure,
        design_refutation=design_refutation,
    )


def format_witness_expression(witness: WeightFiveWitness) -> str:
    """Format a validated weight-5 witness as an explicit polynomial combination over F_9."""
    if type(witness) is not WeightFiveWitness:
        raise ValueError("witness must be a WeightFiveWitness instance")
    exponents = validate_int_sequence(
        witness.exponents, "witness.exponents", minimum=0, maximum=FIELD_ORDER - 2
    )
    if not exponents:
        raise ValueError("witness.exponents must be nonempty")
    if len(set(exponents)) != len(exponents):
        raise ValueError("witness.exponents must not contain duplicates")
    coefficients = validate_int_sequence(
        witness.coefficients,
        "witness.coefficients",
        minimum=0,
        maximum=FIELD_ORDER - 1,
        exact_length=len(exponents),
    )
    codeword = validate_int_sequence(
        witness.codeword,
        "witness.codeword",
        minimum=0,
        maximum=FIELD_ORDER - 1,
        exact_length=LINE_LENGTH,
    )
    support_indices = validate_int_sequence(
        witness.support_indices,
        "witness.support_indices",
        minimum=0,
        maximum=LINE_LENGTH - 1,
        exact_length=5,
    )
    raw_labels = validate_sequence(witness.support_labels, "witness.support_labels")
    if len(raw_labels) != 5 or any(type(lbl) is not str for lbl in raw_labels):
        raise ValueError("witness.support_labels must be a 5-element sequence of strings")

    basis = build_monomial_basis(exponents, degree=DEFAULT_DEGREE)
    expected_vec = [FIELD_NINE.ZERO] * LINE_LENGTH
    for coeff, basis_vec in zip(coefficients, basis):
        if coeff == 0:
            continue
        for pos in range(LINE_LENGTH):
            expected_vec[pos] = FIELD_NINE.add_table[expected_vec[pos]][
                FIELD_NINE.mul_table[coeff][basis_vec[pos]]
            ]
    if tuple(expected_vec) != codeword:
        raise ValueError("witness.codeword does not match exponents and coefficients")
    actual_support = tuple(pos for pos, val in enumerate(codeword) if val != FIELD_NINE.ZERO)
    if actual_support != support_indices:
        raise ValueError("witness.support_indices does not match codeword support")
    expected_labels = tuple(POINT_LABELS[idx] for idx in actual_support)
    if tuple(raw_labels) != expected_labels:
        raise ValueError("witness.support_labels does not match support_indices")

    terms: List[str] = []
    for exp, coeff in zip(exponents, coefficients):
        if coeff == FIELD_NINE.ZERO:
            continue
        label = FIELD_NINE.format_element(coeff)
        if exp == 0:
            terms.append(label)
        elif coeff == FIELD_NINE.ONE:
            terms.append(f"m_{exp}")
        else:
            terms.append(f"({label})*m_{exp}")
    return " + ".join(terms)


def main() -> None:
    summary = verify_all()
    cls = summary.classification
    grp = summary.group_structure
    des = summary.design_refutation
    witness = des.weight_five_witness

    print("=== 1. Exhaustive base-p combinatorial classification ===")
    print(
        f"Checked all {cls.checked_prime_powers} odd prime powers q in "
        f"[{cls.min_order}, {cls.max_order}]."
    )
    print(f"Unique valid triple (q, d, S): {cls.valid_triples[0]}")
    print(
        "Obstructions verified: "
        f"q=7 d=2 (2<=_7 4: {cls.obstructions.prime_seven_two_fails_maximality}), "
        f"q=7 d=4 (4<=_7 5: {cls.obstructions.prime_seven_four_fails_maximality}), "
        f"q=9 d=2 (2<=_3 5: {cls.obstructions.nine_degree_two_fails_maximality}), "
        f"q=25 d=6 (c_6(2)={cls.obstructions.twentyfive_degree_six_missing_image} not in S), "
        f"q=27 d=4 (z_high={cls.obstructions.twentyseven_degree_four_high_fixed_point}, "
        f"|D(z_high) u D(4)|={cls.obstructions.twentyseven_degree_four_union_size} > 6)."
    )

    print("\n=== 2. Exact F_9 linear algebra, PGL(2, 9) invariance, and Frobenius symmetry ===")
    print(
        f"dim(C_9) = {grp.code_dim}, dim(C_9^perp) = {grp.dual_dim}, "
        f"orthogonal basis pairs checked = {grp.orthogonal_pairs_checked}."
    )
    print(
        f"Trivial on all {grp.scalar_matrices_checked} scalar matrices; "
        f"invariant under all {grp.generators_checked} GL(2, 9) generators; "
        f"|PGL(2, 9)| = {grp.pgl_group_order}."
    )
    print(
        f"4-subset orbits under PGL(2, 9): "
        f"{grp.baer_orbit_size} Baer + {grp.nonbaer_orbit_size} non-Baer = 210."
    )
    print(
        f"Frobenius self-equivalence (a -> 3a mod 8 and x -> x^3): "
        f"exponents={grp.frobenius_preserves_exponents}, codes={grp.frobenius_preserves_codes}."
    )

    print("\n=== 3. Complete weight-shell enumeration and 4-design refutation ===")
    print(
        f"C_9 projective nonzero codewords = {des.code_report.projective_count}, "
        f"min distance d = {des.code_report.min_distance}."
    )
    print(f"C_9 projective codeword weight distribution: {des.code_report.codeword_counts_by_weight}")
    print(f"C_9 support-shell sizes: {des.code_report.support_counts_by_weight}")
    print(
        f"C_9^perp projective nonzero codewords = {des.dual_report.projective_count}, "
        f"min distance d^perp = {des.dual_report.min_distance}."
    )
    print(
        f"C_9^perp projective codeword weight distribution: "
        f"{des.dual_report.codeword_counts_by_weight}"
    )
    print(f"C_9^perp support-shell sizes: {des.dual_report.support_counts_by_weight}")
    print(f"Both C_9 ([10, 6, 4]) and C_9^perp ([10, 4, 6]) are near-MDS: {des.is_near_mds}.")
    print(
        f"C_9 w=4 incidences (Baer vs non-Baer): "
        f"{des.code_weight_four_baer} vs {des.code_weight_four_nonbaer}; "
        f"3-(10, 4, {des.code_weight_four_three_design_lambda}) design: "
        f"{des.code_weight_four_is_three_design}."
    )
    print(
        f"C_9 w=5 incidences (Baer vs non-Baer): "
        f"{des.code_weight_five_baer} vs {des.code_weight_five_nonbaer}; "
        f"3-(10, 5, {des.code_weight_five_three_design_lambda}) design: "
        f"{des.code_weight_five_is_three_design}."
    )
    print(
        f"C_9^perp w=6 incidences (Baer vs non-Baer): "
        f"{des.dual_weight_six_baer} vs {des.dual_weight_six_nonbaer}; "
        f"3-(10, 6, {des.dual_weight_six_three_design_lambda}) design: "
        f"{des.dual_weight_six_is_three_design}; "
        f"complements of Baer sublines: {des.dual_weight_six_equals_baer_complements}."
    )
    formatted_vec = tuple(FIELD_NINE.format_element(val) for val in witness.codeword)
    print(
        "Explicit C_9 weight-5 witness containing {0, 1, i, inf}: "
        f"{format_witness_expression(witness)}"
    )
    print(f"  Evaluation on P^1(F_9) {POINT_LABELS}: {formatted_vec}")
    print(f"  Support: {witness.support_labels} (indices {witness.support_indices})")
    print(f"Nontrivial 4-designs across all weight shells of C_9 and C_9^perp: {des.nontrivial_four_design_count}")
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
