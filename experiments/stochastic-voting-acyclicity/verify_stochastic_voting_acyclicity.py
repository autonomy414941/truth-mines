#!/usr/bin/env python3
"""Exact pure-Python verifier for stochastic voting structural acyclicity.

Accompanies the Lean 4 formalization in ``TruthMines/StochasticVotingAcyclicity/``
proving Conjecture 1 (``\\label{conj:strict-majority-acyclic}``) of Pavel Chebotarev
and Anastasia Ivanova, *Cooperation, Competition, and Social Dynamics in Voting on
Stochastic Reforms* (``arXiv:2612.00058v1``).

Scope of Python vs Lean:
  - The universal theorem in Lean proves acyclicity of the strictly beneficial
    one-agent open-group structural transition digraph under simple majority
    ``t = floor(n / 2)`` in a neutral Gaussian environment ``N(0, sigma)`` for
    EVERY population size ``n >= 1``.
  - This standalone verifier provides an independent, exact rational and integer
    computational verification (zero floating-point arithmetic, zero ``math.sqrt``)
    covering four pillars:
      1. **Exact Population DAG & Three-Barrier Verification** across all 50
         populations ``n in 1..45`` (extending past the paper's ``n <= 39``,
         including the exact ``n = 25`` reproduction of **351 states and 778
         directed edges**) plus larger populations ``n in (50, 60, 61, 80, 100)``:
           - Exact state count ``(n + 1)(n + 2) / 2``, exact directed edge count
             and breakdown across all six transition types, explicit topological
             ordering certified against every edge, source/equilibrium counts, and
             exact DAG longest path length;
           - Exact monotone central-binomial threshold
             ``M(n) = max { m in 0..n//2 : m == 0 or m * b(n - 2m + 1)^2 < 1 }``
             and strict monotonicity of ``m * b(n - 2m + 1)^2``;
           - Exact verification of all three barrier lemmas over every valid pair:
             Lemma A (no ``big -> small`` intergroup transfers for all
             ``0 <= small < large``, ``small + large <= n``, including empty-target
             transfers ``small = 0``),
             Lemma B (sqrt-free ``C_num(m, b) * b(n - 2m + 1) <= 2 * E_I(m - 1, b)``,
             eliminating ``I -> small`` edges entering or inside Zone 2
             ``min(g1, g2) > M(n)``), and
             Lemma C (``E_I(c, d - 1) <= E_G(d, c)`` for all ``0 <= c <= M(n)``,
             ``c < d <= n - c``, eliminating ``big -> I`` edges in Zone 1
             ``min(g1, g2) <= M(n)``).
      2. **Exact Analytic Bounds & Finite Base Cases Verification**:
           - Exact Pascal identity linking Theorem ``th:GaussRes`` Eq. ``e:vsN``
             directly to binomial pivotality probabilities ``p(l - 1, k)``;
           - Exact Wallis central-binomial rational bounds
             ``1 / (4r + 1) <= b(2r)^2 <= 1 / (3r + 1)`` and
             ``1 / (2m + 3) <= b(m)^2 <= 2 / (3m + 2)``;
           - Exact binomial Mill's-ratio bound
             ``(sum_{j=k}^l p(l, j)) * 2 * b(l) <= p(l, k)`` for ``2k > l``;
           - Exact central-binomial ratio bound
             ``(b(l) / b(l + k + 1))^2 <= (l + k + 2) / l``;
           - Exhaustive verification of the 22 finite Regime-1 base-case triples
             ``(l, k, c)`` across ``l in {0, 1, 2, 3, 4}`` and the algebraic
             Regime-1 bound across ``5 <= l <= 100``.
      3. **Exact Non-Simple-Majority Counterexample & Threshold Sweep**:
           - Exact rational verification of Example ``ex:strict-voluntary-cycles``
             at ``n = 25, t = 18`` (explicit 3-cycle
             ``(18, 7, 0) -> (18, 6, 1) -> (17, 7, 1) -> (18, 7, 0)`` and 4-cycle
             ``(18, 7, 0) -> (19, 6, 0) -> (18, 6, 1) -> (17, 7, 1) -> (18, 7, 0)``),
             threshold-reflection digraph identity at ``t = 6``, and the exhaustive
             ``t in 0..24`` acyclicity sweep confirming cycles exist iff
             ``t in {4, 5, 6, 18, 19, 20}``.

All arithmetic uses exact built-in ``int`` and ``fractions.Fraction`` only. No
floating-point literals, no ``math.sqrt``, no mapping-proxy wrappers, no ``dict``
fields on dataclasses, and no ``assert`` statements appear anywhere in this module.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Dict, List, Set, Tuple, TypeVar


MAX_POPULATION_N: int = 200
MAX_WALLIS_R: int = 500
MAX_MILLS_L: int = 200
MAX_RATIO_L: int = 200
MAX_RATIO_K: int = 50
MAX_REGIME1_ALGEBRAIC_L: int = 200
MAX_PASCAL_L: int = 100

MOVE_KINDS: Tuple[str, ...] = (
    "I->G1",
    "I->G2",
    "G1->I",
    "G2->I",
    "G1->G2",
    "G2->G1",
)

DEFAULT_POPULATIONS: Tuple[int, ...] = tuple(range(1, 46)) + (50, 60, 61, 80, 100)
DEFAULT_WALLIS_MAX_R: int = 100
DEFAULT_MILLS_MAX_L: int = 100
DEFAULT_RATIO_MAX_L: int = 100
DEFAULT_RATIO_MAX_K: int = 25
DEFAULT_BASE_CASE_L_VALUES: Tuple[int, ...] = (0, 1, 2, 3, 4)
DEFAULT_REGIME1_ALGEBRAIC_MAX_L: int = 100
DEFAULT_PASCAL_MAX_L: int = 40
DEFAULT_NON_MAJORITY_N: int = 25
DEFAULT_NON_MAJORITY_T: int = 18

PAPER_N25_STATE_COUNT: int = 351
PAPER_N25_EDGE_COUNT: int = 778

RationalPair = Tuple[int, int]
StateTriple = Tuple[int, int, int]
EdgeKindCountPair = Tuple[str, int]
BaseCaseTriple = Tuple[int, int, int]

_TYPE_NAME_DESCRIPTOR = type.__dict__["__name__"]
_T = TypeVar("_T")


# ---------------------------------------------------------------------------
# 1. Hardening & Exact-Type Validation Primitives
# ---------------------------------------------------------------------------


def _forbid_reinit(cls: type[_T]) -> type[_T]:
    """Prevent calling __init__ on an already- or partially-initialized slotted dataclass."""
    raw_slots = cls.__slots__  # type: ignore[attr-defined]
    slot_names = (raw_slots,) if type(raw_slots) is str else tuple(raw_slots)
    orig_init = cls.__init__
    cls_name = cls.__name__

    def _guarded_init(self: object, *args: object, **kwargs: object) -> None:
        for slot in slot_names:
            try:
                object.__getattribute__(self, slot)
            except AttributeError:
                continue
            raise TypeError(
                f"{cls_name} instance is already initialized and immutable"
            )
        orig_init(self, *args, **kwargs)

    _guarded_init.__name__ = orig_init.__name__
    _guarded_init.__qualname__ = orig_init.__qualname__
    _guarded_init.__doc__ = orig_init.__doc__
    cls.__init__ = _guarded_init  # type: ignore[method-assign]
    return cls


def _safe_type_name(obj: object) -> str:
    """Read C-level tp_name safely without triggering metaclass __name__ properties."""
    raw_name = _TYPE_NAME_DESCRIPTOR.__get__(type(obj), type)
    if type(raw_name) is str:
        return raw_name
    return "<untrusted-type>"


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
    """Validate that value is an exact built-in str (exact type check before len)."""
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


def require_bounded_int(
    value: object,
    label: str,
    min_val: int,
    max_val: int,
) -> int:
    """Validate an exact built-in int within [min_val, max_val] before allocating."""
    val = require_strict_int(value, label)
    if val < min_val or val > max_val:
        raise ValueError(
            f"{label} must be in [{min_val}, {max_val}], got {val}"
        )
    return val


def fraction_to_rational_pair(value: Fraction) -> RationalPair:
    """Convert an exact Fraction to a canonical reduced (num, den) exact-int pair."""
    if type(value) is not Fraction:
        raise ValueError(
            f"value must be an exact Fraction, got {_safe_type_name(value)}"
        )
    num = int(value.numerator)
    den = int(value.denominator)
    return (num, den)


def require_canonical_rational_pair(
    raw: object,
    label: str,
    *,
    allow_negative: bool = True,
) -> RationalPair:
    """Validate an exact canonical reduced (num, den) rational pair."""
    tup = require_strict_tuple(raw, label)
    if len(tup) != 2:
        raise ValueError(f"{label} must be a 2-tuple (num, den), got length {len(tup)}")
    num = require_strict_int(tup[0], f"{label}[0]")
    den = require_strict_int(tup[1], f"{label}[1]")
    if den <= 0:
        raise ValueError(f"{label} denominator must be > 0, got {den}")
    if not allow_negative and num < 0:
        raise ValueError(f"{label} numerator must be >= 0, got {num}")
    if math.gcd(abs(num), den) != 1:
        raise ValueError(
            f"{label} must be reduced (gcd(|{num}|, {den}) == 1)"
        )
    return (num, den)


def rational_pair_lt(left: RationalPair, right: RationalPair) -> bool:
    """Exact strict inequality left < right on canonical RationalPairs."""
    a = require_canonical_rational_pair(left, "left")
    b = require_canonical_rational_pair(right, "right")
    return a[0] * b[1] < b[0] * a[1]


def require_state_triple(raw: object, population_n: int, label: str) -> StateTriple:
    """Validate an exact (g_left, g_right, ind_count) triple summing to population_n."""
    n_val = require_bounded_int(population_n, f"{label}.population_n", 1, MAX_POPULATION_N)
    tup = require_strict_tuple(raw, label)
    if len(tup) != 3:
        raise ValueError(f"{label} must be a 3-tuple (g1, g2, l), got length {len(tup)}")
    g1 = require_strict_int(tup[0], f"{label}[0]")
    g2 = require_strict_int(tup[1], f"{label}[1]")
    ind = require_strict_int(tup[2], f"{label}[2]")
    if g1 < 0 or g2 < 0 or ind < 0:
        raise ValueError(
            f"{label} coordinates must be nonnegative, got ({g1}, {g2}, {ind})"
        )
    if g1 + g2 + ind != n_val:
        raise ValueError(
            f"{label} coordinates must sum to {n_val}, got {g1} + {g2} + {ind} = {g1 + g2 + ind}"
        )
    return (g1, g2, ind)


def _require_move_kind(raw: object, label: str) -> str:
    """Validate an exact str identifying one of the six one-agent structural moves."""
    text = require_strict_str(raw, label)
    if text not in MOVE_KINDS:
        raise ValueError(f"{label} must be one of {MOVE_KINDS}, got {text!r}")
    return text


def _require_edge_counts_by_kind(
    raw: object,
    label: str,
) -> Tuple[EdgeKindCountPair, ...]:
    """Validate canonical 6-tuple of (move_kind, count) pairs in MOVE_KINDS order."""
    tup = require_strict_tuple(raw, label)
    if len(tup) != len(MOVE_KINDS):
        raise ValueError(
            f"{label} must have length {len(MOVE_KINDS)}, got {len(tup)}"
        )
    items: List[EdgeKindCountPair] = []
    for idx, (raw_entry, expected_kind) in enumerate(zip(tup, MOVE_KINDS, strict=True)):
        entry = require_strict_tuple(raw_entry, f"{label}[{idx}]")
        if len(entry) != 2:
            raise ValueError(
                f"{label}[{idx}] must be a 2-tuple (kind, count), got length {len(entry)}"
            )
        kind = _require_move_kind(entry[0], f"{label}[{idx}][0]")
        if kind != expected_kind:
            raise ValueError(
                f"{label}[{idx}] must have kind {expected_kind!r}, got {kind!r}"
            )
        cnt = require_strict_int(entry[1], f"{label}[{idx}][1]")
        if cnt < 0:
            raise ValueError(f"{label}[{idx}][1] must be >= 0, got {cnt}")
        items.append((kind, cnt))
    return tuple(items)


# ---------------------------------------------------------------------------
# 2. Exact Binomial, ECG, and Transition Engine (Pure int & Fraction)
# ---------------------------------------------------------------------------


def _build_binomial_tables(
    max_m: int,
) -> Tuple[Tuple[Tuple[int, ...], ...], Tuple[Tuple[int, ...], ...]]:
    """Build exact integer Pascal triangle and upper-tail sums up to degree max_m."""
    bound = require_bounded_int(max_m, "max_m", 0, 2 * MAX_WALLIS_R + 10)
    comb_rows: List[Tuple[int, ...]] = [(1,)]
    for m in range(1, bound + 1):
        prev = comb_rows[-1]
        row = [1] * (m + 1)
        for k in range(1, m):
            row[k] = prev[k - 1] + prev[k]
        comb_rows.append(tuple(row))
    tail_rows: List[Tuple[int, ...]] = []
    for m in range(bound + 1):
        c_row = comb_rows[m]
        t_row = [0] * (m + 2)
        running = 0
        for j in range(m, -1, -1):
            running += c_row[j]
            t_row[j] = running
        tail_rows.append(tuple(t_row))
    return (tuple(comb_rows), tuple(tail_rows))


def exact_binomial_pmf(m: int, k: int) -> Fraction:
    """Exact binomial probability p(m, k) = comb(m, k) / 2^m (0 outside [0, m])."""
    m_val = require_bounded_int(m, "m", 0, 2 * MAX_WALLIS_R + 10)
    k_val = require_strict_int(k, "k")
    if k_val < 0 or k_val > m_val:
        return Fraction(0, 1)
    return Fraction(math.comb(m_val, k_val), 1 << m_val)


def exact_central_binomial(r: int) -> Fraction:
    """Exact central binomial probability b(r) = p(r, r // 2)."""
    r_val = require_bounded_int(r, "r", 0, 2 * MAX_WALLIS_R + 10)
    return Fraction(math.comb(r_val, r_val // 2), 1 << r_val)


def exact_binomial_tail(k: int, m: int) -> Fraction:
    """Exact strict upper tail P(k, m) = sum_{j=k+1}^m p(m, j) (1 if k < 0, 0 if k >= m)."""
    k_val = require_strict_int(k, "k")
    m_val = require_bounded_int(m, "m", 0, 2 * MAX_WALLIS_R + 10)
    if k_val < 0:
        return Fraction(1, 1)
    if k_val >= m_val:
        return Fraction(0, 1)
    total = 0
    for j in range(k_val + 1, m_val + 1):
        total += math.comb(m_val, j)
    return Fraction(total, 1 << m_val)


def _validate_state_params(
    population_n: int,
    threshold_t: int,
    g_left: int,
    g_right: int,
) -> Tuple[int, int, int, int, int]:
    """Validate (n, t, g_left, g_right) and return (n, t, g_left, g_right, ind_count)."""
    n_val = require_bounded_int(population_n, "population_n", 1, MAX_POPULATION_N)
    t_val = require_bounded_int(threshold_t, "threshold_t", 0, n_val)
    gl = require_strict_int(g_left, "g_left")
    gr = require_strict_int(g_right, "g_right")
    if gl < 0 or gr < 0 or gl + gr > n_val:
        raise ValueError(
            f"Invalid group sizes ({gl}, {gr}) for population_n={n_val}"
        )
    return (n_val, t_val, gl, gr, n_val - gl - gr)


def exact_individualist_ecg(
    population_n: int,
    threshold_t: int,
    g_left: int,
    g_right: int,
) -> Fraction:
    """Exact scaled individualist ECG E_I(n, t, g_left, g_right) (Theorem th:GaussRes, mu=0)."""
    _, t_val, gl, gr, ind = _validate_state_params(
        population_n, threshold_t, g_left, g_right
    )
    if ind < 1:
        raise ValueError(
            f"Individualist ECG requires ind_count >= 1, got ind_count={ind}"
        )
    rem = ind - 1
    h_left = Fraction(1, 1) if gl == 0 else Fraction(1, 2)
    h_right = Fraction(1, 1) if gr == 0 else Fraction(1, 2)
    return (
        h_left * h_right * exact_binomial_pmf(rem, t_val)
        + (Fraction(1, 1) - h_left) * h_right * exact_binomial_pmf(rem, t_val - gl)
        + h_left * (Fraction(1, 1) - h_right) * exact_binomial_pmf(rem, t_val - gr)
        + (Fraction(1, 1) - h_left)
        * (Fraction(1, 1) - h_right)
        * exact_binomial_pmf(rem, t_val - gl - gr)
    )


def exact_group_c_num(
    population_n: int,
    threshold_t: int,
    g_left: int,
    g_right: int,
) -> Fraction:
    """Exact scaled numerator C_num(n, t, g_left, g_right) with E_G = C_num / (2 * sqrt(g_left))."""
    _, t_val, gl, gr, ind = _validate_state_params(
        population_n, threshold_t, g_left, g_right
    )
    if gl < 1:
        raise ValueError(f"Group ECG requires g_left >= 1, got g_left={gl}")
    h_right = Fraction(1, 1) if gr == 0 else Fraction(1, 2)
    term_1 = exact_binomial_tail(t_val - gl, ind) - exact_binomial_tail(t_val, ind)
    term_2 = exact_binomial_tail(t_val - gl - gr, ind) - exact_binomial_tail(
        t_val - gr, ind
    )
    return Fraction(2, 1) * (
        h_right * term_1 + (Fraction(1, 1) - h_right) * term_2
    )


def exact_individualist_ecg_squared(
    population_n: int,
    threshold_t: int,
    g_left: int,
    g_right: int,
) -> RationalPair:
    """Exact squared scaled individualist ECG E_I^2 as a canonical RationalPair."""
    ei = exact_individualist_ecg(population_n, threshold_t, g_left, g_right)
    return fraction_to_rational_pair(ei * ei)


def exact_group1_ecg_squared(
    population_n: int,
    threshold_t: int,
    g_left: int,
    g_right: int,
) -> RationalPair:
    """Exact squared scaled Group 1 ECG E_G1^2 = C_num^2 / (4 * g_left)."""
    c_num = exact_group_c_num(population_n, threshold_t, g_left, g_right)
    return fraction_to_rational_pair((c_num * c_num) / (4 * g_left))


def exact_group2_ecg_squared(
    population_n: int,
    threshold_t: int,
    g_left: int,
    g_right: int,
) -> RationalPair:
    """Exact squared scaled Group 2 ECG E_G2^2 by symmetry."""
    return exact_group1_ecg_squared(population_n, threshold_t, g_right, g_left)


def apply_move_to_state(
    population_n: int,
    from_state: StateTriple,
    move_kind: str,
) -> StateTriple:
    """Compute the destination state of a single one-agent open-group structural move."""
    n_val = require_bounded_int(population_n, "population_n", 1, MAX_POPULATION_N)
    g1, g2, ind = require_state_triple(from_state, n_val, "from_state")
    kind = _require_move_kind(move_kind, "move_kind")
    if kind == "I->G1":
        if ind < 1:
            raise ValueError(f"Move {kind} requires ind_count >= 1, got {from_state}")
        return (g1 + 1, g2, ind - 1)
    if kind == "I->G2":
        if ind < 1:
            raise ValueError(f"Move {kind} requires ind_count >= 1, got {from_state}")
        return (g1, g2 + 1, ind - 1)
    if kind == "G1->I":
        if g1 < 1:
            raise ValueError(f"Move {kind} requires g1 >= 1, got {from_state}")
        return (g1 - 1, g2, ind + 1)
    if kind == "G2->I":
        if g2 < 1:
            raise ValueError(f"Move {kind} requires g2 >= 1, got {from_state}")
        return (g1, g2 - 1, ind + 1)
    if kind == "G1->G2":
        if g1 < 1:
            raise ValueError(f"Move {kind} requires g1 >= 1, got {from_state}")
        return (g1 - 1, g2 + 1, ind)
    # kind == "G2->G1"
    if g2 < 1:
        raise ValueError(f"Move {kind} requires g2 >= 1, got {from_state}")
    return (g1 + 1, g2 - 1, ind)


def _compute_move_ecg_squares(
    population_n: int,
    threshold_t: int,
    from_state: StateTriple,
    move_kind: str,
) -> Tuple[StateTriple, RationalPair, RationalPair, bool]:
    """Compute destination state and exact squared ECGs before and after a single move."""
    n_val = require_bounded_int(population_n, "population_n", 1, MAX_POPULATION_N)
    t_val = require_bounded_int(threshold_t, "threshold_t", 0, n_val)
    s_from = require_state_triple(from_state, n_val, "from_state")
    kind = _require_move_kind(move_kind, "move_kind")
    to_state = apply_move_to_state(n_val, s_from, kind)
    g1, g2, _ = s_from
    ng1, ng2, _ = to_state
    if kind == "I->G1":
        before_sq = exact_individualist_ecg_squared(n_val, t_val, g1, g2)
        after_sq = exact_group1_ecg_squared(n_val, t_val, ng1, ng2)
    elif kind == "I->G2":
        before_sq = exact_individualist_ecg_squared(n_val, t_val, g1, g2)
        after_sq = exact_group2_ecg_squared(n_val, t_val, ng1, ng2)
    elif kind == "G1->I":
        before_sq = exact_group1_ecg_squared(n_val, t_val, g1, g2)
        after_sq = exact_individualist_ecg_squared(n_val, t_val, ng1, ng2)
    elif kind == "G2->I":
        before_sq = exact_group2_ecg_squared(n_val, t_val, g1, g2)
        after_sq = exact_individualist_ecg_squared(n_val, t_val, ng1, ng2)
    elif kind == "G1->G2":
        before_sq = exact_group1_ecg_squared(n_val, t_val, g1, g2)
        after_sq = exact_group2_ecg_squared(n_val, t_val, ng1, ng2)
    else:  # "G2->G1"
        before_sq = exact_group2_ecg_squared(n_val, t_val, g1, g2)
        after_sq = exact_group1_ecg_squared(n_val, t_val, ng1, ng2)
    strictly_beneficial = rational_pair_lt(before_sq, after_sq)
    return (to_state, before_sq, after_sq, strictly_beneficial)


def exact_threshold_m(
    population_n: int,
) -> Tuple[int, bool, RationalPair, bool, RationalPair]:
    """Compute M(n), verify strict monotonicity of m * b(n - 2m + 1)^2, and return witnesses."""
    n_val = require_bounded_int(population_n, "population_n", 1, MAX_POPULATION_N)
    comb, _ = _build_binomial_tables(n_val + 2)
    half_n = n_val // 2
    values: List[Tuple[int, int, int]] = []
    for m in range(1, half_n + 1):
        r = n_val - 2 * m + 1
        br = comb[r][r // 2]
        values.append((m, m * br * br, 1 << (2 * r)))

    monotone_ok = True
    for idx in range(len(values) - 1):
        _, num_a, den_a = values[idx]
        _, num_b, den_b = values[idx + 1]
        if not (num_a * den_b < num_b * den_a):
            monotone_ok = False
            break

    threshold_m = 0
    for m, num, den in values:
        if num < den:
            threshold_m = m
        else:
            break

    for m, num, den in values:
        if m > threshold_m and num < den:
            monotone_ok = False

    if threshold_m == 0:
        val_m_pair: RationalPair = (0, 1)
    else:
        _, num_m, den_m = values[threshold_m - 1]
        val_m_pair = fraction_to_rational_pair(Fraction(num_m, den_m))

    has_next = threshold_m < half_n
    if has_next:
        _, num_next, den_next = values[threshold_m]
        val_next_pair = fraction_to_rational_pair(Fraction(num_next, den_next))
    else:
        val_next_pair = (0, 1)

    return (threshold_m, monotone_ok, val_m_pair, has_next, val_next_pair)


def _build_transition_digraph_exact(
    population_n: int,
    threshold_t: int,
    comb: Tuple[Tuple[int, ...], ...],
    tail: Tuple[Tuple[int, ...], ...],
) -> Tuple[
    Tuple[Tuple[int, int], ...],
    Dict[Tuple[int, int], Tuple[Tuple[Tuple[int, int], str], ...]],
    Tuple[int, int, int, int, int, int],
]:
    """Construct the exact strictly beneficial transition digraph for (n, t) via exact integers.

    Exact algebraic identities linking integer numerators to scaled ECGs:
      - ``E_I(g1, g2) = E_I_num(g1, g2) / 2^(ind + 1)`` (where ``ind = n - g1 - g2 >= 1``)
      - ``C_num(g1, g2) = C_int(g1, g2) / 2^ind`` (where ``g1 >= 1``)
      - ``E_G(a, b) = C_int(a, b) / (2 * 2^(n - a - b) * sqrt(a))``
    Hence:
      - ``E_G(a, b) > E_I(a - 1, b)  <=>  4 * C_int(a, b)^2 > a * E_I_num(a - 1, b)^2``
      - ``E_I(a - 1, b) > E_G(a, b)  <=>  a * E_I_num(a - 1, b)^2 > 4 * C_int(a, b)^2``
      - ``E_G(a + 1, b - 1) > E_G(b, a)  <=>  b * C_int(a + 1, b - 1)^2 > (a + 1) * C_int(b, a)^2``
    """

    def tail_int(k: int, m: int) -> int:
        if k < -1:
            return 1 << m
        if k >= m:
            return 0
        return tail[m][k + 1]

    def ei_num(g1: int, g2: int) -> int:
        ind = population_n - g1 - g2
        rem = ind - 1
        c_row = comb[rem]
        p0 = c_row[threshold_t] if 0 <= threshold_t <= rem else 0
        if g1 == 0 and g2 == 0:
            return 4 * p0
        if g1 == 0:
            k2 = threshold_t - g2
            p2 = c_row[k2] if 0 <= k2 <= rem else 0
            return 2 * (p0 + p2)
        if g2 == 0:
            k1 = threshold_t - g1
            p1 = c_row[k1] if 0 <= k1 <= rem else 0
            return 2 * (p0 + p1)
        k1 = threshold_t - g1
        k2 = threshold_t - g2
        k12 = threshold_t - g1 - g2
        p1 = c_row[k1] if 0 <= k1 <= rem else 0
        p2 = c_row[k2] if 0 <= k2 <= rem else 0
        p12 = c_row[k12] if 0 <= k12 <= rem else 0
        return p0 + p1 + p2 + p12

    def c_int(g1: int, g2: int) -> int:
        ind = population_n - g1 - g2
        if g2 == 0:
            return 2 * (tail_int(threshold_t - g1, ind) - tail_int(threshold_t, ind))
        return (
            (tail_int(threshold_t - g1, ind) - tail_int(threshold_t, ind))
            + (
                tail_int(threshold_t - g1 - g2, ind)
                - tail_int(threshold_t - g2, ind)
            )
        )

    states = tuple(
        (g1, g2)
        for g1 in range(population_n + 1)
        for g2 in range(population_n + 1 - g1)
    )
    adj: Dict[Tuple[int, int], Tuple[Tuple[Tuple[int, int], str], ...]] = {}
    cnt_ig1 = 0
    cnt_ig2 = 0
    cnt_g1i = 0
    cnt_g2i = 0
    cnt_g1g2 = 0
    cnt_g2g1 = 0

    for g1, g2 in states:
        ind = population_n - g1 - g2
        out_edges: List[Tuple[Tuple[int, int], str]] = []
        if ind >= 1:
            ei = ei_num(g1, g2)
            ei_sq = ei * ei
            c1 = c_int(g1 + 1, g2)
            if 4 * c1 * c1 > (g1 + 1) * ei_sq:
                out_edges.append(((g1 + 1, g2), "I->G1"))
                cnt_ig1 += 1
            c2 = c_int(g2 + 1, g1)
            if 4 * c2 * c2 > (g2 + 1) * ei_sq:
                out_edges.append(((g1, g2 + 1), "I->G2"))
                cnt_ig2 += 1
        if g1 >= 1:
            cg1 = c_int(g1, g2)
            cg1_sq = cg1 * cg1
            ei_out = ei_num(g1 - 1, g2)
            if g1 * ei_out * ei_out > 4 * cg1_sq:
                out_edges.append(((g1 - 1, g2), "G1->I"))
                cnt_g1i += 1
            c_tr = c_int(g2 + 1, g1 - 1)
            if g1 * c_tr * c_tr > (g2 + 1) * cg1_sq:
                out_edges.append(((g1 - 1, g2 + 1), "G1->G2"))
                cnt_g1g2 += 1
        if g2 >= 1:
            cg2 = c_int(g2, g1)
            cg2_sq = cg2 * cg2
            ei_out = ei_num(g1, g2 - 1)
            if g2 * ei_out * ei_out > 4 * cg2_sq:
                out_edges.append(((g1, g2 - 1), "G2->I"))
                cnt_g2i += 1
            c_tr = c_int(g1 + 1, g2 - 1)
            if g2 * c_tr * c_tr > (g1 + 1) * cg2_sq:
                out_edges.append(((g1 + 1, g2 - 1), "G2->G1"))
                cnt_g2g1 += 1
        adj[(g1, g2)] = tuple(out_edges)

    return (states, adj, (cnt_ig1, cnt_ig2, cnt_g1i, cnt_g2i, cnt_g1g2, cnt_g2g1))


def _check_digraph_acyclicity(
    states: Tuple[Tuple[int, int], ...],
    adj: Dict[Tuple[int, int], Tuple[Tuple[Tuple[int, int], str], ...]],
) -> Tuple[bool, bool, int, int, int]:
    """Run Kahn topological sort and verify rank[u] < rank[v] on every directed edge.

    Returns ``(is_acyclic, topo_order_verified, source_count, equilibrium_count, longest_path_len)``.
    """
    indeg: Dict[Tuple[int, int], int] = {s: 0 for s in states}
    for u in states:
        for v, _ in adj[u]:
            indeg[v] += 1

    sources = [s for s in states if indeg[s] == 0]
    source_count = len(sources)
    equilibrium_count = sum(1 for s in states if len(adj[s]) == 0)

    topo_order: List[Tuple[int, int]] = list(sources)
    dist: Dict[Tuple[int, int], int] = {s: 0 for s in states}
    cursor = 0
    while cursor < len(topo_order):
        u = topo_order[cursor]
        cursor += 1
        du = dist[u]
        for v, _ in adj[u]:
            if du + 1 > dist[v]:
                dist[v] = du + 1
            indeg[v] -= 1
            if indeg[v] == 0:
                topo_order.append(v)

    if len(topo_order) != len(states):
        return (False, False, source_count, equilibrium_count, 0)

    # Independently certify topological order against EVERY vertex and EVERY directed edge.
    rank: Dict[Tuple[int, int], int] = {node: idx for idx, node in enumerate(topo_order)}
    if len(rank) != len(states):
        return (False, False, source_count, equilibrium_count, 0)
    for u in states:
        ru = rank[u]
        for v, _ in adj[u]:
            if ru >= rank[v]:
                return (False, False, source_count, equilibrium_count, 0)

    longest_path = max(dist.values()) if dist else 0
    return (True, True, source_count, equilibrium_count, longest_path)


def _compute_population_verification_tuple(
    population_n: int,
) -> Tuple[
    int,
    int,
    int,
    int,
    Tuple[EdgeKindCountPair, ...],
    int,
    bool,
    RationalPair,
    bool,
    RationalPair,
    bool,
    bool,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
]:
    """Compute and verify every graph, topological-sort, threshold, and barrier metric for n."""
    n_val = require_bounded_int(population_n, "population_n", 1, MAX_POPULATION_N)
    t_val = n_val // 2
    comb, tail = _build_binomial_tables(n_val + 2)

    threshold_m, mono_ok, val_m_pair, has_next, val_next_pair = exact_threshold_m(n_val)
    states, adj, kind_counts = _build_transition_digraph_exact(n_val, t_val, comb, tail)
    (
        is_acyclic,
        topo_verified,
        source_count,
        equilibrium_count,
        longest_path_length,
    ) = _check_digraph_acyclicity(states, adj)

    def tail_int(k: int, m: int) -> int:
        if k < -1:
            return 1 << m
        if k >= m:
            return 0
        return tail[m][k + 1]

    def ei_num(g1: int, g2: int) -> int:
        ind = n_val - g1 - g2
        rem = ind - 1
        c_row = comb[rem]
        p0 = c_row[t_val] if 0 <= t_val <= rem else 0
        if g1 == 0 and g2 == 0:
            return 4 * p0
        if g1 == 0:
            k2 = t_val - g2
            return 2 * (p0 + (c_row[k2] if 0 <= k2 <= rem else 0))
        if g2 == 0:
            k1 = t_val - g1
            return 2 * (p0 + (c_row[k1] if 0 <= k1 <= rem else 0))
        k1 = t_val - g1
        k2 = t_val - g2
        k12 = t_val - g1 - g2
        return (
            p0
            + (c_row[k1] if 0 <= k1 <= rem else 0)
            + (c_row[k2] if 0 <= k2 <= rem else 0)
            + (c_row[k12] if 0 <= k12 <= rem else 0)
        )

    def c_int(g1: int, g2: int) -> int:
        ind = n_val - g1 - g2
        if g2 == 0:
            return 2 * (tail_int(t_val - g1, ind) - tail_int(t_val, ind))
        return (
            (tail_int(t_val - g1, ind) - tail_int(t_val, ind))
            + (tail_int(t_val - g1 - g2, ind) - tail_int(t_val - g2, ind))
        )

    # Lemma A: no big -> small transfers: for all 0 <= small < large, small + large <= n
    # (including transfers into an empty group small = 0),
    # E_G(small + 1, large - 1) <= E_G(large, small)
    # <=> large * C_int(small + 1, large - 1)^2 <= (small + 1) * C_int(large, small)^2.
    lemma_a_pairs = 0
    lemma_a_violations = 0
    for large in range(1, n_val + 1):
        for small in range(0, min(large, n_val - large + 1)):
            lemma_a_pairs += 1
            lhs = large * (c_int(small + 1, large - 1) ** 2)
            rhs = (small + 1) * (c_int(large, small) ** 2)
            if lhs > rhs:
                lemma_a_violations += 1

    # Lemma B: sqrt-free C_num(m, b) * b(n - 2m + 1) <= 2 * E_I(m - 1, b) for all 1 <= m <= b, m + b <= n.
    # Equivalently: 2 * C_int(m, b) * comb[r][r//2] <= E_I_num(m - 1, b) * 2^r, where r = n - 2m + 1.
    lemma_b_pairs = 0
    lemma_b_violations = 0
    for m in range(1, n_val // 2 + 1):
        r = n_val - 2 * m + 1
        br = comb[r][r // 2]
        shift_r = 1 << r
        for b in range(m, n_val - m + 1):
            lemma_b_pairs += 1
            if 2 * c_int(m, b) * br > ei_num(m - 1, b) * shift_r:
                lemma_b_violations += 1

    # Zone 2 I -> small edge count (entering or moving inside Zone 2: min(g1, g2) > M(n)).
    zone2_enter_small_edges = 0
    for (g1, g2), out_edges in adj.items():
        for (ng1, ng2), kind in out_edges:
            if kind == "I->G1" and g1 < g2 and ng1 > threshold_m:
                zone2_enter_small_edges += 1
            elif kind == "I->G2" and g2 < g1 and ng2 > threshold_m:
                zone2_enter_small_edges += 1

    # Lemma C: E_I(c, d - 1) <= E_G(d, c) for all 0 <= c <= M(n), c < d <= n - c.
    # Equivalently: d * E_I_num(c, d - 1)^2 <= 4 * C_int(d, c)^2.
    lemma_c_pairs = 0
    lemma_c_violations = 0
    for c in range(0, threshold_m + 1):
        for d in range(c + 1, n_val - c + 1):
            lemma_c_pairs += 1
            if d * (ei_num(c, d - 1) ** 2) > 4 * (c_int(d, c) ** 2):
                lemma_c_violations += 1

    # Zone 1 big -> I edge count (min(g1, g2) <= M(n) and exiting strictly larger group).
    zone1_exit_large_edges = 0
    for (g1, g2), out_edges in adj.items():
        for _, kind in out_edges:
            if kind == "G1->I" and g1 > g2 and g2 <= threshold_m:
                zone1_exit_large_edges += 1
            elif kind == "G2->I" and g2 > g1 and g1 <= threshold_m:
                zone1_exit_large_edges += 1

    edge_counts_by_kind = tuple(
        zip(MOVE_KINDS, kind_counts, strict=True)
    )
    edge_count = sum(kind_counts)
    return (
        n_val,
        t_val,
        len(states),
        edge_count,
        edge_counts_by_kind,
        threshold_m,
        mono_ok,
        val_m_pair,
        has_next,
        val_next_pair,
        is_acyclic,
        topo_verified,
        source_count,
        equilibrium_count,
        longest_path_length,
        lemma_a_pairs,
        lemma_a_violations,
        lemma_b_pairs,
        lemma_b_violations,
        zone2_enter_small_edges,
        lemma_c_pairs,
        lemma_c_violations,
        zone1_exit_large_edges,
    )


def _compute_analytic_bounds_tuple(
    max_wallis_r: int,
    max_mills_l: int,
    max_ratio_l: int,
    max_ratio_k: int,
    base_case_l_values: Tuple[int, ...],
    regime1_algebraic_max_l: int,
    pascal_identity_max_l: int,
) -> Tuple[
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    Tuple[int, ...],
    Tuple[BaseCaseTriple, ...],
    int,
    int,
    int,
    int,
    bool,
]:
    """Independently compute and verify every analytic rational bound and base case."""
    w_r = require_bounded_int(max_wallis_r, "max_wallis_r", 0, MAX_WALLIS_R)
    m_l = require_bounded_int(max_mills_l, "max_mills_l", 0, MAX_MILLS_L)
    r_l = require_bounded_int(max_ratio_l, "max_ratio_l", 1, MAX_RATIO_L)
    r_k = require_bounded_int(max_ratio_k, "max_ratio_k", 1, MAX_RATIO_K)
    alg_l = require_bounded_int(
        regime1_algebraic_max_l,
        "regime1_algebraic_max_l",
        5,
        MAX_REGIME1_ALGEBRAIC_L,
    )
    pasc_l = require_bounded_int(
        pascal_identity_max_l, "pascal_identity_max_l", 1, MAX_PASCAL_L
    )

    raw_base_l = require_strict_tuple(base_case_l_values, "base_case_l_values")
    if len(raw_base_l) != len(DEFAULT_BASE_CASE_L_VALUES):
        raise ValueError(
            f"base_case_l_values must have length {len(DEFAULT_BASE_CASE_L_VALUES)}, "
            f"got {len(raw_base_l)}"
        )
    base_l_vals: Tuple[int, ...] = tuple(
        require_strict_int(v, f"base_case_l_values[{i}]")
        for i, v in enumerate(raw_base_l)
    )
    if base_l_vals != DEFAULT_BASE_CASE_L_VALUES:
        raise ValueError(
            f"base_case_l_values must be {DEFAULT_BASE_CASE_L_VALUES}, got {base_l_vals!r}"
        )

    max_deg = max(2 * w_r + 2, m_l + 2, r_l + r_k + 2, pasc_l + 2, 20)
    comb, tail = _build_binomial_tables(max_deg)

    # 1. Wallis rational bounds: 1/(4r+1) <= b(2r)^2 <= 1/(3r+1) for 0 <= r <= w_r
    #    and 1/(2m+3) <= b(m)^2 <= 2/(3m+2) for 0 <= m <= 2 * w_r.
    wallis_even_checked = 0
    for r in range(w_r + 1):
        c2r = comb[2 * r][r]
        num = c2r * c2r
        den = 1 << (4 * r)
        _require_condition(
            den <= (4 * r + 1) * num,
            f"Wallis lower bound failed at r={r}",
        )
        _require_condition(
            (3 * r + 1) * num <= den,
            f"Wallis upper bound failed at r={r}",
        )
        wallis_even_checked += 1

    wallis_all_checked = 0
    for m in range(2 * w_r + 1):
        cm = comb[m][m // 2]
        num = cm * cm
        den = 1 << (2 * m)
        _require_condition(
            den <= (2 * m + 3) * num,
            f"General Wallis lower bound failed at m={m}",
        )
        _require_condition(
            (3 * m + 2) * num <= 2 * den,
            f"General Wallis upper bound failed at m={m}",
        )
        wallis_all_checked += 1

    # 2. Binomial Mill's-ratio rational bound: for all 0 <= l <= m_l and l//2 + 1 <= k <= l,
    #    (sum_{j=k}^l p(l, j)) * 2 * b(l) <= p(l, k)
    #    <=> 2 * tail[l][k] * comb[l][l // 2] <= comb[l][k] * 2^l.
    mills_pairs_checked = 0
    for l_val in range(m_l + 1):
        bl = comb[l_val][l_val // 2]
        shift_l = 1 << l_val
        for k_val in range(l_val // 2 + 1, l_val + 1):
            _require_condition(
                2 * tail[l_val][k_val] * bl <= comb[l_val][k_val] * shift_l,
                f"Mill's ratio bound failed at l={l_val}, k={k_val}",
            )
            mills_pairs_checked += 1

    # 3. Central-binomial ratio bound: (b(l) / b(l + k + 1))^2 <= (l + k + 2) / l
    #    for all 1 <= l <= r_l, 1 <= k <= r_k.
    ratio_pairs_checked = 0
    for l_val in range(1, r_l + 1):
        bl = comb[l_val][l_val // 2]
        bl_sq = bl * bl
        for k_val in range(1, r_k + 1):
            blk1 = comb[l_val + k_val + 1][(l_val + k_val + 1) // 2]
            # b(l)^2 / b(l+k+1)^2 = (bl^2 * 4^(k+1)) / blk1^2 <= (l + k + 2) / l
            _require_condition(
                (bl_sq << (2 * (k_val + 1))) * l_val
                <= (blk1 * blk1) * (l_val + k_val + 2),
                f"Central-binomial ratio bound failed at l={l_val}, k={k_val}",
            )
            ratio_pairs_checked += 1

    # 4. Finite Regime-1 base cases l in {0, 1, 2, 3, 4}:
    #    Enumerate EVERY (l, k, c) with k >= 1, 4k^2 < c + k, and c * b(l + k + 1)^2 < 1,
    #    and verify exact rational target (sqrt(c + k) - k) * b(l) <= 1
    #    <=> (c + k) * b(l)^2 <= (1 + k * b(l))^2.
    base_triples: List[BaseCaseTriple] = []
    for l_val in base_l_vals:
        bl_frac = Fraction(comb[l_val][l_val // 2], 1 << l_val)
        k_val = 1
        # By Wallis lower bound b(r)^2 >= 1/(2r+3), c < 2*(l+k+1) + 3 = 2*l + 2*k + 5.
        while 4 * k_val * k_val - k_val + 1 < 2 * l_val + 2 * k_val + 5:
            r_idx = l_val + k_val + 1
            br = comb[r_idx][r_idx // 2]
            den_r = 1 << (2 * r_idx)
            c_val = 4 * k_val * k_val - k_val + 1
            while c_val * br * br < den_r:
                lhs_target = (c_val + k_val) * bl_frac * bl_frac
                rhs_target = (Fraction(1, 1) + k_val * bl_frac) ** 2
                _require_condition(
                    lhs_target <= rhs_target,
                    f"Regime-1 base case failed at (l={l_val}, k={k_val}, c={c_val})",
                )
                base_triples.append((l_val, k_val, c_val))
                c_val += 1
            k_val += 1

    # 5. Algebraic Regime-1 inequality for 5 <= l <= alg_l:
    #    (sqrt(c + k) - k) * sqrt((l + k + 2) / l) <= sqrt(c)
    #    <=> (c*(k + 2) + (k + k^2)*(l + k + 2))^2 <= 4 * k^2 * (c + k) * (l + k + 2)^2
    #    for every k >= 1 and every c with 4k^2 - k + 1 <= c < 2*(l + k + 1) + 3.
    regime1_algebraic_checked = 0
    for l_val in range(5, alg_l + 1):
        k_val = 1
        while 4 * k_val * k_val - k_val + 1 < 2 * (l_val + k_val + 1) + 3:
            span = l_val + k_val + 2
            span_sq = span * span
            kk = k_val + k_val * k_val
            four_k2 = 4 * k_val * k_val
            for c_val in range(
                4 * k_val * k_val - k_val + 1, 2 * (l_val + k_val + 1) + 3
            ):
                lhs_alg = (c_val * (k_val + 2) + kk * span) ** 2
                rhs_alg = four_k2 * (c_val + k_val) * span_sq
                _require_condition(
                    lhs_alg <= rhs_alg,
                    f"Regime-1 algebraic bound failed at (l={l_val}, k={k_val}, c={c_val})",
                )
                regime1_algebraic_checked += 1
            k_val += 1

    # 6. Exact Eq. e:vsN Pascal identity: 2 * (P(k - 1, l - 1) - P(k, l)) == p(l - 1, k)
    #    for all 1 <= l <= pasc_l and all -2 <= k <= l + 1.
    pascal_identity_checked = 0
    for l_val in range(1, pasc_l + 1):
        for k_val in range(-2, l_val + 2):
            lhs_eq = Fraction(2, 1) * (
                exact_binomial_tail(k_val - 1, l_val - 1)
                - exact_binomial_tail(k_val, l_val)
            )
            rhs_eq = exact_binomial_pmf(l_val - 1, k_val)
            _require_condition(
                lhs_eq == rhs_eq,
                f"Eq. e:vsN Pascal identity failed at l={l_val}, k={k_val}: {lhs_eq} != {rhs_eq}",
            )
            pascal_identity_checked += 1

    return (
        w_r,
        wallis_even_checked,
        wallis_all_checked,
        m_l,
        mills_pairs_checked,
        r_l,
        r_k,
        ratio_pairs_checked,
        base_l_vals,
        tuple(base_triples),
        alg_l,
        regime1_algebraic_checked,
        pasc_l,
        pascal_identity_checked,
        True,
    )


# ---------------------------------------------------------------------------
# 3. Hardened Frozen Slotted Dataclasses & Validators
# ---------------------------------------------------------------------------


def _validate_and_normalize_transition_witness_fields(
    raw_n: object,
    raw_t: object,
    raw_from: object,
    raw_to: object,
    raw_kind: object,
    raw_before_sq: object,
    raw_after_sq: object,
    raw_strict: object,
    *,
    label: str = "TransitionWitness",
) -> Tuple[int, int, StateTriple, StateTriple, str, RationalPair, RationalPair, bool]:
    """Validate and genuinely re-verify a TransitionWitness."""
    n_val = require_bounded_int(raw_n, f"{label}.population_n", 1, MAX_POPULATION_N)
    t_val = require_bounded_int(raw_t, f"{label}.threshold_t", 0, n_val)
    from_state = require_state_triple(raw_from, n_val, f"{label}.from_state")
    to_state = require_state_triple(raw_to, n_val, f"{label}.to_state")
    kind = _require_move_kind(raw_kind, f"{label}.move_kind")
    before_sq = require_canonical_rational_pair(
        raw_before_sq, f"{label}.before_ecg_squared", allow_negative=False
    )
    after_sq = require_canonical_rational_pair(
        raw_after_sq, f"{label}.after_ecg_squared", allow_negative=False
    )
    strict = require_strict_bool(raw_strict, f"{label}.strictly_beneficial")

    exp_to, exp_before, exp_after, exp_strict = _compute_move_ecg_squares(
        n_val, t_val, from_state, kind
    )
    _require_condition(
        to_state == exp_to,
        f"{label}.to_state mismatch: got {to_state}, expected {exp_to}",
    )
    _require_condition(
        before_sq == exp_before,
        f"{label}.before_ecg_squared mismatch: got {before_sq}, expected {exp_before}",
    )
    _require_condition(
        after_sq == exp_after,
        f"{label}.after_ecg_squared mismatch: got {after_sq}, expected {exp_after}",
    )
    _require_condition(
        strict is exp_strict,
        f"{label}.strictly_beneficial mismatch: got {strict}, expected {exp_strict}",
    )
    return (n_val, t_val, from_state, to_state, kind, before_sq, after_sq, strict)


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class TransitionWitness:
    """Exact verified witness of a single one-agent open-group structural transition."""

    population_n: int
    threshold_t: int
    from_state: StateTriple
    to_state: StateTriple
    move_kind: str
    before_ecg_squared: RationalPair
    after_ecg_squared: RationalPair
    strictly_beneficial: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "TransitionWitness is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        raw_n = object.__getattribute__(self, "population_n")
        raw_t = object.__getattribute__(self, "threshold_t")
        raw_from = object.__getattribute__(self, "from_state")
        raw_to = object.__getattribute__(self, "to_state")
        raw_kind = object.__getattribute__(self, "move_kind")
        raw_before = object.__getattribute__(self, "before_ecg_squared")
        raw_after = object.__getattribute__(self, "after_ecg_squared")
        raw_strict = object.__getattribute__(self, "strictly_beneficial")
        vals = _validate_and_normalize_transition_witness_fields(
            raw_n, raw_t, raw_from, raw_to, raw_kind, raw_before, raw_after, raw_strict
        )
        field_names = (
            "population_n",
            "threshold_t",
            "from_state",
            "to_state",
            "move_kind",
            "before_ecg_squared",
            "after_ecg_squared",
            "strictly_beneficial",
        )
        for fname, fval in zip(field_names, vals, strict=True):
            object.__setattr__(self, fname, fval)

    def canonical_spec(
        self,
    ) -> Tuple[int, int, StateTriple, StateTriple, str, RationalPair, RationalPair, bool]:
        """Return a pure nested exact-type tuple representing every field."""
        return (
            self.population_n,
            self.threshold_t,
            self.from_state,
            self.to_state,
            self.move_kind,
            self.before_ecg_squared,
            self.after_ecg_squared,
            self.strictly_beneficial,
        )


def validate_transition_witness(
    raw: object,
    label: str = "transition_witness",
) -> TransitionWitness:
    """Validate raw as an exact TransitionWitness (single-pass detached reconstruction)."""
    if type(raw) is not TransitionWitness:
        raise ValueError(
            f"{label} must be an exact TransitionWitness, got {_safe_type_name(raw)}"
        )
    try:
        raw_n = object.__getattribute__(raw, "population_n")
        raw_t = object.__getattribute__(raw, "threshold_t")
        raw_from = object.__getattribute__(raw, "from_state")
        raw_to = object.__getattribute__(raw, "to_state")
        raw_kind = object.__getattribute__(raw, "move_kind")
        raw_before = object.__getattribute__(raw, "before_ecg_squared")
        raw_after = object.__getattribute__(raw, "after_ecg_squared")
        raw_strict = object.__getattribute__(raw, "strictly_beneficial")
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required TransitionWitness attribute: {exc}"
        ) from exc
    vals = _validate_and_normalize_transition_witness_fields(
        raw_n,
        raw_t,
        raw_from,
        raw_to,
        raw_kind,
        raw_before,
        raw_after,
        raw_strict,
        label=label,
    )
    fresh = object.__new__(TransitionWitness)
    field_names = (
        "population_n",
        "threshold_t",
        "from_state",
        "to_state",
        "move_kind",
        "before_ecg_squared",
        "after_ecg_squared",
        "strictly_beneficial",
    )
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


def build_transition_witness(
    population_n: int,
    threshold_t: int,
    from_state: StateTriple,
    move_kind: str,
) -> TransitionWitness:
    """Construct an exact verified TransitionWitness for (n, t, from_state, move_kind)."""
    n_val = require_bounded_int(population_n, "population_n", 1, MAX_POPULATION_N)
    t_val = require_bounded_int(threshold_t, "threshold_t", 0, n_val)
    s_from = require_state_triple(from_state, n_val, "from_state")
    kind = _require_move_kind(move_kind, "move_kind")
    s_to, before_sq, after_sq, strict = _compute_move_ecg_squares(
        n_val, t_val, s_from, kind
    )
    fresh = object.__new__(TransitionWitness)
    object.__setattr__(fresh, "population_n", n_val)
    object.__setattr__(fresh, "threshold_t", t_val)
    object.__setattr__(fresh, "from_state", s_from)
    object.__setattr__(fresh, "to_state", s_to)
    object.__setattr__(fresh, "move_kind", kind)
    object.__setattr__(fresh, "before_ecg_squared", before_sq)
    object.__setattr__(fresh, "after_ecg_squared", after_sq)
    object.__setattr__(fresh, "strictly_beneficial", strict)
    return fresh


def _validate_and_normalize_population_fields(
    raw_n: object,
    raw_t: object,
    raw_states: object,
    raw_edges: object,
    raw_by_kind: object,
    raw_m: object,
    raw_mono: object,
    raw_val_m: object,
    raw_has_next: object,
    raw_val_next: object,
    raw_acyclic: object,
    raw_topo_ok: object,
    raw_sources: object,
    raw_equilibria: object,
    raw_longest: object,
    raw_la_pairs: object,
    raw_la_viol: object,
    raw_lb_pairs: object,
    raw_lb_viol: object,
    raw_z2_edges: object,
    raw_lc_pairs: object,
    raw_lc_viol: object,
    raw_z1_edges: object,
    *,
    label: str = "PopulationVerificationResult",
) -> Tuple[
    int,
    int,
    int,
    int,
    Tuple[EdgeKindCountPair, ...],
    int,
    bool,
    RationalPair,
    bool,
    RationalPair,
    bool,
    bool,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
]:
    """Validate types and genuinely re-verify every population DAG and barrier metric."""
    n_val = require_bounded_int(raw_n, f"{label}.population_n", 1, MAX_POPULATION_N)
    t_val = require_bounded_int(raw_t, f"{label}.threshold_t", 0, n_val)
    state_count = require_strict_int(raw_states, f"{label}.state_count")
    edge_count = require_strict_int(raw_edges, f"{label}.edge_count")
    by_kind = _require_edge_counts_by_kind(raw_by_kind, f"{label}.edge_counts_by_kind")
    m_val = require_strict_int(raw_m, f"{label}.threshold_m")
    mono_ok = require_strict_bool(raw_mono, f"{label}.threshold_monotone_verified")
    val_m = require_canonical_rational_pair(
        raw_val_m, f"{label}.threshold_m_value_squared", allow_negative=False
    )
    has_next = require_strict_bool(raw_has_next, f"{label}.has_next_threshold_witness")
    val_next = require_canonical_rational_pair(
        raw_val_next, f"{label}.threshold_next_value_squared", allow_negative=False
    )
    is_acyclic = require_strict_bool(raw_acyclic, f"{label}.is_acyclic")
    topo_ok = require_strict_bool(raw_topo_ok, f"{label}.topological_order_verified")
    sources = require_strict_int(raw_sources, f"{label}.topological_source_count")
    equilibria = require_strict_int(raw_equilibria, f"{label}.equilibrium_count")
    longest = require_strict_int(raw_longest, f"{label}.longest_path_length")
    la_pairs = require_strict_int(raw_la_pairs, f"{label}.lemma_a_pairs_checked")
    la_viol = require_strict_int(raw_la_viol, f"{label}.lemma_a_violations")
    lb_pairs = require_strict_int(raw_lb_pairs, f"{label}.lemma_b_pairs_checked")
    lb_viol = require_strict_int(raw_lb_viol, f"{label}.lemma_b_violations")
    z2_edges = require_strict_int(raw_z2_edges, f"{label}.zone2_enter_small_edges")
    lc_pairs = require_strict_int(raw_lc_pairs, f"{label}.lemma_c_pairs_checked")
    lc_viol = require_strict_int(raw_lc_viol, f"{label}.lemma_c_violations")
    z1_edges = require_strict_int(raw_z1_edges, f"{label}.zone1_exit_large_edges")

    # Cheap flag & invariant checks BEFORE building any binomial/Pascal tables.
    _require_condition(
        t_val == n_val // 2,
        f"{label}.threshold_t mismatch for n={n_val}: got {t_val!r}, expected {n_val // 2!r}",
    )
    exp_states = (n_val + 1) * (n_val + 2) // 2
    _require_condition(
        state_count == exp_states,
        f"{label}.state_count mismatch for n={n_val}: got {state_count!r}, expected {exp_states!r}",
    )
    _require_condition(mono_ok is True, f"{label}: threshold monotonicity failed for n={n_val}")
    _require_condition(is_acyclic is True, f"{label}: digraph is not acyclic for n={n_val}")
    _require_condition(
        topo_ok is True, f"{label}: topological sort certificate failed for n={n_val}"
    )
    _require_condition(la_viol == 0, f"{label}: Lemma A violation at n={n_val}")
    _require_condition(lb_viol == 0, f"{label}: Lemma B violation at n={n_val}")
    _require_condition(z2_edges == 0, f"{label}: Zone 2 enter-small edge at n={n_val}")
    _require_condition(lc_viol == 0, f"{label}: Lemma C violation at n={n_val}")
    _require_condition(z1_edges == 0, f"{label}: Zone 1 exit-large edge at n={n_val}")

    expected = _compute_population_verification_tuple(n_val)
    actual = (
        n_val,
        t_val,
        state_count,
        edge_count,
        by_kind,
        m_val,
        mono_ok,
        val_m,
        has_next,
        val_next,
        is_acyclic,
        topo_ok,
        sources,
        equilibria,
        longest,
        la_pairs,
        la_viol,
        lb_pairs,
        lb_viol,
        z2_edges,
        lc_pairs,
        lc_viol,
        z1_edges,
    )
    field_names = (
        "population_n",
        "threshold_t",
        "state_count",
        "edge_count",
        "edge_counts_by_kind",
        "threshold_m",
        "threshold_monotone_verified",
        "threshold_m_value_squared",
        "has_next_threshold_witness",
        "threshold_next_value_squared",
        "is_acyclic",
        "topological_order_verified",
        "topological_source_count",
        "equilibrium_count",
        "longest_path_length",
        "lemma_a_pairs_checked",
        "lemma_a_violations",
        "lemma_b_pairs_checked",
        "lemma_b_violations",
        "zone2_enter_small_edges",
        "lemma_c_pairs_checked",
        "lemma_c_violations",
        "zone1_exit_large_edges",
    )
    for fname, got_val, exp_val in zip(field_names, actual, expected, strict=True):
        _require_condition(
            got_val == exp_val,
            f"{label}.{fname} mismatch for n={n_val}: got {got_val!r}, expected {exp_val!r}",
        )

    _require_condition(mono_ok is True, f"{label}: threshold monotonicity failed for n={n_val}")
    _require_condition(is_acyclic is True, f"{label}: digraph is not acyclic for n={n_val}")
    _require_condition(
        topo_ok is True, f"{label}: topological sort certificate failed for n={n_val}"
    )
    _require_condition(la_viol == 0, f"{label}: Lemma A violation at n={n_val}")
    _require_condition(lb_viol == 0, f"{label}: Lemma B violation at n={n_val}")
    _require_condition(z2_edges == 0, f"{label}: Zone 2 enter-small edge at n={n_val}")
    _require_condition(lc_viol == 0, f"{label}: Lemma C violation at n={n_val}")
    _require_condition(z1_edges == 0, f"{label}: Zone 1 exit-large edge at n={n_val}")
    return actual


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class PopulationVerificationResult:
    """Exact simple-majority DAG, threshold, and 3-barrier verification for population n."""

    population_n: int
    threshold_t: int
    state_count: int
    edge_count: int
    edge_counts_by_kind: Tuple[EdgeKindCountPair, ...]
    threshold_m: int
    threshold_monotone_verified: bool
    threshold_m_value_squared: RationalPair
    has_next_threshold_witness: bool
    threshold_next_value_squared: RationalPair
    is_acyclic: bool
    topological_order_verified: bool
    topological_source_count: int
    equilibrium_count: int
    longest_path_length: int
    lemma_a_pairs_checked: int
    lemma_a_violations: int
    lemma_b_pairs_checked: int
    lemma_b_violations: int
    zone2_enter_small_edges: int
    lemma_c_pairs_checked: int
    lemma_c_violations: int
    zone1_exit_large_edges: int

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "PopulationVerificationResult is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        field_names = (
            "population_n",
            "threshold_t",
            "state_count",
            "edge_count",
            "edge_counts_by_kind",
            "threshold_m",
            "threshold_monotone_verified",
            "threshold_m_value_squared",
            "has_next_threshold_witness",
            "threshold_next_value_squared",
            "is_acyclic",
            "topological_order_verified",
            "topological_source_count",
            "equilibrium_count",
            "longest_path_length",
            "lemma_a_pairs_checked",
            "lemma_a_violations",
            "lemma_b_pairs_checked",
            "lemma_b_violations",
            "zone2_enter_small_edges",
            "lemma_c_pairs_checked",
            "lemma_c_violations",
            "zone1_exit_large_edges",
        )
        raw_vals = tuple(object.__getattribute__(self, f) for f in field_names)
        vals = _validate_and_normalize_population_fields(*raw_vals)
        for fname, fval in zip(field_names, vals, strict=True):
            object.__setattr__(self, fname, fval)

    def summary_tuple(self) -> Tuple[int, int, int, int, int]:
        """Return (population_n, state_count, edge_count, threshold_m, longest_path_length)."""
        return (
            self.population_n,
            self.state_count,
            self.edge_count,
            self.threshold_m,
            self.longest_path_length,
        )


def validate_population_verification_result(
    raw: object,
    label: str = "population_result",
) -> PopulationVerificationResult:
    """Validate raw as an exact PopulationVerificationResult (single-pass detached)."""
    if type(raw) is not PopulationVerificationResult:
        raise ValueError(
            f"{label} must be an exact PopulationVerificationResult, "
            f"got {_safe_type_name(raw)}"
        )
    field_names = (
        "population_n",
        "threshold_t",
        "state_count",
        "edge_count",
        "edge_counts_by_kind",
        "threshold_m",
        "threshold_monotone_verified",
        "threshold_m_value_squared",
        "has_next_threshold_witness",
        "threshold_next_value_squared",
        "is_acyclic",
        "topological_order_verified",
        "topological_source_count",
        "equilibrium_count",
        "longest_path_length",
        "lemma_a_pairs_checked",
        "lemma_a_violations",
        "lemma_b_pairs_checked",
        "lemma_b_violations",
        "zone2_enter_small_edges",
        "lemma_c_pairs_checked",
        "lemma_c_violations",
        "zone1_exit_large_edges",
    )
    try:
        raw_vals = tuple(object.__getattribute__(raw, f) for f in field_names)
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required PopulationVerificationResult attribute: {exc}"
        ) from exc
    vals = _validate_and_normalize_population_fields(*raw_vals, label=label)
    fresh = object.__new__(PopulationVerificationResult)
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


def verify_population(population_n: int) -> PopulationVerificationResult:
    """Verify DAG acyclicity, M(n) monotonicity, and Lemmas A/B/C for population n."""
    n_val = require_bounded_int(population_n, "population_n", 1, MAX_POPULATION_N)
    vals = _compute_population_verification_tuple(n_val)
    _require_condition(vals[6] is True, f"M(n) monotonicity failed for n={n_val}")
    _require_condition(vals[10] is True, f"Simple-majority digraph cyclic at n={n_val}")
    _require_condition(vals[11] is True, f"Topological order certificate failed at n={n_val}")
    _require_condition(vals[16] == 0, f"Lemma A violation at n={n_val}")
    _require_condition(vals[18] == 0, f"Lemma B violation at n={n_val}")
    _require_condition(vals[19] == 0, f"Zone 2 enter-small edge at n={n_val}")
    _require_condition(vals[21] == 0, f"Lemma C violation at n={n_val}")
    _require_condition(vals[22] == 0, f"Zone 1 exit-large edge at n={n_val}")
    field_names = (
        "population_n",
        "threshold_t",
        "state_count",
        "edge_count",
        "edge_counts_by_kind",
        "threshold_m",
        "threshold_monotone_verified",
        "threshold_m_value_squared",
        "has_next_threshold_witness",
        "threshold_next_value_squared",
        "is_acyclic",
        "topological_order_verified",
        "topological_source_count",
        "equilibrium_count",
        "longest_path_length",
        "lemma_a_pairs_checked",
        "lemma_a_violations",
        "lemma_b_pairs_checked",
        "lemma_b_violations",
        "zone2_enter_small_edges",
        "lemma_c_pairs_checked",
        "lemma_c_violations",
        "zone1_exit_large_edges",
    )
    fresh = object.__new__(PopulationVerificationResult)
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


def _require_base_case_triples(
    raw: object,
    label: str,
) -> Tuple[BaseCaseTriple, ...]:
    """Validate an exact bounded tuple of (l, k, c) exact-int triples."""
    tup = require_strict_tuple(raw, label)
    if len(tup) > 1000:
        raise ValueError(f"{label} length must be <= 1000, got {len(tup)}")
    out: List[BaseCaseTriple] = []
    for idx, raw_item in enumerate(tup):
        item = require_strict_tuple(raw_item, f"{label}[{idx}]")
        if len(item) != 3:
            raise ValueError(
                f"{label}[{idx}] must be a 3-tuple (l, k, c), got length {len(item)}"
            )
        l_val = require_strict_int(item[0], f"{label}[{idx}][0]")
        k_val = require_strict_int(item[1], f"{label}[{idx}][1]")
        c_val = require_strict_int(item[2], f"{label}[{idx}][2]")
        out.append((l_val, k_val, c_val))
    return tuple(out)


def _validate_and_normalize_analytic_bounds_fields(
    raw_wallis_r: object,
    raw_wallis_even: object,
    raw_wallis_all: object,
    raw_mills_l: object,
    raw_mills_pairs: object,
    raw_ratio_l: object,
    raw_ratio_k: object,
    raw_ratio_pairs: object,
    raw_base_l: object,
    raw_base_triples: object,
    raw_alg_l: object,
    raw_alg_checked: object,
    raw_pasc_l: object,
    raw_pasc_checked: object,
    raw_all_ok: object,
    *,
    label: str = "AnalyticBoundsVerificationResult",
) -> Tuple[
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    Tuple[int, ...],
    Tuple[BaseCaseTriple, ...],
    int,
    int,
    int,
    int,
    bool,
]:
    """Validate types and genuinely re-verify all analytic bounds and finite base cases."""
    w_r = require_bounded_int(raw_wallis_r, f"{label}.max_wallis_r", 0, MAX_WALLIS_R)
    w_even = require_strict_int(raw_wallis_even, f"{label}.wallis_even_checked")
    w_all = require_strict_int(raw_wallis_all, f"{label}.wallis_all_checked")
    m_l = require_bounded_int(raw_mills_l, f"{label}.max_mills_l", 0, MAX_MILLS_L)
    m_pairs = require_strict_int(raw_mills_pairs, f"{label}.mills_pairs_checked")
    r_l = require_bounded_int(raw_ratio_l, f"{label}.max_ratio_l", 1, MAX_RATIO_L)
    r_k = require_bounded_int(raw_ratio_k, f"{label}.max_ratio_k", 1, MAX_RATIO_K)
    r_pairs = require_strict_int(raw_ratio_pairs, f"{label}.ratio_pairs_checked")
    raw_bl_tup = require_strict_tuple(raw_base_l, f"{label}.base_case_l_values")
    if len(raw_bl_tup) != len(DEFAULT_BASE_CASE_L_VALUES):
        raise ValueError(
            f"{label}.base_case_l_values must have length {len(DEFAULT_BASE_CASE_L_VALUES)}, "
            f"got {len(raw_bl_tup)}"
        )
    base_l_vals = tuple(
        require_strict_int(v, f"{label}.base_case_l_values[{i}]")
        for i, v in enumerate(raw_bl_tup)
    )
    if base_l_vals != DEFAULT_BASE_CASE_L_VALUES:
        raise ValueError(
            f"{label}.base_case_l_values must be {DEFAULT_BASE_CASE_L_VALUES}, "
            f"got {base_l_vals!r}"
        )
    base_triples = _require_base_case_triples(
        raw_base_triples, f"{label}.base_case_triples"
    )
    alg_l = require_bounded_int(
        raw_alg_l,
        f"{label}.regime1_algebraic_max_l",
        5,
        MAX_REGIME1_ALGEBRAIC_L,
    )
    alg_checked = require_strict_int(
        raw_alg_checked, f"{label}.regime1_algebraic_checked"
    )
    pasc_l = require_bounded_int(
        raw_pasc_l, f"{label}.pascal_identity_max_l", 1, MAX_PASCAL_L
    )
    pasc_checked = require_strict_int(
        raw_pasc_checked, f"{label}.pascal_identity_checked"
    )
    all_ok = require_strict_bool(raw_all_ok, f"{label}.all_bounds_verified")

    # Cheap flag & closed-form count validation BEFORE allocating any binomial/Pascal tables.
    _require_condition(all_ok is True, f"{label}.all_bounds_verified must be True")
    _require_condition(
        w_even == w_r + 1,
        f"{label}.wallis_even_checked mismatch: got {w_even!r}, expected {w_r + 1!r}",
    )
    _require_condition(
        w_all == 2 * w_r + 1,
        f"{label}.wallis_all_checked mismatch: got {w_all!r}, expected {2 * w_r + 1!r}",
    )
    exp_mills_pairs = ((m_l + 1) // 2) * (m_l // 2 + 1)
    _require_condition(
        m_pairs == exp_mills_pairs,
        f"{label}.mills_pairs_checked mismatch: got {m_pairs!r}, expected {exp_mills_pairs!r}",
    )
    _require_condition(
        r_pairs == r_l * r_k,
        f"{label}.ratio_pairs_checked mismatch: got {r_pairs!r}, expected {r_l * r_k!r}",
    )
    exp_pasc_checked = pasc_l * (pasc_l + 9) // 2
    _require_condition(
        pasc_checked == exp_pasc_checked,
        f"{label}.pascal_identity_checked mismatch: got {pasc_checked!r}, expected {exp_pasc_checked!r}",
    )
    _require_condition(
        len(base_triples) == 22,
        f"{label}.base_case_triples length mismatch: got {len(base_triples)!r}, expected 22",
    )
    if alg_checked < 0:
        raise ValueError(
            f"{label}.regime1_algebraic_checked must be >= 0, got {alg_checked!r}"
        )

    expected = _compute_analytic_bounds_tuple(
        w_r, m_l, r_l, r_k, base_l_vals, alg_l, pasc_l
    )
    actual = (
        w_r,
        w_even,
        w_all,
        m_l,
        m_pairs,
        r_l,
        r_k,
        r_pairs,
        base_l_vals,
        base_triples,
        alg_l,
        alg_checked,
        pasc_l,
        pasc_checked,
        all_ok,
    )
    field_names = (
        "max_wallis_r",
        "wallis_even_checked",
        "wallis_all_checked",
        "max_mills_l",
        "mills_pairs_checked",
        "max_ratio_l",
        "max_ratio_k",
        "ratio_pairs_checked",
        "base_case_l_values",
        "base_case_triples",
        "regime1_algebraic_max_l",
        "regime1_algebraic_checked",
        "pascal_identity_max_l",
        "pascal_identity_checked",
        "all_bounds_verified",
    )
    for fname, got_val, exp_val in zip(field_names, actual, expected, strict=True):
        _require_condition(
            got_val == exp_val,
            f"{label}.{fname} mismatch: got {got_val!r}, expected {exp_val!r}",
        )
    _require_condition(all_ok is True, f"{label}.all_bounds_verified must be True")
    return actual


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class AnalyticBoundsVerificationResult:
    """Exact verification of Wallis, Mill's-ratio, ratio, Pascal, and Regime-1 bounds."""

    max_wallis_r: int
    wallis_even_checked: int
    wallis_all_checked: int
    max_mills_l: int
    mills_pairs_checked: int
    max_ratio_l: int
    max_ratio_k: int
    ratio_pairs_checked: int
    base_case_l_values: Tuple[int, ...]
    base_case_triples: Tuple[BaseCaseTriple, ...]
    regime1_algebraic_max_l: int
    regime1_algebraic_checked: int
    pascal_identity_max_l: int
    pascal_identity_checked: int
    all_bounds_verified: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "AnalyticBoundsVerificationResult is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        field_names = (
            "max_wallis_r",
            "wallis_even_checked",
            "wallis_all_checked",
            "max_mills_l",
            "mills_pairs_checked",
            "max_ratio_l",
            "max_ratio_k",
            "ratio_pairs_checked",
            "base_case_l_values",
            "base_case_triples",
            "regime1_algebraic_max_l",
            "regime1_algebraic_checked",
            "pascal_identity_max_l",
            "pascal_identity_checked",
            "all_bounds_verified",
        )
        raw_vals = tuple(object.__getattribute__(self, f) for f in field_names)
        vals = _validate_and_normalize_analytic_bounds_fields(*raw_vals)
        for fname, fval in zip(field_names, vals, strict=True):
            object.__setattr__(self, fname, fval)

    def canonical_spec(
        self,
    ) -> Tuple[
        int,
        int,
        int,
        int,
        int,
        int,
        int,
        int,
        Tuple[int, ...],
        Tuple[BaseCaseTriple, ...],
        int,
        int,
        int,
        int,
        bool,
    ]:
        """Return a pure nested exact-type tuple representing every field."""
        return (
            self.max_wallis_r,
            self.wallis_even_checked,
            self.wallis_all_checked,
            self.max_mills_l,
            self.mills_pairs_checked,
            self.max_ratio_l,
            self.max_ratio_k,
            self.ratio_pairs_checked,
            self.base_case_l_values,
            self.base_case_triples,
            self.regime1_algebraic_max_l,
            self.regime1_algebraic_checked,
            self.pascal_identity_max_l,
            self.pascal_identity_checked,
            self.all_bounds_verified,
        )


def validate_analytic_bounds_result(
    raw: object,
    label: str = "analytic_bounds_result",
) -> AnalyticBoundsVerificationResult:
    """Validate raw as an exact AnalyticBoundsVerificationResult (single-pass detached)."""
    if type(raw) is not AnalyticBoundsVerificationResult:
        raise ValueError(
            f"{label} must be an exact AnalyticBoundsVerificationResult, "
            f"got {_safe_type_name(raw)}"
        )
    field_names = (
        "max_wallis_r",
        "wallis_even_checked",
        "wallis_all_checked",
        "max_mills_l",
        "mills_pairs_checked",
        "max_ratio_l",
        "max_ratio_k",
        "ratio_pairs_checked",
        "base_case_l_values",
        "base_case_triples",
        "regime1_algebraic_max_l",
        "regime1_algebraic_checked",
        "pascal_identity_max_l",
        "pascal_identity_checked",
        "all_bounds_verified",
    )
    try:
        raw_vals = tuple(object.__getattribute__(raw, f) for f in field_names)
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required AnalyticBoundsVerificationResult attribute: {exc}"
        ) from exc
    vals = _validate_and_normalize_analytic_bounds_fields(*raw_vals, label=label)
    fresh = object.__new__(AnalyticBoundsVerificationResult)
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


def verify_analytic_bounds(
    *,
    max_wallis_r: int = DEFAULT_WALLIS_MAX_R,
    max_mills_l: int = DEFAULT_MILLS_MAX_L,
    max_ratio_l: int = DEFAULT_RATIO_MAX_L,
    max_ratio_k: int = DEFAULT_RATIO_MAX_K,
    base_case_l_values: Tuple[int, ...] = DEFAULT_BASE_CASE_L_VALUES,
    regime1_algebraic_max_l: int = DEFAULT_REGIME1_ALGEBRAIC_MAX_L,
    pascal_identity_max_l: int = DEFAULT_PASCAL_MAX_L,
) -> AnalyticBoundsVerificationResult:
    """Verify Wallis, Mill's-ratio, ratio, Pascal, and Regime-1 algebraic/base-case bounds."""
    vals = _compute_analytic_bounds_tuple(
        max_wallis_r,
        max_mills_l,
        max_ratio_l,
        max_ratio_k,
        base_case_l_values,
        regime1_algebraic_max_l,
        pascal_identity_max_l,
    )
    field_names = (
        "max_wallis_r",
        "wallis_even_checked",
        "wallis_all_checked",
        "max_mills_l",
        "mills_pairs_checked",
        "max_ratio_l",
        "max_ratio_k",
        "ratio_pairs_checked",
        "base_case_l_values",
        "base_case_triples",
        "regime1_algebraic_max_l",
        "regime1_algebraic_checked",
        "pascal_identity_max_l",
        "pascal_identity_checked",
        "all_bounds_verified",
    )
    fresh = object.__new__(AnalyticBoundsVerificationResult)
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


def _validate_directed_cycle(
    raw_cycle: object,
    population_n: int,
    threshold_t: int,
    expected_len: int,
    label: str,
) -> Tuple[TransitionWitness, ...]:
    """Validate an exact strictly beneficial directed simple cycle of length expected_len."""
    tup = require_strict_tuple(raw_cycle, label)
    if len(tup) != expected_len:
        raise ValueError(
            f"{label} must have length {expected_len}, got {len(tup)}"
        )
    steps: List[TransitionWitness] = []
    seen_starts: Set[StateTriple] = set()
    for idx, raw_step in enumerate(tup):
        step = validate_transition_witness(raw_step, f"{label}[{idx}]")
        _require_condition(
            step.population_n == population_n and step.threshold_t == threshold_t,
            f"{label}[{idx}] has (n, t)=({step.population_n}, {step.threshold_t}), "
            f"expected ({population_n}, {threshold_t})",
        )
        _require_condition(
            step.strictly_beneficial is True,
            f"{label}[{idx}] is not strictly beneficial",
        )
        _require_condition(
            step.from_state not in seen_starts,
            f"{label} revisits vertex {step.from_state} before closing cycle",
        )
        seen_starts.add(step.from_state)
        steps.append(step)

    for idx in range(expected_len):
        cur_step = steps[idx]
        nxt_step = steps[(idx + 1) % expected_len]
        _require_condition(
            cur_step.to_state == nxt_step.from_state,
            f"{label} broken edge chain at index {idx}: "
            f"{cur_step.to_state} != {nxt_step.from_state}",
        )
    return tuple(steps)


def _compute_threshold_sweep(
    population_n: int,
    threshold_t: int,
) -> Tuple[int, bool, int, int, Tuple[int, ...]]:
    """Compute reflection threshold, graph identity, state/edge counts, and all cyclic t in 0..n-1."""
    n_val = require_bounded_int(population_n, "population_n", 1, MAX_POPULATION_N)
    t_val = require_bounded_int(threshold_t, "threshold_t", 0, n_val - 1)
    reflected_t = n_val - 1 - t_val
    comb, tail = _build_binomial_tables(n_val + 2)

    states_t, adj_t, kc_t = _build_transition_digraph_exact(n_val, t_val, comb, tail)
    _, adj_ref, _ = _build_transition_digraph_exact(n_val, reflected_t, comb, tail)
    reflection_identical = adj_t == adj_ref

    cyclic_ts: List[int] = []
    for cand_t in range(n_val):
        st_c, adj_c, _ = _build_transition_digraph_exact(n_val, cand_t, comb, tail)
        is_acyc, _, _, _, _ = _check_digraph_acyclicity(st_c, adj_c)
        if not is_acyc:
            cyclic_ts.append(cand_t)

    return (
        reflected_t,
        reflection_identical,
        len(states_t),
        sum(kc_t),
        tuple(cyclic_ts),
    )


def _validate_and_normalize_non_majority_fields(
    raw_n: object,
    raw_t: object,
    raw_ref_t: object,
    raw_ref_identical: object,
    raw_states: object,
    raw_edges: object,
    raw_three: object,
    raw_four: object,
    raw_all_checked: object,
    raw_cyclic_ts: object,
    raw_verified: object,
    *,
    label: str = "NonMajorityCycleResult",
) -> Tuple[
    int,
    int,
    int,
    bool,
    int,
    int,
    Tuple[TransitionWitness, ...],
    Tuple[TransitionWitness, ...],
    int,
    Tuple[int, ...],
    bool,
]:
    """Validate and genuinely re-verify the non-simple-majority cycle counterexamples."""
    n_val = require_bounded_int(raw_n, f"{label}.population_n", 1, MAX_POPULATION_N)
    t_val = require_bounded_int(raw_t, f"{label}.threshold_t", 0, n_val - 1)
    ref_t = require_bounded_int(raw_ref_t, f"{label}.reflected_threshold_t", 0, n_val - 1)
    ref_ident = require_strict_bool(
        raw_ref_identical, f"{label}.reflection_graph_identical"
    )
    state_count = require_strict_int(raw_states, f"{label}.state_count")
    edge_count = require_strict_int(raw_edges, f"{label}.edge_count")
    three_cycle = _validate_directed_cycle(
        raw_three, n_val, t_val, 3, f"{label}.three_cycle"
    )
    four_cycle = _validate_directed_cycle(
        raw_four, n_val, t_val, 4, f"{label}.four_cycle"
    )
    all_checked = require_strict_int(
        raw_all_checked, f"{label}.all_thresholds_checked"
    )
    raw_ct_tup = require_strict_tuple(raw_cyclic_ts, f"{label}.cyclic_thresholds")
    if len(raw_ct_tup) > n_val:
        raise ValueError(
            f"{label}.cyclic_thresholds length ({len(raw_ct_tup)}) exceeds n={n_val}"
        )
    cyclic_ts = tuple(
        require_strict_int(v, f"{label}.cyclic_thresholds[{i}]")
        for i, v in enumerate(raw_ct_tup)
    )
    verified = require_strict_bool(raw_verified, f"{label}.cycles_verified")

    # Cheap flag & invariant checks BEFORE running the full threshold sweep.
    _require_condition(
        ref_t == n_val - 1 - t_val,
        f"{label}.reflected_threshold_t mismatch: got {ref_t}, expected {n_val - 1 - t_val}",
    )
    _require_condition(
        ref_ident is True,
        f"{label}.reflection_graph_identical must be True",
    )
    exp_state_cnt = (n_val + 1) * (n_val + 2) // 2
    _require_condition(
        state_count == exp_state_cnt,
        f"{label}.state_count mismatch: got {state_count}, expected {exp_state_cnt}",
    )
    _require_condition(
        all_checked == n_val,
        f"{label}.all_thresholds_checked mismatch: got {all_checked}, expected {n_val}",
    )
    _require_condition(
        t_val in cyclic_ts and ref_t in cyclic_ts,
        f"{label}: expected both t={t_val} and reflected t={ref_t} to be cyclic",
    )
    _require_condition(verified is True, f"{label}.cycles_verified must be True")

    (
        exp_ref_t,
        exp_ref_ident,
        exp_states,
        exp_edges,
        exp_cyclic_ts,
    ) = _compute_threshold_sweep(n_val, t_val)

    _require_condition(
        ref_t == exp_ref_t,
        f"{label}.reflected_threshold_t mismatch: got {ref_t}, expected {exp_ref_t}",
    )
    _require_condition(
        ref_ident is exp_ref_ident and ref_ident is True,
        f"{label}.reflection_graph_identical mismatch: got {ref_ident}, expected {exp_ref_ident}",
    )
    _require_condition(
        state_count == exp_states,
        f"{label}.state_count mismatch: got {state_count}, expected {exp_states}",
    )
    _require_condition(
        edge_count == exp_edges,
        f"{label}.edge_count mismatch: got {edge_count}, expected {exp_edges}",
    )
    _require_condition(
        all_checked == n_val,
        f"{label}.all_thresholds_checked mismatch: got {all_checked}, expected {n_val}",
    )
    _require_condition(
        cyclic_ts == exp_cyclic_ts,
        f"{label}.cyclic_thresholds mismatch: got {cyclic_ts}, expected {exp_cyclic_ts}",
    )
    _require_condition(
        t_val in cyclic_ts and ref_t in cyclic_ts,
        f"{label}: expected both t={t_val} and reflected t={ref_t} to be cyclic",
    )
    _require_condition(verified is True, f"{label}.cycles_verified must be True")
    return (
        n_val,
        t_val,
        ref_t,
        ref_ident,
        state_count,
        edge_count,
        three_cycle,
        four_cycle,
        all_checked,
        cyclic_ts,
        verified,
    )


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class NonMajorityCycleResult:
    """Exact verification of Example ex:strict-voluntary-cycles and n=25 threshold sweep."""

    population_n: int
    threshold_t: int
    reflected_threshold_t: int
    reflection_graph_identical: bool
    state_count: int
    edge_count: int
    three_cycle: Tuple[TransitionWitness, ...]
    four_cycle: Tuple[TransitionWitness, ...]
    all_thresholds_checked: int
    cyclic_thresholds: Tuple[int, ...]
    cycles_verified: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "NonMajorityCycleResult is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        field_names = (
            "population_n",
            "threshold_t",
            "reflected_threshold_t",
            "reflection_graph_identical",
            "state_count",
            "edge_count",
            "three_cycle",
            "four_cycle",
            "all_thresholds_checked",
            "cyclic_thresholds",
            "cycles_verified",
        )
        raw_vals = tuple(object.__getattribute__(self, f) for f in field_names)
        vals = _validate_and_normalize_non_majority_fields(*raw_vals)
        for fname, fval in zip(field_names, vals, strict=True):
            object.__setattr__(self, fname, fval)

    def canonical_spec(
        self,
    ) -> Tuple[
        int,
        int,
        int,
        bool,
        int,
        int,
        Tuple[
            Tuple[int, int, StateTriple, StateTriple, str, RationalPair, RationalPair, bool],
            ...,
        ],
        Tuple[
            Tuple[int, int, StateTriple, StateTriple, str, RationalPair, RationalPair, bool],
            ...,
        ],
        int,
        Tuple[int, ...],
        bool,
    ]:
        """Return a pure nested exact-type tuple representing every field."""
        return (
            self.population_n,
            self.threshold_t,
            self.reflected_threshold_t,
            self.reflection_graph_identical,
            self.state_count,
            self.edge_count,
            tuple(w.canonical_spec() for w in self.three_cycle),
            tuple(w.canonical_spec() for w in self.four_cycle),
            self.all_thresholds_checked,
            self.cyclic_thresholds,
            self.cycles_verified,
        )


def validate_non_majority_cycle_result(
    raw: object,
    label: str = "non_majority_cycle_result",
) -> NonMajorityCycleResult:
    """Validate raw as an exact NonMajorityCycleResult (single-pass detached)."""
    if type(raw) is not NonMajorityCycleResult:
        raise ValueError(
            f"{label} must be an exact NonMajorityCycleResult, got {_safe_type_name(raw)}"
        )
    field_names = (
        "population_n",
        "threshold_t",
        "reflected_threshold_t",
        "reflection_graph_identical",
        "state_count",
        "edge_count",
        "three_cycle",
        "four_cycle",
        "all_thresholds_checked",
        "cyclic_thresholds",
        "cycles_verified",
    )
    try:
        raw_vals = tuple(object.__getattribute__(raw, f) for f in field_names)
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required NonMajorityCycleResult attribute: {exc}"
        ) from exc
    vals = _validate_and_normalize_non_majority_fields(*raw_vals, label=label)
    fresh = object.__new__(NonMajorityCycleResult)
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


def verify_non_majority_cycles(
    population_n: int = DEFAULT_NON_MAJORITY_N,
    threshold_t: int = DEFAULT_NON_MAJORITY_T,
) -> NonMajorityCycleResult:
    """Verify the explicit 3-cycle and 4-cycle at n=25, t in {18, 6} and all-threshold sweep."""
    n_val = require_bounded_int(population_n, "population_n", 1, MAX_POPULATION_N)
    t_val = require_bounded_int(threshold_t, "threshold_t", 0, n_val - 1)
    if n_val != 25 or t_val not in (18, 6):
        raise ValueError(
            f"Default paper cycle witnesses are defined for (n=25, t in {{18, 6}}), "
            f"got (n={n_val}, t={t_val})"
        )
    three_cycle = (
        build_transition_witness(n_val, t_val, (18, 7, 0), "G2->I"),
        build_transition_witness(n_val, t_val, (18, 6, 1), "G1->G2"),
        build_transition_witness(n_val, t_val, (17, 7, 1), "I->G1"),
    )
    four_cycle = (
        build_transition_witness(n_val, t_val, (18, 7, 0), "G2->G1"),
        build_transition_witness(n_val, t_val, (19, 6, 0), "G1->I"),
        build_transition_witness(n_val, t_val, (18, 6, 1), "G1->G2"),
        build_transition_witness(n_val, t_val, (17, 7, 1), "I->G1"),
    )
    ref_t, ref_ident, state_cnt, edge_cnt, cyclic_ts = _compute_threshold_sweep(
        n_val, t_val
    )
    return NonMajorityCycleResult(
        population_n=n_val,
        threshold_t=t_val,
        reflected_threshold_t=ref_t,
        reflection_graph_identical=ref_ident,
        state_count=state_cnt,
        edge_count=edge_cnt,
        three_cycle=three_cycle,
        four_cycle=four_cycle,
        all_thresholds_checked=n_val,
        cyclic_thresholds=cyclic_ts,
        cycles_verified=True,
    )


def _validate_and_normalize_full_report_fields(
    raw_pops: object,
    raw_analytic: object,
    raw_non_maj: object,
    raw_total_pops: object,
    raw_total_states: object,
    raw_total_edges: object,
    raw_total_la: object,
    raw_total_lb: object,
    raw_total_lc: object,
    raw_n25_states: object,
    raw_n25_edges: object,
    raw_all_acyc: object,
    *,
    label: str = "FullVerificationReport",
) -> Tuple[
    Tuple[PopulationVerificationResult, ...],
    AnalyticBoundsVerificationResult,
    NonMajorityCycleResult,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
]:
    """Validate and genuinely re-verify every component and aggregate of a full report."""
    pops_tup = require_strict_tuple(raw_pops, f"{label}.population_results")
    if len(pops_tup) == 0 or len(pops_tup) > MAX_POPULATION_N:
        raise ValueError(
            f"{label}.population_results length must be in [1, {MAX_POPULATION_N}], "
            f"got {len(pops_tup)}"
        )
    for idx, raw_pop in enumerate(pops_tup):
        if type(raw_pop) is not PopulationVerificationResult:
            raise ValueError(
                f"{label}.population_results[{idx}] must be an exact "
                f"PopulationVerificationResult, got {_safe_type_name(raw_pop)}"
            )
    if type(raw_analytic) is not AnalyticBoundsVerificationResult:
        raise ValueError(
            f"{label}.analytic_bounds_result must be an exact "
            f"AnalyticBoundsVerificationResult, got {_safe_type_name(raw_analytic)}"
        )
    if type(raw_non_maj) is not NonMajorityCycleResult:
        raise ValueError(
            f"{label}.non_majority_cycle_result must be an exact "
            f"NonMajorityCycleResult, got {_safe_type_name(raw_non_maj)}"
        )

    total_pops = require_strict_int(raw_total_pops, f"{label}.total_populations_verified")
    total_states = require_strict_int(raw_total_states, f"{label}.total_states_verified")
    total_edges = require_strict_int(raw_total_edges, f"{label}.total_edges_verified")
    total_la = require_strict_int(raw_total_la, f"{label}.total_lemma_a_pairs_verified")
    total_lb = require_strict_int(raw_total_lb, f"{label}.total_lemma_b_pairs_verified")
    total_lc = require_strict_int(raw_total_lc, f"{label}.total_lemma_c_pairs_verified")
    n25_states = require_strict_int(raw_n25_states, f"{label}.paper_n25_state_count")
    n25_edges = require_strict_int(raw_n25_edges, f"{label}.paper_n25_edge_count")
    all_acyc = require_strict_bool(raw_all_acyc, f"{label}.all_simple_majority_acyclic")

    # Cheap top-level invariant checks BEFORE heavy per-population and analytic recomputation.
    _require_condition(
        all_acyc is True,
        f"{label}.all_simple_majority_acyclic must be True",
    )
    _require_condition(
        total_pops == len(pops_tup),
        f"{label}.total_populations_verified mismatch: {total_pops} != {len(pops_tup)}",
    )
    _require_condition(
        n25_states == PAPER_N25_STATE_COUNT,
        f"{label}.paper_n25_state_count mismatch: {n25_states} != {PAPER_N25_STATE_COUNT}",
    )
    _require_condition(
        n25_edges == PAPER_N25_EDGE_COUNT,
        f"{label}.paper_n25_edge_count mismatch: {n25_edges} != {PAPER_N25_EDGE_COUNT}",
    )

    validated_pops: List[PopulationVerificationResult] = []
    prev_n = 0
    n25_match: List[PopulationVerificationResult] = []
    for idx, raw_pop in enumerate(pops_tup):
        pop = validate_population_verification_result(
            raw_pop, f"{label}.population_results[{idx}]"
        )
        _require_condition(
            pop.population_n > prev_n,
            f"{label}.population_results must be strictly increasing by population_n "
            f"(got {pop.population_n} after {prev_n})",
        )
        prev_n = pop.population_n
        if pop.population_n == 25:
            n25_match.append(pop)
        validated_pops.append(pop)

    analytic = validate_analytic_bounds_result(
        raw_analytic, f"{label}.analytic_bounds_result"
    )
    non_maj = validate_non_majority_cycle_result(
        raw_non_maj, f"{label}.non_majority_cycle_result"
    )

    _require_condition(
        len(n25_match) == 1,
        f"{label}.population_results must include n=25",
    )
    pop25 = n25_match[0]

    exp_total_pops = len(validated_pops)
    exp_total_states = sum(p.state_count for p in validated_pops)
    exp_total_edges = sum(p.edge_count for p in validated_pops)
    exp_total_la = sum(p.lemma_a_pairs_checked for p in validated_pops)
    exp_total_lb = sum(p.lemma_b_pairs_checked for p in validated_pops)
    exp_total_lc = sum(p.lemma_c_pairs_checked for p in validated_pops)

    _require_condition(
        total_pops == exp_total_pops,
        f"{label}.total_populations_verified mismatch: {total_pops} != {exp_total_pops}",
    )
    _require_condition(
        total_states == exp_total_states,
        f"{label}.total_states_verified mismatch: {total_states} != {exp_total_states}",
    )
    _require_condition(
        total_edges == exp_total_edges,
        f"{label}.total_edges_verified mismatch: {total_edges} != {exp_total_edges}",
    )
    _require_condition(
        total_la == exp_total_la,
        f"{label}.total_lemma_a_pairs_verified mismatch: {total_la} != {exp_total_la}",
    )
    _require_condition(
        total_lb == exp_total_lb,
        f"{label}.total_lemma_b_pairs_verified mismatch: {total_lb} != {exp_total_lb}",
    )
    _require_condition(
        total_lc == exp_total_lc,
        f"{label}.total_lemma_c_pairs_verified mismatch: {total_lc} != {exp_total_lc}",
    )
    _require_condition(
        n25_states == pop25.state_count and n25_states == PAPER_N25_STATE_COUNT,
        f"{label}.paper_n25_state_count mismatch: {n25_states} != {PAPER_N25_STATE_COUNT}",
    )
    _require_condition(
        n25_edges == pop25.edge_count and n25_edges == PAPER_N25_EDGE_COUNT,
        f"{label}.paper_n25_edge_count mismatch: {n25_edges} != {PAPER_N25_EDGE_COUNT}",
    )
    _require_condition(
        all_acyc is True and all(p.is_acyclic for p in validated_pops),
        f"{label}.all_simple_majority_acyclic must be True",
    )
    return (
        tuple(validated_pops),
        analytic,
        non_maj,
        total_pops,
        total_states,
        total_edges,
        total_la,
        total_lb,
        total_lc,
        n25_states,
        n25_edges,
        all_acyc,
    )


@_forbid_reinit
@dataclass(frozen=True, slots=True)
class FullVerificationReport:
    """Top-level exact verification certificate covering all 50 populations, bounds, and cycles."""

    population_results: Tuple[PopulationVerificationResult, ...]
    analytic_bounds_result: AnalyticBoundsVerificationResult
    non_majority_cycle_result: NonMajorityCycleResult
    total_populations_verified: int
    total_states_verified: int
    total_edges_verified: int
    total_lemma_a_pairs_verified: int
    total_lemma_b_pairs_verified: int
    total_lemma_c_pairs_verified: int
    paper_n25_state_count: int
    paper_n25_edge_count: int
    all_simple_majority_acyclic: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            "FullVerificationReport is immutable and does not support __setstate__"
        )

    def __post_init__(self) -> None:
        field_names = (
            "population_results",
            "analytic_bounds_result",
            "non_majority_cycle_result",
            "total_populations_verified",
            "total_states_verified",
            "total_edges_verified",
            "total_lemma_a_pairs_verified",
            "total_lemma_b_pairs_verified",
            "total_lemma_c_pairs_verified",
            "paper_n25_state_count",
            "paper_n25_edge_count",
            "all_simple_majority_acyclic",
        )
        raw_vals = tuple(object.__getattribute__(self, f) for f in field_names)
        vals = _validate_and_normalize_full_report_fields(*raw_vals)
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
    field_names = (
        "population_results",
        "analytic_bounds_result",
        "non_majority_cycle_result",
        "total_populations_verified",
        "total_states_verified",
        "total_edges_verified",
        "total_lemma_a_pairs_verified",
        "total_lemma_b_pairs_verified",
        "total_lemma_c_pairs_verified",
        "paper_n25_state_count",
        "paper_n25_edge_count",
        "all_simple_majority_acyclic",
    )
    try:
        raw_vals = tuple(object.__getattribute__(raw, f) for f in field_names)
    except AttributeError as exc:
        raise ValueError(
            f"{label} is missing required FullVerificationReport attribute: {exc}"
        ) from exc
    vals = _validate_and_normalize_full_report_fields(*raw_vals, label=label)
    fresh = object.__new__(FullVerificationReport)
    for fname, fval in zip(field_names, vals, strict=True):
        object.__setattr__(fresh, fname, fval)
    return fresh


# ---------------------------------------------------------------------------
# 4. Expected Default CLI Specs, Execution, and Formatting
# ---------------------------------------------------------------------------


DEFAULT_POPULATION_SUMMARY_EXPECTED: Tuple[Tuple[int, int, int, int, int], ...] = (
    (1, 3, 0, 0, 0),
    (2, 6, 4, 1, 1),
    (3, 10, 10, 1, 2),
    (4, 15, 20, 2, 4),
    (5, 21, 30, 2, 5),
    (6, 28, 46, 3, 8),
    (7, 36, 58, 3, 9),
    (8, 45, 80, 3, 11),
    (9, 55, 98, 3, 12),
    (10, 66, 126, 4, 14),
    (11, 78, 148, 4, 15),
    (12, 91, 182, 5, 19),
    (13, 105, 208, 5, 20),
    (14, 120, 248, 6, 24),
    (15, 136, 278, 6, 25),
    (16, 153, 324, 7, 29),
    (17, 171, 358, 7, 30),
    (18, 190, 408, 7, 31),
    (19, 210, 446, 7, 32),
    (20, 231, 506, 8, 36),
    (21, 253, 548, 8, 37),
    (22, 276, 612, 9, 41),
    (23, 300, 658, 9, 42),
    (24, 325, 728, 10, 45),
    (25, 351, 778, 10, 46),
    (26, 378, 854, 10, 48),
    (27, 406, 908, 10, 49),
    (28, 435, 990, 11, 53),
    (29, 465, 1048, 11, 54),
    (30, 496, 1134, 12, 58),
    (31, 528, 1196, 12, 59),
    (32, 561, 1292, 13, 62),
    (33, 595, 1358, 13, 63),
    (34, 630, 1458, 13, 65),
    (35, 666, 1528, 13, 66),
    (36, 703, 1634, 14, 70),
    (37, 741, 1708, 14, 71),
    (38, 780, 1820, 15, 74),
    (39, 820, 1898, 15, 75),
    (40, 861, 2016, 16, 80),
    (41, 903, 2098, 16, 81),
    (42, 946, 2222, 16, 83),
    (43, 990, 2308, 16, 84),
    (44, 1035, 2438, 17, 88),
    (45, 1081, 2528, 17, 89),
    (50, 1326, 3146, 19, 101),
    (60, 1891, 4526, 23, 123),
    (61, 1953, 4648, 23, 124),
    (80, 3321, 8036, 31, 169),
    (100, 5151, 12546, 38, 213),
)

DEFAULT_ANALYTIC_BOUNDS_EXPECTED_SPEC = (
    100,
    101,
    201,
    100,
    2550,
    100,
    25,
    2500,
    (0, 1, 2, 3, 4),
    (
        (1, 1, 4),
        (1, 1, 5),
        (1, 1, 6),
        (1, 1, 7),
        (2, 1, 4),
        (2, 1, 5),
        (2, 1, 6),
        (2, 1, 7),
        (3, 1, 4),
        (3, 1, 5),
        (3, 1, 6),
        (3, 1, 7),
        (3, 1, 8),
        (3, 1, 9),
        (3, 1, 10),
        (4, 1, 4),
        (4, 1, 5),
        (4, 1, 6),
        (4, 1, 7),
        (4, 1, 8),
        (4, 1, 9),
        (4, 1, 10),
    ),
    100,
    39030,
    40,
    980,
    True,
)

DEFAULT_NON_MAJORITY_CYCLE_EXPECTED_SPEC = (
    25,
    18,
    6,
    True,
    351,
    880,
    (
        (25, 18, (18, 7, 0), (18, 6, 1), "G2->I", (1, 28), (1, 16), True),
        (25, 18, (18, 6, 1), (17, 7, 1), "G1->G2", (1, 32), (1, 28), True),
        (25, 18, (17, 7, 1), (18, 7, 0), "I->G1", (0, 1), (1, 72), True),
    ),
    (
        (25, 18, (18, 7, 0), (19, 6, 0), "G2->G1", (1, 28), (1, 19), True),
        (25, 18, (19, 6, 0), (18, 6, 1), "G1->I", (1, 19), (1, 16), True),
        (25, 18, (18, 6, 1), (17, 7, 1), "G1->G2", (1, 32), (1, 28), True),
        (25, 18, (17, 7, 1), (18, 7, 0), "I->G1", (0, 1), (1, 72), True),
    ),
    25,
    (4, 5, 6, 18, 19, 20),
    True,
)


def run_full_verification() -> FullVerificationReport:
    """Execute the full verification suite and return a validated report."""
    pop_results = tuple(verify_population(n) for n in DEFAULT_POPULATIONS)
    analytic_result = verify_analytic_bounds()
    non_maj_result = verify_non_majority_cycles()

    pop25 = next(r for r in pop_results if r.population_n == 25)
    fresh = object.__new__(FullVerificationReport)
    object.__setattr__(fresh, "population_results", pop_results)
    object.__setattr__(fresh, "analytic_bounds_result", analytic_result)
    object.__setattr__(fresh, "non_majority_cycle_result", non_maj_result)
    object.__setattr__(fresh, "total_populations_verified", len(pop_results))
    object.__setattr__(
        fresh, "total_states_verified", sum(r.state_count for r in pop_results)
    )
    object.__setattr__(
        fresh, "total_edges_verified", sum(r.edge_count for r in pop_results)
    )
    object.__setattr__(
        fresh,
        "total_lemma_a_pairs_verified",
        sum(r.lemma_a_pairs_checked for r in pop_results),
    )
    object.__setattr__(
        fresh,
        "total_lemma_b_pairs_verified",
        sum(r.lemma_b_pairs_checked for r in pop_results),
    )
    object.__setattr__(
        fresh,
        "total_lemma_c_pairs_verified",
        sum(r.lemma_c_pairs_checked for r in pop_results),
    )
    object.__setattr__(fresh, "paper_n25_state_count", pop25.state_count)
    object.__setattr__(fresh, "paper_n25_edge_count", pop25.edge_count)
    object.__setattr__(
        fresh,
        "all_simple_majority_acyclic",
        all(r.is_acyclic for r in pop_results),
    )
    return fresh


def _precheck_default_cli_report_metadata(report: object) -> None:
    """Cheap single-pass exact-type & default-spec metadata check before heavy allocation."""
    if type(report) is not FullVerificationReport:
        raise ValueError(
            f"report must be an exact FullVerificationReport, got {_safe_type_name(report)}"
        )
    try:
        raw_pops = object.__getattribute__(report, "population_results")
        raw_analytic = object.__getattribute__(report, "analytic_bounds_result")
        raw_non_maj = object.__getattribute__(report, "non_majority_cycle_result")
        raw_total_pops = object.__getattribute__(report, "total_populations_verified")
        raw_all_acyc = object.__getattribute__(report, "all_simple_majority_acyclic")
    except AttributeError as exc:
        raise ValueError(
            f"report is missing required FullVerificationReport attribute: {exc}"
        ) from exc

    total_pops = require_strict_int(raw_total_pops, "report.total_populations_verified")
    if total_pops != len(DEFAULT_POPULATIONS):
        raise ValueError(
            f"Default CLI report must cover {len(DEFAULT_POPULATIONS)} populations, "
            f"got total_populations_verified={total_pops}"
        )
    all_acyc = require_strict_bool(raw_all_acyc, "report.all_simple_majority_acyclic")
    if all_acyc is not True:
        raise ValueError("Default CLI report.all_simple_majority_acyclic must be True")

    pops_tup = require_strict_tuple(raw_pops, "report.population_results")
    if len(pops_tup) != len(DEFAULT_POPULATIONS):
        raise ValueError(
            f"Default CLI report.population_results must have length "
            f"{len(DEFAULT_POPULATIONS)}, got {len(pops_tup)}"
        )
    for idx, (raw_pop, exp_n) in enumerate(
        zip(pops_tup, DEFAULT_POPULATIONS, strict=True)
    ):
        pop_label = f"report.population_results[{idx}]"
        if type(raw_pop) is not PopulationVerificationResult:
            raise ValueError(
                f"{pop_label} must be an exact PopulationVerificationResult, "
                f"got {_safe_type_name(raw_pop)}"
            )
        try:
            pop_n = object.__getattribute__(raw_pop, "population_n")
            pop_t = object.__getattribute__(raw_pop, "threshold_t")
            pop_mono = object.__getattribute__(raw_pop, "threshold_monotone_verified")
            pop_acyc = object.__getattribute__(raw_pop, "is_acyclic")
            pop_topo = object.__getattribute__(raw_pop, "topological_order_verified")
            pop_la_v = object.__getattribute__(raw_pop, "lemma_a_violations")
            pop_lb_v = object.__getattribute__(raw_pop, "lemma_b_violations")
            pop_z2 = object.__getattribute__(raw_pop, "zone2_enter_small_edges")
            pop_lc_v = object.__getattribute__(raw_pop, "lemma_c_violations")
            pop_z1 = object.__getattribute__(raw_pop, "zone1_exit_large_edges")
        except AttributeError as exc:
            raise ValueError(
                f"{pop_label} is missing required PopulationVerificationResult attribute: {exc}"
            ) from exc
        got_n = require_strict_int(pop_n, f"{pop_label}.population_n")
        got_t = require_strict_int(pop_t, f"{pop_label}.threshold_t")
        got_mono = require_strict_bool(
            pop_mono, f"{pop_label}.threshold_monotone_verified"
        )
        got_acyc = require_strict_bool(pop_acyc, f"{pop_label}.is_acyclic")
        got_topo = require_strict_bool(
            pop_topo, f"{pop_label}.topological_order_verified"
        )
        got_la_v = require_strict_int(pop_la_v, f"{pop_label}.lemma_a_violations")
        got_lb_v = require_strict_int(pop_lb_v, f"{pop_label}.lemma_b_violations")
        got_z2 = require_strict_int(pop_z2, f"{pop_label}.zone2_enter_small_edges")
        got_lc_v = require_strict_int(pop_lc_v, f"{pop_label}.lemma_c_violations")
        got_z1 = require_strict_int(pop_z1, f"{pop_label}.zone1_exit_large_edges")
        if got_n != exp_n:
            raise ValueError(
                f"{pop_label}.population_n must be {exp_n}, got {got_n}"
            )
        if got_t != exp_n // 2:
            raise ValueError(
                f"{pop_label}.threshold_t must be {exp_n // 2}, got {got_t}"
            )
        if (
            got_mono is not True
            or got_acyc is not True
            or got_topo is not True
            or got_la_v != 0
            or got_lb_v != 0
            or got_z2 != 0
            or got_lc_v != 0
            or got_z1 != 0
        ):
            raise ValueError(
                f"{pop_label} failed default CLI pre-check flags for n={exp_n}"
            )

    if type(raw_analytic) is not AnalyticBoundsVerificationResult:
        raise ValueError(
            "report.analytic_bounds_result must be an exact "
            f"AnalyticBoundsVerificationResult, got {_safe_type_name(raw_analytic)}"
        )
    try:
        raw_w_r = object.__getattribute__(raw_analytic, "max_wallis_r")
        raw_w_even = object.__getattribute__(raw_analytic, "wallis_even_checked")
        raw_w_all = object.__getattribute__(raw_analytic, "wallis_all_checked")
        raw_m_l = object.__getattribute__(raw_analytic, "max_mills_l")
        raw_m_pairs = object.__getattribute__(raw_analytic, "mills_pairs_checked")
        raw_r_l = object.__getattribute__(raw_analytic, "max_ratio_l")
        raw_r_k = object.__getattribute__(raw_analytic, "max_ratio_k")
        raw_r_pairs = object.__getattribute__(raw_analytic, "ratio_pairs_checked")
        raw_base_l = object.__getattribute__(raw_analytic, "base_case_l_values")
        raw_base_triples = object.__getattribute__(raw_analytic, "base_case_triples")
        raw_alg_l = object.__getattribute__(raw_analytic, "regime1_algebraic_max_l")
        raw_alg_checked = object.__getattribute__(
            raw_analytic, "regime1_algebraic_checked"
        )
        raw_pasc_l = object.__getattribute__(raw_analytic, "pascal_identity_max_l")
        raw_pasc_checked = object.__getattribute__(
            raw_analytic, "pascal_identity_checked"
        )
        raw_all_ok = object.__getattribute__(raw_analytic, "all_bounds_verified")
    except AttributeError as exc:
        raise ValueError(
            "report.analytic_bounds_result is missing required "
            f"AnalyticBoundsVerificationResult attribute: {exc}"
        ) from exc
    w_r = require_strict_int(raw_w_r, "report.analytic_bounds_result.max_wallis_r")
    w_even = require_strict_int(
        raw_w_even, "report.analytic_bounds_result.wallis_even_checked"
    )
    w_all = require_strict_int(
        raw_w_all, "report.analytic_bounds_result.wallis_all_checked"
    )
    m_l = require_strict_int(raw_m_l, "report.analytic_bounds_result.max_mills_l")
    m_pairs = require_strict_int(
        raw_m_pairs, "report.analytic_bounds_result.mills_pairs_checked"
    )
    r_l = require_strict_int(raw_r_l, "report.analytic_bounds_result.max_ratio_l")
    r_k = require_strict_int(raw_r_k, "report.analytic_bounds_result.max_ratio_k")
    r_pairs = require_strict_int(
        raw_r_pairs, "report.analytic_bounds_result.ratio_pairs_checked"
    )
    bl_tup = require_strict_tuple(
        raw_base_l, "report.analytic_bounds_result.base_case_l_values"
    )
    if len(bl_tup) != len(DEFAULT_BASE_CASE_L_VALUES):
        raise ValueError(
            "report.analytic_bounds_result.base_case_l_values must have length "
            f"{len(DEFAULT_BASE_CASE_L_VALUES)}, got {len(bl_tup)}"
        )
    base_l_vals = tuple(
        require_strict_int(
            v, f"report.analytic_bounds_result.base_case_l_values[{i}]"
        )
        for i, v in enumerate(bl_tup)
    )
    base_triples_tup = require_strict_tuple(
        raw_base_triples, "report.analytic_bounds_result.base_case_triples"
    )
    alg_l = require_strict_int(
        raw_alg_l, "report.analytic_bounds_result.regime1_algebraic_max_l"
    )
    alg_checked = require_strict_int(
        raw_alg_checked, "report.analytic_bounds_result.regime1_algebraic_checked"
    )
    pasc_l = require_strict_int(
        raw_pasc_l, "report.analytic_bounds_result.pascal_identity_max_l"
    )
    pasc_checked = require_strict_int(
        raw_pasc_checked, "report.analytic_bounds_result.pascal_identity_checked"
    )
    all_ok = require_strict_bool(
        raw_all_ok, "report.analytic_bounds_result.all_bounds_verified"
    )
    if w_r != DEFAULT_WALLIS_MAX_R:
        raise ValueError(
            f"Default CLI max_wallis_r must be {DEFAULT_WALLIS_MAX_R}, got {w_r}"
        )
    if w_even != DEFAULT_WALLIS_MAX_R + 1:
        raise ValueError(
            f"Default CLI wallis_even_checked must be {DEFAULT_WALLIS_MAX_R + 1}, got {w_even}"
        )
    if w_all != 2 * DEFAULT_WALLIS_MAX_R + 1:
        raise ValueError(
            f"Default CLI wallis_all_checked must be {2 * DEFAULT_WALLIS_MAX_R + 1} "
            f"(max_all_index_m={2 * DEFAULT_WALLIS_MAX_R}), got {w_all}"
        )
    if m_l != DEFAULT_MILLS_MAX_L:
        raise ValueError(
            f"Default CLI max_mills_l must be {DEFAULT_MILLS_MAX_L}, got {m_l}"
        )
    exp_default_mills = ((DEFAULT_MILLS_MAX_L + 1) // 2) * (DEFAULT_MILLS_MAX_L // 2 + 1)
    if m_pairs != exp_default_mills:
        raise ValueError(
            f"Default CLI mills_pairs_checked must be {exp_default_mills}, got {m_pairs}"
        )
    if r_l != DEFAULT_RATIO_MAX_L:
        raise ValueError(
            f"Default CLI max_ratio_l must be {DEFAULT_RATIO_MAX_L}, got {r_l}"
        )
    if r_k != DEFAULT_RATIO_MAX_K:
        raise ValueError(
            f"Default CLI max_ratio_k must be {DEFAULT_RATIO_MAX_K}, got {r_k}"
        )
    exp_default_ratios = DEFAULT_RATIO_MAX_L * DEFAULT_RATIO_MAX_K
    if r_pairs != exp_default_ratios:
        raise ValueError(
            f"Default CLI ratio_pairs_checked must be {exp_default_ratios}, got {r_pairs}"
        )
    if base_l_vals != DEFAULT_BASE_CASE_L_VALUES:
        raise ValueError(
            f"Default CLI base_case_l_values must be {DEFAULT_BASE_CASE_L_VALUES}, "
            f"got {base_l_vals!r}"
        )
    if len(base_triples_tup) != 22:
        raise ValueError(
            f"Default CLI base_case_triples length must be 22, got {len(base_triples_tup)}"
        )
    if alg_l != DEFAULT_REGIME1_ALGEBRAIC_MAX_L:
        raise ValueError(
            f"Default CLI regime1_algebraic_max_l must be "
            f"{DEFAULT_REGIME1_ALGEBRAIC_MAX_L}, got {alg_l}"
        )
    if alg_checked != 39030:
        raise ValueError(
            f"Default CLI regime1_algebraic_checked must be 39030, got {alg_checked}"
        )
    if pasc_l != DEFAULT_PASCAL_MAX_L:
        raise ValueError(
            f"Default CLI pascal_identity_max_l must be {DEFAULT_PASCAL_MAX_L}, got {pasc_l}"
        )
    exp_default_pasc = DEFAULT_PASCAL_MAX_L * (DEFAULT_PASCAL_MAX_L + 9) // 2
    if pasc_checked != exp_default_pasc:
        raise ValueError(
            f"Default CLI pascal_identity_checked must be {exp_default_pasc}, got {pasc_checked}"
        )
    if all_ok is not True:
        raise ValueError(
            "Default CLI analytic_bounds_result.all_bounds_verified must be True"
        )

    if type(raw_non_maj) is not NonMajorityCycleResult:
        raise ValueError(
            "report.non_majority_cycle_result must be an exact "
            f"NonMajorityCycleResult, got {_safe_type_name(raw_non_maj)}"
        )
    try:
        raw_nm_n = object.__getattribute__(raw_non_maj, "population_n")
        raw_nm_t = object.__getattribute__(raw_non_maj, "threshold_t")
        raw_nm_ref_t = object.__getattribute__(raw_non_maj, "reflected_threshold_t")
        raw_nm_ref_id = object.__getattribute__(
            raw_non_maj, "reflection_graph_identical"
        )
        raw_nm_all_t = object.__getattribute__(raw_non_maj, "all_thresholds_checked")
        raw_nm_ok = object.__getattribute__(raw_non_maj, "cycles_verified")
    except AttributeError as exc:
        raise ValueError(
            "report.non_majority_cycle_result is missing required "
            f"NonMajorityCycleResult attribute: {exc}"
        ) from exc
    nm_n = require_strict_int(raw_nm_n, "report.non_majority_cycle_result.population_n")
    nm_t = require_strict_int(raw_nm_t, "report.non_majority_cycle_result.threshold_t")
    nm_ref_t = require_strict_int(
        raw_nm_ref_t, "report.non_majority_cycle_result.reflected_threshold_t"
    )
    nm_ref_id = require_strict_bool(
        raw_nm_ref_id, "report.non_majority_cycle_result.reflection_graph_identical"
    )
    nm_all_t = require_strict_int(
        raw_nm_all_t, "report.non_majority_cycle_result.all_thresholds_checked"
    )
    nm_ok = require_strict_bool(
        raw_nm_ok, "report.non_majority_cycle_result.cycles_verified"
    )
    expected_ref_t = DEFAULT_NON_MAJORITY_N - 1 - DEFAULT_NON_MAJORITY_T
    if (
        nm_n != DEFAULT_NON_MAJORITY_N
        or nm_t != DEFAULT_NON_MAJORITY_T
        or nm_ref_t != expected_ref_t
        or nm_ref_id is not True
        or nm_all_t != DEFAULT_NON_MAJORITY_N
        or nm_ok is not True
    ):
        raise ValueError(
            "Default CLI non_majority_cycle_result does not match expected "
            f"(n={DEFAULT_NON_MAJORITY_N}, t={DEFAULT_NON_MAJORITY_T}, "
            f"reflected_t={expected_ref_t}) parameters"
        )


def _validate_default_cli_report(report: object) -> FullVerificationReport:
    """Strictly validate AND mathematically re-verify every entry of the default CLI report."""
    _precheck_default_cli_report_metadata(report)
    rep = validate_full_verification_report(report, "report")

    got_pop_summaries = tuple(r.summary_tuple() for r in rep.population_results)
    _require_condition(
        got_pop_summaries == DEFAULT_POPULATION_SUMMARY_EXPECTED,
        "Default CLI report population_results does not match exact canonical summaries",
    )
    _require_condition(
        rep.analytic_bounds_result.canonical_spec()
        == DEFAULT_ANALYTIC_BOUNDS_EXPECTED_SPEC,
        "Default CLI report analytic_bounds_result does not match exact canonical spec",
    )
    _require_condition(
        rep.non_majority_cycle_result.canonical_spec()
        == DEFAULT_NON_MAJORITY_CYCLE_EXPECTED_SPEC,
        "Default CLI report non_majority_cycle_result does not match exact canonical spec",
    )
    _require_condition(
        rep.total_populations_verified == 50,
        f"Expected 50 verified populations, got {rep.total_populations_verified}",
    )
    _require_condition(
        rep.total_states_verified == 30937,
        f"Expected 30937 verified states, got {rep.total_states_verified}",
    )
    _require_condition(
        rep.total_edges_verified == 72240,
        f"Expected 72240 verified edges, got {rep.total_edges_verified}",
    )
    _require_condition(
        rep.total_lemma_a_pairs_verified == 15103,
        f"Expected 15103 Lemma A pairs, got {rep.total_lemma_a_pairs_verified}",
    )
    _require_condition(
        rep.total_lemma_b_pairs_verified == 14398,
        f"Expected 14398 Lemma B pairs, got {rep.total_lemma_b_pairs_verified}",
    )
    _require_condition(
        rep.total_lemma_c_pairs_verified == 14487,
        f"Expected 14487 Lemma C pairs, got {rep.total_lemma_c_pairs_verified}",
    )
    _require_condition(
        rep.paper_n25_state_count == PAPER_N25_STATE_COUNT,
        f"Expected n=25 state count {PAPER_N25_STATE_COUNT}, got {rep.paper_n25_state_count}",
    )
    _require_condition(
        rep.paper_n25_edge_count == PAPER_N25_EDGE_COUNT,
        f"Expected n=25 edge count {PAPER_N25_EDGE_COUNT}, got {rep.paper_n25_edge_count}",
    )
    return rep


def _format_rational_pair(pair: RationalPair) -> str:
    """Format a canonical RationalPair as num or num/den."""
    return f"{pair[0]}" if pair[1] == 1 else f"{pair[0]}/{pair[1]}"


def _format_validated_report(rep: FullVerificationReport) -> str:
    """Format an already-detached FullVerificationReport as an exact plain-text summary."""
    lines: List[str] = [
        "=== Stochastic Voting Structural Acyclicity: Exact Pure-Rational Verification ===",
        "",
        f"1. Simple-Majority DAG & Three-Barrier Verification ({rep.total_populations_verified} populations)",
        f"   Populations covered: n in 1..45 plus (50, 60, 61, 80, 100)",
        f"   Totals: states={rep.total_states_verified}, edges={rep.total_edges_verified}, "
        f"Lemma A={rep.total_lemma_a_pairs_verified} (0 violations), "
        f"Lemma B={rep.total_lemma_b_pairs_verified} (0 violations), "
        f"Lemma C={rep.total_lemma_c_pairs_verified} (0 violations)",
        f"   Paper anchor n=25 (t=12): states={rep.paper_n25_state_count}, "
        f"edges={rep.paper_n25_edge_count}, acyclic=True",
    ]
    anchor_ns = (1, 2, 3, 10, 25, 39, 45, 50, 60, 61, 80, 100)
    for r in rep.population_results:
        if r.population_n in anchor_ns:
            lines.append(
                f"   n={r.population_n:3d} t={r.threshold_t:2d} "
                f"states={r.state_count:4d} edges={r.edge_count:5d} "
                f"M(n)={r.threshold_m:2d} depth={r.longest_path_length:3d} "
                f"eq={r.equilibrium_count} A/B/C=({r.lemma_a_pairs_checked}/{r.lemma_b_pairs_checked}/{r.lemma_c_pairs_checked}) OK"
            )

    ab = rep.analytic_bounds_result
    lines.append("")
    lines.append("2. Exact Analytic Bounds & Finite Base Cases")
    lines.append(
        f"   Wallis bounds: even r in 0..{ab.max_wallis_r} ({ab.wallis_even_checked} cases), "
        f"all m in 0..{2 * ab.max_wallis_r} ({ab.wallis_all_checked} cases) OK"
    )
    lines.append(
        f"   Mill's ratio (2k > l): l in 0..{ab.max_mills_l} ({ab.mills_pairs_checked} pairs) OK"
    )
    lines.append(
        f"   Central-binomial ratio: l in 1..{ab.max_ratio_l}, k in 1..{ab.max_ratio_k} "
        f"({ab.ratio_pairs_checked} pairs) OK"
    )
    lines.append(
        f"   Regime-1 base cases l in {ab.base_case_l_values}: {len(ab.base_case_triples)} feasible triples OK; "
        f"algebraic Regime-1 (5 <= l <= {ab.regime1_algebraic_max_l}): {ab.regime1_algebraic_checked} triples OK"
    )
    lines.append(
        f"   Eq. e:vsN Pascal identity (1 <= l <= {ab.pascal_identity_max_l}): "
        f"{ab.pascal_identity_checked} pairs OK"
    )

    nm = rep.non_majority_cycle_result
    lines.append("")
    lines.append(
        f"3. Non-Simple-Majority Counterexamples (n={nm.population_n}, t={nm.threshold_t}, "
        f"reflected t={nm.reflected_threshold_t})"
    )
    lines.append(
        f"   Digraph: states={nm.state_count}, edges={nm.edge_count}, "
        f"reflection_graph_identical={nm.reflection_graph_identical}"
    )
    lines.append(
        f"   Exhaustive t in 0..{nm.all_thresholds_checked - 1} cyclic thresholds: "
        f"{nm.cyclic_thresholds}"
    )
    lines.append("   Explicit 3-cycle:")
    for step in nm.three_cycle:
        lines.append(
            f"     {step.from_state} -> {step.to_state} [{step.move_kind:6s}] "
            f"ECG^2: {_format_rational_pair(step.before_ecg_squared)} < "
            f"{_format_rational_pair(step.after_ecg_squared)}"
        )
    lines.append("   Explicit 4-cycle:")
    for step in nm.four_cycle:
        lines.append(
            f"     {step.from_state} -> {step.to_state} [{step.move_kind:6s}] "
            f"ECG^2: {_format_rational_pair(step.before_ecg_squared)} < "
            f"{_format_rational_pair(step.after_ecg_squared)}"
        )

    lines.append("")
    lines.append("ALL STOCHASTIC VOTING ACYCLICITY CHECKS PASSED.")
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
