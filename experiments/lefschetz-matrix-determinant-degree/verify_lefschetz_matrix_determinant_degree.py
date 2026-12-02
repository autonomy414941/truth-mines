#!/usr/bin/env python3
"""Exact pure-Python computational verifier for arXiv:2612.00554v1 Conjecture 3.7.

Accompanies the Lean 4 formalization resolving Conjecture 3.7 (``\\label{degree-conj}``)
of Matthew Davidson Booth and Adela Vraciu (``arXiv:2612.00554v1``, *A family of
matrices detecting the weak Lefschetz property for monomial almost complete
intersections in three variables*).

For valid integer triples ``(K, L, a3)`` satisfying ``K >= 1``, ``a3 >= 1``, and
``K + a3 <= L <= 2 * K``, set ``delta = L - K`` and ``S = L - 2 * K + 2 * a3``
(equivalently ``delta - K + 2 * a3``). Booth and Vraciu conjectured that for
``eps in {0, 1}``,

    deg det A^(eps)(t) = L^2 - a3 * delta + max(0, S - 3).

The true exact degree for all valid triples and both parities ``eps in {0, 1}`` is

    deg det A^(eps)(t) = L^2 - a3 * delta + max_{0 <= k <= a3} k * (S - 3 * k),

which agrees with Conjecture 3.7 if and only if ``S <= 9``. The smallest
counterexample is ``(K, L, a3) = (5, 10, 5)`` (``S = 10``, ``k* = 2``, true degree
``83`` vs conjectured ``82``).

This script independently verifies:
  1. Exact polynomial matrix construction of ``A^(eps)(t)`` directly from
     Equations (left-side-entries) and (right-side-entries) of arXiv:2612.00554v1,
     together with the exact Double Pascal unimodular reduction
     ``P_L * A^(eps)(t) * P_R = A_tilde^(eps)(t)`` (``det(P_L) = det(P_R) = 1``)
     verified entrywise over ``Q[t]``.
  2. Exact determinant degree and signed leading coefficient of ``det(A^(eps)(t))``
     via exact two-prime modular polynomial evaluation and Newton forward
     differences modulo ``1000000007`` and ``1000000009`` at ``D + 2`` points across
     all 84 valid triples with ``1 <= K <= 7`` plus the larger key witnesses
     ``(8, 16, 8)`` and ``(9, 17, 8)`` for both ``eps in {0, 1}`` (172 cases total),
     cross-checked against direct exact ``Fraction`` polynomial interpolation over
     ``Q`` on key triples including ``(3, 5, 2)``, ``(4, 7, 2)``, and ``(5, 10, 5)``.
  3. Exact scaled-by-8 integer dual potentials ``(8 * u_i, 8 * v_j)`` and exact
     ``Fraction`` Gaussian elimination of the leading-term matrix ``M_inf`` across
     all 172 cases:
       - ``8 * deg(entry) <= 8 * u_i + 8 * v_j`` on every entry and
         ``sum(8 * u_i) + sum(8 * v_j) == 8 * true_degree``.
       - Non-tie regime (not ``(S >= 3 and S % 6 == 3)``, including negative
         ``S = -3`` such as ``(6, 7, 1)`` which has unique maximizer ``k = 0``):
         all 12 off-diagonal blocks of ``M_inf`` are identically zero (strictly
         block-diagonal) and ``|det(M_inf)| == D_k > 0`` matches the exact
         factorial-Toeplitz product.
       - Tie regime (``S >= 3`` with ``S % 6 == 3``, i.e., ``S = 6 * k + 3``
         for integer ``k >= 0``): ``|det(M_inf)|`` equals either
         ``D_k + D_{k+1}`` or ``|D_{k+1} - D_k|``, and the exact rational ratio
         ``D_{k+1} / D_k > 1`` matches the ``m``-factor telescoping product with
         common pair sum ``L`` where every factor exceeds ``1``.
  4. Exact iff classification ``(true_degree == conjectured_degree) == (S <= 9)``
     across all 172 cases.

All arithmetic uses exact built-in ``int`` and ``fractions.Fraction`` only. No
floating-point literals, no ``assert`` statements, no ``dict`` fields on
dataclasses, and no mapping proxies appear anywhere in this module.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import inspect
import math
from typing import Callable, Dict, List, Sequence, Tuple


PRIME_1: int = 1000000007
PRIME_2: int = 1000000009
PRIME_PRODUCT: int = PRIME_1 * PRIME_2

MAX_COMPUTATIONAL_L: int = 64
MAX_INTERP_DEGREE_BOUND: int = 8192

DEFAULT_SUITE_NAME: str = "lefschetz_matrix_determinant_degree_core"

DEFAULT_PASCAL_WITNESS_TRIPLES: Tuple[Tuple[int, int, int], ...] = (
    (3, 5, 2),
    (4, 7, 2),
    (5, 10, 5),
    (6, 11, 5),
    (6, 12, 6),
    (8, 16, 8),
    (9, 17, 8),
)

DEFAULT_EXACT_Q_WITNESS_TRIPLES: Tuple[Tuple[int, int, int], ...] = (
    (1, 2, 1),
    (3, 5, 2),
    (4, 7, 2),
    (5, 10, 5),
)

_TYPE_NAME_DESCR = type.__dict__["__name__"]


class VerificationFailure(RuntimeError):
    """Raised when a mathematical verification invariant fails."""


# ---------------------------------------------------------------------------
# Strict Type & Boundary Validation Helpers
# ---------------------------------------------------------------------------


def _safe_type_name(obj: object) -> str:
    """Return the exact class name without invoking metaclass __name__ descriptors."""
    cls = type(obj)
    try:
        raw_name = _TYPE_NAME_DESCR.__get__(cls, type)
    except Exception:
        return "<untrusted-type>"
    if type(raw_name) is str:
        return raw_name
    return "<untrusted-type>"


def _require_condition(condition: object, message: str) -> None:
    """Explicit invariant check immune to python3 -O optimization."""
    if type(condition) is not bool:
        raise ValueError(
            f"condition must be an exact bool, got {_safe_type_name(condition)}"
        )
    if not condition:
        raise VerificationFailure(message)


def require_strict_int(value: object, label: str = "value") -> int:
    """Validate that value is an exact built-in int (rejecting bool and int subclasses)."""
    if type(value) is not int:
        raise ValueError(f"{label} must be an exact int, got {_safe_type_name(value)}")
    return value


def require_strict_bool(value: object, label: str = "value") -> bool:
    """Validate that value is an exact built-in bool."""
    if type(value) is not bool:
        raise ValueError(f"{label} must be an exact bool, got {_safe_type_name(value)}")
    return value


def require_strict_str(value: object, label: str = "value") -> str:
    """Validate that value is an exact built-in str (rejecting str subclasses)."""
    if type(value) is not str:
        raise ValueError(f"{label} must be an exact str, got {_safe_type_name(value)}")
    return value


def require_nonempty_str(value: object, label: str = "value") -> str:
    """Validate exact built-in str first, then require non-empty length."""
    text = require_strict_str(value, label)
    if len(text) == 0:
        raise ValueError(f"{label} must be a non-empty str")
    return text


def require_strict_tuple(value: object, label: str = "value") -> Tuple[object, ...]:
    """Validate that value is an exact built-in tuple (rejecting tuple subclasses)."""
    if type(value) is not tuple:
        raise ValueError(f"{label} must be an exact tuple, got {_safe_type_name(value)}")
    return value


def require_reduced_fraction_pair(
    value: object,
    label: str = "fraction",
) -> Tuple[int, int]:
    """Validate canonical reduced exact-int pair (num, den) with den > 0, gcd(|num|, den) == 1."""
    raw = require_strict_tuple(value, label)
    if len(raw) != 2:
        raise ValueError(f"{label} must be a 2-tuple (num, den), got length {len(raw)}")
    num = require_strict_int(raw[0], f"{label}[0]")
    den = require_strict_int(raw[1], f"{label}[1]")
    if den <= 0:
        raise ValueError(f"{label} denominator must be > 0, got {den}")
    if math.gcd(abs(num), den) != 1:
        raise ValueError(f"{label} ({num}, {den}) is not in lowest terms")
    return (num, den)


def _require_strict_fraction(value: object, label: str = "fraction") -> Tuple[int, int]:
    """Validate an exact built-in Fraction with exact int numerator and positive int denominator."""
    if type(value) is not Fraction:
        raise ValueError(f"{label} must be an exact Fraction, got {_safe_type_name(value)}")
    try:
        num = value.numerator
        den = value.denominator
    except AttributeError as exc:
        raise ValueError(f"{label} is an uninitialized Fraction") from exc
    if type(num) is not int or type(den) is not int:
        raise ValueError(
            f"{label} must have exact int numerator and denominator, "
            f"got ({_safe_type_name(num)}, {_safe_type_name(den)})"
        )
    if den <= 0:
        raise ValueError(f"{label} denominator must be > 0, got {den}")
    if den != 1 and math.gcd(abs(num), den) != 1:
        raise ValueError(f"{label} ({num}, {den}) is not in lowest terms")
    return (num, den)


def fraction_to_pair(value: Fraction) -> Tuple[int, int]:
    """Convert an exact Fraction into its canonical reduced (num, den) exact-int pair."""
    return _require_strict_fraction(value, "fraction")


def pair_to_fraction(pair: Tuple[int, int], label: str = "fraction") -> Fraction:
    """Convert a validated canonical reduced (num, den) pair to an exact Fraction."""
    num, den = require_reduced_fraction_pair(pair, label)
    return Fraction(num, den)


def fraction_pair_mod(pair: Tuple[int, int], mod: int) -> int:
    """Reduce a canonical exact rational pair (num, den) modulo prime mod."""
    num, den = require_reduced_fraction_pair(pair, "pair")
    p = require_strict_int(mod, "mod")
    if p <= 1:
        raise ValueError(f"mod must be > 1, got {p}")
    den_mod = den % p
    if den_mod == 0:
        raise ValueError(f"denominator {den} is divisible by mod {p}")
    return ((num % p) * pow(den_mod, -1, p)) % p


def _require_computational_bound(l_val: int, label: str = "L") -> int:
    """Reject parameter sizes above MAX_COMPUTATIONAL_L before factorial or matrix work."""
    if l_val > MAX_COMPUTATIONAL_L:
        raise ValueError(
            f"{label} exceeds computational bound MAX_COMPUTATIONAL_L={MAX_COMPUTATIONAL_L}: "
            f"got {l_val}"
        )
    return l_val


def validate_triple_parameters(
    K: object,
    L: object,
    a3: object,
) -> Tuple[int, int, int]:
    """Validate exact Booth-Vraciu parameters (K, L, a3) under K, a3 >= 1 and K + a3 <= L <= 2K."""
    k_val = require_strict_int(K, "K")
    l_val = require_strict_int(L, "L")
    a3_val = require_strict_int(a3, "a3")
    if k_val < 1:
        raise ValueError(f"K must be >= 1, got {k_val}")
    if a3_val < 1:
        raise ValueError(f"a3 must be >= 1, got {a3_val}")
    if l_val < k_val + a3_val or l_val > 2 * k_val:
        raise ValueError(
            f"L must satisfy K + a3 <= L <= 2*K ({k_val + a3_val} <= L <= {2 * k_val}), "
            f"got L={l_val}"
        )
    return (k_val, l_val, a3_val)


def validate_case_parameters(
    K: object,
    L: object,
    a3: object,
    eps: object,
) -> Tuple[int, int, int, int]:
    """Validate exact (K, L, a3, eps) with eps in {0, 1}."""
    k_val, l_val, a3_val = validate_triple_parameters(K, L, a3)
    eps_val = require_strict_int(eps, "eps")
    if eps_val != 0 and eps_val != 1:
        raise ValueError(f"eps must be 0 or 1, got {eps_val}")
    return (k_val, l_val, a3_val, eps_val)


# ---------------------------------------------------------------------------
# Closed-Form Invariants, Dual Weights, & Factorial-Toeplitz Determinants
# ---------------------------------------------------------------------------


def compute_degree_invariants(
    K: int,
    L: int,
    a3: int,
) -> Tuple[int, int, int, bool, int, int, int, bool]:
    """Return (delta, S, optimal_k, is_tie, true_deg, conj_deg, excess, conj_holds).

    Tie points occur iff S >= 3 with S % 6 == 3 (equivalently S = 6*k + 3 for integer
    k >= 0, which automatically satisfies k < a3); negative S = -3 (such as (6, 7, 1))
    has unique maximizer k = 0. At tie points optimal_k is the lower tie index k
    (so both k and k + 1 attain the maximum k*(S - 3*k)).
    """
    k_val, l_val, a3_val = validate_triple_parameters(K, L, a3)
    delta = l_val - k_val
    s_val = l_val - 2 * k_val + 2 * a3_val
    is_tie = (s_val >= 3) and (s_val % 6 == 3) and ((s_val - 3) // 6 < a3_val)
    if is_tie:
        opt_k = (s_val - 3) // 6
    else:
        opt_k = max(0, min(a3_val, (s_val + 3) // 6))

    # Evaluate the concave quadratic bonus m*(S - 3*m) at opt_k and neighbors (and exhaustively for small a3).
    best_bonus = 0
    if a3_val <= MAX_COMPUTATIONAL_L:
        for m in range(a3_val + 1):
            val = m * (s_val - 3 * m)
            if val > best_bonus:
                best_bonus = val
    else:
        for cand in (0, a3_val, opt_k - 1, opt_k, opt_k + 1):
            if 0 <= cand <= a3_val:
                val = cand * (s_val - 3 * cand)
                if val > best_bonus:
                    best_bonus = val

    opt_bonus = opt_k * (s_val - 3 * opt_k)
    _require_condition(
        opt_bonus == best_bonus,
        f"optimal_k={opt_k} bonus {opt_bonus} != max bonus {best_bonus} for {(k_val, l_val, a3_val)}",
    )
    if is_tie:
        next_bonus = (opt_k + 1) * (s_val - 3 * (opt_k + 1))
        _require_condition(
            next_bonus == best_bonus,
            f"tie k+1={opt_k + 1} bonus {next_bonus} != max bonus {best_bonus}",
        )

    base = l_val * l_val - a3_val * delta
    true_deg = base + best_bonus
    conj_bonus = s_val - 3 if s_val > 3 else 0
    conj_deg = base + conj_bonus
    excess = true_deg - conj_deg
    conj_holds = true_deg == conj_deg
    _require_condition(
        conj_holds == (s_val <= 9),
        f"iff classification failed for {(k_val, l_val, a3_val)}: "
        f"S={s_val}, true_deg={true_deg}, conj_deg={conj_deg}",
    )
    return (delta, s_val, opt_k, is_tie, true_deg, conj_deg, excess, conj_holds)


def exact_det_degree(K: int, L: int, a3: int) -> int:
    """Return the exact determinant degree L^2 - a3*delta + max_{0 <= k <= a3} k*(S - 3*k)."""
    _, _, _, _, true_deg, _, _, _ = compute_degree_invariants(K, L, a3)
    return true_deg


def compute_explicit_dual_weights_scaled8(
    K: int,
    L: int,
    a3: int,
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Compute exact integer dual potentials (8*u_i, 8*v_j) on A_tilde^(eps)(t)."""
    k_val, l_val, a3_val = validate_triple_parameters(K, L, a3)
    _require_computational_bound(l_val, "L")
    delta, s_val, opt_k, is_tie, _, _, _, _ = compute_degree_invariants(
        k_val, l_val, a3_val
    )
    n_size = 2 * l_val

    if is_tie:
        beta8 = 8
        c8 = 8 * (k_val - delta - a3_val + 3 * opt_k + 1)
        cr8 = 8 * opt_k
    else:
        c_lo = k_val - delta - a3_val + 3 * opt_k - 2
        if opt_k == 0:
            beta8 = 6
            c8 = 8 * c_lo + beta8 + 12
            cr8 = 0
        elif opt_k < a3_val:
            lo = max(0, s_val - 6 * opt_k + 1)
            hi = min(4, s_val - 6 * opt_k + 3)
            beta8 = lo + hi
            c8 = 8 * c_lo + 3 * (lo + hi)
            cr8 = 8 * (opt_k - 1) + (lo + hi)
        else:
            beta8 = 4
            c8 = 8 * c_lo + 12
            cr8 = 8 * (a3_val - 2 * opt_k - 1) - c8

    ru8 = [0] * n_size
    cv8 = [0] * n_size
    for i in range(1, opt_k + 1):
        ru8[i - 1] = 8 * (a3_val - i) - cr8
    for i in range(opt_k + 1, l_val + 1):
        ru8[i - 1] = 8 * i + c8
    for i in range(l_val + 1, n_size - a3_val + opt_k + 1):
        ru8[i - 1] = 8 * (n_size - a3_val + opt_k - i) + beta8
    for i in range(n_size - a3_val + opt_k + 1, n_size + 1):
        ru8[i - 1] = 0

    for j in range(1, l_val - opt_k + 1):
        cv8[j - 1] = 8 * (k_val - j) - c8
    for j in range(l_val - opt_k + 1, n_size - a3_val + 1):
        cv8[j - 1] = 8 * (j + delta - (n_size - a3_val + opt_k)) - beta8
    for r in range(opt_k):
        cv8[n_size - a3_val + r] = cr8 - 8 * r
    for r in range(opt_k, a3_val):
        cv8[n_size - a3_val + r] = 0

    return (tuple(ru8), tuple(cv8))


def det_fraction_matrix(matrix: Sequence[Sequence[Fraction]]) -> Fraction:
    """Compute exact determinant of a square Fraction matrix via Bareiss elimination."""
    if type(matrix) is not list and type(matrix) is not tuple:
        raise TypeError(
            f"matrix must be a list or tuple of rows, got {_safe_type_name(matrix)}"
        )
    n = len(matrix)
    if n == 0:
        return Fraction(1)
    # Pass 1: validate container types, exact squareness, and every entry strictly
    # across ALL rows before any denominator clearing (math.lcm) or elimination.
    for r_idx, row in enumerate(matrix):
        if type(row) is not list and type(row) is not tuple:
            raise TypeError(
                f"matrix row {r_idx} must be a list or tuple, got {_safe_type_name(row)}"
            )
        if len(row) != n:
            raise ValueError(
                f"matrix must be square ({n}x{n}), got row {r_idx} of length {len(row)}"
            )
    parsed_rows: List[List[Tuple[int, int]]] = []
    for r_idx, row in enumerate(matrix):
        parsed_row: List[Tuple[int, int]] = []
        for c_idx, entry in enumerate(row):
            parsed_row.append(
                _require_strict_fraction(entry, f"matrix[{r_idx}][{c_idx}]")
            )
        parsed_rows.append(parsed_row)

    # Pass 2: clear row denominators via math.lcm and run Bareiss integer elimination.
    int_mat: List[List[int]] = []
    denom_prod = 1
    for parsed_row in parsed_rows:
        row_lcm = 1
        for _, den in parsed_row:
            if den != 1:
                row_lcm = math.lcm(row_lcm, den)
        denom_prod *= row_lcm
        int_mat.append([num * (row_lcm // den) for num, den in parsed_row])

    sign = 1
    prev_piv = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if int_mat[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return Fraction(0)
        if piv != col:
            int_mat[col], int_mat[piv] = int_mat[piv], int_mat[col]
            sign = -sign
        row_c = int_mat[col]
        pv = row_c[col]
        for r in range(col + 1, n):
            ar = int_mat[r]
            v = ar[col]
            if v == 0:
                if pv != prev_piv:
                    for c in range(col + 1, n):
                        if ar[c] != 0:
                            ar[c] = (ar[c] * pv) // prev_piv
            else:
                for c in range(col + 1, n):
                    ar[c] = (pv * ar[c] - v * row_c[c]) // prev_piv
        prev_piv = pv
    return Fraction(sign * int_mat[n - 1][n - 1], denom_prod)


def factorial_toeplitz_matrix(size: int, shift: int) -> List[List[Fraction]]:
    """Build the size x size matrix with (i, j)-entry 1/(i - j + shift)! (0 if < 0)."""
    n = require_strict_int(size, "size")
    s = require_strict_int(shift, "shift")
    if n < 0:
        raise ValueError(f"size must be >= 0, got {n}")
    if s < 0:
        raise ValueError(f"shift must be >= 0, got {s}")
    if n > 2 * MAX_COMPUTATIONAL_L or n + s > 4 * MAX_COMPUTATIONAL_L:
        raise ValueError(
            f"factorial_toeplitz_matrix parameters (size={n}, shift={s}) exceed computational bound"
        )
    mat: List[List[Fraction]] = []
    for i in range(1, n + 1):
        row: List[Fraction] = []
        for j in range(1, n + 1):
            d = i - j + s
            row.append(Fraction(1, math.factorial(d)) if d >= 0 else Fraction(0))
        mat.append(row)
    return mat


def factorial_toeplitz_det_closed_form(size: int, shift: int) -> Fraction:
    """Exact Vandermonde closed form prod_{q=0}^{size-1} q! / (shift + q)!."""
    n = require_strict_int(size, "size")
    s = require_strict_int(shift, "shift")
    if n < 0:
        raise ValueError(f"size must be >= 0, got {n}")
    if s < 0:
        raise ValueError(f"shift must be >= 0, got {s}")
    if n > 2 * MAX_COMPUTATIONAL_L or n + s > 4 * MAX_COMPUTATIONAL_L:
        raise ValueError(
            f"factorial_toeplitz_det_closed_form parameters (size={n}, shift={s}) exceed computational bound"
        )
    res = Fraction(1)
    for q in range(n):
        res *= Fraction(math.factorial(q), math.factorial(s + q))
    return res


def compute_block_det_k(K: int, L: int, a3: int, k: int) -> Fraction:
    """Compute exact positive block-product determinant D_k for index k in [0, a3]."""
    k_val, l_val, a3_val = validate_triple_parameters(K, L, a3)
    k_idx = require_strict_int(k, "k")
    if k_idx < 0 or k_idx > a3_val:
        raise ValueError(f"k must lie in [0, {a3_val}], got {k_idx}")
    _require_computational_bound(l_val, "L")
    delta = l_val - k_val
    res = Fraction(1)
    # TR_k block: prod_{q=0}^{k-1} q! / (a3 - 1 - q)!
    for q in range(k_idx):
        res *= Fraction(math.factorial(q), math.factorial(a3_val - 1 - q))
    # TL_{L-k} block: prod_{q=0}^{L-k-1} q! / (K + k + q)!
    res *= factorial_toeplitz_det_closed_form(l_val - k_idx, k_val + k_idx)
    # BM_{L-a3+k} block: prod_{q=0}^{L-a3+k-1} q! / (delta - k + q)!
    res *= factorial_toeplitz_det_closed_form(l_val - a3_val + k_idx, delta - k_idx)
    return res


def compute_tie_telescoping_ratio(
    K: int,
    L: int,
    a3: int,
    k: int,
) -> Tuple[int, Fraction]:
    """Compute m-factor telescoping product for D_{k+1} / D_k at tie point S = 6*k + 3 (k >= 0).

    Returns (m, ratio) where m = a3 - 2*k - 1 >= 1 and every factor has common pair
    sum L with strictly larger numerator product than denominator product.
    """
    k_val, l_val, a3_val = validate_triple_parameters(K, L, a3)
    k_idx = require_strict_int(k, "k")
    delta = l_val - k_val
    s_val = l_val - 2 * k_val + 2 * a3_val
    if s_val < 3 or s_val != 6 * k_idx + 3 or not (0 <= k_idx < a3_val):
        raise ValueError(
            f"{(k_val, l_val, a3_val)} with k={k_idx} is not a tie point (S={s_val})"
        )
    _require_computational_bound(l_val, "L")
    m = a3_val - 2 * k_idx - 1
    _require_condition(
        m >= 1,
        f"tie factor count m={m} must be >= 1 for {(k_val, l_val, a3_val)}, k={k_idx}",
    )
    ratio = Fraction(1)
    for j in range(1, m + 1):
        a = delta - k_idx - 1 + j
        b = k_val + k_idx + 1 - j
        c = k_idx + j
        d = l_val - k_idx - j
        _require_condition(
            a + b == l_val and c + d == l_val,
            f"telescoping factor pair sums must equal L={l_val}: ({a}+{b}), ({c}+{d})",
        )
        _require_condition(
            c > 0 and d > 0 and a * b > c * d,
            f"telescoping factor ({a}*{b})/({c}*{d}) must strictly exceed 1",
        )
        ratio *= Fraction(a * b, c * d)
    _require_condition(ratio > 1, f"tie ratio {ratio} must strictly exceed 1")
    return (m, ratio)


def verify_dual_certificate(
    K: int,
    L: int,
    a3: int,
    eps: int,
    row_weights_8: Tuple[int, ...],
    col_weights_8: Tuple[int, ...],
    opt_k: int,
    true_degree: int,
) -> Tuple[int, Fraction]:
    """Verify dual weight inequalities on every entry of A_tilde^(eps)(t) and compute det(M_inf).

    Returns (off_diagonal_nonzero_count, det_m_inf).
    """
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    k_idx = require_strict_int(opt_k, "opt_k")
    deg_val = require_strict_int(true_degree, "true_degree")
    n_size = 2 * l_val
    delta = l_val - k_val
    left_cols = n_size - a3_val

    ru_raw = require_strict_tuple(row_weights_8, "row_weights_8")
    cv_raw = require_strict_tuple(col_weights_8, "col_weights_8")
    if len(ru_raw) != n_size or len(cv_raw) != n_size:
        raise ValueError(
            f"dual weight tuples must have length {n_size}, "
            f"got ({len(ru_raw)}, {len(cv_raw)})"
        )
    _require_computational_bound(l_val, "L")
    ru8 = tuple(require_strict_int(x, f"row_weights_8[{i}]") for i, x in enumerate(ru_raw))
    cv8 = tuple(require_strict_int(x, f"col_weights_8[{j}]") for j, x in enumerate(cv_raw))

    if sum(ru8) + sum(cv8) != 8 * deg_val:
        raise ValueError(
            f"sum(8*u) + sum(8*v) = {sum(ru8) + sum(cv8)} != 8 * {deg_val}"
        )

    # 4x4 block partition corresponding to index opt_k.
    def _row_block(r0: int) -> int:
        if r0 < k_idx:
            return 0
        if r0 < l_val:
            return 1
        if r0 < left_cols + k_idx:
            return 2
        return 3

    def _col_block(c0: int) -> int:
        if c0 < l_val - k_idx:
            return 1
        if c0 < left_cols:
            return 2
        if c0 < left_cols + k_idx:
            return 0
        return 3

    m_inf = [[Fraction(0)] * n_size for _ in range(n_size)]
    off_diag_nz = 0

    for i in range(1, n_size + 1):
        r0 = i - 1
        rb = _row_block(r0)
        u_i = ru8[r0]
        for j in range(1, left_cols + 1):
            c0 = j - 1
            d = (i - j + k_val) if i <= l_val else (j - i + delta)
            if d >= 0:
                rhs = u_i + cv8[c0]
                if 8 * d > rhs:
                    raise ValueError(
                        f"dual inequality violated at left entry ({i}, {j}): "
                        f"8*{d} > {rhs}"
                    )
                if 8 * d == rhs:
                    m_inf[r0][c0] = Fraction(1, math.factorial(d))
                    if rb != _col_block(c0):
                        off_diag_nz += 1
        for r in range(a3_val):
            c0 = left_cols + r
            if i <= l_val:
                m = a3_val - i - r
                if m >= 0:
                    rhs = u_i + cv8[c0]
                    if 8 * m > rhs:
                        raise ValueError(
                            f"dual inequality violated at top-right entry ({i}, {c0 + 1}): "
                            f"8*{m} > {rhs}"
                        )
                    if 8 * m == rhs:
                        sgn = -1 if ((delta + r + 1) & 1) else 1
                        m_inf[r0][c0] = Fraction(sgn, math.factorial(m))
                        if rb != _col_block(c0):
                            off_diag_nz += 1
            else:
                m = a3_val - 1 - r
                if n_size - i >= m:
                    rhs = u_i + cv8[c0]
                    if 0 > rhs:
                        raise ValueError(
                            f"dual inequality violated at bottom-right entry ({i}, {c0 + 1}): "
                            f"0 > {rhs}"
                        )
                    if 0 == rhs:
                        sgn = -1 if ((i - k_val + eps_val + r) & 1) else 1
                        m_inf[r0][c0] = Fraction(sgn * math.comb(n_size - i, m))
                        if rb != _col_block(c0):
                            off_diag_nz += 1

    det_val = det_fraction_matrix(m_inf)
    return (off_diag_nz, det_val)


# ---------------------------------------------------------------------------
# Exact Polynomial Matrix Construction & Double Pascal Unimodular Reduction
# ---------------------------------------------------------------------------


_POLY_FALLING_CACHE: Dict[Tuple[int, int], Tuple[int, ...]] = {}


def _poly_falling_int_cached(shift: int, deg: int) -> Tuple[int, ...]:
    """Exact integer polynomial coefficients [c_0, ..., c_deg] of (t+shift)_deg = deg! * binom(t+shift, deg)."""
    if deg < 0:
        return ()
    key = (shift, deg)
    cached = _POLY_FALLING_CACHE.get(key)
    if cached is not None:
        return cached
    if deg == 0:
        res: Tuple[int, ...] = (1,)
        _POLY_FALLING_CACHE[key] = res
        return res
    coeffs: List[int] = [1]
    for s in range(deg):
        c = shift - s
        nxt = [0] * (len(coeffs) + 1)
        for idx, v in enumerate(coeffs):
            nxt[idx] += v * c
            nxt[idx + 1] += v
        coeffs = nxt
    res = tuple(coeffs)
    _POLY_FALLING_CACHE[key] = res
    return res


def _poly_binom_scaled_int(shift: int, deg: int, scale_fact: int) -> Tuple[int, ...]:
    """Exact integer polynomial coefficients of scale_fact * binom(t + shift, deg)."""
    if deg < 0:
        return ()
    base = _poly_falling_int_cached(shift, deg)
    mult = scale_fact // math.factorial(deg)
    if mult == 1:
        return base
    return tuple(v * mult for v in base)


def _poly_add_scaled_int(
    acc: List[int],
    poly: Tuple[int, ...],
    scalar: int,
) -> None:
    """In-place exact integer polynomial accumulation acc += scalar * poly."""
    if len(poly) == 0 or scalar == 0:
        return
    if len(poly) > len(acc):
        acc.extend([0] * (len(poly) - len(acc)))
    for idx, v in enumerate(poly):
        acc[idx] += v * scalar


def _poly_trim_int(coeffs: List[int]) -> Tuple[int, ...]:
    """Trim trailing exact zeros from integer polynomial coefficient list."""
    end = len(coeffs)
    while end > 0 and coeffs[end - 1] == 0:
        end -= 1
    return tuple(coeffs[:end])


def _verify_pascal_reduction_exact(
    K: int,
    L: int,
    a3: int,
    eps: int,
) -> Tuple[int, int, int, int, bool]:
    """Build exact Q[t] matrices A^(eps)(t), P_L, P_R (scaled by (2L)! into Z[t]) and verify P_L * A * P_R == A_tilde."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    _require_computational_bound(l_val, "L")
    n_size = 2 * l_val
    delta = l_val - k_val
    left_cols = n_size - a3_val
    scale_fact = math.factorial(n_size)

    # Build unimodular integer matrices P_L (unit lower triangular) and P_R (unit upper triangular).
    p_left = [
        [
            math.comb(i, u) if (i < l_val and u <= i) else (1 if i == u else 0)
            for u in range(n_size)
        ]
        for i in range(n_size)
    ]
    p_right = [[0] * n_size for _ in range(n_size)]
    for j in range(left_cols):
        p_right[j][j] = 1
    for ell in range(a3_val):
        for r in range(ell, a3_val):
            p_right[left_cols + ell][left_cols + r] = math.comb(r, ell)

    # Independently verify det(P_L) == 1 and det(P_R) == 1 from exact triangularity.
    det_pl = 1
    det_pr = 1
    for i in range(n_size):
        det_pl *= p_left[i][i]
        det_pr *= p_right[i][i]
        for j in range(i + 1, n_size):
            _require_condition(
                p_left[i][j] == 0,
                f"P_L is not lower triangular at ({i}, {j})",
            )
        for j in range(i):
            _require_condition(
                p_right[i][j] == 0,
                f"P_R is not upper triangular at ({i}, {j})",
            )
    _require_condition(det_pl == 1, f"det(P_L) must be 1, got {det_pl}")
    _require_condition(det_pr == 1, f"det(P_R) must be 1, got {det_pr}")

    # Build exact polynomial matrix scale_fact * A^(eps)(t) directly from (left-side-entries) & (right-side-entries).
    mat_a: List[List[Tuple[int, ...]]] = [[() for _ in range(n_size)] for _ in range(n_size)]
    for i in range(1, n_size + 1):
        for j in range(1, left_cols + 1):
            d = (i - j + k_val) if i <= l_val else (j - i + delta)
            if d >= 0:
                mat_a[i - 1][j - 1] = _poly_binom_scaled_int(0, d, scale_fact)
        for ell in range(a3_val):
            col = left_cols + ell
            if i <= l_val:
                poly = _poly_binom_scaled_int(l_val - i + ell, a3_val - 1, scale_fact)
                if (delta + i - ell) & 1:
                    poly = tuple(-v for v in poly)
                mat_a[i - 1][col] = poly
            else:
                val = math.comb(n_size - i + ell, a3_val - 1)
                if val != 0:
                    if (i - k_val - ell + eps_val) & 1:
                        val = -val
                    mat_a[i - 1][col] = (val * scale_fact,)

    # Compute tmp = P_L * (scale_fact * A^(eps)(t)) using exact integer polynomial arithmetic.
    tmp: List[List[Tuple[int, ...]]] = [[() for _ in range(n_size)] for _ in range(n_size)]
    for i in range(n_size):
        nz_u = [(u, p_left[i][u]) for u in range(n_size) if p_left[i][u] != 0]
        if len(nz_u) == 1 and nz_u[0] == (i, 1):
            tmp[i] = mat_a[i][:]
        else:
            for j in range(n_size):
                acc: List[int] = []
                for u, coeff in nz_u:
                    _poly_add_scaled_int(acc, mat_a[u][j], coeff)
                tmp[i][j] = _poly_trim_int(acc)

    # Compute prod = tmp * P_R using exact integer polynomial arithmetic.
    prod: List[List[Tuple[int, ...]]] = [[() for _ in range(n_size)] for _ in range(n_size)]
    for j in range(n_size):
        nz_u = [(u, p_right[u][j]) for u in range(n_size) if p_right[u][j] != 0]
        if len(nz_u) == 1 and nz_u[0] == (j, 1):
            for i in range(n_size):
                prod[i][j] = tmp[i][j]
        else:
            for i in range(n_size):
                acc = []
                for u, coeff in nz_u:
                    _poly_add_scaled_int(acc, tmp[i][u], coeff)
                prod[i][j] = _poly_trim_int(acc)

    # Compare every entry against closed-form scale_fact * A_tilde^(eps)(t).
    entries_checked = 0
    for i in range(1, n_size + 1):
        for j in range(1, left_cols + 1):
            if i <= l_val:
                expected = _poly_binom_scaled_int(i - 1, i - j + k_val, scale_fact)
            else:
                expected = _poly_binom_scaled_int(0, j - i + delta, scale_fact)
            _require_condition(
                prod[i - 1][j - 1] == expected,
                f"Pascal reduction mismatch at left entry ({i}, {j}) for {(k_val, l_val, a3_val, eps_val)}",
            )
            entries_checked += 1
        for r in range(a3_val):
            col = left_cols + r
            if i <= l_val:
                expected = _poly_binom_scaled_int(l_val - i, a3_val - i - r, scale_fact)
                if (delta + r + 1) & 1:
                    expected = tuple(-v for v in expected)
            else:
                val = math.comb(n_size - i, a3_val - 1 - r)
                if val != 0:
                    if (i - k_val + eps_val + r) & 1:
                        val = -val
                    expected = (val * scale_fact,)
                else:
                    expected = ()
            _require_condition(
                prod[i - 1][col] == expected,
                f"Pascal reduction mismatch at right entry ({i}, {col + 1}) for {(k_val, l_val, a3_val, eps_val)}",
            )
            entries_checked += 1

    return (n_size, det_pl, det_pr, entries_checked, True)


# ---------------------------------------------------------------------------
# Exact Rational & Two-Prime Modular Polynomial Interpolation on A^(eps)(t)
# ---------------------------------------------------------------------------


def eval_original_matrix_fraction(
    K: int,
    L: int,
    a3: int,
    eps: int,
    t_val: int,
) -> List[List[Fraction]]:
    """Evaluate the original matrix A^(eps)(t_val) over exact Fraction."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    t_int = require_strict_int(t_val, "t_val")
    _require_computational_bound(l_val, "L")
    n_size = 2 * l_val
    delta = l_val - k_val
    left_cols = n_size - a3_val

    bt: List[Fraction] = [Fraction(1)]
    ff = 1
    for d in range(1, n_size + 1):
        ff *= t_int - (d - 1)
        bt.append(Fraction(ff, math.factorial(d)))

    am1 = a3_val - 1
    f_am1 = math.factorial(am1)
    mat = [[Fraction(0)] * n_size for _ in range(n_size)]

    for i in range(1, l_val + 1):
        row = mat[i - 1]
        for j in range(1, left_cols + 1):
            d = i - j + k_val
            if d >= 0:
                row[j - 1] = bt[d]
        for ell in range(a3_val):
            x = t_int + l_val - i + ell
            val = 1
            for q in range(am1):
                val *= x - q
            sgn = -1 if ((delta + i - ell) & 1) else 1
            row[left_cols + ell] = Fraction(sgn * val, f_am1)

    for i in range(l_val + 1, n_size + 1):
        row = mat[i - 1]
        for j in range(1, left_cols + 1):
            d = j - i + delta
            if d >= 0:
                row[j - 1] = bt[d]
        for ell in range(a3_val):
            sgn = -1 if ((i - k_val - ell + eps_val) & 1) else 1
            row[left_cols + ell] = Fraction(sgn * math.comb(n_size - i + ell, am1))

    return mat


def compute_exact_q_interp(
    K: int,
    L: int,
    a3: int,
    eps: int,
    expected_degree: int,
) -> Tuple[int, int, Tuple[int, int]]:
    """Evaluate det(A^(eps)(t)) over Q at t = 0..expected_degree + 1 and compute exact deg & lead."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    exp_deg = require_strict_int(expected_degree, "expected_degree")
    _require_computational_bound(l_val, "L")
    min_deg = exact_det_degree(k_val, l_val, a3_val)
    if exp_deg < min_deg:
        raise ValueError(
            f"expected_degree {exp_deg} must be >= exact_det_degree {min_deg} "
            f"for {(k_val, l_val, a3_val)}"
        )
    if exp_deg > MAX_INTERP_DEGREE_BOUND:
        raise ValueError(
            f"expected_degree {exp_deg} exceeds MAX_INTERP_DEGREE_BOUND={MAX_INTERP_DEGREE_BOUND}"
        )
    num_points = exp_deg + 2
    vals = [
        det_fraction_matrix(eval_original_matrix_fraction(k_val, l_val, a3_val, eps_val, t))
        for t in range(num_points)
    ]
    cur = vals
    diffs = [cur[0]]
    for _ in range(num_points - 1):
        cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
        diffs.append(cur[0])
    deg = -1
    for idx in range(num_points - 1, -1, -1):
        if diffs[idx] != 0:
            deg = idx
            break
    _require_condition(
        deg == min_deg,
        f"exact Q interpolation degree {deg} != exact_det_degree {min_deg} for {(k_val, l_val, a3_val, eps_val)}",
    )
    lead = diffs[deg] / math.factorial(deg)
    return (num_points, deg, fraction_to_pair(lead))


def _precompute_inv_factorials(limit: int, mod: int) -> Tuple[int, ...]:
    """Precompute inverse factorials 0!^{-1} .. limit!^{-1} modulo mod."""
    fact = [1] * (limit + 1)
    for x in range(1, limit + 1):
        fact[x] = (fact[x - 1] * x) % mod
    inv_fact = [1] * (limit + 1)
    inv_fact[limit] = pow(fact[limit], -1, mod)
    for x in range(limit, 0, -1):
        inv_fact[x - 1] = (inv_fact[x] * x) % mod
    return tuple(inv_fact)


_INV_FACT_P1: Tuple[int, ...] = _precompute_inv_factorials(400, PRIME_1)
_INV_FACT_P2: Tuple[int, ...] = _precompute_inv_factorials(400, PRIME_2)
_INV_FACT_P12: Tuple[int, ...] = _precompute_inv_factorials(400, PRIME_PRODUCT)


def _get_inv_fact(limit: int, mod: int) -> Tuple[int, ...]:
    if mod == PRIME_1 and limit < len(_INV_FACT_P1):
        return _INV_FACT_P1
    if mod == PRIME_2 and limit < len(_INV_FACT_P2):
        return _INV_FACT_P2
    if mod == PRIME_PRODUCT and limit < len(_INV_FACT_P12):
        return _INV_FACT_P12
    return _precompute_inv_factorials(limit, mod)


def _build_bottom_right_mod(
    K: int,
    L: int,
    a3: int,
    mod: int,
) -> List[List[int]]:
    """Precompute bottom-right block of A^(0)(t) modulo mod."""
    n_size = 2 * L
    am1 = a3 - 1
    rows: List[List[int]] = []
    for i in range(L + 1, n_size + 1):
        row: List[int] = []
        for ell in range(a3):
            v = math.comb(n_size - i + ell, am1) % mod
            if ((i - K - ell) & 1) and v:
                v = mod - v
            row.append(v)
        rows.append(row)
    return rows


def _build_binom_am1_table(
    max_x: int,
    am1: int,
    mod: int,
    inv_fact: Tuple[int, ...],
) -> List[int]:
    """Precompute binom(x, am1) mod mod for 0 <= x < max_x."""
    if am1 == 0:
        return [1] * max_x
    inv_am1 = inv_fact[am1]
    table = [0] * max_x
    for x in range(am1, max_x):
        val = 1
        for q in range(am1):
            val = (val * (x - q)) % mod
        table[x] = (val * inv_am1) % mod
    return table


def _det_single_mod_ring(
    L: int,
    a3: int,
    t_val: int,
    mod: int,
    bt: List[int],
    binom_am1: List[int],
    top_specs: List[Tuple[int, int, int, int, int]],
    bot_specs: List[Tuple[int, int, int, List[int]]],
) -> int:
    """Compute det(A^(eps)(t_val)) mod mod directly from Equations (left/right-side-entries).

    Uses exact delayed-modulo Gaussian elimination with pre-inverted pivot rows.
    Raises ValueError if any pivot is non-invertible modulo mod (triggering single-prime
    fallback when mod = PRIME_1 * PRIME_2).
    """
    n_size = 2 * L
    left_cols = n_size - a3

    work: List[List[int]] = []
    for base, c_lo, c_hi, sgn_base, x_off in top_specs:
        row = [0] * n_size
        for c in range(c_lo, c_hi):
            row[c] = bt[base - 1 - c]
        x_base = t_val + x_off
        for ell in range(a3):
            val = binom_am1[x_base + ell]
            if (sgn_base ^ (ell & 1)) and val:
                val = mod - val
            row[left_cols + ell] = val
        work.append(row)

    for off1, c_lo, c_hi, br_row in bot_specs:
        row = [0] * n_size
        for c in range(c_lo, c_hi):
            row[c] = bt[c + off1]
        row[left_cols:] = br_row
        work.append(row)

    det_val = 1
    for col in range(n_size):
        piv = -1
        for r in range(col, n_size):
            v = work[r][col]
            if v:
                v %= mod
                work[r][col] = v
                if v:
                    piv = r
                    break
        if piv == -1:
            return 0
        if piv != col:
            work[col], work[piv] = work[piv], work[col]
            det_val = mod - det_val
        row_c = work[col]
        pv = row_c[col]
        det_val = (det_val * pv) % mod
        inv_pv = pow(pv, -1, mod)
        nz: List[Tuple[int, int]] = []
        for c in range(col + 1, n_size):
            rc = row_c[c]
            if rc:
                rc = (rc * inv_pv) % mod
                if rc:
                    nz.append((c, rc))
        if not nz:
            continue
        for r in range(col + 1, n_size):
            ar = work[r]
            v = ar[col]
            if v:
                v %= mod
                if v:
                    for c, rc in nz:
                        ar[c] -= v * rc
    return det_val % mod


def _det_pair_mod_ring(
    L: int,
    a3: int,
    t_val: int,
    mod: int,
    bt: List[int],
    binom_am1: List[int],
    top_specs: List[Tuple[int, int, int, int, int]],
    bot_specs_pair: List[Tuple[int, int, int, List[int]]],
) -> Tuple[int, int]:
    """Compute (det(A^(0)(t_val)) mod mod, det(A^(1)(t_val)) mod mod) exactly.

    Eliminates the shared left (2L - a3) columns once on [Left | Right_0 | Right_1],
    then finishes the two a3 x a3 trailing Schur complements independently.
    Raises ValueError if any pivot is non-invertible modulo mod (triggering single-prime
    fallback when mod = PRIME_1 * PRIME_2).
    """
    n_size = 2 * L
    left_cols = n_size - a3
    width = n_size + a3

    work: List[List[int]] = []
    for base, c_lo, c_hi, sgn_base, x_off in top_specs:
        row = [0] * width
        for c in range(c_lo, c_hi):
            row[c] = bt[base - 1 - c]
        x_base = t_val + x_off
        for ell in range(a3):
            val = binom_am1[x_base + ell]
            if (sgn_base ^ (ell & 1)) and val:
                val = mod - val
            row[left_cols + ell] = val
            row[n_size + ell] = val
        work.append(row)

    for off1, c_lo, c_hi, br_both in bot_specs_pair:
        row = [0] * width
        for c in range(c_lo, c_hi):
            row[c] = bt[c + off1]
        row[left_cols:] = br_both
        work.append(row)

    det_prefix = 1
    for col in range(left_cols):
        piv = -1
        for r in range(col, n_size):
            v = work[r][col]
            if v:
                v %= mod
                work[r][col] = v
                if v:
                    piv = r
                    break
        if piv == -1:
            return (0, 0)
        if piv != col:
            work[col], work[piv] = work[piv], work[col]
            det_prefix = mod - det_prefix
        row_c = work[col]
        pv = row_c[col]
        det_prefix = (det_prefix * pv) % mod
        inv_pv = pow(pv, -1, mod)
        nz: List[Tuple[int, int]] = []
        for c in range(col + 1, width):
            rc = row_c[c]
            if rc:
                rc = (rc * inv_pv) % mod
                if rc:
                    nz.append((c, rc))
        if not nz:
            continue
        for r in range(col + 1, n_size):
            ar = work[r]
            v = ar[col]
            if v:
                v %= mod
                if v:
                    for c, rc in nz:
                        ar[c] -= v * rc

    def _det_trailing(sub: List[List[int]]) -> int:
        m = len(sub)
        det_val = det_prefix
        for col in range(m):
            piv = -1
            for r in range(col, m):
                v = sub[r][col]
                if v:
                    v %= mod
                    sub[r][col] = v
                    if v:
                        piv = r
                        break
            if piv == -1:
                return 0
            if piv != col:
                sub[col], sub[piv] = sub[piv], sub[col]
                det_val = mod - det_val
            rc = sub[col]
            pv = rc[col]
            det_val = (det_val * pv) % mod
            inv_pv = pow(pv, -1, mod)
            nz_t: List[Tuple[int, int]] = []
            for c in range(col + 1, m):
                val_c = rc[c]
                if val_c:
                    val_c = (val_c * inv_pv) % mod
                    if val_c:
                        nz_t.append((c, val_c))
            if not nz_t:
                continue
            for r in range(col + 1, m):
                ar = sub[r]
                v = ar[col]
                if v:
                    v %= mod
                    if v:
                        for c, val_c in nz_t:
                            ar[c] -= v * val_c
        return det_val % mod

    sub0 = [work[r][left_cols:n_size] for r in range(left_cols, n_size)]
    sub1 = [work[r][n_size:width] for r in range(left_cols, n_size)]
    return (_det_trailing(sub0), _det_trailing(sub1))


def _newton_deg_and_lead_mod(
    vals: List[int],
    mod: int,
    inv_fact: Tuple[int, ...],
) -> Tuple[int, int]:
    """Compute exact polynomial degree and leading coefficient mod prime from f(0..m)."""
    cur = vals
    diffs = [cur[0]]
    for _ in range(len(vals) - 1):
        cur = [(cur[i + 1] - cur[i]) % mod for i in range(len(cur) - 1)]
        diffs.append(cur[0])
    deg = -1
    for k in range(len(diffs) - 1, -1, -1):
        if diffs[k] != 0:
            deg = k
            break
    lead = (diffs[deg] * inv_fact[deg]) % mod if deg >= 0 else 0
    return (deg, lead)


def _build_top_row_specs(
    k_val: int,
    l_val: int,
    a3_val: int,
) -> List[Tuple[int, int, int, int, int]]:
    n_size = 2 * l_val
    delta = l_val - k_val
    left_cols = n_size - a3_val
    specs: List[Tuple[int, int, int, int, int]] = []
    for i in range(1, l_val + 1):
        base = i + k_val
        j_lo = 1 if base <= n_size else base - n_size
        j_hi = left_cols if base >= left_cols else base
        specs.append((base, j_lo - 1, j_hi, (delta + i) & 1, l_val - i))
    return specs


def _build_bot_row_specs_single(
    k_val: int,
    l_val: int,
    a3_val: int,
    eps_val: int,
    mod: int,
    comb_br: List[List[int]],
) -> List[Tuple[int, int, int, List[int]]]:
    n_size = 2 * l_val
    delta = l_val - k_val
    left_cols = n_size - a3_val
    specs: List[Tuple[int, int, int, List[int]]] = []
    for i in range(l_val + 1, n_size + 1):
        off = delta - i
        j_lo = 1 if off >= -1 else -off
        br = comb_br[i - l_val - 1]
        br_row = br if eps_val == 0 else [(mod - v) if v else 0 for v in br]
        specs.append((off + 1, j_lo - 1, left_cols, br_row))
    return specs


def _build_bot_row_specs_pair(
    k_val: int,
    l_val: int,
    a3_val: int,
    mod: int,
    comb_br: List[List[int]],
) -> List[Tuple[int, int, int, List[int]]]:
    n_size = 2 * l_val
    delta = l_val - k_val
    left_cols = n_size - a3_val
    specs: List[Tuple[int, int, int, List[int]]] = []
    for i in range(l_val + 1, n_size + 1):
        off = delta - i
        j_lo = 1 if off >= -1 else -off
        br = comb_br[i - l_val - 1]
        br_both = br + [(mod - v) if v else 0 for v in br]
        specs.append((off + 1, j_lo - 1, left_cols, br_both))
    return specs


def compute_modular_interp_pair(
    K: int,
    L: int,
    a3: int,
    eps: int,
    degree_bound: int,
) -> Tuple[int, int, int, int, int]:
    """Compute exact degree & leading coeff of det(A^(eps)(t)) mod PRIME_1 and PRIME_2.

    Requires ``degree_bound >= exact_det_degree(K, L, a3)`` (and bounded by
    ``MAX_INTERP_DEGREE_BOUND``) so the interpolation grid ``t = 0, 1, ..., degree_bound + 1``
    (``degree_bound + 2`` points) never truncates the true polynomial degree.
    Uses CRT-packed arithmetic mod PRIME_1 * PRIME_2 with exact single-prime fallback
    whenever any pivot fails invertibility mod PRIME_1 * PRIME_2.
    Returns ``(deg1, lead1, deg2, lead2, eval_points)``.
    """
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    deg_bound = require_strict_int(degree_bound, "degree_bound")
    _require_computational_bound(l_val, "L")
    min_deg = exact_det_degree(k_val, l_val, a3_val)
    if deg_bound < min_deg:
        raise ValueError(
            f"degree_bound {deg_bound} must be >= exact_det_degree {min_deg} "
            f"for {(k_val, l_val, a3_val)}"
        )
    if deg_bound > MAX_INTERP_DEGREE_BOUND:
        raise ValueError(
            f"degree_bound {deg_bound} exceeds MAX_INTERP_DEGREE_BOUND={MAX_INTERP_DEGREE_BOUND}"
        )
    n_size = 2 * l_val
    eval_points = deg_bound + 2
    max_f = max(n_size, eval_points)
    inv_p1 = _get_inv_fact(max_f, PRIME_1)
    inv_p2 = _get_inv_fact(max_f, PRIME_2)
    inv_p12 = _get_inv_fact(max_f, PRIME_PRODUCT)

    max_x = eval_points + l_val + a3_val
    am1 = a3_val - 1
    top_specs = _build_top_row_specs(k_val, l_val, a3_val)
    br12 = _build_bottom_right_mod(k_val, l_val, a3_val, PRIME_PRODUCT)
    bot12 = _build_bot_row_specs_single(
        k_val, l_val, a3_val, eps_val, PRIME_PRODUCT, br12
    )
    binom12 = _build_binom_am1_table(max_x, am1, PRIME_PRODUCT, inv_p12)

    bot1: List[Tuple[int, int, int, List[int]]] = []
    bot2: List[Tuple[int, int, int, List[int]]] = []
    binom1: List[int] = []
    binom2: List[int] = []

    bt12 = [0] * (n_size + 1)
    bt12[0] = 1
    v1: List[int] = []
    v2: List[int] = []

    for t in range(eval_points):
        if t > 0:
            hi_d = t if t < n_size else n_size
            for d in range(hi_d, 0, -1):
                s = bt12[d] + bt12[d - 1]
                bt12[d] = s - PRIME_PRODUCT if s >= PRIME_PRODUCT else s
        try:
            d12 = _det_single_mod_ring(
                l_val, a3_val, t, PRIME_PRODUCT, bt12, binom12, top_specs, bot12
            )
            a_val = d12 % PRIME_1
            b_val = d12 % PRIME_2
        except ValueError:
            if not bot1:
                br1 = _build_bottom_right_mod(k_val, l_val, a3_val, PRIME_1)
                br2 = _build_bottom_right_mod(k_val, l_val, a3_val, PRIME_2)
                bot1 = _build_bot_row_specs_single(
                    k_val, l_val, a3_val, eps_val, PRIME_1, br1
                )
                bot2 = _build_bot_row_specs_single(
                    k_val, l_val, a3_val, eps_val, PRIME_2, br2
                )
                binom1 = _build_binom_am1_table(max_x, am1, PRIME_1, inv_p1)
                binom2 = _build_binom_am1_table(max_x, am1, PRIME_2, inv_p2)
            bt1 = [x % PRIME_1 for x in bt12]
            bt2 = [x % PRIME_2 for x in bt12]
            a_val = _det_single_mod_ring(
                l_val, a3_val, t, PRIME_1, bt1, binom1, top_specs, bot1
            )
            b_val = _det_single_mod_ring(
                l_val, a3_val, t, PRIME_2, bt2, binom2, top_specs, bot2
            )
        v1.append(a_val)
        v2.append(b_val)

    deg1, lead1 = _newton_deg_and_lead_mod(v1, PRIME_1, inv_p1)
    deg2, lead2 = _newton_deg_and_lead_mod(v2, PRIME_2, inv_p2)
    return (deg1, lead1, deg2, lead2, eval_points)


def _compute_modular_interp_both_parities(
    K: int,
    L: int,
    a3: int,
    degree_bound: int,
) -> Tuple[Tuple[int, int, int, int, int], Tuple[int, int, int, int, int]]:
    """Compute exact modular interpolation pairs for both eps=0 and eps=1 sharing left columns."""
    k_val, l_val, a3_val = validate_triple_parameters(K, L, a3)
    deg_bound = require_strict_int(degree_bound, "degree_bound")
    _require_computational_bound(l_val, "L")
    min_deg = exact_det_degree(k_val, l_val, a3_val)
    if deg_bound < min_deg:
        raise ValueError(
            f"degree_bound {deg_bound} must be >= exact_det_degree {min_deg} "
            f"for {(k_val, l_val, a3_val)}"
        )
    if deg_bound > MAX_INTERP_DEGREE_BOUND:
        raise ValueError(
            f"degree_bound {deg_bound} exceeds MAX_INTERP_DEGREE_BOUND={MAX_INTERP_DEGREE_BOUND}"
        )
    n_size = 2 * l_val
    eval_points = deg_bound + 2
    max_f = max(n_size, eval_points)
    inv_p1 = _get_inv_fact(max_f, PRIME_1)
    inv_p2 = _get_inv_fact(max_f, PRIME_2)
    inv_p12 = _get_inv_fact(max_f, PRIME_PRODUCT)

    max_x = eval_points + l_val + a3_val
    am1 = a3_val - 1
    top_specs = _build_top_row_specs(k_val, l_val, a3_val)
    br12 = _build_bottom_right_mod(k_val, l_val, a3_val, PRIME_PRODUCT)
    bot12 = _build_bot_row_specs_pair(k_val, l_val, a3_val, PRIME_PRODUCT, br12)
    binom12 = _build_binom_am1_table(max_x, am1, PRIME_PRODUCT, inv_p12)

    bot1: List[Tuple[int, int, int, List[int]]] = []
    bot2: List[Tuple[int, int, int, List[int]]] = []
    binom1: List[int] = []
    binom2: List[int] = []

    bt12 = [0] * (n_size + 1)
    bt12[0] = 1
    v10: List[int] = []
    v11: List[int] = []
    v20: List[int] = []
    v21: List[int] = []

    for t in range(eval_points):
        if t > 0:
            hi_d = t if t < n_size else n_size
            for d in range(hi_d, 0, -1):
                s = bt12[d] + bt12[d - 1]
                bt12[d] = s - PRIME_PRODUCT if s >= PRIME_PRODUCT else s
        try:
            d0_12, d1_12 = _det_pair_mod_ring(
                l_val, a3_val, t, PRIME_PRODUCT, bt12, binom12, top_specs, bot12
            )
            a0, a1 = d0_12 % PRIME_1, d1_12 % PRIME_1
            b0, b1 = d0_12 % PRIME_2, d1_12 % PRIME_2
        except ValueError:
            if not bot1:
                br1 = _build_bottom_right_mod(k_val, l_val, a3_val, PRIME_1)
                br2 = _build_bottom_right_mod(k_val, l_val, a3_val, PRIME_2)
                bot1 = _build_bot_row_specs_pair(k_val, l_val, a3_val, PRIME_1, br1)
                bot2 = _build_bot_row_specs_pair(k_val, l_val, a3_val, PRIME_2, br2)
                binom1 = _build_binom_am1_table(max_x, am1, PRIME_1, inv_p1)
                binom2 = _build_binom_am1_table(max_x, am1, PRIME_2, inv_p2)
            bt1 = [x % PRIME_1 for x in bt12]
            bt2 = [x % PRIME_2 for x in bt12]
            a0, a1 = _det_pair_mod_ring(
                l_val, a3_val, t, PRIME_1, bt1, binom1, top_specs, bot1
            )
            b0, b1 = _det_pair_mod_ring(
                l_val, a3_val, t, PRIME_2, bt2, binom2, top_specs, bot2
            )
        v10.append(a0)
        v11.append(a1)
        v20.append(b0)
        v21.append(b1)

    deg0_p1, lead0_p1 = _newton_deg_and_lead_mod(v10, PRIME_1, inv_p1)
    deg1_p1, lead1_p1 = _newton_deg_and_lead_mod(v11, PRIME_1, inv_p1)
    deg0_p2, lead0_p2 = _newton_deg_and_lead_mod(v20, PRIME_2, inv_p2)
    deg1_p2, lead1_p2 = _newton_deg_and_lead_mod(v21, PRIME_2, inv_p2)
    return (
        (deg0_p1, lead0_p1, deg0_p2, lead0_p2, eval_points),
        (deg1_p1, lead1_p1, deg1_p2, lead1_p2, eval_points),
    )


# ---------------------------------------------------------------------------
# Hardened Frozen Slotted Dataclasses & Full Mathematical Validators
# ---------------------------------------------------------------------------


def _forbid_reinit(
    validator: Callable[..., Tuple[object, ...]],
) -> Callable[[type], type]:
    """Harden a frozen slotted dataclass: validate-once before setting any slot, block re-init & __post_init__."""

    def _decorator(cls: type) -> type:
        orig_init = cls.__init__
        raw_slots = cls.__slots__  # type: ignore[attr-defined]
        slot_names: Tuple[str, ...] = (
            (raw_slots,) if type(raw_slots) is str else tuple(raw_slots)
        )
        field_names: Tuple[str, ...] = tuple(cls.__dataclass_fields__.keys())  # type: ignore[attr-defined]
        cls_name = cls.__name__
        sig = inspect.signature(orig_init)

        def _guarded_init(self: object, *args: object, **kwargs: object) -> None:
            if not isinstance(self, cls):
                raise TypeError(
                    f"{cls_name}.__init__ requires a {cls_name} instance, "
                    f"got {_safe_type_name(self)}"
                )
            for slot in slot_names:
                try:
                    object.__getattribute__(self, slot)
                except AttributeError:
                    continue
                raise TypeError(f"{cls_name} instance is already initialized and immutable")
            bound = sig.bind(self, *args, **kwargs)
            bound.apply_defaults()
            raw_vals = tuple(bound.arguments[fname] for fname in field_names)
            cleaned = validator(*raw_vals)
            for fname, fval in zip(field_names, cleaned):
                object.__setattr__(self, fname, fval)

        def _blocked_post_init(self: object) -> None:
            raise TypeError(f"{cls_name} does not support direct __post_init__ calls")

        _guarded_init.__name__ = orig_init.__name__
        _guarded_init.__qualname__ = orig_init.__qualname__
        _guarded_init.__doc__ = orig_init.__doc__
        _guarded_init.__annotations__ = getattr(orig_init, "__annotations__", {})
        _guarded_init.__signature__ = sig  # type: ignore[attr-defined]
        cls.__init__ = _guarded_init  # type: ignore[method-assign]
        cls.__post_init__ = _blocked_post_init  # type: ignore[attr-defined]
        return cls

    return _decorator


def _snapshot_slots(obj: object, field_names: Tuple[str, ...]) -> Tuple[object, ...]:
    """Read all dataclass slots once via object.__getattribute__, rejecting unset slots."""
    values: List[object] = []
    for fname in field_names:
        try:
            values.append(object.__getattribute__(obj, fname))
        except AttributeError as exc:
            raise ValueError(
                f"{_safe_type_name(obj)} is missing required slot {fname!r}"
            ) from exc
    return tuple(values)


def _construct_from_validated(cls: type, field_names: Tuple[str, ...], values: Tuple[object, ...]) -> object:
    """Internal helper: construct a detached slotted dataclass from just-validated field values."""
    inst = object.__new__(cls)
    for fname, fval in zip(field_names, values):
        object.__setattr__(inst, fname, fval)
    return inst


_PASCAL_FIELDS: Tuple[str, ...] = (
    "K",
    "L",
    "a3",
    "eps",
    "matrix_size",
    "det_p_left",
    "det_p_right",
    "entries_verified",
    "entrywise_polynomial_identity_holds",
)

_DUAL_FIELDS: Tuple[str, ...] = (
    "K",
    "L",
    "a3",
    "eps",
    "delta",
    "S",
    "optimal_k",
    "is_tie",
    "true_degree",
    "conjectured_degree",
    "degree_excess",
    "conjecture_holds",
    "row_weights_8",
    "col_weights_8",
    "off_diagonal_nonzero_count",
    "is_strictly_block_diagonal",
    "leading_coeff",
    "block_det_k",
    "block_det_k_plus_1",
    "tie_ratio",
    "tie_factor_count",
)

_EXACT_Q_FIELDS: Tuple[str, ...] = (
    "K",
    "L",
    "a3",
    "eps",
    "eval_point_count",
    "exact_degree",
    "leading_coeff",
)

_CASE_FIELDS: Tuple[str, ...] = (
    "K",
    "L",
    "a3",
    "eps",
    "dual",
    "prime_1",
    "prime_2",
    "eval_point_count",
    "interp_degree_mod_p1",
    "interp_degree_mod_p2",
    "interp_lead_mod_p1",
    "interp_lead_mod_p2",
)

_REPORT_FIELDS: Tuple[str, ...] = (
    "suite_name",
    "cases",
    "pascal_witnesses",
    "exact_q_witnesses",
    "total_triples",
    "total_cases",
    "non_tie_cases",
    "tie_cases",
    "conjecture_holds_cases",
    "counterexample_cases",
    "max_degree_excess",
    "iff_classification_verified",
)


def _precheck_pascal_slots(
    K: object,
    L: object,
    a3: object,
    eps: object,
    matrix_size: object,
    det_p_left: object,
    det_p_right: object,
    entries_verified: object,
    entrywise_polynomial_identity_holds: object,
) -> Tuple[int, int, int, int, int, int, int, int, bool]:
    """Cheap structural precheck for PascalReductionWitness (no factorial or polynomial work)."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    n_val = require_strict_int(matrix_size, "matrix_size")
    dpl = require_strict_int(det_p_left, "det_p_left")
    dpr = require_strict_int(det_p_right, "det_p_right")
    e_cnt = require_strict_int(entries_verified, "entries_verified")
    id_holds = require_strict_bool(
        entrywise_polynomial_identity_holds, "entrywise_polynomial_identity_holds"
    )

    _require_computational_bound(l_val, "L")
    expected_n = 2 * l_val
    if n_val != expected_n:
        raise ValueError(f"matrix_size {n_val} != expected {expected_n}")
    if dpl != 1:
        raise ValueError(f"det_p_left {dpl} != expected 1")
    if dpr != 1:
        raise ValueError(f"det_p_right {dpr} != expected 1")
    if e_cnt != expected_n * expected_n:
        raise ValueError(
            f"entries_verified {e_cnt} != expected {expected_n * expected_n}"
        )
    if not id_holds:
        raise ValueError(
            f"entrywise_polynomial_identity_holds {id_holds} != expected True"
        )
    return (k_val, l_val, a3_val, eps_val, n_val, dpl, dpr, e_cnt, id_holds)


def _finish_pascal_verification(
    pre: Tuple[int, int, int, int, int, int, int, int, bool],
) -> Tuple[int, int, int, int, int, int, int, int, bool]:
    """Run full exact polynomial verification on already-prechecked Pascal witness slots."""
    k_val, l_val, a3_val, eps_val, n_val, dpl, dpr, e_cnt, id_holds = pre
    exp_n, exp_dpl, exp_dpr, exp_cnt, exp_holds = _verify_pascal_reduction_exact(
        k_val, l_val, a3_val, eps_val
    )
    if n_val != exp_n:
        raise ValueError(f"matrix_size {n_val} != expected {exp_n}")
    if dpl != exp_dpl:
        raise ValueError(f"det_p_left {dpl} != expected {exp_dpl}")
    if dpr != exp_dpr:
        raise ValueError(f"det_p_right {dpr} != expected {exp_dpr}")
    if e_cnt != exp_cnt:
        raise ValueError(f"entries_verified {e_cnt} != expected {exp_cnt}")
    if id_holds != exp_holds:
        raise ValueError(
            f"entrywise_polynomial_identity_holds {id_holds} != expected {exp_holds}"
        )
    return pre


def _validate_pascal_reduction_slots(
    K: object,
    L: object,
    a3: object,
    eps: object,
    matrix_size: object,
    det_p_left: object,
    det_p_right: object,
    entries_verified: object,
    entrywise_polynomial_identity_holds: object,
) -> Tuple[int, int, int, int, int, int, int, int, bool]:
    pre = _precheck_pascal_slots(
        K,
        L,
        a3,
        eps,
        matrix_size,
        det_p_left,
        det_p_right,
        entries_verified,
        entrywise_polynomial_identity_holds,
    )
    return _finish_pascal_verification(pre)


@_forbid_reinit(_validate_pascal_reduction_slots)
@dataclass(frozen=True, slots=True)
class PascalReductionWitness:
    """Exact polynomial verification of P_L * A^(eps)(t) * P_R = A_tilde^(eps)(t)."""

    K: int
    L: int
    a3: int
    eps: int
    matrix_size: int
    det_p_left: int
    det_p_right: int
    entries_verified: int
    entrywise_polynomial_identity_holds: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            f"{_safe_type_name(self)} does not support __setstate__ mutation"
        )


def validate_pascal_reduction_witness(obj: object) -> PascalReductionWitness:
    """Snapshot slots once, re-verify P_L * A * P_R == A_tilde over Q[t], return detached copy."""
    if type(obj) is not PascalReductionWitness:
        raise ValueError(
            f"expected exact PascalReductionWitness, got {_safe_type_name(obj)}"
        )
    vals = _validate_pascal_reduction_slots(*_snapshot_slots(obj, _PASCAL_FIELDS))
    return _construct_from_validated(PascalReductionWitness, _PASCAL_FIELDS, vals)  # type: ignore[return-value]


def verify_pascal_reduction(
    K: int,
    L: int,
    a3: int,
    eps: int,
) -> PascalReductionWitness:
    """Build and verify exact Double Pascal reduction witness for (K, L, a3, eps)."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    _require_computational_bound(l_val, "L")
    n_size, det_pl, det_pr, entries_cnt, id_holds = _verify_pascal_reduction_exact(
        k_val, l_val, a3_val, eps_val
    )
    vals = (k_val, l_val, a3_val, eps_val, n_size, det_pl, det_pr, entries_cnt, id_holds)
    return _construct_from_validated(PascalReductionWitness, _PASCAL_FIELDS, vals)  # type: ignore[return-value]


_DualSlotTuple = Tuple[
    int,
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
    bool,
    Tuple[int, ...],
    Tuple[int, ...],
    int,
    bool,
    Tuple[int, int],
    Tuple[int, int],
    Tuple[int, int],
    Tuple[int, int],
    int,
]


def _precheck_dual_slots(
    K: object,
    L: object,
    a3: object,
    eps: object,
    delta: object,
    S: object,
    optimal_k: object,
    is_tie: object,
    true_degree: object,
    conjectured_degree: object,
    degree_excess: object,
    conjecture_holds: object,
    row_weights_8: object,
    col_weights_8: object,
    off_diagonal_nonzero_count: object,
    is_strictly_block_diagonal: object,
    leading_coeff: object,
    block_det_k: object,
    block_det_k_plus_1: object,
    tie_ratio: object,
    tie_factor_count: object,
) -> _DualSlotTuple:
    """Cheap structural precheck for DualLeadingMatrixResult (no factorials, M_inf, or Bareiss)."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    d_val = require_strict_int(delta, "delta")
    s_val = require_strict_int(S, "S")
    opt_k = require_strict_int(optimal_k, "optimal_k")
    tie_flag = require_strict_bool(is_tie, "is_tie")
    t_deg = require_strict_int(true_degree, "true_degree")
    c_deg = require_strict_int(conjectured_degree, "conjectured_degree")
    exc = require_strict_int(degree_excess, "degree_excess")
    c_holds = require_strict_bool(conjecture_holds, "conjecture_holds")
    ru_raw = require_strict_tuple(row_weights_8, "row_weights_8")
    cv_raw = require_strict_tuple(col_weights_8, "col_weights_8")
    off_nz = require_strict_int(off_diagonal_nonzero_count, "off_diagonal_nonzero_count")
    strict_bd = require_strict_bool(
        is_strictly_block_diagonal, "is_strictly_block_diagonal"
    )
    lead_pair = require_reduced_fraction_pair(leading_coeff, "leading_coeff")
    dk_pair = require_reduced_fraction_pair(block_det_k, "block_det_k")
    dk1_pair = require_reduced_fraction_pair(block_det_k_plus_1, "block_det_k_plus_1")
    ratio_pair = require_reduced_fraction_pair(tie_ratio, "tie_ratio")
    tie_m = require_strict_int(tie_factor_count, "tie_factor_count")

    # Cheap computational bound and weight-tuple length checks BEFORE iterating or matrix work.
    _require_computational_bound(l_val, "L")
    n_size = 2 * l_val
    if len(ru_raw) != n_size or len(cv_raw) != n_size:
        raise ValueError(
            f"dual weight tuples must have length {n_size}, "
            f"got ({len(ru_raw)}, {len(cv_raw)})"
        )

    ru8 = tuple(require_strict_int(x, f"row_weights_8[{i}]") for i, x in enumerate(ru_raw))
    cv8 = tuple(require_strict_int(x, f"col_weights_8[{j}]") for j, x in enumerate(cv_raw))

    # Independently recompute all closed-form degree invariants.
    (
        exp_delta,
        exp_s,
        exp_opt_k,
        exp_tie,
        exp_true_deg,
        exp_conj_deg,
        exp_exc,
        exp_conj_holds,
    ) = compute_degree_invariants(k_val, l_val, a3_val)

    if d_val != exp_delta:
        raise ValueError(f"delta {d_val} != expected {exp_delta}")
    if s_val != exp_s:
        raise ValueError(f"S {s_val} != expected {exp_s}")
    if opt_k != exp_opt_k:
        raise ValueError(f"optimal_k {opt_k} != expected {exp_opt_k}")
    if tie_flag != exp_tie:
        raise ValueError(f"is_tie {tie_flag} != expected {exp_tie}")
    if t_deg != exp_true_deg:
        raise ValueError(f"true_degree {t_deg} != expected {exp_true_deg}")
    if c_deg != exp_conj_deg:
        raise ValueError(f"conjectured_degree {c_deg} != expected {exp_conj_deg}")
    if exc != exp_exc:
        raise ValueError(f"degree_excess {exc} != expected {exp_exc}")
    if c_holds != exp_conj_holds:
        raise ValueError(f"conjecture_holds {c_holds} != expected {exp_conj_holds}")

    if lead_pair[0] == 0:
        raise ValueError("leading_coeff must be nonzero")
    if dk_pair[0] <= 0:
        raise ValueError(f"block_det_k must be positive, got {dk_pair}")

    # Cheap regime flag & canonical dual-weight checks BEFORE Bareiss determinant work.
    if not exp_tie:
        if off_nz != 0 or not strict_bd:
            raise ValueError(
                f"non-tie regime must be strictly block-diagonal with 0 off-diagonal nonzeros, "
                f"got off_nz={off_nz}, is_strictly_block_diagonal={strict_bd}"
            )
        if dk1_pair != (0, 1) or ratio_pair != (0, 1) or tie_m != 0:
            raise ValueError(
                "non-tie case must have block_det_k_plus_1=(0, 1), tie_ratio=(0, 1), tie_factor_count=0"
            )
    else:
        if off_nz <= 0 or strict_bd:
            raise ValueError(
                f"tie regime must have off_diagonal_nonzero_count > 0 and is_strictly_block_diagonal=False, "
                f"got off_nz={off_nz}, is_strictly_block_diagonal={strict_bd}"
            )
        if dk1_pair[0] <= 0:
            raise ValueError(f"tie block_det_k_plus_1 must be positive, got {dk1_pair}")
        if ratio_pair[0] <= ratio_pair[1]:
            raise ValueError(f"tie_ratio must strictly exceed 1, got {ratio_pair}")
        exp_m = a3_val - 2 * exp_opt_k - 1
        if tie_m != exp_m:
            raise ValueError(f"tie_factor_count {tie_m} != expected {exp_m}")

    exp_ru8, exp_cv8 = compute_explicit_dual_weights_scaled8(k_val, l_val, a3_val)
    if ru8 != exp_ru8 or cv8 != exp_cv8:
        raise ValueError("dual weights (row_weights_8, col_weights_8) do not match canonical formula")

    return (
        k_val,
        l_val,
        a3_val,
        eps_val,
        d_val,
        s_val,
        opt_k,
        tie_flag,
        t_deg,
        c_deg,
        exc,
        c_holds,
        ru8,
        cv8,
        off_nz,
        strict_bd,
        lead_pair,
        dk_pair,
        dk1_pair,
        ratio_pair,
        tie_m,
    )


def _finish_dual_verification(pre: _DualSlotTuple) -> _DualSlotTuple:
    """Run full M_inf Bareiss determinant & block-determinant checks on prechecked dual slots."""
    (
        k_val,
        l_val,
        a3_val,
        eps_val,
        _d_val,
        _s_val,
        exp_opt_k,
        exp_tie,
        exp_true_deg,
        _c_deg,
        _exc,
        _c_holds,
        ru8,
        cv8,
        off_nz,
        _strict_bd,
        lead_pair,
        dk_pair,
        dk1_pair,
        ratio_pair,
        tie_m,
    ) = pre

    actual_off_nz, actual_det = verify_dual_certificate(
        k_val, l_val, a3_val, eps_val, ru8, cv8, exp_opt_k, exp_true_deg
    )
    if actual_det == 0:
        raise VerificationFailure(
            f"det(M_inf) vanished unexpectedly for {(k_val, l_val, a3_val, eps_val)}"
        )
    exp_lead_pair = fraction_to_pair(actual_det)
    if lead_pair != exp_lead_pair:
        raise ValueError(f"leading_coeff {lead_pair} != exact det(M_inf) {exp_lead_pair}")
    if off_nz != actual_off_nz:
        raise ValueError(
            f"off_diagonal_nonzero_count {off_nz} != actual {actual_off_nz}"
        )

    # Independently verify block-determinant D_k and tie / non-tie structure.
    actual_dk = compute_block_det_k(k_val, l_val, a3_val, exp_opt_k)
    exp_dk_pair = fraction_to_pair(actual_dk)
    if dk_pair != exp_dk_pair:
        raise ValueError(f"block_det_k {dk_pair} != exact D_k {exp_dk_pair}")

    if not exp_tie:
        if abs(actual_det) != actual_dk:
            raise VerificationFailure(
                f"non-tie |det(M_inf)|={abs(actual_det)} != D_k={actual_dk}"
            )
    else:
        actual_dk1 = compute_block_det_k(k_val, l_val, a3_val, exp_opt_k + 1)
        exp_dk1_pair = fraction_to_pair(actual_dk1)
        if dk1_pair != exp_dk1_pair:
            raise ValueError(f"block_det_k_plus_1 {dk1_pair} != exact D_{{k+1}} {exp_dk1_pair}")

        exp_m, exp_ratio = compute_tie_telescoping_ratio(
            k_val, l_val, a3_val, exp_opt_k
        )
        if actual_dk1 / actual_dk != exp_ratio:
            raise VerificationFailure(
                f"D_{{k+1}}/D_k={actual_dk1 / actual_dk} != telescoping product {exp_ratio}"
            )
        exp_ratio_pair = fraction_to_pair(exp_ratio)
        if ratio_pair != exp_ratio_pair:
            raise ValueError(f"tie_ratio {ratio_pair} != exact ratio {exp_ratio_pair}")
        if tie_m != exp_m:
            raise ValueError(f"tie_factor_count {tie_m} != expected {exp_m}")
        if abs(actual_det) != actual_dk + actual_dk1 and abs(actual_det) != abs(
            actual_dk1 - actual_dk
        ):
            raise VerificationFailure(
                f"tie |det(M_inf)|={abs(actual_det)} is neither D_k+D_{{k+1}} nor |D_{{k+1}}-D_k|"
            )

    return pre


def _validate_dual_leading_matrix_slots(
    K: object,
    L: object,
    a3: object,
    eps: object,
    delta: object,
    S: object,
    optimal_k: object,
    is_tie: object,
    true_degree: object,
    conjectured_degree: object,
    degree_excess: object,
    conjecture_holds: object,
    row_weights_8: object,
    col_weights_8: object,
    off_diagonal_nonzero_count: object,
    is_strictly_block_diagonal: object,
    leading_coeff: object,
    block_det_k: object,
    block_det_k_plus_1: object,
    tie_ratio: object,
    tie_factor_count: object,
) -> _DualSlotTuple:
    pre = _precheck_dual_slots(
        K,
        L,
        a3,
        eps,
        delta,
        S,
        optimal_k,
        is_tie,
        true_degree,
        conjectured_degree,
        degree_excess,
        conjecture_holds,
        row_weights_8,
        col_weights_8,
        off_diagonal_nonzero_count,
        is_strictly_block_diagonal,
        leading_coeff,
        block_det_k,
        block_det_k_plus_1,
        tie_ratio,
        tie_factor_count,
    )
    return _finish_dual_verification(pre)


@_forbid_reinit(_validate_dual_leading_matrix_slots)
@dataclass(frozen=True, slots=True)
class DualLeadingMatrixResult:
    """Exact dual-weight certificate and M_inf leading-term analysis for (K, L, a3, eps)."""

    K: int
    L: int
    a3: int
    eps: int
    delta: int
    S: int
    optimal_k: int
    is_tie: bool
    true_degree: int
    conjectured_degree: int
    degree_excess: int
    conjecture_holds: bool
    row_weights_8: Tuple[int, ...]
    col_weights_8: Tuple[int, ...]
    off_diagonal_nonzero_count: int
    is_strictly_block_diagonal: bool
    leading_coeff: Tuple[int, int]
    block_det_k: Tuple[int, int]
    block_det_k_plus_1: Tuple[int, int]
    tie_ratio: Tuple[int, int]
    tie_factor_count: int

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            f"{_safe_type_name(self)} does not support __setstate__ mutation"
        )


def validate_dual_leading_matrix_result(obj: object) -> DualLeadingMatrixResult:
    """Snapshot slots once, independently re-verify M_inf & dual weights, return detached copy."""
    if type(obj) is not DualLeadingMatrixResult:
        raise ValueError(
            f"expected exact DualLeadingMatrixResult, got {_safe_type_name(obj)}"
        )
    cleaned = _validate_dual_leading_matrix_slots(*_snapshot_slots(obj, _DUAL_FIELDS))
    return _construct_from_validated(DualLeadingMatrixResult, _DUAL_FIELDS, cleaned)  # type: ignore[return-value]


def analyze_dual_leading_matrix(
    K: int,
    L: int,
    a3: int,
    eps: int,
) -> DualLeadingMatrixResult:
    """Build and verify DualLeadingMatrixResult for (K, L, a3, eps)."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    _require_computational_bound(l_val, "L")
    (
        delta,
        s_val,
        opt_k,
        is_tie,
        true_deg,
        conj_deg,
        excess,
        conj_holds,
    ) = compute_degree_invariants(k_val, l_val, a3_val)
    ru8, cv8 = compute_explicit_dual_weights_scaled8(k_val, l_val, a3_val)
    off_nz, det_val = verify_dual_certificate(
        k_val, l_val, a3_val, eps_val, ru8, cv8, opt_k, true_deg
    )
    _require_condition(
        det_val != 0,
        f"det(M_inf) vanished unexpectedly for {(k_val, l_val, a3_val, eps_val)}",
    )
    dk = compute_block_det_k(k_val, l_val, a3_val, opt_k)
    if is_tie:
        _require_condition(
            off_nz > 0,
            f"tie regime expected off_nz > 0 for {(k_val, l_val, a3_val, eps_val)}",
        )
        dk1 = compute_block_det_k(k_val, l_val, a3_val, opt_k + 1)
        tie_m, ratio = compute_tie_telescoping_ratio(k_val, l_val, a3_val, opt_k)
        _require_condition(
            dk1 / dk == ratio,
            f"D_{{k+1}}/D_k mismatch for {(k_val, l_val, a3_val, eps_val)}",
        )
        _require_condition(
            abs(det_val) == dk + dk1 or abs(det_val) == abs(dk1 - dk),
            f"tie |det(M_inf)| mismatch for {(k_val, l_val, a3_val, eps_val)}",
        )
        dk1_pair = fraction_to_pair(dk1)
        ratio_pair = fraction_to_pair(ratio)
        strict_bd = False
    else:
        _require_condition(
            off_nz == 0,
            f"non-tie regime expected strictly block-diagonal M_inf, got off_nz={off_nz}",
        )
        _require_condition(
            abs(det_val) == dk,
            f"non-tie |det(M_inf)| != D_k for {(k_val, l_val, a3_val, eps_val)}",
        )
        dk1_pair = (0, 1)
        ratio_pair = (0, 1)
        tie_m = 0
        strict_bd = True

    cleaned = (
        k_val,
        l_val,
        a3_val,
        eps_val,
        delta,
        s_val,
        opt_k,
        is_tie,
        true_deg,
        conj_deg,
        excess,
        conj_holds,
        ru8,
        cv8,
        off_nz,
        strict_bd,
        fraction_to_pair(det_val),
        fraction_to_pair(dk),
        dk1_pair,
        ratio_pair,
        tie_m,
    )
    return _construct_from_validated(DualLeadingMatrixResult, _DUAL_FIELDS, cleaned)  # type: ignore[return-value]


_ExactQSlotTuple = Tuple[int, int, int, int, int, int, Tuple[int, int]]


def _precheck_exact_q_slots(
    K: object,
    L: object,
    a3: object,
    eps: object,
    eval_point_count: object,
    exact_degree: object,
    leading_coeff: object,
) -> _ExactQSlotTuple:
    """Cheap structural precheck for ExactRationalInterpWitness (no exact Q interpolation)."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    pts = require_strict_int(eval_point_count, "eval_point_count")
    deg = require_strict_int(exact_degree, "exact_degree")
    lead_pair = require_reduced_fraction_pair(leading_coeff, "leading_coeff")

    _require_computational_bound(l_val, "L")
    exp_true_deg = exact_det_degree(k_val, l_val, a3_val)
    if pts != exp_true_deg + 2:
        raise ValueError(f"eval_point_count {pts} != expected {exp_true_deg + 2}")
    if deg != exp_true_deg:
        raise ValueError(f"exact_degree {deg} != expected {exp_true_deg}")
    if lead_pair[0] == 0:
        raise ValueError("leading_coeff must be nonzero")
    return (k_val, l_val, a3_val, eps_val, pts, deg, lead_pair)


def _finish_exact_q_verification(pre: _ExactQSlotTuple) -> _ExactQSlotTuple:
    """Run exact Q polynomial interpolation and M_inf cross-check on prechecked slots."""
    k_val, l_val, a3_val, eps_val, pts, deg, lead_pair = pre
    actual_pts, actual_deg, actual_lead = compute_exact_q_interp(
        k_val, l_val, a3_val, eps_val, deg
    )
    if pts != actual_pts:
        raise ValueError(f"eval_point_count {pts} != expected {actual_pts}")
    if deg != actual_deg:
        raise ValueError(f"exact_degree {deg} != actual {actual_deg}")
    if lead_pair != actual_lead:
        raise ValueError(f"leading_coeff {lead_pair} != actual {actual_lead}")

    # Cross-check against independent M_inf computation.
    dual = analyze_dual_leading_matrix(k_val, l_val, a3_val, eps_val)
    if lead_pair != dual.leading_coeff:
        raise VerificationFailure(
            f"exact Q leading_coeff {lead_pair} != det(M_inf) {dual.leading_coeff}"
        )
    return pre


def _validate_exact_q_interp_slots(
    K: object,
    L: object,
    a3: object,
    eps: object,
    eval_point_count: object,
    exact_degree: object,
    leading_coeff: object,
) -> _ExactQSlotTuple:
    pre = _precheck_exact_q_slots(
        K, L, a3, eps, eval_point_count, exact_degree, leading_coeff
    )
    return _finish_exact_q_verification(pre)


@_forbid_reinit(_validate_exact_q_interp_slots)
@dataclass(frozen=True, slots=True)
class ExactRationalInterpWitness:
    """Direct exact-Fraction polynomial interpolation of det(A^(eps)(t)) over Q."""

    K: int
    L: int
    a3: int
    eps: int
    eval_point_count: int
    exact_degree: int
    leading_coeff: Tuple[int, int]

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            f"{_safe_type_name(self)} does not support __setstate__ mutation"
        )


def validate_exact_rational_interp_witness(obj: object) -> ExactRationalInterpWitness:
    """Snapshot slots once, independently re-run exact Q interpolation, return detached copy."""
    if type(obj) is not ExactRationalInterpWitness:
        raise ValueError(
            f"expected exact ExactRationalInterpWitness, got {_safe_type_name(obj)}"
        )
    cleaned = _validate_exact_q_interp_slots(*_snapshot_slots(obj, _EXACT_Q_FIELDS))
    return _construct_from_validated(ExactRationalInterpWitness, _EXACT_Q_FIELDS, cleaned)  # type: ignore[return-value]


validate_exact_q_interp_witness = validate_exact_rational_interp_witness


def verify_exact_q_interpolation(
    K: int,
    L: int,
    a3: int,
    eps: int,
) -> ExactRationalInterpWitness:
    """Build and verify ExactRationalInterpWitness for (K, L, a3, eps)."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    _require_computational_bound(l_val, "L")
    true_deg = exact_det_degree(k_val, l_val, a3_val)
    pts, deg, lead_pair = compute_exact_q_interp(k_val, l_val, a3_val, eps_val, true_deg)
    dual = analyze_dual_leading_matrix(k_val, l_val, a3_val, eps_val)
    _require_condition(
        lead_pair == dual.leading_coeff,
        f"exact Q leading_coeff {lead_pair} != det(M_inf) {dual.leading_coeff}",
    )
    cleaned = (k_val, l_val, a3_val, eps_val, pts, deg, lead_pair)
    return _construct_from_validated(ExactRationalInterpWitness, _EXACT_Q_FIELDS, cleaned)  # type: ignore[return-value]


_PreCaseSlotTuple = Tuple[
    int,
    int,
    int,
    int,
    _DualSlotTuple,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
]


def _precheck_case_slots(
    K: object,
    L: object,
    a3: object,
    eps: object,
    dual: object,
    prime_1: object,
    prime_2: object,
    eval_point_count: object,
    interp_degree_mod_p1: object,
    interp_degree_mod_p2: object,
    interp_lead_mod_p1: object,
    interp_lead_mod_p2: object,
) -> _PreCaseSlotTuple:
    """Cheap single-snapshot structural precheck for CaseVerificationResult and its nested dual."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    p1 = require_strict_int(prime_1, "prime_1")
    p2 = require_strict_int(prime_2, "prime_2")
    pts = require_strict_int(eval_point_count, "eval_point_count")
    deg_p1 = require_strict_int(interp_degree_mod_p1, "interp_degree_mod_p1")
    deg_p2 = require_strict_int(interp_degree_mod_p2, "interp_degree_mod_p2")
    lead_p1 = require_strict_int(interp_lead_mod_p1, "interp_lead_mod_p1")
    lead_p2 = require_strict_int(interp_lead_mod_p2, "interp_lead_mod_p2")

    if p1 != PRIME_1 or p2 != PRIME_2:
        raise ValueError(
            f"primes must be ({PRIME_1}, {PRIME_2}), got ({p1}, {p2})"
        )
    _require_computational_bound(l_val, "L")
    exp_true_deg = exact_det_degree(k_val, l_val, a3_val)
    if pts != exp_true_deg + 2:
        raise ValueError(
            f"eval_point_count {pts} != true_degree + 2 = {exp_true_deg + 2}"
        )
    if deg_p1 != exp_true_deg or deg_p2 != exp_true_deg:
        raise ValueError(
            f"modular degrees ({deg_p1}, {deg_p2}) != exact true_degree {exp_true_deg}"
        )
    if lead_p1 <= 0 or lead_p1 >= PRIME_1:
        raise ValueError(f"interp_lead_mod_p1 must lie in (0, {PRIME_1}), got {lead_p1}")
    if lead_p2 <= 0 or lead_p2 >= PRIME_2:
        raise ValueError(f"interp_lead_mod_p2 must lie in (0, {PRIME_2}), got {lead_p2}")
    if type(dual) is not DualLeadingMatrixResult:
        raise ValueError(
            f"expected exact DualLeadingMatrixResult, got {_safe_type_name(dual)}"
        )

    # Snapshot dual ONCE and strictly type-check ALL dual slots BEFORE any tuple comparison.
    pre_dual = _precheck_dual_slots(*_snapshot_slots(dual, _DUAL_FIELDS))
    if (pre_dual[0], pre_dual[1], pre_dual[2], pre_dual[3]) != (
        k_val,
        l_val,
        a3_val,
        eps_val,
    ):
        raise ValueError("CaseVerificationResult parameters do not match dual result")

    exp_lead_p1 = fraction_pair_mod(pre_dual[16], PRIME_1)
    exp_lead_p2 = fraction_pair_mod(pre_dual[16], PRIME_2)
    if lead_p1 != exp_lead_p1 or lead_p2 != exp_lead_p2:
        raise ValueError(
            f"modular leading coeffs ({lead_p1}, {lead_p2}) != "
            f"exact det(M_inf) mod (P1, P2) = ({exp_lead_p1}, {exp_lead_p2})"
        )

    return (
        k_val,
        l_val,
        a3_val,
        eps_val,
        pre_dual,
        p1,
        p2,
        pts,
        deg_p1,
        deg_p2,
        lead_p1,
        lead_p2,
    )


def _finish_case_verification(
    pre: _PreCaseSlotTuple,
) -> Tuple[
    int,
    int,
    int,
    int,
    DualLeadingMatrixResult,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
]:
    """Run full M_inf Bareiss + two-prime modular interpolation on prechecked case slots."""
    (
        k_val,
        l_val,
        a3_val,
        eps_val,
        pre_dual,
        p1,
        p2,
        pts,
        deg_p1,
        deg_p2,
        lead_p1,
        lead_p2,
    ) = pre

    verified_dual_slots = _finish_dual_verification(pre_dual)
    clean_dual = _construct_from_validated(
        DualLeadingMatrixResult, _DUAL_FIELDS, verified_dual_slots
    )  # type: ignore[assignment]

    exp_lead_p1 = fraction_pair_mod(clean_dual.leading_coeff, PRIME_1)
    exp_lead_p2 = fraction_pair_mod(clean_dual.leading_coeff, PRIME_2)
    if exp_lead_p1 == 0 or exp_lead_p2 == 0:
        raise VerificationFailure(
            f"leading_coeff {clean_dual.leading_coeff} vanishes mod PRIME_1 or PRIME_2"
        )
    if lead_p1 != exp_lead_p1 or lead_p2 != exp_lead_p2:
        raise ValueError(
            f"modular leading coeffs ({lead_p1}, {lead_p2}) != "
            f"exact det(M_inf) mod (P1, P2) = ({exp_lead_p1}, {exp_lead_p2})"
        )

    # Independently evaluate & interpolate det(A^(eps)(t)) modulo PRIME_1 and PRIME_2.
    act_deg1, act_lead1, act_deg2, act_lead2, act_pts = compute_modular_interp_pair(
        k_val, l_val, a3_val, eps_val, clean_dual.true_degree
    )
    if act_pts != pts:
        raise VerificationFailure(
            f"modular interpolation eval_points {act_pts} != submitted {pts}"
        )
    if act_deg1 != deg_p1 or act_deg2 != deg_p2:
        raise VerificationFailure(
            f"independent modular interpolation degrees ({act_deg1}, {act_deg2}) != "
            f"submitted ({deg_p1}, {deg_p2}) for {(k_val, l_val, a3_val, eps_val)}"
        )
    if act_lead1 != lead_p1 or act_lead2 != lead_p2:
        raise VerificationFailure(
            f"independent modular interpolation leads ({act_lead1}, {act_lead2}) != "
            f"submitted ({lead_p1}, {lead_p2}) for {(k_val, l_val, a3_val, eps_val)}"
        )

    return (
        k_val,
        l_val,
        a3_val,
        eps_val,
        clean_dual,
        p1,
        p2,
        pts,
        deg_p1,
        deg_p2,
        lead_p1,
        lead_p2,
    )


def _validate_case_result_slots(
    K: object,
    L: object,
    a3: object,
    eps: object,
    dual: object,
    prime_1: object,
    prime_2: object,
    eval_point_count: object,
    interp_degree_mod_p1: object,
    interp_degree_mod_p2: object,
    interp_lead_mod_p1: object,
    interp_lead_mod_p2: object,
) -> Tuple[
    int,
    int,
    int,
    int,
    DualLeadingMatrixResult,
    int,
    int,
    int,
    int,
    int,
    int,
    int,
]:
    pre = _precheck_case_slots(
        K,
        L,
        a3,
        eps,
        dual,
        prime_1,
        prime_2,
        eval_point_count,
        interp_degree_mod_p1,
        interp_degree_mod_p2,
        interp_lead_mod_p1,
        interp_lead_mod_p2,
    )
    return _finish_case_verification(pre)


@_forbid_reinit(_validate_case_result_slots)
@dataclass(frozen=True, slots=True)
class CaseVerificationResult:
    """Combined M_inf + two-prime modular determinant-degree verification for one (K, L, a3, eps)."""

    K: int
    L: int
    a3: int
    eps: int
    dual: DualLeadingMatrixResult
    prime_1: int
    prime_2: int
    eval_point_count: int
    interp_degree_mod_p1: int
    interp_degree_mod_p2: int
    interp_lead_mod_p1: int
    interp_lead_mod_p2: int

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            f"{_safe_type_name(self)} does not support __setstate__ mutation"
        )


def validate_case_verification_result(obj: object) -> CaseVerificationResult:
    """Snapshot slots once, re-verify dual M_inf AND independent modular interpolation, return detached copy."""
    if type(obj) is not CaseVerificationResult:
        raise ValueError(
            f"expected exact CaseVerificationResult, got {_safe_type_name(obj)}"
        )
    cleaned = _validate_case_result_slots(*_snapshot_slots(obj, _CASE_FIELDS))
    return _construct_from_validated(CaseVerificationResult, _CASE_FIELDS, cleaned)  # type: ignore[return-value]


validate_case_result = validate_case_verification_result


def verify_case(
    K: int,
    L: int,
    a3: int,
    eps: int,
) -> CaseVerificationResult:
    """Verify one (K, L, a3, eps) case via M_inf and independent two-prime modular interpolation."""
    k_val, l_val, a3_val, eps_val = validate_case_parameters(K, L, a3, eps)
    _require_computational_bound(l_val, "L")
    dual_obj = analyze_dual_leading_matrix(k_val, l_val, a3_val, eps_val)
    true_deg = dual_obj.true_degree
    dp1, lp1, dp2, lp2, eval_pts = compute_modular_interp_pair(
        k_val, l_val, a3_val, eps_val, true_deg
    )
    _require_condition(
        eval_pts == true_deg + 2 and dp1 == true_deg and dp2 == true_deg,
        f"modular degree mismatch for {(k_val, l_val, a3_val, eps_val)}: ({dp1}, {dp2}) vs {true_deg}",
    )
    exp_lp1 = fraction_pair_mod(dual_obj.leading_coeff, PRIME_1)
    exp_lp2 = fraction_pair_mod(dual_obj.leading_coeff, PRIME_2)
    _require_condition(
        lp1 == exp_lp1 and lp2 == exp_lp2 and exp_lp1 != 0 and exp_lp2 != 0,
        f"modular leading coeff mismatch for {(k_val, l_val, a3_val, eps_val)}",
    )
    return _construct_from_validated(
        CaseVerificationResult,
        _CASE_FIELDS,
        (k_val, l_val, a3_val, eps_val, dual_obj, PRIME_1, PRIME_2, eval_pts, dp1, dp2, lp1, lp2),
    )  # type: ignore[return-value]


def verify_triple_both_parities(
    K: int,
    L: int,
    a3: int,
) -> Tuple[CaseVerificationResult, CaseVerificationResult]:
    """Verify both eps=0 and eps=1 for triple (K, L, a3) via M_inf and two-prime interpolation."""
    k_val, l_val, a3_val = validate_triple_parameters(K, L, a3)
    _require_computational_bound(l_val, "L")
    dual0 = analyze_dual_leading_matrix(k_val, l_val, a3_val, 0)
    dual1 = analyze_dual_leading_matrix(k_val, l_val, a3_val, 1)
    true_deg = dual0.true_degree
    _require_condition(
        dual1.true_degree == true_deg,
        f"parity degree mismatch for {(k_val, l_val, a3_val)}: {true_deg} vs {dual1.true_degree}",
    )
    (d0_p1, l0_p1, d0_p2, l0_p2, pts0), (d1_p1, l1_p1, d1_p2, l1_p2, pts1) = (
        _compute_modular_interp_both_parities(k_val, l_val, a3_val, true_deg)
    )
    for eps_val, dual_obj, dp1, dp2, lp1, lp2, pts in (
        (0, dual0, d0_p1, d0_p2, l0_p1, l0_p2, pts0),
        (1, dual1, d1_p1, d1_p2, l1_p1, l1_p2, pts1),
    ):
        _require_condition(
            pts == true_deg + 2 and dp1 == true_deg and dp2 == true_deg,
            f"modular degree mismatch for {(k_val, l_val, a3_val, eps_val)}: ({dp1}, {dp2}) vs {true_deg}",
        )
        exp_lp1 = fraction_pair_mod(dual_obj.leading_coeff, PRIME_1)
        exp_lp2 = fraction_pair_mod(dual_obj.leading_coeff, PRIME_2)
        _require_condition(
            lp1 == exp_lp1 and lp2 == exp_lp2 and exp_lp1 != 0 and exp_lp2 != 0,
            f"modular leading coeff mismatch for {(k_val, l_val, a3_val, eps_val)}",
        )
    res0 = _construct_from_validated(
        CaseVerificationResult,
        _CASE_FIELDS,
        (k_val, l_val, a3_val, 0, dual0, PRIME_1, PRIME_2, pts0, d0_p1, d0_p2, l0_p1, l0_p2),
    )
    res1 = _construct_from_validated(
        CaseVerificationResult,
        _CASE_FIELDS,
        (k_val, l_val, a3_val, 1, dual1, PRIME_1, PRIME_2, pts1, d1_p1, d1_p2, l1_p1, l1_p2),
    )
    return (res0, res1)  # type: ignore[return-value]


_PascalSlotTuple = Tuple[int, int, int, int, int, int, int, int, bool]
_PreReportSlotTuple = Tuple[
    str,
    Tuple[_PreCaseSlotTuple, ...],
    Tuple[_PascalSlotTuple, ...],
    Tuple[_ExactQSlotTuple, ...],
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
]


def _precheck_report_slots(
    suite_name: object,
    cases: object,
    pascal_witnesses: object,
    exact_q_witnesses: object,
    total_triples: object,
    total_cases: object,
    non_tie_cases: object,
    tie_cases: object,
    conjecture_holds_cases: object,
    counterexample_cases: object,
    max_degree_excess: object,
    iff_classification_verified: object,
) -> _PreReportSlotTuple:
    """Full-report single-snapshot cheap structural precheck BEFORE any heavy math work."""
    name = require_nonempty_str(suite_name, "suite_name")
    raw_cases = require_strict_tuple(cases, "cases")
    raw_pascal = require_strict_tuple(pascal_witnesses, "pascal_witnesses")
    raw_exact_q = require_strict_tuple(exact_q_witnesses, "exact_q_witnesses")
    t_triples = require_strict_int(total_triples, "total_triples")
    t_cases = require_strict_int(total_cases, "total_cases")
    nt_cases = require_strict_int(non_tie_cases, "non_tie_cases")
    ti_cases = require_strict_int(tie_cases, "tie_cases")
    ch_cases = require_strict_int(conjecture_holds_cases, "conjecture_holds_cases")
    ce_cases = require_strict_int(counterexample_cases, "counterexample_cases")
    max_exc = require_strict_int(max_degree_excess, "max_degree_excess")
    iff_flag = require_strict_bool(
        iff_classification_verified, "iff_classification_verified"
    )

    if len(raw_cases) == 0:
        raise ValueError("cases must be nonempty")
    if len(raw_pascal) == 0:
        raise ValueError("pascal_witnesses must be nonempty")
    if len(raw_exact_q) == 0:
        raise ValueError("exact_q_witnesses must be nonempty")

    if t_cases != len(raw_cases):
        raise ValueError(f"total_cases {t_cases} != len(cases) {len(raw_cases)}")
    if nt_cases < 0 or ti_cases < 0 or nt_cases + ti_cases != t_cases:
        raise ValueError(
            f"non_tie_cases ({nt_cases}) + tie_cases ({ti_cases}) != total_cases ({t_cases})"
        )
    if ch_cases < 0 or ce_cases < 0 or ch_cases + ce_cases != t_cases:
        raise ValueError(
            f"conjecture_holds_cases ({ch_cases}) + counterexample_cases ({ce_cases}) "
            f"!= total_cases ({t_cases})"
        )
    if max_exc < 0:
        raise ValueError(f"max_degree_excess must be >= 0, got {max_exc}")
    if not iff_flag:
        raise ValueError("iff_classification_verified must be True")

    # Precheck EVERY CaseVerificationResult (and its nested DualLeadingMatrixResult).
    pre_cases: List[_PreCaseSlotTuple] = []
    pre_seen_cases: Dict[Tuple[int, int, int, int], _PreCaseSlotTuple] = {}
    pre_parities: Dict[Tuple[int, int, int], List[int]] = {}
    for idx, item in enumerate(raw_cases):
        if type(item) is not CaseVerificationResult:
            raise ValueError(
                f"cases[{idx}] must be exact CaseVerificationResult, "
                f"got {_safe_type_name(item)}"
            )
        pre_c = _precheck_case_slots(*_snapshot_slots(item, _CASE_FIELDS))
        key = (pre_c[0], pre_c[1], pre_c[2], pre_c[3])
        if key in pre_seen_cases:
            raise ValueError(f"duplicate case {key} in report.cases")
        pre_seen_cases[key] = pre_c
        t_key = (pre_c[0], pre_c[1], pre_c[2])
        if t_key not in pre_parities:
            pre_parities[t_key] = []
        pre_parities[t_key].append(pre_c[3])
        pre_cases.append(pre_c)

    for t_key, eps_list in pre_parities.items():
        if sorted(eps_list) != [0, 1]:
            raise ValueError(
                f"triple {t_key} must appear for both eps=0 and eps=1, got {eps_list}"
            )
    if t_triples != len(pre_parities):
        raise ValueError(f"total_triples {t_triples} != expected {len(pre_parities)}")

    # Check aggregate summary counts cheaply against prechecked closed-form invariants.
    pre_tie = sum(1 for c in pre_cases if c[4][7])
    pre_non_tie = len(pre_cases) - pre_tie
    pre_holds = sum(1 for c in pre_cases if c[4][11])
    pre_cex = len(pre_cases) - pre_holds
    pre_max_exc = max(c[4][10] for c in pre_cases)
    pre_iff = all((c[4][8] == c[4][9]) == (c[4][5] <= 9) for c in pre_cases)
    if nt_cases != pre_non_tie:
        raise ValueError(f"non_tie_cases {nt_cases} != expected {pre_non_tie}")
    if ti_cases != pre_tie:
        raise ValueError(f"tie_cases {ti_cases} != expected {pre_tie}")
    if ch_cases != pre_holds:
        raise ValueError(f"conjecture_holds_cases {ch_cases} != expected {pre_holds}")
    if ce_cases != pre_cex:
        raise ValueError(f"counterexample_cases {ce_cases} != expected {pre_cex}")
    if max_exc != pre_max_exc:
        raise ValueError(f"max_degree_excess {max_exc} != expected {pre_max_exc}")
    if iff_flag != pre_iff or not iff_flag:
        raise ValueError(
            f"iff_classification_verified {iff_flag} != expected {pre_iff}"
        )

    # Precheck EVERY PascalReductionWitness.
    pre_pascal: List[_PascalSlotTuple] = []
    pre_seen_pascal: set[Tuple[int, int, int, int]] = set()
    for idx, item in enumerate(raw_pascal):
        if type(item) is not PascalReductionWitness:
            raise ValueError(
                f"pascal_witnesses[{idx}] must be exact PascalReductionWitness, "
                f"got {_safe_type_name(item)}"
            )
        pre_p = _precheck_pascal_slots(*_snapshot_slots(item, _PASCAL_FIELDS))
        key = (pre_p[0], pre_p[1], pre_p[2], pre_p[3])
        if key in pre_seen_pascal:
            raise ValueError(f"duplicate pascal witness {key}")
        pre_seen_pascal.add(key)
        pre_pascal.append(pre_p)

    # Precheck EVERY ExactRationalInterpWitness.
    pre_exact_q: List[_ExactQSlotTuple] = []
    pre_seen_exact_q: set[Tuple[int, int, int, int]] = set()
    for idx, item in enumerate(raw_exact_q):
        if type(item) is not ExactRationalInterpWitness:
            raise ValueError(
                f"exact_q_witnesses[{idx}] must be exact ExactRationalInterpWitness, "
                f"got {_safe_type_name(item)}"
            )
        pre_q = _precheck_exact_q_slots(*_snapshot_slots(item, _EXACT_Q_FIELDS))
        key = (pre_q[0], pre_q[1], pre_q[2], pre_q[3])
        if key in pre_seen_exact_q:
            raise ValueError(f"duplicate exact Q witness {key}")
        pre_seen_exact_q.add(key)
        if key in pre_seen_cases:
            pre_dual = pre_seen_cases[key][4]
            if pre_q[5] != pre_dual[8] or pre_q[6] != pre_dual[16]:
                raise ValueError(
                    f"exact Q witness {key} disagrees with CaseVerificationResult"
                )
        pre_exact_q.append(pre_q)

    return (
        name,
        tuple(pre_cases),
        tuple(pre_pascal),
        tuple(pre_exact_q),
        t_triples,
        t_cases,
        nt_cases,
        ti_cases,
        ch_cases,
        ce_cases,
        max_exc,
        iff_flag,
    )


def _finish_report_verification(
    pre: _PreReportSlotTuple,
) -> Tuple[
    str,
    Tuple[CaseVerificationResult, ...],
    Tuple[PascalReductionWitness, ...],
    Tuple[ExactRationalInterpWitness, ...],
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
]:
    """Run full independent mathematical verification on already-prechecked report slots."""
    (
        name,
        pre_cases,
        pre_pascal,
        pre_exact_q,
        t_triples,
        t_cases,
        nt_cases,
        ti_cases,
        ch_cases,
        ce_cases,
        max_exc,
        iff_flag,
    ) = pre

    clean_cases: List[CaseVerificationResult] = []
    seen_case_keys: Dict[Tuple[int, int, int, int], CaseVerificationResult] = {}
    parities_by_triple: Dict[Tuple[int, int, int], List[int]] = {}
    for pre_c in pre_cases:
        verified_c = _finish_case_verification(pre_c)
        c = _construct_from_validated(
            CaseVerificationResult, _CASE_FIELDS, verified_c
        )  # type: ignore[assignment]
        key = (c.K, c.L, c.a3, c.eps)
        if key in seen_case_keys:
            raise ValueError(f"duplicate case {key} in report.cases")
        seen_case_keys[key] = c
        t_key = (c.K, c.L, c.a3)
        if t_key not in parities_by_triple:
            parities_by_triple[t_key] = []
        parities_by_triple[t_key].append(c.eps)
        clean_cases.append(c)

    for t_key, eps_list in parities_by_triple.items():
        if sorted(eps_list) != [0, 1]:
            raise ValueError(
                f"triple {t_key} must appear for both eps=0 and eps=1, got {eps_list}"
            )

    clean_pascal: List[PascalReductionWitness] = []
    seen_pascal: set[Tuple[int, int, int, int]] = set()
    for pre_p in pre_pascal:
        verified_p = _finish_pascal_verification(pre_p)
        w = _construct_from_validated(
            PascalReductionWitness, _PASCAL_FIELDS, verified_p
        )  # type: ignore[assignment]
        key = (w.K, w.L, w.a3, w.eps)
        if key in seen_pascal:
            raise ValueError(f"duplicate pascal witness {key}")
        seen_pascal.add(key)
        clean_pascal.append(w)

    clean_exact_q: List[ExactRationalInterpWitness] = []
    seen_exact_q: set[Tuple[int, int, int, int]] = set()
    for pre_q in pre_exact_q:
        verified_q = _finish_exact_q_verification(pre_q)
        w = _construct_from_validated(
            ExactRationalInterpWitness, _EXACT_Q_FIELDS, verified_q
        )  # type: ignore[assignment]
        key = (w.K, w.L, w.a3, w.eps)
        if key in seen_exact_q:
            raise ValueError(f"duplicate exact Q witness {key}")
        seen_exact_q.add(key)
        if key in seen_case_keys:
            c = seen_case_keys[key]
            if w.exact_degree != c.dual.true_degree or w.leading_coeff != c.dual.leading_coeff:
                raise VerificationFailure(
                    f"exact Q witness {key} disagrees with CaseVerificationResult"
                )
        clean_exact_q.append(w)

    exp_triples = len(parities_by_triple)
    exp_cases = len(clean_cases)
    exp_tie = sum(1 for c in clean_cases if c.dual.is_tie)
    exp_non_tie = exp_cases - exp_tie
    exp_holds = sum(1 for c in clean_cases if c.dual.conjecture_holds)
    exp_cex = exp_cases - exp_holds
    exp_max_exc = max(c.dual.degree_excess for c in clean_cases)
    exp_iff = all(
        (c.dual.true_degree == c.dual.conjectured_degree) == (c.dual.S <= 9)
        for c in clean_cases
    )

    if t_triples != exp_triples:
        raise ValueError(f"total_triples {t_triples} != expected {exp_triples}")
    if t_cases != exp_cases:
        raise ValueError(f"total_cases {t_cases} != expected {exp_cases}")
    if nt_cases != exp_non_tie:
        raise ValueError(f"non_tie_cases {nt_cases} != expected {exp_non_tie}")
    if ti_cases != exp_tie:
        raise ValueError(f"tie_cases {ti_cases} != expected {exp_tie}")
    if ch_cases != exp_holds:
        raise ValueError(f"conjecture_holds_cases {ch_cases} != expected {exp_holds}")
    if ce_cases != exp_cex:
        raise ValueError(f"counterexample_cases {ce_cases} != expected {exp_cex}")
    if max_exc != exp_max_exc:
        raise ValueError(f"max_degree_excess {max_exc} != expected {exp_max_exc}")
    if iff_flag != exp_iff or not iff_flag:
        raise ValueError(
            f"iff_classification_verified {iff_flag} != expected {exp_iff}"
        )

    return (
        name,
        tuple(clean_cases),
        tuple(clean_pascal),
        tuple(clean_exact_q),
        t_triples,
        t_cases,
        nt_cases,
        ti_cases,
        ch_cases,
        ce_cases,
        max_exc,
        iff_flag,
    )


def _validate_report_slots(
    suite_name: object,
    cases: object,
    pascal_witnesses: object,
    exact_q_witnesses: object,
    total_triples: object,
    total_cases: object,
    non_tie_cases: object,
    tie_cases: object,
    conjecture_holds_cases: object,
    counterexample_cases: object,
    max_degree_excess: object,
    iff_classification_verified: object,
) -> Tuple[
    str,
    Tuple[CaseVerificationResult, ...],
    Tuple[PascalReductionWitness, ...],
    Tuple[ExactRationalInterpWitness, ...],
    int,
    int,
    int,
    int,
    int,
    int,
    int,
    bool,
]:
    pre = _precheck_report_slots(
        suite_name,
        cases,
        pascal_witnesses,
        exact_q_witnesses,
        total_triples,
        total_cases,
        non_tie_cases,
        tie_cases,
        conjecture_holds_cases,
        counterexample_cases,
        max_degree_excess,
        iff_classification_verified,
    )
    return _finish_report_verification(pre)


@_forbid_reinit(_validate_report_slots)
@dataclass(frozen=True, slots=True)
class VerificationReport:
    """Complete immutable verification report for arXiv:2612.00554v1 Conjecture 3.7."""

    suite_name: str
    cases: Tuple[CaseVerificationResult, ...]
    pascal_witnesses: Tuple[PascalReductionWitness, ...]
    exact_q_witnesses: Tuple[ExactRationalInterpWitness, ...]
    total_triples: int
    total_cases: int
    non_tie_cases: int
    tie_cases: int
    conjecture_holds_cases: int
    counterexample_cases: int
    max_degree_excess: int
    iff_classification_verified: bool

    def __setstate__(self, state: object) -> None:
        raise TypeError(
            f"{_safe_type_name(self)} does not support __setstate__ mutation"
        )


def validate_verification_report(obj: object) -> VerificationReport:
    """Snapshot slots once, re-validate every child and invariant, return detached copy."""
    if type(obj) is not VerificationReport:
        raise ValueError(
            f"expected exact VerificationReport, got {_safe_type_name(obj)}"
        )
    cleaned = _validate_report_slots(*_snapshot_slots(obj, _REPORT_FIELDS))
    return _construct_from_validated(VerificationReport, _REPORT_FIELDS, cleaned)  # type: ignore[return-value]


# ---------------------------------------------------------------------------
# Default Verification Suite & CLI Entry Point
# ---------------------------------------------------------------------------


def build_default_suite_triples() -> Tuple[Tuple[int, int, int], ...]:
    """Return all 84 valid triples with 1 <= K <= 7 plus (8, 16, 8) and (9, 17, 8)."""
    triples: List[Tuple[int, int, int]] = []
    for k_val in range(1, 8):
        for a3_val in range(1, k_val + 1):
            for l_val in range(k_val + a3_val, 2 * k_val + 1):
                triples.append((k_val, l_val, a3_val))
    triples.append((8, 16, 8))
    triples.append((9, 17, 8))
    return tuple(triples)


DEFAULT_SUITE_TRIPLES: Tuple[Tuple[int, int, int], ...] = build_default_suite_triples()
DEFAULT_EXPECTED_CASE_KEYS: Tuple[Tuple[int, int, int, int], ...] = tuple(
    (k, l, a3, eps) for (k, l, a3) in DEFAULT_SUITE_TRIPLES for eps in (0, 1)
)
DEFAULT_EXPECTED_PASCAL_KEYS: Tuple[Tuple[int, int, int, int], ...] = tuple(
    (k, l, a3, eps) for (k, l, a3) in DEFAULT_PASCAL_WITNESS_TRIPLES for eps in (0, 1)
)
DEFAULT_EXPECTED_EXACT_Q_KEYS: Tuple[Tuple[int, int, int, int], ...] = tuple(
    (k, l, a3, eps) for (k, l, a3) in DEFAULT_EXACT_Q_WITNESS_TRIPLES for eps in (0, 1)
)
DEFAULT_EXPECTED_TOTALS: Tuple[int, int, int, int, int, int, int, bool] = (
    86,
    172,
    152,
    20,
    154,
    18,
    8,
    True,
)


def run_full_verification() -> VerificationReport:
    """Execute the full computational verification suite and return a frozen report."""
    cases: List[CaseVerificationResult] = []
    for k_val, l_val, a3_val in DEFAULT_SUITE_TRIPLES:
        c0, c1 = verify_triple_both_parities(k_val, l_val, a3_val)
        cases.append(c0)
        cases.append(c1)

    pascal_witnesses = tuple(
        verify_pascal_reduction(k_val, l_val, a3_val, eps)
        for (k_val, l_val, a3_val) in DEFAULT_PASCAL_WITNESS_TRIPLES
        for eps in (0, 1)
    )
    exact_q_witnesses = tuple(
        verify_exact_q_interpolation(k_val, l_val, a3_val, eps)
        for (k_val, l_val, a3_val) in DEFAULT_EXACT_Q_WITNESS_TRIPLES
        for eps in (0, 1)
    )

    tie_cnt = sum(1 for c in cases if c.dual.is_tie)
    non_tie_cnt = len(cases) - tie_cnt
    holds_cnt = sum(1 for c in cases if c.dual.conjecture_holds)
    cex_cnt = len(cases) - holds_cnt
    max_exc = max(c.dual.degree_excess for c in cases)
    iff_ok = all(
        (c.dual.true_degree == c.dual.conjectured_degree) == (c.dual.S <= 9)
        for c in cases
    )

    cleaned = (
        DEFAULT_SUITE_NAME,
        tuple(cases),
        pascal_witnesses,
        exact_q_witnesses,
        len(DEFAULT_SUITE_TRIPLES),
        len(cases),
        non_tie_cnt,
        tie_cnt,
        holds_cnt,
        cex_cnt,
        max_exc,
        iff_ok,
    )
    return _construct_from_validated(VerificationReport, _REPORT_FIELDS, cleaned)  # type: ignore[return-value]


def _validate_default_cli_report(report: object) -> VerificationReport:
    """Single-snapshot full structural precheck + default CLI suite membership/order FIRST, then heavy verification."""
    if type(report) is not VerificationReport:
        raise ValueError(
            f"expected exact VerificationReport, got {_safe_type_name(report)}"
        )
    raw_slots = _snapshot_slots(report, _REPORT_FIELDS)
    (
        raw_name,
        _raw_cases,
        _raw_pascal,
        _raw_exact_q,
        raw_t_triples,
        raw_t_cases,
        raw_nt_cases,
        raw_ti_cases,
        raw_ch_cases,
        raw_ce_cases,
        raw_max_exc,
        raw_iff_flag,
    ) = raw_slots

    name = require_nonempty_str(raw_name, "suite_name")
    if name != DEFAULT_SUITE_NAME:
        raise ValueError(
            f"CLI report suite_name must be {DEFAULT_SUITE_NAME!r}, got {name!r}"
        )

    pre_totals = (
        require_strict_int(raw_t_triples, "total_triples"),
        require_strict_int(raw_t_cases, "total_cases"),
        require_strict_int(raw_nt_cases, "non_tie_cases"),
        require_strict_int(raw_ti_cases, "tie_cases"),
        require_strict_int(raw_ch_cases, "conjecture_holds_cases"),
        require_strict_int(raw_ce_cases, "counterexample_cases"),
        require_strict_int(raw_max_exc, "max_degree_excess"),
        require_strict_bool(raw_iff_flag, "iff_classification_verified"),
    )
    if pre_totals != DEFAULT_EXPECTED_TOTALS:
        raise ValueError(
            f"CLI report totals {pre_totals} != expected {DEFAULT_EXPECTED_TOTALS}"
        )

    # Pass 1: full single-snapshot cheap structural precheck across ALL cases, duals, Pascal & exact-Q witnesses.
    pre_report = _precheck_report_slots(*raw_slots)
    pre_case_keys = tuple((c[0], c[1], c[2], c[3]) for c in pre_report[1])
    if pre_case_keys != DEFAULT_EXPECTED_CASE_KEYS:
        raise ValueError("CLI report cases do not match DEFAULT_EXPECTED_CASE_KEYS")
    pre_pascal_keys = tuple((w[0], w[1], w[2], w[3]) for w in pre_report[2])
    if pre_pascal_keys != DEFAULT_EXPECTED_PASCAL_KEYS:
        raise ValueError(
            "CLI report pascal_witnesses do not match DEFAULT_EXPECTED_PASCAL_KEYS"
        )
    pre_exact_q_keys = tuple((w[0], w[1], w[2], w[3]) for w in pre_report[3])
    if pre_exact_q_keys != DEFAULT_EXPECTED_EXACT_Q_KEYS:
        raise ValueError(
            "CLI report exact_q_witnesses do not match DEFAULT_EXPECTED_EXACT_Q_KEYS"
        )

    # Pass 2: full genuine mathematical re-verification & detachment of every case and witness.
    cleaned = _finish_report_verification(pre_report)
    checked = _construct_from_validated(
        VerificationReport, _REPORT_FIELDS, cleaned
    )  # type: ignore[assignment]
    if checked.suite_name != DEFAULT_SUITE_NAME:
        raise ValueError(
            f"CLI report suite_name must be {DEFAULT_SUITE_NAME!r}, got {checked.suite_name!r}"
        )
    actual_case_keys = tuple((c.K, c.L, c.a3, c.eps) for c in checked.cases)
    if actual_case_keys != DEFAULT_EXPECTED_CASE_KEYS:
        raise ValueError("CLI report cases do not match DEFAULT_EXPECTED_CASE_KEYS")
    actual_pascal_keys = tuple(
        (w.K, w.L, w.a3, w.eps) for w in checked.pascal_witnesses
    )
    if actual_pascal_keys != DEFAULT_EXPECTED_PASCAL_KEYS:
        raise ValueError(
            "CLI report pascal_witnesses do not match DEFAULT_EXPECTED_PASCAL_KEYS"
        )
    actual_exact_q_keys = tuple(
        (w.K, w.L, w.a3, w.eps) for w in checked.exact_q_witnesses
    )
    if actual_exact_q_keys != DEFAULT_EXPECTED_EXACT_Q_KEYS:
        raise ValueError(
            "CLI report exact_q_witnesses do not match DEFAULT_EXPECTED_EXACT_Q_KEYS"
        )
    actual_totals = (
        checked.total_triples,
        checked.total_cases,
        checked.non_tie_cases,
        checked.tie_cases,
        checked.conjecture_holds_cases,
        checked.counterexample_cases,
        checked.max_degree_excess,
        checked.iff_classification_verified,
    )
    if actual_totals != DEFAULT_EXPECTED_TOTALS:
        raise ValueError(
            f"CLI report totals {actual_totals} != expected {DEFAULT_EXPECTED_TOTALS}"
        )
    return checked


def _format_validated_report(checked: VerificationReport) -> str:
    """Format an already-validated detached VerificationReport."""
    lines: List[str] = [
        (
            f"arXiv:2612.00554v1 Conjecture 3.7 verification "
            f"({checked.total_triples} triples, {checked.total_cases} cases): OK"
        ),
        (
            f"  Regimes: non-tie={checked.non_tie_cases}, tie={checked.tie_cases} | "
            f"Conjecture holds (S <= 9)={checked.conjecture_holds_cases}, "
            f"counterexamples (S > 9)={checked.counterexample_cases}, "
            f"max_excess={checked.max_degree_excess}"
        ),
        (
            f"  Exact witnesses: Double Pascal Q[t]={len(checked.pascal_witnesses)} cases, "
            f"exact Q interpolation={len(checked.exact_q_witnesses)} cases, "
            f"iff S <= 9 verified={checked.iff_classification_verified}"
        ),
        "  Key witnesses (eps=0):",
    ]
    key_triples = {
        (3, 5, 2),
        (4, 7, 2),
        (5, 10, 5),
        (6, 11, 5),
        (6, 12, 6),
        (8, 16, 8),
        (9, 17, 8),
    }
    for c in checked.cases:
        if c.eps == 0 and (c.K, c.L, c.a3) in key_triples:
            d = c.dual
            regime = (
                f"TIE k={d.optimal_k} D_{{k+1}}/D_k={d.tie_ratio[0]}/{d.tie_ratio[1]} (m={d.tie_factor_count})"
                if d.is_tie
                else f"BLOCK-DIAG k={d.optimal_k}"
            )
            status = "MATCH" if d.conjecture_holds else f"COUNTEREXAMPLE (+{d.degree_excess})"
            lines.append(
                f"    - (K={c.K}, L={c.L}, a3={c.a3}) [S={d.S:2d}, true={d.true_degree:3d}, "
                f"conj={d.conjectured_degree:3d}, {status:20s}, {regime}]"
            )
    return "\n".join(lines)


def format_report(report: object) -> str:
    """Validate and format a VerificationReport as a human-readable summary."""
    checked = validate_verification_report(report)
    return _format_validated_report(checked)


def main() -> int:
    verified = _validate_default_cli_report(run_full_verification())
    print(_format_validated_report(verified))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
