#!/usr/bin/env python3
"""Exact finite checks for circulant even cycle decompositions (arXiv:2611.41240v1).

Verifies the closed-form 3-ecd colourings used in TruthMines/CirculantEvenCycles/:
  1. Invertible 4-regular circulants C_n(a, b) (odd n >= 7, gcd(a, n) = gcd(b, n) = 1),
     with third colour class support cardinality at most 8 (rect_coloring for k in {1, 2},
     and two_quads_coloring).
  2. Non-invertible connected 4-regular circulants C_n(a, b) (odd n >= 7, gcd(n, a, b) = 1),
     via the twisted-torus isomorphism and the five twisted-torus regimes (unit-predecessor
     twist, width-five twist, coprime shift/half-shift/unit-shift, untwisted grid, and
     composite twist).
  3. Exhaustive check that K_5 = C_5(1, 2) admits no even cycle decomposition, and explicit
     rotation-merging verification on sample 4r-regular invertible circulants with
     n > 64 * (r - 1).
"""
from __future__ import annotations

from itertools import combinations, permutations
from math import gcd
from typing import Callable

VALID_FOUR_TUPLES = (
    frozenset((0, 1, 2, 3)),
    frozenset((0, 1, 4, 5)),
    frozenset((2, 3, 4, 5)),
)


def verify_circulant_four_coloring(
    n: int,
    a: int,
    b: int,
    f_a: Callable[[int], int],
    f_b: Callable[[int], int],
) -> tuple[bool, int, str]:
    """Check Proposition 2 (local 3-ecd colouring condition) on C_n(a, b).

    f_a(v) colours edge {v, (v + a) % n} in {0..5}.
    f_b(v) colours edge {v, (v + b) % n} in {0..5}.
    Returns (ok, third_class_support_size, message).
    """
    supp3: set[int] = set()
    for v in range(n):
        cols = (
            f_a((v - a) % n),
            f_a(v),
            f_b((v - b) % n),
            f_b(v),
        )
        col_set = frozenset(cols)
        if len(col_set) != 4 or col_set not in VALID_FOUR_TUPLES:
            return False, -1, f"C_{n}({a},{b}) failed at v={v}: {cols}"
        if 4 in col_set or 5 in col_set:
            supp3.add(v)
    return True, len(supp3), "ok"


def verify_torus_coloring(
    L: int,
    d: int,
    s: int,
    fH: Callable[[int, int], int],
    fV: Callable[[int, int], int],
) -> tuple[bool, str]:
    """Check the local 3-ecd colouring condition on the twisted torus T(L, d, s)."""
    for x in range(L):
        for y in range(d):
            ch_in = fH((x - 1) % L, y)
            ch_out = fH(x, y)
            cv_out = fV(x, y)
            cv_in = fV(x, y - 1) if y > 0 else fV((x - s) % L, d - 1)
            cols = (ch_in, ch_out, cv_in, cv_out)
            col_set = frozenset(cols)
            if len(col_set) != 4 or col_set not in VALID_FOUR_TUPLES:
                return False, f"T({L},{d},{s}) failed at ({x},{y}): {cols}"
    return True, "ok"


def rect_coloring(n: int, S: int, T: int, k: int) -> tuple[Callable[[int], int], Callable[[int], int]]:
    """Closed-form 3-ecd colouring for C_n(1, S) using a 1 x k rectangle (k in {1, 2})."""
    M = (k * T) % n

    def f1(u: int) -> int:
        if u < k:
            return 4 + (u % 2)
        if u < S:
            return 2 * ((u - k) % 2)
        if u < S + k:
            return 4 + ((u - S) % 2)
        return 2 * ((u - (S + k)) % 2)

    def base_class(m: int) -> int:
        if 1 <= m < M:
            return (S - k + m) % 2
        return (m - (M + 1)) % 2

    def fs(u: int) -> int:
        m = (T * u) % n
        if m == 0:
            return 5
        if m == M:
            return 4 + (k % 2)
        if 1 <= u < k:
            return 2 * base_class(m - 1)
        return 2 * base_class(m) + 1

    return f1, fs


def two_quads_coloring(n: int, S: int, T: int) -> tuple[Callable[[int], int], Callable[[int], int]]:
    """Closed-form 3-ecd colouring for C_n(1, S) using two 4-cycles at 0 and S - 2 (support 8).

    Applies when 5 <= S < n / 2 is odd and n / 2 < T < n is even with S * T = 1 (mod n).
    """
    u = n - T

    def f1(v: int) -> int:
        if v in (0, S - 2, S, 2 * S - 2):
            return 4
        if 1 <= v < S - 2:
            return 2 * ((v - 1) % 2)
        if v == S - 1:
            return 0
        if S + 1 <= v < 2 * S - 2:
            return 2 * ((v - (S + 1)) % 2)
        return 2 * ((v - (2 * S - 1)) % 2)

    def fs(v: int) -> int:
        if v in (0, 1, S - 2, S - 1):
            return 5
        m = (T * v) % n
        if 3 * u < n:
            if 1 <= m <= u:
                return 2 * ((m - 1) % 2) + 1
            if u + 2 <= m <= 2 * u:
                return 2 * ((m - (u + 2)) % 2) + 1
            if 2 * u + 2 <= m <= n - u - 1:
                return 2 * ((m - (2 * u + 2) + 1) % 2) + 1
            return 2 * ((m - (n - u + 1)) % 2) + 1
        if 1 <= m <= u:
            return 2 * ((m - 1) % 2) + 1
        if u + 2 <= m <= n - u - 1:
            return 2 * ((m - (u + 2)) % 2) + 1
        if n - u + 1 <= m <= 2 * u:
            return 2 * ((m - (n - u + 1)) % 2) + 1
        return 2 * ((m - (2 * u + 2) + 1) % 2) + 1

    return f1, fs


def solve_invertible(n: int, a: int, b: int) -> tuple[Callable[[int], int], Callable[[int], int]]:
    """Construct an explicit 3-ecd colouring of C_n(a, b) with third-class support <= 8."""
    assert n >= 7 and n % 2 == 1
    assert gcd(a, n) == 1 and gcd(b, n) == 1
    a_inv = pow(a, -1, n)
    s_raw = (b * a_inv) % n
    sign_b = 1
    if s_raw > n // 2:
        s_raw = n - s_raw
        sign_b = -1
    s = s_raw
    t = pow(s, -1, n)

    if s % 2 == t % 2:
        f1, fs = rect_coloring(n, s, t, 1)

        def f_a(v: int) -> int:
            return f1((v * a_inv) % n)

        def f_b(v: int) -> int:
            u = (v * a_inv) % n
            return fs(u) if sign_b == 1 else fs((u - s) % n)

        return f_a, f_b

    if s % 2 == 0 and t % 2 == 1:
        if s == 2:
            S, T = (n - 1) // 2, n - 2
            f1, fs = rect_coloring(n, S, T, 2)
            b_eff = (sign_b * b) % n
            b_inv = pow(b_eff, -1, n)

            def f_a(v: int) -> int:
                return fs(((v * b_inv) - S) % n)

            def f_b(v: int) -> int:
                u = (v * b_inv) % n
                return f1(u) if sign_b == 1 else f1((u - 1) % n)

            return f_a, f_b

        if 2 * t > n:
            f1, fs = rect_coloring(n, s, t, 2)

            def f_a(v: int) -> int:
                return f1((v * a_inv) % n)

            def f_b(v: int) -> int:
                u = (v * a_inv) % n
                return fs(u) if sign_b == 1 else fs((u - s) % n)

            return f_a, f_b

        f1, fs = rect_coloring(n, t, s, 2)
        b_eff = (sign_b * b) % n
        b_inv = pow(b_eff, -1, n)

        def f_a(v: int) -> int:
            return fs((v * b_inv) % n)

        def f_b(v: int) -> int:
            u = (v * b_inv) % n
            return f1(u) if sign_b == 1 else f1((u - 1) % n)

        return f_a, f_b

    if 2 * t < n:
        f1, fs = rect_coloring(n, s, t, 2)
    else:
        f1, fs = two_quads_coloring(n, s, t)

    def f_a(v: int) -> int:
        return f1((v * a_inv) % n)

    def f_b(v: int) -> int:
        u = (v * a_inv) % n
        return fs(u) if sign_b == 1 else fs((u - s) % n)

    return f_a, f_b


def torus_unit_pred_twist(
    L: int, d: int
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """Unit-predecessor twist s = L - 1 (odd L >= 3, odd d >= 3)."""
    def fH(x: int, y: int) -> int:
        return 4 if x == 0 else 2 * (x % 2)

    def fV(x: int, y: int) -> int:
        if x == 0 and y % 2 == 1:
            return 5
        if x == 1 and y % 2 == 0:
            return 5
        if x == 0:
            return 1
        if x == 1:
            return 3
        k = 1 + (L - 1 - x) * d + y
        return 2 * (k % 2) + 1

    return fH, fV


def torus_width_five_twist(
    d: int,
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """Width-five twist L = 5, s = 2 (odd d >= 3)."""
    def fH(x: int, y: int) -> int:
        x0 = y if y < 3 else 3
        if x == x0:
            return 4
        return 2 * ((1 + (x - (x0 + 1)) % 5) % 2)

    def fV(x: int, y: int) -> int:
        if y == 0 and x == 1:
            return 5
        if y == 1 and x == 2:
            return 5
        if y == 2 and x == 3:
            return 5
        if y >= 3 and (y - 3) % 2 == 0 and x == 4:
            return 5
        if y >= 3 and (y - 3) % 2 == 1 and x == 3:
            return 5
        if x == 0:
            return 2 * (y % 2) + 1
        if x == 2:
            return 2 * ((d + y) % 2) + 1 if y < 1 else 2 * ((y - 2) % 2) + 1
        if x == 4:
            return 2 * (((d - 2) + y) % 2) + 1 if y < 3 else 3
        if x == 1:
            return 2 * ((y - 1) % 2) + 1
        return 2 * (((d - 1) + y) % 2) + 1 if y < 2 else 1

    return fH, fV


def torus_coprime_shift(
    L: int, d: int, s: int, t: int, a: int
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """Coprime twist shift construction (L >= 7, 2 <= s <= (L - 1) // 2, gcd(s, L) = 1, xm = a * s mod L)."""
    xm = (a * s) % L
    r0 = ((a + 1) * s) % L

    def fH(x: int, y: int) -> int:
        if y == 0:
            if x == 0 or x == r0:
                return 4
            if 1 <= x < r0:
                return 2 * ((x - 1) % 2)
            return 2 * ((x - (r0 + 1)) % 2)
        if y < d - 1:
            return 4 if x == 0 else 2 * (x % 2)
        if x == xm:
            return 4
        return 2 * ((1 + a + (x - (xm + 1)) % L) % 2)

    def fV(x: int, y: int) -> int:
        if y == d - 1 and (x == xm or x == (xm + 1) % L):
            return 5
        if y < d - 1 and y % 2 == 0 and (x == 0 or x == 1):
            return 5
        if x == 0:
            return 1 if y < d - 1 else 3
        if x == 1:
            return 3 if y < d - 1 else 1
        k = (t * x) % L
        if 1 <= k <= a:
            return 2 * ((2 + (k - 1) * d + y) % 2) + 1
        if a + 1 <= k <= t - 1:
            return 2 * ((r0 + (k - (a + 1)) * d + y) % 2) + 1
        if t + 1 <= k <= t + a:
            return 2 * ((1 + 2 + (k - (t + 1)) * d + y) % 2) + 1
        return 2 * (((k - (t + a + 1)) * d + y) % 2) + 1

    return fH, fV


def torus_coprime_half_shift(
    L: int, d: int
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """Half-shift boundary coprime twist (L >= 9, L = 1 mod 4, s = (L - 1) // 2, t = L - 2)."""
    s = (L - 1) // 2
    t = L - 2
    r0 = s - 1

    def fH(x: int, y: int) -> int:
        if y == 0:
            if x == 0 or x == r0:
                return 4
            if 1 <= x < r0:
                return 2 * ((x - 1) % 2)
            return 2 * ((1 + x - s) % 2)
        if y < d - 1:
            return 4 if x == 0 else 2 * (x % 2)
        return 4 if x == L - 1 else 2 * (x % 2)

    def fV(x: int, y: int) -> int:
        if y == d - 1 and (x == L - 1 or x == 0):
            return 5
        if y < d - 1 and y % 2 == 0 and (x == 0 or x == 1):
            return 5
        if x == 0:
            return 1
        if x == 1:
            return 3 if y < d - 1 else 1
        k = (t * x) % L
        if k in (1, 2):
            return 2 * ((1 + (k - 1) * d + y) % 2) + 1
        if 3 <= k <= L - 3:
            return 2 * ((1 + (k - 3) * d + y) % 2) + 1
        return 2 * ((1 + y) % 2) + 1

    return fH, fV


def torus_coprime_unit_shift(
    L: int, d: int, s: int, t: int
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """Unit-shift boundary coprime twist (L >= 7, s odd, t even, s * t = L + 1)."""
    r0 = s + 1

    def fH(x: int, y: int) -> int:
        if y == 0:
            if x == 0 or x == r0:
                return 4
            if 1 <= x < r0:
                return 2 * ((x - 1) % 2)
            return 2 * ((x - (r0 + 1)) % 2)
        if y < d - 1:
            return 4 if x == 0 else 2 * (x % 2)
        return 4 if x == 1 else 2 * (((x - 2) % L) % 2)

    def fV(x: int, y: int) -> int:
        if y == d - 1 and (x == 1 or x == 2):
            return 5
        if y < d - 1 and y % 2 == 0 and (x == 0 or x == 1):
            return 5
        if x == 0:
            return 1 if y < d - 1 else 3
        if x == 1:
            return 3
        k = (t * x) % L
        if 1 <= k <= t - 1:
            return 2 * ((2 + (k - 1) * d + y) % 2) + 1
        if t + 1 <= k <= 2 * t:
            return 2 * (((k - (t + 1)) * d + y) % 2) + 1
        return 2 * (((k - (2 * t + 1)) * d + y) % 2) + 1

    return fH, fV


def torus_untwisted(
    L: int, d: int
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """Untwisted grid s = 0 (odd d > L >= 3)."""
    def fH(x: int, y: int) -> int:
        if y < L:
            if x == y:
                return 4
            return 2 * ((1 + (x - (y + 1)) % L) % 2)
        return 4 if x == 0 else 2 * (x % 2)

    def fV(x: int, y: int) -> int:
        if y < L and x == (y + 1) % L:
            return 5
        if y >= L and (y - L) % 2 == 0 and x == 1:
            return 5
        if y >= L and (y - L) % 2 == 1 and x == 0:
            return 5
        if x >= 2:
            return 2 * (((y - x) % d) % 2) + 1
        if x == 1:
            return 2 * ((y - 1) % 2) + 1 if 1 <= y < L else 3
        return 2 * (y % 2) + 1 if y < L - 1 else 1

    return fH, fV


def torus_composite_twist(
    L: int, d: int, d2: int, s: int
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """Composite twist (d > d2 >= 3 odd, d2 = gcd(s, L), s != 0, 1 <= s // d2 <= (L // d2 - 1) // 2)."""
    q = L // d2
    sp = s // d2
    tp = pow(sp, -1, q)

    def q_col(y: int) -> int:
        if y == 1 or y >= d2 + 1:
            return 0
        return 2 * (y // 2)

    def fH(x: int, y: int) -> int:
        if y == 0:
            if x == 0 or x == s:
                return 4
            if 1 <= x < s:
                return 2 * ((x - 1) % 2)
            return 2 * ((1 + x - (s + 1)) % 2)
        x0 = q_col(y)
        if x == x0:
            return 4
        if y == 1 or y >= d2 + 1:
            c_start = 1
        elif y == d2 - 1:
            c_start = (s + tp) % 2
        elif y == d2:
            c_start = (s + tp + 1) % 2
        else:
            c_start = (y + 1) % 2
        return 2 * ((c_start + (x - (x0 + 1)) % L) % 2)

    def fV(x: int, y: int) -> int:
        if y == d - 1 and (x == 0 or x == 1):
            return 5
        if y < d - 1 and y % 2 == 0:
            if y == 0 or y >= d2 + 1:
                if x == 0 or x == 1:
                    return 5
            elif x == y or x == y + 1:
                return 5
        r = x % d2
        u = x // d2
        k = (tp * u) % q
        if r == 0:
            if u == 0:
                return 2 * ((y - 1) % 2) + 1 if 1 <= y <= d2 else 1
            if k == tp and y >= d2:
                return 2 * ((s + tp + 1 + y - d2) % 2) + 1
            if k == tp and y < d2 - 1:
                return 2 * ((s + (tp - 1) * d + y) % 2) + 1
            if 1 <= k < tp:
                return 2 * ((s + (k - 1) * d + y) % 2) + 1
            return 2 * ((s + tp + 1 + (d - d2) + (k - (tp + 1)) * d + y) % 2) + 1
        if r == 1:
            if u == 0:
                return 2 * ((1 + y - 1) % 2) + 1 if 1 <= y <= d2 else 3
            return 2 * ((1 + (k - 1) * d + y) % 2) + 1
        y0 = 2 * (r // 2)
        c_start = ((s + tp) % 2) if r == d2 - 1 else (1 if r % 2 == 0 else 0)
        if u == 0 and y >= y0 + 1:
            step = y - (y0 + 1)
        elif u == 0 and y < y0:
            step = (d - (y0 + 1)) + (q - 1) * d + y
        else:
            step = (d - (y0 + 1)) + (k - 1) * d + y
        return 2 * ((c_start + step) % 2) + 1

    return fH, fV


def solve_twisted_torus(L: int, d: int, s: int) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """Select the closed-form 3-ecd colouring on T(L, d, s) for odd L, d >= 3, 0 <= s < L."""
    d2 = gcd(s, L)
    if s == 0:
        assert d > L
        return torus_untwisted(L, d)
    if s == L - 1:
        return torus_unit_pred_twist(L, d)
    if d2 == 1:
        assert 1 <= s <= (L - 1) // 2
        if s == 1:
            raise ValueError("Flip b -> -b so s = L - 1 before calling solve_twisted_torus")
        if L == 5 and s == 2:
            return torus_width_five_twist(d)
        t = pow(s, -1, L)
        if s % 2 == t % 2:
            return torus_coprime_shift(L, d, s, t, 0)
        if s % 2 == 0:
            if 2 * s < L - 1:
                return torus_coprime_shift(L, d, s, t, 1)
            return torus_coprime_half_shift(L, d)
        if s * t == L + 1:
            return torus_coprime_unit_shift(L, d, s, t)
        return torus_coprime_shift(L, d, s, t, L // s)
    assert d > d2 >= 3 and s <= L // 2
    return torus_composite_twist(L, d, d2, s)


def solve_circulant_four(n: int, a: int, b: int) -> tuple[Callable[[int], int], Callable[[int], int]]:
    """Construct an explicit 3-ecd colouring for any connected simple C_n(a, b) with odd n >= 7."""
    assert n >= 7 and n % 2 == 1
    assert 0 < a < b < n / 2
    assert gcd(n, gcd(a, b)) == 1
    d1, d2 = gcd(a, n), gcd(b, n)
    if d1 == 1 and d2 == 1:
        return solve_invertible(n, a, b)

    swapped = False
    ga, gb = a, b
    if d1 < d2:
        ga, gb = b, a
        d1, d2 = d2, d1
        swapped = True
    d = d1
    L = n // d
    a0 = ga // d
    s = ((gb % L) * pow(a0, -1, L)) % L
    assert (d * gb - s * ga) % n == 0

    flip_b = False
    if s != 0:
        if s == 1:
            s = L - 1
            flip_b = True
        elif s > L // 2 and s != L - 1:
            s = L - s
            flip_b = True

    gb_eff = (-gb) % n if flip_b else gb
    assert (d * gb_eff - s * ga) % n == 0

    fH, fV = solve_twisted_torus(L, d, s)

    inv_map: list[tuple[int, int]] = [(-1, -1)] * n
    for x in range(L):
        for y in range(d):
            inv_map[(x * ga + y * gb_eff) % n] = (x, y)

    def f_ga(v: int) -> int:
        x, y = inv_map[v]
        return fH(x, y)

    def f_gb(v: int) -> int:
        if not flip_b:
            x, y = inv_map[v]
            return fV(x, y)
        x, y = inv_map[(v + gb) % n]
        return fV(x, y)

    return (f_gb, f_ga) if swapped else (f_ga, f_gb)


def verify_k5_has_no_ecd() -> tuple[bool, int]:
    """Exhaustively verify that K_5 = C_5(1, 2) admits no even cycle decomposition.

    Enumerates all simple even cycles in C_5(1, 2) (all 15 4-cycles) and checks by
    backtracking that no edge-disjoint collection covers all 10 edges.
    Returns (no_ecd_confirmed, num_simple_even_cycles).
    """
    edges = {
        (min(v, (v + step) % 5), max(v, (v + step) % 5))
        for v in range(5)
        for step in (1, 2)
    }
    assert len(edges) == 10
    even_cycles: set[frozenset[tuple[int, int]]] = set()
    for length in range(4, 6, 2):
        for verts in combinations(range(5), length):
            v0 = verts[0]
            for perm in permutations(verts[1:]):
                cyc = (v0,) + perm
                cyc_edges = frozenset(
                    (min(cyc[i], cyc[(i + 1) % length]), max(cyc[i], cyc[(i + 1) % length]))
                    for i in range(length)
                )
                if cyc_edges.issubset(edges):
                    even_cycles.add(cyc_edges)
    cycle_list = list(even_cycles)

    def can_cover(remaining: frozenset[tuple[int, int]], start_idx: int) -> bool:
        if not remaining:
            return True
        for idx in range(start_idx, len(cycle_list)):
            c = cycle_list[idx]
            if c.issubset(remaining) and can_cover(remaining - c, idx + 1):
                return True
        return False

    has_ecd = can_cover(frozenset(edges), 0)
    return (not has_ecd), len(cycle_list)


def _remap_merged_color(col: int, factor_idx: int) -> int:
    """Map class 2 of factor_idx into merged class 0 and classes 0..1 into disjoint slots."""
    cls = col // 2
    par = col % 2
    if cls == 2:
        return par
    return 2 * (1 + 2 * factor_idx + cls) + par


def verify_rotation_merging_instance(n: int, gens: list[int]) -> tuple[bool, str]:
    """Construct and verify a (2r + 1)-ecd colouring of C_n(gens) by rotation merging.

    Assumes n is odd, len(gens) = 2r, every generator is in (0, n / 2) and coprime to n,
    and n > 64 * (r - 1). Checks Proposition 2 at every vertex across all 2r + 1 classes.
    """
    if not (n >= 7 and n % 2 == 1):
        return False, f"expected odd n >= 7, got {n}"
    if not (len(gens) % 2 == 0 and len(gens) >= 2):
        return False, f"expected an even nonzero number of generators, got {gens}"
    r = len(gens) // 2
    if not (n > 64 * (r - 1)):
        return False, f"order {n} does not satisfy n > 64 * (r - 1) for r = {r}"
    ordered = sorted(gens)
    if len(set(ordered)) != 2 * r:
        return False, f"duplicate generators in {gens}"
    for g in ordered:
        if not (0 < g and 2 * g < n and gcd(g, n) == 1):
            return False, f"invalid invertible generator {g} for n = {n}"

    # Solve each consecutive pair and find greedy disjoint shifts for their third-class supports.
    used_support: set[int] = set()
    merged_edge_colors: dict[tuple[int, int], int] = {}
    K = 2 * r + 1

    for t in range(r):
        a, b = ordered[2 * t], ordered[2 * t + 1]
        f_a, f_b = solve_invertible(n, a, b)
        ok, supp_size, msg = verify_circulant_four_coloring(n, a, b, f_a, f_b)
        if not ok or supp_size > 8:
            return False, f"factor ({a},{b}) failed: {msg}, supp={supp_size}"
        supp = set()
        for v in range(n):
            incident_cols = (f_a((v - a) % n), f_a(v), f_b((v - b) % n), f_b(v))
            if 4 in incident_cols or 5 in incident_cols:
                supp.add(v)
        shift = None
        for delta in range(n):
            shifted = {(v + delta) % n for v in supp}
            if shifted.isdisjoint(used_support):
                shift = delta
                used_support |= shifted
                break
        if shift is None:
            return False, f"no disjoint shift found for factor {t} of C_{n}({ordered})"

        for v in range(n):
            u = (v - shift) % n
            ea = (min(v, (v + a) % n), max(v, (v + a) % n))
            eb = (min(v, (v + b) % n), max(v, (v + b) % n))
            merged_edge_colors[ea] = _remap_merged_color(f_a(u), t)
            merged_edge_colors[eb] = _remap_merged_color(f_b(u), t)

    # Check Proposition 2 across all vertices and all K = 2r + 1 classes.
    incident: list[list[int]] = [[] for _ in range(n)]
    for (u, v), col in merged_edge_colors.items():
        incident[u].append(col)
        incident[v].append(col)
    for v in range(n):
        cols = incident[v]
        if len(cols) != 4 * r:
            return False, f"vertex {v} has degree {len(cols)} != {4 * r}"
        for cls in range(K):
            c0 = cols.count(2 * cls)
            c1 = cols.count(2 * cls + 1)
            if not ((c0 == 0 and c1 == 0) or (c0 == 1 and c1 == 1)):
                return False, f"vertex {v} class {cls} invalid counts ({c0}, {c1})"
    return True, "ok"


ROTATION_MERGING_SAMPLES: tuple[tuple[int, list[int]], ...] = (
    (65, [1, 2, 3, 4]),
    (67, [1, 5, 11, 23]),
    (73, [2, 9, 17, 31]),
    (131, [1, 5, 13, 21, 37, 51]),
    (137, [2, 7, 19, 29, 43, 61]),
)


def verify_rotation_merging_samples() -> list[tuple[int, list[int], bool, str]]:
    """Verify rotation merging on sample 4r-regular invertible circulants (r = 2, 3)."""
    results: list[tuple[int, list[int], bool, str]] = []
    for n, gens in ROTATION_MERGING_SAMPLES:
        ok, msg = verify_rotation_merging_instance(n, gens)
        results.append((n, gens, ok, msg))
    return results


def verify_all_odd_circulants(max_n: int = 85) -> tuple[int, int, int]:
    """Exhaustively verify all connected simple 4-regular odd-order circulants 7 <= n <= max_n."""
    total = 0
    invertible_count = 0
    max_invertible_supp = 0
    for n in range(7, max_n + 1, 2):
        for a in range(1, n // 2 + 1):
            for b in range(a + 1, n // 2 + 1):
                if gcd(n, gcd(a, b)) != 1:
                    continue
                total += 1
                f_a, f_b = solve_circulant_four(n, a, b)
                ok, supp3, msg = verify_circulant_four_coloring(n, a, b, f_a, f_b)
                if not ok:
                    raise ValueError(msg)
                if gcd(a, n) == 1 and gcd(b, n) == 1:
                    invertible_count += 1
                    if supp3 > 8:
                        raise ValueError(f"C_{n}({a},{b}) had support {supp3} > 8")
                    if supp3 > max_invertible_supp:
                        max_invertible_supp = supp3
    return total, invertible_count, max_invertible_supp


def main() -> None:
    total, inv_cnt, max_supp = verify_all_odd_circulants(85)
    no_ecd, num_k5_cycles = verify_k5_has_no_ecd()
    if not (no_ecd and num_k5_cycles == 15):
        raise ValueError(f"unexpected K_5 check result: no_ecd={no_ecd}, cycles={num_k5_cycles}")
    rm_results = verify_rotation_merging_samples()
    for n, gens, ok, msg in rm_results:
        if not ok:
            raise ValueError(f"rotation-merging sample C_{n}({gens}) failed: {msg}")
    print(
        f"Verified all {total} connected simple 4-regular odd-order circulants "
        f"(7 <= n <= 85): 0 failures; {inv_cnt} invertible pairs all have third-class support <= {max_supp}; "
        f"K_5 non-existence confirmed across all {num_k5_cycles} simple even cycles; "
        f"{len(rm_results)} rotation-merging 4r-regular samples verified."
    )


if __name__ == "__main__":
    main()
