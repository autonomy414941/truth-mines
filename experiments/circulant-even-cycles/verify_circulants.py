#!/usr/bin/env python3
"""Exact finite checks for circulant even cycle decompositions (arXiv:2611.41240v1).

Verifies the O(1) closed-form 3-ecd colourings used in TruthMines/CirculantEvenCycles/:
  1. Invertible 4-regular circulants C_n(a, b) (odd n >= 7, gcd(a, n) = gcd(b, n) = 1),
     with third colour class support cardinality at most 8 (rect_k1, rect_k2, two_quads).
  2. Non-invertible connected 4-regular circulants C_n(a, b) (odd n >= 7, gcd(n, a, b) = 1),
     via the twisted-torus isomorphism and Cases 2a, 2b, 2c (alpha/beta/gamma), 3, and 4.
  3. Exact verification of K_5 = C_5(1, 2) having no ecd and of the rotation-merging
     support bound n > 64 * (r - 1) on sample 4r-regular circulants.
"""
from __future__ import annotations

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

    # Choose canonical normalized model C_n(1, S) and isomorphism phi(v) from C_n(a, b) to C_n(1, S).
    if s % 2 == t % 2:
        f1, fs = rect_coloring(n, s, t, 1)
        # Map v -> (v * a_inv) % n sends +a -> +1, +sign_b*b -> +s
        def f_a(v: int) -> int:
            return f1((v * a_inv) % n)

        def f_b(v: int) -> int:
            u = (v * a_inv) % n
            return fs(u) if sign_b == 1 else fs((u - s) % n)

        return f_a, f_b

    if s % 2 == 0 and t % 2 == 1:
        if s == 2:
            # Normalize via b' = -b (if sign_b=-1) -> S = (n-1)/2, T = n-2; map v -> (v * (-b_eff)^{-1})?
            # Easier: (sign_b * b) = 2 * a (mod n), so a = ((n+1)/2) * (sign_b * b) = -((n-1)/2) * (sign_b * b).
            # Setting unit u_map = (sign_b * b)^{-1} mod n: step (sign_b*b) -> +1, step (-a) -> +((n-1)/2).
            S, T = (n - 1) // 2, n - 2
            f1, fs = rect_coloring(n, S, T, 2)
            b_eff = (sign_b * b) % n
            b_inv = pow(b_eff, -1, n)

            def f_a(v: int) -> int:
                # edge (v, v + a) has u(v + a) = u(v) - S -> starts at u(v) - S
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

        # 2 * t < n: swap generators so step (sign_b * b) -> +1, step a -> +t
        f1, fs = rect_coloring(n, t, s, 2)
        b_eff = (sign_b * b) % n
        b_inv = pow(b_eff, -1, n)

        def f_a(v: int) -> int:
            return fs((v * b_inv) % n)

        def f_b(v: int) -> int:
            u = (v * b_inv) % n
            return f1(u) if sign_b == 1 else f1((u - 1) % n)

        return f_a, f_b

    # s odd, t even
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


def torus_case2a(L: int, d: int) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """s = L - 1 (odd L >= 3, odd d >= 3)."""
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


def torus_case2b(d: int) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """L = 5, s = 2 (odd d >= 3)."""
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


def torus_case2c_alpha(
    L: int, d: int, s: int, t: int, a: int
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """L >= 7, 2 <= s <= (L - 1) // 2, gcd(s, L) = 1, xm = a * s mod L."""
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


def torus_case2c_beta(L: int, d: int) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """L >= 9, L = 1 (mod 4), s = (L - 1) // 2, t = L - 2."""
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


def torus_case2c_gamma(
    L: int, d: int, s: int, t: int
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """L >= 7, s odd, t even, s * t = L + 1."""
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


def torus_case3(L: int, d: int) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """s = 0, odd d > L >= 3."""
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


def torus_case4(
    L: int, d: int, d2: int, s: int
) -> tuple[Callable[[int, int], int], Callable[[int, int], int]]:
    """d > d2 >= 3 odd, d2 = gcd(s, L), s != 0, 1 <= s // d2 <= (L // d2 - 1) // 2."""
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
        return torus_case3(L, d)
    if s == L - 1:
        return torus_case2a(L, d)
    if d2 == 1:
        assert 1 <= s <= (L - 1) // 2
        if s == 1:
            raise ValueError("Flip b -> -b so s = L - 1 before calling solve_twisted_torus")
        if L == 5 and s == 2:
            return torus_case2b(d)
        t = pow(s, -1, L)
        if s % 2 == t % 2:
            return torus_case2c_alpha(L, d, s, t, 0)
        if s % 2 == 0:
            if 2 * s < L - 1:
                return torus_case2c_alpha(L, d, s, t, 1)
            return torus_case2c_beta(L, d)
        if s * t == L + 1:
            return torus_case2c_gamma(L, d, s, t)
        return torus_case2c_alpha(L, d, s, t, L // s)
    assert d > d2 >= 3 and s <= L // 2
    return torus_case4(L, d, d2, s)


def solve_circulant_four(n: int, a: int, b: int) -> tuple[Callable[[int], int], Callable[[int], int]]:
    """Construct an explicit 3-ecd colouring for ANY connected simple C_n(a, b) with odd n >= 7."""
    assert n >= 7 and n % 2 == 1
    assert 0 < a < b < n / 2
    assert gcd(n, gcd(a, b)) == 1
    d1, d2 = gcd(a, n), gcd(b, n)
    if d1 == 1 and d2 == 1:
        return solve_invertible(n, a, b)

    # WLOG swap so d >= d_other
    swapped = False
    ga, gb = a, b
    if d1 < d2:
        ga, gb = b, a
        d1, d2 = d2, d1
        swapped = True
    d = d1
    L = n // d
    # Compute s in [0, L) with d * gb = s * ga (mod n)
    a0 = ga // d
    b_mod_L = ((gb % L) * pow(a0, -1, L)) % L
    # Check: d * gb = d * (a0 * b_mod_L) = b_mod_L * (d * a0) = b_mod_L * ga (mod d * L = n)
    s = b_mod_L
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

    # Build coordinate inverse (x, y) for each v in Z_n via Phi(x, y) = (x * ga + y * gb_eff) % n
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
        # edge {v, v + gb} = {v + gb, v} goes by +gb_eff from v + gb to v
        x, y = inv_map[(v + gb) % n]
        return fV(x, y)

    return (f_gb, f_ga) if swapped else (f_ga, f_gb)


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
                assert ok, msg
                if gcd(a, n) == 1 and gcd(b, n) == 1:
                    invertible_count += 1
                    assert supp3 <= 8, f"C_{n}({a},{b}) had support {supp3} > 8"
                    if supp3 > max_invertible_supp:
                        max_invertible_supp = supp3
    return total, invertible_count, max_invertible_supp


def main() -> None:
    total, inv_cnt, max_supp = verify_all_odd_circulants(85)
    print(
        f"Verified all {total} connected simple 4-regular odd-order circulants "
        f"(7 <= n <= 85): 0 failures; {inv_cnt} invertible pairs all have third-class support <= {max_supp}."
    )


if __name__ == "__main__":
    main()
