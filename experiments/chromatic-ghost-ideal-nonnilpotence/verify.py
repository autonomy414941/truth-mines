#!/usr/bin/env python3
"""Exact finite algebraic and homological verification for:
'Non-Nilpotence of Topological Chromatic Ghost Ideals and Infinite Ghost
Dimension of L_h S^0 and L_{K(h)} S^0 at All Heights and Primes'.

Replayable under `python3 -E -B -O verify.py` using Python stdlib only.
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(f"VERIFICATION FAILURE: {message}")


# ---------------------------------------------------------------------------
# 1. Power series and height-h Honda formal group helpers
# ---------------------------------------------------------------------------

def poly_mul_trunc(a: list[int], b: list[int], deg: int, mod: int) -> list[int]:
    out = [0] * (deg + 1)
    la = min(len(a), deg + 1)
    lb = min(len(b), deg + 1)
    for i in range(la):
        ai = a[i] % mod
        if ai == 0:
            continue
        lim = min(lb, deg + 1 - i)
        for j in range(lim):
            out[i + j] = (out[i + j] + ai * b[j]) % mod
    return out


def honda_log_exp_q(p: int, h: int, deg: int) -> tuple[list[Fraction], list[Fraction]]:
    """Compute Honda logarithm log_{F_H}(t) = sum_{j>=0} t^(p^(hj))/p^j and its
    exact reversion exp_{F_H}(y) over Q up to degree `deg`.
    """
    log_c = [Fraction(0)] * (deg + 1)
    j = 0
    while True:
        exp_j = p ** (h * j)
        if exp_j > deg:
            break
        log_c[exp_j] = Fraction(1, p ** j)
        j += 1

    exp_c = [Fraction(0)] * (deg + 1)
    exp_c[1] = Fraction(1)
    log_pows: list[list[Fraction]] = [[Fraction(0)] * (deg + 1)]
    log_pows[0][0] = Fraction(1)
    for _ in range(1, deg + 1):
        prev = log_pows[-1]
        cur = [Fraction(0)] * (deg + 1)
        for i in range(deg + 1):
            if prev[i] == 0:
                continue
            for m in range(1, deg + 1 - i):
                if log_c[m] != 0:
                    cur[i + m] += prev[i] * log_c[m]
        log_pows.append(cur)

    for n in range(2, deg + 1):
        s = Fraction(0)
        for k in range(1, n):
            if exp_c[k] != 0:
                s += exp_c[k] * log_pows[k][n]
        exp_c[n] = -s
    return log_c, exp_c


def honda_fgl_coeffs_mod(p: int, h: int, deg: int, mod: int) -> dict[tuple[int, int], int]:
    """Compute bivariate Honda formal group law F_H(x, y) mod (mod, (x,y)^(deg+1))
    from log_{F_H}(t) and exp_{F_H}(y) over Q, then reduce mod `mod`.
    """
    log_c, exp_c = honda_log_exp_q(p, h, deg)

    s_poly: dict[tuple[int, int], Fraction] = {}
    for d in range(1, deg + 1):
        if log_c[d] != 0:
            s_poly[(d, 0)] = log_c[d]
            s_poly[(0, d)] = log_c[d]

    def bivar_mul(
        a: dict[tuple[int, int], Fraction],
        b: dict[tuple[int, int], Fraction],
    ) -> dict[tuple[int, int], Fraction]:
        res: dict[tuple[int, int], Fraction] = {}
        for (i1, j1), v1 in a.items():
            for (i2, j2), v2 in b.items():
                if i1 + j1 + i2 + j2 <= deg:
                    key = (i1 + i2, j1 + j2)
                    res[key] = res.get(key, Fraction(0)) + v1 * v2
        return {k: v for k, v in res.items() if v != 0}

    f_poly: dict[tuple[int, int], Fraction] = {}
    s_pow: dict[tuple[int, int], Fraction] = {(0, 0): Fraction(1)}
    for k in range(1, deg + 1):
        s_pow = bivar_mul(s_pow, s_poly)
        ek = exp_c[k]
        if ek != 0:
            for key, val in s_pow.items():
                f_poly[key] = f_poly.get(key, Fraction(0)) + ek * val

    out: dict[tuple[int, int], int] = {}
    for key, val in f_poly.items():
        if val == 0:
            continue
        require(math.gcd(val.denominator, p) == 1, f"Non-p-integral Honda FGL coeff {val} at {key}")
        inv_den = pow(val.denominator % mod, -1, mod)
        c_mod = (val.numerator * inv_den) % mod
        if c_mod != 0:
            out[key] = c_mod
    return out


def fgl_eval_univar(
    fgl: dict[tuple[int, int], int],
    a: list[int],
    b: list[int],
    deg: int,
    mod: int,
) -> list[int]:
    """Evaluate F(a(t), b(t)) mod (mod, t^(deg+1))."""
    a_pows = [[1 % mod] + [0] * deg]
    b_pows = [[1 % mod] + [0] * deg]
    for _ in range(deg):
        a_pows.append(poly_mul_trunc(a_pows[-1], a, deg, mod))
        b_pows.append(poly_mul_trunc(b_pows[-1], b, deg, mod))
    out = [0] * (deg + 1)
    for (i, j), coeff in fgl.items():
        if i + j > deg:
            continue
        prod = poly_mul_trunc(a_pows[i], b_pows[j], deg, mod)
        for d in range(deg + 1):
            out[d] = (out[d] + coeff * prod[d]) % mod
    return out


def fgl_n_series(fgl: dict[tuple[int, int], int], n: int, deg: int, mod: int) -> list[int]:
    """Compute [n]_F(t) mod (mod, t^(deg+1)) by binary addition in F."""
    require(n >= 0, "n must be nonnegative")
    res = [0] * (deg + 1)
    base = [0] * (deg + 1)
    if deg >= 1:
        base[1] = 1 % mod
    k = n
    while k > 0:
        if k & 1:
            res = fgl_eval_univar(fgl, res, base, deg, mod)
        k >>= 1
        if k > 0:
            base = fgl_eval_univar(fgl, base, base, deg, mod)
    return res


# ---------------------------------------------------------------------------
# Test 1: Low-Degree Lubin-Tate Rigidity (Lemma 3.1) + W_2(F_4) + Negative Control
# ---------------------------------------------------------------------------

def test_lubin_tate_rigidity() -> None:
    print("[Test 1] Low-degree Lubin-Tate rigidity over Z/p^2 and W_2(F_4) (Lemma 3.1)...")

    def is_fgl_hom_mod(f: list[int], fgl_map: dict[tuple[int, int], int], m_mod: int, d_max: int) -> bool:
        def bmul(a: dict[tuple[int, int], int], b: dict[tuple[int, int], int]) -> dict[tuple[int, int], int]:
            r: dict[tuple[int, int], int] = {}
            for (i1, j1), v1 in a.items():
                for (i2, j2), v2 in b.items():
                    if i1 + j1 + i2 + j2 <= d_max:
                        k = (i1 + i2, j1 + j2)
                        r[k] = (r.get(k, 0) + v1 * v2) % m_mod
            return {k: v for k, v in r.items() if v != 0}

        def bcomp(series: list[int], arg: dict[tuple[int, int], int]) -> dict[tuple[int, int], int]:
            r: dict[tuple[int, int], int] = {}
            pw: dict[tuple[int, int], int] = {(0, 0): 1 % m_mod}
            for k in range(1, min(len(series), d_max + 1)):
                pw = bmul(pw, arg)
                ck = series[k] % m_mod
                if ck:
                    for key, val in pw.items():
                        r[key] = (r.get(key, 0) + ck * val) % m_mod
            return {k: v for k, v in r.items() if v != 0}

        lhs = bcomp(f, fgl_map)
        fx = {(k, 0): f[k] % m_mod for k in range(1, len(f)) if f[k] % m_mod != 0}
        fy = {(0, k): f[k] % m_mod for k in range(1, len(f)) if f[k] % m_mod != 0}
        fx_pows = [{(0, 0): 1 % m_mod}]
        fy_pows = [{(0, 0): 1 % m_mod}]
        for _ in range(d_max):
            fx_pows.append(bmul(fx_pows[-1], fx))
            fy_pows.append(bmul(fy_pows[-1], fy))
        rhs: dict[tuple[int, int], int] = {}
        for (i, j), coeff in fgl_map.items():
            if i + j <= d_max:
                term = bmul(fx_pows[i], fy_pows[j])
                for key, val in term.items():
                    rhs[key] = (rhs.get(key, 0) + coeff * val) % m_mod
        rhs = {k: v for k, v in rhs.items() if v != 0}
        return lhs == rhs

    # Part A: Honda lifts over Z/p^2 (verifying exact height h via [p]_F mod p == t^(p^h))
    for p, h, deg, pert_deg in [(2, 1, 6, 3), (2, 2, 8, 2), (3, 1, 6, 2), (3, 2, 9, 1)]:
        mod = p * p
        fgl = honda_fgl_coeffs_mod(p, h, deg, mod)
        p_ser_mod_p = [c % p for c in fgl_n_series(fgl, p, deg, mod)]
        expected_p_ser = [0] * (deg + 1)
        expected_p_ser[p ** h] = 1
        require(p_ser_mod_p == expected_p_ser, f"Height-{h} Honda [p]_F mod p mismatch at p={p}")

        u = 1 + p
        end_u = fgl_n_series(fgl, u, deg, mod)
        require(is_fgl_hom_mod(end_u, fgl, mod, deg), f"[{u}]_F must be an FGL hom for (p={p}, h={h})")

        require(deg >= pert_deg * (p ** h), "Truncation degree must be at least pert_deg * p^h")
        for coeffs in itertools.product(range(p), repeat=pert_deg):
            if all(c == 0 for c in coeffs):
                continue
            cand = list(end_u)
            for idx, c in enumerate(coeffs, start=1):
                cand[idx] = (cand[idx] + p * c) % mod
            require(
                not is_fgl_hom_mod(cand, fgl, mod, deg),
                f"Nontrivial perturbation {coeffs} unexpectedly gave FGL hom for (p={p}, h={h})",
            )

        # Negative control: height-infinity additive formal group F_add(x,y) = x + y over Z/p^2
        fgl_add = {(1, 0): 1, (0, 1): 1}
        bad_f = [0] * (max(p, 3) + 1)
        bad_f[1] = 1
        bad_f[p] = p
        require(
            is_fgl_hom_mod(bad_f, fgl_add, p * p, max(p, 3)),
            f"Negative control failed: additive formal group at p={p} should admit non-rigid lift t + p t^p",
        )

    # Part B: Genuine height-2 Artinian quotient E_2^0 / (4, u_1) = W_2(F_4) = (Z/4)[w]/(w^2 + w + 1)
    def w2f4_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] + y[0]) % 4, (x[1] + y[1]) % 4)

    def w2f4_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        a1, b1 = x
        a2, b2 = y
        return ((a1 * a2 - b1 * b2) % 4, (a1 * b2 + b1 * a2 - b1 * b2) % 4)

    # Verify Witt ring arithmetic: w^2 = -w - 1 = (3, 3) and w^3 = 1 in W_2(F_4)
    w_elem = (0, 1)
    w_sq = w2f4_mul(w_elem, w_elem)
    require(w_sq == (3, 3), "Witt generator must satisfy w^2 == -w - 1 mod 4")
    require(w2f4_mul(w_sq, w_elem) == (1, 0), "Witt generator must satisfy w^3 == 1 in W_2(F_4)")

    def is_fgl_hom_w2f4(
        f: list[tuple[int, int]],
        fgl_map: dict[tuple[int, int], tuple[int, int]],
        d_max: int,
    ) -> bool:
        zero = (0, 0)
        one = (1, 0)

        def bmul(
            a: dict[tuple[int, int], tuple[int, int]],
            b: dict[tuple[int, int], tuple[int, int]],
        ) -> dict[tuple[int, int], tuple[int, int]]:
            r: dict[tuple[int, int], tuple[int, int]] = {}
            for (i1, j1), v1 in a.items():
                for (i2, j2), v2 in b.items():
                    if i1 + j1 + i2 + j2 <= d_max:
                        k = (i1 + i2, j1 + j2)
                        r[k] = w2f4_add(r.get(k, zero), w2f4_mul(v1, v2))
            return {k: v for k, v in r.items() if v != zero}

        def bcomp(
            series: list[tuple[int, int]],
            arg: dict[tuple[int, int], tuple[int, int]],
        ) -> dict[tuple[int, int], tuple[int, int]]:
            r: dict[tuple[int, int], tuple[int, int]] = {}
            pw: dict[tuple[int, int], tuple[int, int]] = {(0, 0): one}
            for k in range(1, min(len(series), d_max + 1)):
                pw = bmul(pw, arg)
                ck = series[k]
                if ck != zero:
                    for key, val in pw.items():
                        r[key] = w2f4_add(r.get(key, zero), w2f4_mul(ck, val))
            return {k: v for k, v in r.items() if v != zero}

        lhs = bcomp(f, fgl_map)
        fx = {(k, 0): f[k] for k in range(1, len(f)) if f[k] != zero}
        fy = {(0, k): f[k] for k in range(1, len(f)) if f[k] != zero}
        fx_pows = [{(0, 0): one}]
        fy_pows = [{(0, 0): one}]
        for _ in range(d_max):
            fx_pows.append(bmul(fx_pows[-1], fx))
            fy_pows.append(bmul(fy_pows[-1], fy))
        rhs: dict[tuple[int, int], tuple[int, int]] = {}
        for (i, j), coeff in fgl_map.items():
            if i + j <= d_max:
                term = bmul(fx_pows[i], fy_pows[j])
                for key, val in term.items():
                    rhs[key] = w2f4_add(rhs.get(key, zero), w2f4_mul(coeff, val))
        rhs = {k: v for k, v in rhs.items() if v != zero}
        return lhs == rhs

    deg_w2 = 8
    pert_deg_w2 = 2
    fgl_h2_z4 = honda_fgl_coeffs_mod(2, 2, deg_w2, 4)
    p2_h2 = [c % 2 for c in fgl_n_series(fgl_h2_z4, 2, deg_w2, 4)]
    require(p2_h2 == [0, 0, 0, 0, 1, 0, 0, 0, 0], "W_2(F_4) formal group must have height 2 ([2]_F = t^4 mod 2)")
    fgl_h2_w2f4 = {k: (v, 0) for k, v in fgl_h2_z4.items()}

    # Probe t -> w*t: genuine automorphism of height-2 Honda FGL over W_2(F_4) since w^4 == w
    # (detects both height-2 -> height-1 mutation and Witt-ring w^2 -> 0 mutation).
    w_aut = [(0, 0), w_elem] + [(0, 0)] * (deg_w2 - 1)
    require(
        is_fgl_hom_w2f4(w_aut, fgl_h2_w2f4, deg_w2),
        "t -> w*t must be an automorphism of height-2 Honda FGL over W_2(F_4)",
    )

    end_3_z4 = fgl_n_series(fgl_h2_z4, 3, deg_w2, 4)
    end_3_w2f4 = [(c, 0) for c in end_3_z4]
    require(is_fgl_hom_w2f4(end_3_w2f4, fgl_h2_w2f4, deg_w2), "[3]_{F_H} must be an FGL hom over W_2(F_4)")

    f4_elems = [(0, 0), (1, 0), (0, 1), (1, 1)]
    for pert in itertools.product(f4_elems, repeat=pert_deg_w2):
        if all(c == (0, 0) for c in pert):
            continue
        cand = list(end_3_w2f4)
        for r_deg, (a, b) in enumerate(pert, start=1):
            cand[r_deg] = w2f4_add(cand[r_deg], ((2 * a) % 4, (2 * b) % 4))
        require(
            not is_fgl_hom_w2f4(cand, fgl_h2_w2f4, deg_w2),
            f"Nontrivial W_2(F_4) perturbation {pert} unexpectedly gave FGL hom",
        )

    # Negative control over W_2(F_4): additive FGL accepts non-rigid lift t + 2*w*t^2
    fgl_add_w2 = {(1, 0): (1, 0), (0, 1): (1, 0)}
    bad_w2 = [(0, 0), (1, 0), (0, 2), (0, 0)]
    require(
        is_fgl_hom_w2f4(bad_w2, fgl_add_w2, 3),
        "Negative control failed: additive FGL over W_2(F_4) should admit lift t + 2*w*t^2",
    )
    print("  PASS: Low-degree Lubin-Tate rigidity over Z/p^2 and E_2^0/(4,u_1)=W_2(F_4) (with w-probe) and additive controls confirmed.")


# ---------------------------------------------------------------------------
# Test 2: Uniform Pic_h Trivialization over R_F^x AND Aut_Z(M_F) (Lemma 4.1)
# ---------------------------------------------------------------------------

def padic_val(n: int, p: int) -> int:
    require(n != 0, "padic_val(0) undefined")
    v = 0
    x = abs(n)
    while x % p == 0:
        x //= p
        v += 1
    return v


def padic_discrete_log_base_1_plus_p2(val: int, p: int, k_digits: int) -> int:
    """Compute alpha in [0, p^k_digits) such that (1 + p^2)^alpha == val mod p^(k_digits + 2),
    assuming val == 1 mod p^2.
    """
    mod_log = p ** (k_digits + 2)
    require((val - 1) % (p * p) == 0, "Input to discrete log must lie in 1 + p^2 Z_p")
    g = 1 + p * p
    target = val % mod_log
    alpha = 0
    cur = 1
    for bit in range(k_digits):
        step_g = pow(g, p ** bit, mod_log)
        target_mod = p ** (bit + 3)
        found = False
        for c in range(p):
            cand = (cur * pow(step_g, c, mod_log)) % mod_log
            if cand % target_mod == target % target_mod:
                cur = cand
                alpha += c * (p ** bit)
                found = True
                break
        require(found, "Failed p-adic discrete log lift")
    require(cur == target, "Discrete log reconstruction mismatch")
    return alpha


def mat_mul_mod(A: list[list[int]], B: list[list[int]], mod: int) -> list[list[int]]:
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Oi = out[i]
        for k in range(n):
            aik = Ai[k]
            if aik == 0:
                continue
            Bk = B[k]
            for j in range(n):
                Oi[j] = (Oi[j] + aik * Bk[j]) % mod
    return out


def mat_pow_mod(A: list[list[int]], e: int, mod: int) -> list[list[int]]:
    n = len(A)
    res = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    base = [row[:] for row in A]
    k = e
    while k > 0:
        if k & 1:
            res = mat_mul_mod(res, base, mod)
        k >>= 1
        if k > 0:
            base = mat_mul_mod(base, base, mod)
    return res


def test_uniform_pic_trivialization() -> None:
    print("[Test 2] Uniform Pic_h trivialization on R_F^x and Aut_Z(M_F)=GL_2(F_3) (Lemma 4.1)...")
    configs = [
        (2, 1, 2),
        (2, 2, 2),
        (2, 3, 1),
        (3, 1, 2),
        (3, 2, 2),
        (5, 2, 1),
    ]
    for p, i0, i1 in configs:
        mod = p ** i0

        def rmul(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
            res = [0] * i1
            for s in range(i1):
                for t in range(i1 - s):
                    res[s + t] = (res[s + t] + a[s] * b[t]) % mod
            return tuple(res)

        def rpow(a: tuple[int, ...], e: int) -> tuple[int, ...]:
            res = tuple([1 % mod] + [0] * (i1 - 1))
            base = a
            k = e
            while k > 0:
                if k & 1:
                    res = rmul(res, base)
                k >>= 1
                if k > 0:
                    base = rmul(base, base)
            return res

        one = tuple([1 % mod] + [0] * (i1 - 1))
        units = [
            tup for tup in itertools.product(range(mod), repeat=i1)
            if math.gcd(tup[0], p) == 1
        ]
        order_units = len(units)
        expected_order = (p - 1) * (p ** (i0 - 1)) * (mod ** (i1 - 1))
        require(order_units == expected_order, "Unexpected unit group size")

        e_R = 0
        rem_order = order_units
        while rem_order % p == 0:
            rem_order //= p
            e_R += 1

        p_sylow = [x for x in units if rpow(x, p ** e_R) == one]
        require(len(p_sylow) == p ** e_R, "Sylow p-subgroup order mismatch")
        exp_p = 0
        while any(rpow(x, p ** exp_p) != one for x in p_sylow):
            exp_p += 1

        prec = p ** (e_R + 5)
        g_pow = pow(1 + p * p, order_units, prec)
        require(g_pow != 1, "Precision too small")
        require(padic_val(g_pow - 1, p) == e_R + 2, f"Expected valuation {e_R + 2} for (1+p^2)^|R_F^x| - 1")

        N = max(i0, e_R + 2, 2)
        u = 1 + p ** N
        k_digits = e_R + 2
        mod_log = p ** (k_digits + 2)
        u_inv = pow(u, -1, mod_log)
        alpha = padic_discrete_log_base_1_plus_p2(u_inv, p, k_digits)
        require(alpha % (p ** e_R) == 0, f"u^-1 exponent {alpha} must be divisible by p^{e_R}")

        for img in p_sylow:
            require(rpow(img, alpha) == one, "Homomorphism failed to kill z = u^{-1}")

        for k in range(-10, 11):
            val = pow(u, k, mod) if k >= 0 else pow(pow(u, -1, mod), -k, mod)
            require(val == 1 % mod, f"u^{k} != 1 mod p^{i0}")

        if exp_p >= 1:
            u_bad = 1 + p ** (exp_p + 1)
            u_bad_inv = pow(u_bad, -1, mod_log)
            alpha_bad = padic_discrete_log_base_1_plus_p2(u_bad_inv, p, k_digits)
            require(
                any(rpow(img, alpha_bad) != one for img in p_sylow),
                "Negative control failed: insufficient N should leave a Pic_h twist nontrivial",
            )

    # Part B: Non-scalar automorphism group Aut_Z(M_F) = GL_2(F_3) (|GL_2(F_3)| = 48 = 16 * 3^1, e_F = 1)
    gl2_f3 = []
    for a, b, c, d in itertools.product(range(3), repeat=4):
        if (a * d - b * c) % 3 != 0:
            gl2_f3.append([[a, b], [c, d]])
    require(len(gl2_f3) == 48, "Expected |GL_2(F_3)| = 48")
    eye2 = [[1, 0], [0, 1]]
    # Enumerate all 9 elements of order dividing 3 in GL_2(F_3) (all possible images of 1 + 9 in 3-power order)
    order_div3_gl2 = [A for A in gl2_f3 if mat_pow_mod(A, 3, 3) == eye2]
    require(len(order_div3_gl2) == 9, "Expected 9 elements of order dividing 3 in GL_2(F_3)")

    k_gl = 3
    mod_gl = 3 ** (k_gl + 2)
    u_gl = 1 + 3 ** 3
    alpha_gl = padic_discrete_log_base_1_plus_p2(pow(u_gl, -1, mod_gl), 3, k_gl)
    for A in order_div3_gl2:
        require(mat_pow_mod(A, alpha_gl, 3) == eye2, "Lemma 4.1 bound failed to kill GL_2(F_3) action")

    u_scalar_only = 1 + 3 ** 2
    alpha_scalar = padic_discrete_log_base_1_plus_p2(pow(u_scalar_only, -1, mod_gl), 3, k_gl)
    require(
        any(mat_pow_mod(A, alpha_scalar, 3) != eye2 for A in order_div3_gl2),
        "Negative control failed: scalar-only N=2 should fail to kill non-scalar unipotent GL_2(F_3) action",
    )

    # Negative control 2 (p = 2): group order check in (1 + 2Z_2)/(1 + 16Z_2) vs (1 + 4Z_2)/(1 + 32Z_2)
    def mult_order(x: int, mod_n: int) -> int:
        cur = x % mod_n
        ord_val = 1
        while cur != 1:
            cur = (cur * x) % mod_n
            ord_val += 1
        return ord_val

    g_1_plus_2 = [x for x in range(1, 16, 2)]
    orders_2 = [mult_order(x, 16) for x in g_1_plus_2]
    require(len(g_1_plus_2) == 8 and max(orders_2) == 4, "(1+2Z_2)/(1+16Z_2) must be non-cyclic of exponent 4")
    require(mult_order(15, 16) == 2, "-1 must be nontrivial 2-torsion in (1+2Z_2)/(1+16Z_2)")
    g_1_plus_4 = [x for x in range(1, 32, 4)]
    require(len(g_1_plus_4) == 8 and mult_order(5, 32) == 8, "(1+4Z_2)/(1+32Z_2) must be cyclic of order 8 generated by 5")
    require(padic_val((1 + 2) ** 2 - 1, 2) == 3, "Expected LTE jump v_2(3^2 - 1) = 3 at p=2, N=1")

    print("  PASS: Uniform Pic_h trivialization on R_F^x and GL_2(F_3), discrete-log controls, and p=2 group check verified.")


# ---------------------------------------------------------------------------
# Test 3: Explicit Continuous Bar-Complex Chain Homotopy (Proposition 5.2)
# ---------------------------------------------------------------------------

class FiniteGroup:
    def __init__(self, elements: list, mul_fn, ident):
        self.elements = elements
        self.mul = mul_fn
        self.ident = ident
        self.center = [
            z for z in elements
            if all(mul_fn(z, g) == mul_fn(g, z) for g in elements)
        ]


def make_dihedral_8() -> FiniteGroup:
    elems = [(a, b) for a in range(4) for b in range(2)]

    def mul(x, y):
        a1, b1 = x
        a2, b2 = y
        if b1 == 0:
            return ((a1 + a2) % 4, b2)
        return ((a1 - a2) % 4, (b1 + b2) % 2)

    return FiniteGroup(elems, mul, (0, 0))


def make_quaternion_8() -> FiniteGroup:
    elems = [(s, a) for s in (1, -1) for a in range(4)]
    table = {
        (0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
        (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
        (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
        (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0),
    }

    def mul(x, y):
        s, a = table[(x[1], y[1])]
        return (x[0] * y[0] * s, a)

    return FiniteGroup(elems, mul, (1, 0))


def make_heisenberg_3() -> FiniteGroup:
    elems = [(a, b, c) for a in range(3) for b in range(3) for c in range(3)]

    def mul(x, y):
        a1, b1, c1 = x
        a2, b2, c2 = y
        return ((a1 + a2) % 3, (b1 + b2) % 3, (c1 + c2 + a1 * b2) % 3)

    return FiniteGroup(elems, mul, (0, 0, 0))


def bar_differential(G: FiniteGroup, act, mod: int, s: int, f: dict) -> dict:
    """Compute (delta^s f)(g_1, ..., g_{s+1}) for inhomogeneous cochain f: G^s -> (Z/mod)^dim."""
    out = {}
    for tup in itertools.product(G.elements, repeat=s + 1):
        g1 = tup[0]
        acc = list(act(g1, f[tup[1:]]))
        for i in range(1, s + 1):
            merged = tup[:i - 1] + (G.mul(tup[i - 1], tup[i]),) + tup[i + 1:]
            val = f[merged]
            sign = -1 if (i % 2 == 1) else 1
            for idx in range(len(acc)):
                acc[idx] = (acc[idx] + sign * val[idx]) % mod
        last = f[tup[:-1]]
        sign_last = -1 if ((s + 1) % 2 == 1) else 1
        for idx in range(len(acc)):
            acc[idx] = (acc[idx] + sign_last * last[idx]) % mod
        out[tup] = tuple(acc)
    return out


def bar_homotopy(G: FiniteGroup, z, mod: int, s: int, f: dict) -> dict:
    """Explicit homotopy (sigma^s f)(g_1, ..., g_{s-1}) = sum_{j=0}^{s-1} (-1)^j f(..., g_j, z, g_{j+1}, ...)."""
    require(s >= 1, "sigma^s defined for s >= 1")
    dim = len(next(iter(f.values())))
    out = {}
    for tup in itertools.product(G.elements, repeat=s - 1):
        acc = [0] * dim
        for j in range(s):
            ins = tup[:j] + (z,) + tup[j:]
            val = f[ins]
            sign = -1 if (j % 2 == 1) else 1
            for idx in range(dim):
                acc[idx] = (acc[idx] + sign * val[idx]) % mod
        out[tup] = tuple(acc)
    return out


def test_bar_homotopy() -> None:
    print("[Test 3] Continuous bar-complex central-element chain homotopy (Proposition 5.2)...")
    # Case A: Q_8 acting on M = (Z/4)^4 = Z/4[Q_8] / ((-1, 0) + (1, 0))
    Q8 = make_quaternion_8()

    def act_q8(g, vec):
        res = [0, 0, 0, 0]
        for a in range(4):
            if vec[a] == 0:
                continue
            s, b = Q8.mul(g, (1, a))
            res[b] = (res[b] + s * vec[a]) % 4
        return tuple(res)

    z_q8 = (-1, 0)
    require(z_q8 in Q8.center, "-1 must be central in Q_8")
    require(act_q8(z_q8, (1, 0, 0, 0)) != (1, 0, 0, 0), "z must act nontrivially on M")

    for g1 in Q8.elements:
        for g2 in Q8.elements:
            v = (1, 2, 3, 1)
            require(act_q8(Q8.mul(g1, g2), v) == act_q8(g1, act_q8(g2, v)), "Action associativity failed for Q_8")

    # s = 0 on Q_8
    for e_idx in range(4):
        v = tuple(1 if i == e_idx else 0 for i in range(4))
        f0 = {(): v}
        df0 = bar_differential(Q8, act_q8, 4, 0, f0)
        ddf0 = bar_differential(Q8, act_q8, 4, 1, df0)
        require(all(val == (0, 0, 0, 0) for val in ddf0.values()), "d^1 d^0 != 0 on Q_8")
        h1df0 = bar_homotopy(Q8, z_q8, 4, 1, df0)
        expected = tuple((act_q8(z_q8, v)[i] - v[i]) % 4 for i in range(4))
        require(h1df0[()] == expected, "sigma^1 d^0 != lambda_z - id on Q_8")

    # s = 1 on Q_8 (normalized and unnormalized cochains distinguishing g from -g)
    f1_for_nc = None
    df1_for_nc = None
    for is_norm in (False, True):
        f1 = {}
        for g in Q8.elements:
            if is_norm and g == Q8.ident:
                f1[(g,)] = (0, 0, 0, 0)
            else:
                s_bit = 0 if g[0] == 1 else 1
                a_axis = g[1]
                f1[(g,)] = (
                    (a_axis + 2 * s_bit + 1) % 4,
                    (2 * a_axis + s_bit + 1) % 4,
                    (a_axis * a_axis + 3 * s_bit) % 4,
                    (3 * a_axis + s_bit) % 4,
                )
        df1 = bar_differential(Q8, act_q8, 4, 1, f1)
        ddf1 = bar_differential(Q8, act_q8, 4, 2, df1)
        require(all(val == (0, 0, 0, 0) for val in ddf1.values()), "d^2 d^1 != 0 on Q_8")
        h1f1 = bar_homotopy(Q8, z_q8, 4, 1, f1)
        dh1 = bar_differential(Q8, act_q8, 4, 0, h1f1)
        h2df1 = bar_homotopy(Q8, z_q8, 4, 2, df1)
        if is_norm:
            require(h2df1[(Q8.ident,)] == (0, 0, 0, 0), "sigma^2 failed to preserve normalization on Q_8")
            f1_for_nc = f1
            df1_for_nc = df1
        for g in Q8.elements:
            lhs = tuple((dh1[(g,)][i] + h2df1[(g,)][i]) % 4 for i in range(4))
            rhs = tuple((act_q8(z_q8, f1[(g,)])[i] - f1[(g,)][i]) % 4 for i in range(4))
            require(lhs == rhs, f"d^0 sigma^1 + sigma^2 d^1 != lambda_z - id at {g} on Q_8")

    # s = 2 on Q_8 (checks all 64 pairs using all 512 differential triples)
    f2 = {}
    for pair_idx, (g1, g2) in enumerate(itertools.product(Q8.elements, repeat=2)):
        if g1 == Q8.ident or g2 == Q8.ident:
            f2[(g1, g2)] = (0, 0, 0, 0)
        else:
            f2[(g1, g2)] = ((pair_idx + 1) % 4, (pair_idx + 2) % 4, (3 * pair_idx + 1) % 4, (pair_idx * pair_idx + 1) % 4)
    # Guard against degenerate all-zero f2
    require(any(act_q8(z_q8, val) != val for val in f2.values()), "f2 must have nontrivial (lambda_z - id) image")
    h2f2 = bar_homotopy(Q8, z_q8, 4, 2, f2)
    require(h2f2[(Q8.ident,)] == (0, 0, 0, 0), "sigma^2 failed to preserve normalization on f2")
    dh2 = bar_differential(Q8, act_q8, 4, 1, h2f2)
    df2 = bar_differential(Q8, act_q8, 4, 2, f2)
    h3df2 = bar_homotopy(Q8, z_q8, 4, 3, df2)
    for g1, g2 in itertools.product(Q8.elements, repeat=2):
        lhs = tuple((dh2[(g1, g2)][i] + h3df2[(g1, g2)][i]) % 4 for i in range(4))
        rhs = tuple((act_q8(z_q8, f2[(g1, g2)])[i] - f2[(g1, g2)][i]) % 4 for i in range(4))
        require(lhs == rhs, f"d^1 sigma^2 + sigma^3 d^2 != lambda_z - id at {(g1, g2)} on Q_8")

    # Negative control: non-central element g_bad = (1, 1) (i in Q_8) fails central bar homotopy
    require(f1_for_nc is not None and df1_for_nc is not None, "Normalized f1 missing")
    g_bad = (1, 1)
    require(g_bad not in Q8.center, "i must be non-central in Q_8")
    dh1_bad = bar_differential(Q8, act_q8, 4, 0, bar_homotopy(Q8, g_bad, 4, 1, f1_for_nc))
    h2df1_bad = bar_homotopy(Q8, g_bad, 4, 2, df1_for_nc)
    mismatch_found = False
    for g in Q8.elements:
        lhs = tuple((dh1_bad[(g,)][i] + h2df1_bad[(g,)][i]) % 4 for i in range(4))
        rhs = tuple((act_q8(g_bad, f1_for_nc[(g,)])[i] - f1_for_nc[(g,)][i]) % 4 for i in range(4))
        if lhs != rhs:
            mismatch_found = True
            break
    require(mismatch_found, "Negative control failed: non-central element unexpectedly satisfied central bar homotopy")

    # Case B: Heis_3(F_3) acting on F_3^3 (s = 1, verifying action associativity & d^1 d^0 == 0)
    H3 = make_heisenberg_3()

    def act_h3(g, vec):
        a, b, c = g
        v0, v1, v2 = vec
        return ((v0 + a * v1 + c * v2) % 3, (v1 + b * v2) % 3, v2 % 3)

    z_h3 = (0, 0, 1)
    require(z_h3 in H3.center, "(0,0,1) must be central in Heis_3(F_3)")
    require(act_h3(z_h3, (0, 0, 1)) != (0, 0, 1), "z must act nontrivially on F_3^3")
    require(act_h3((1, 0, 0), (0, 1, 0)) == (1, 1, 0), "Generator x must act nontrivially on e_2 in Heis_3")
    for g1 in [(1, 0, 0), (0, 1, 0), (1, 2, 1), z_h3]:
        for g2 in [(1, 0, 0), (0, 1, 0), (2, 1, 2), z_h3]:
            tv = (1, 2, 1)
            require(act_h3(H3.mul(g1, g2), tv) == act_h3(g1, act_h3(g2, tv)), "Heis_3 action associativity failed")
    ddf0_h3 = bar_differential(H3, act_h3, 3, 1, bar_differential(H3, act_h3, 3, 0, {(): (1, 2, 1)}))
    require(all(val == (0, 0, 0) for val in ddf0_h3.values()), "d^1 d^0 != 0 on Heis_3(F_3)")

    f1_h3 = {
        (g,): ((g[0] + 2 * g[2]) % 3, (g[1] + g[0] * g[1]) % 3, (1 + g[2]) % 3)
        for g in H3.elements
    }
    df1_h3 = bar_differential(H3, act_h3, 3, 1, f1_h3)
    dh1_h3 = bar_differential(H3, act_h3, 3, 0, bar_homotopy(H3, z_h3, 3, 1, f1_h3))
    h2df1_h3 = bar_homotopy(H3, z_h3, 3, 2, df1_h3)
    for g in H3.elements:
        lhs = tuple((dh1_h3[(g,)][i] + h2df1_h3[(g,)][i]) % 3 for i in range(3))
        rhs = tuple((act_h3(z_h3, f1_h3[(g,)])[i] - f1_h3[(g,)][i]) % 3 for i in range(3))
        require(lhs == rhs, f"Bar homotopy failed at {g} on Heis_3(F_3)")

    # Case C: D_8 acting on (Z/4)^2 (s = 1, verifying action associativity & d^1 d^0 == 0)
    D8 = make_dihedral_8()

    def act_d8(g, vec):
        a, b = g
        x, y = vec
        if b == 1:
            y = (-y) % 4
        for _ in range(a):
            x, y = (-y) % 4, x
        return (x, y)

    z_d8 = (2, 0)
    require(z_d8 in D8.center, "r^2 must be central in D_8")
    require(act_d8(z_d8, (1, 0)) == (3, 0), "r^2 must act as -1 on (Z/4)^2")
    require(act_d8((0, 1), (0, 1)) == (0, 3), "Reflection s must act as -1 on y in D_8")
    for g1 in D8.elements:
        for g2 in D8.elements:
            tv = (1, 2)
            require(act_d8(D8.mul(g1, g2), tv) == act_d8(g1, act_d8(g2, tv)), "D_8 action associativity failed")
    ddf0_d8 = bar_differential(D8, act_d8, 4, 1, bar_differential(D8, act_d8, 4, 0, {(): (1, 2)}))
    require(all(val == (0, 0) for val in ddf0_d8.values()), "d^1 d^0 != 0 on D_8")

    f1_d8 = {(g,): ((g[0] + g[1]) % 4, (2 * g[0] + 1) % 4) for g in D8.elements}
    df1_d8 = bar_differential(D8, act_d8, 4, 1, f1_d8)
    dh1_d8 = bar_differential(D8, act_d8, 4, 0, bar_homotopy(D8, z_d8, 4, 1, f1_d8))
    h2df1_d8 = bar_homotopy(D8, z_d8, 4, 2, df1_d8)
    for g in D8.elements:
        lhs = tuple((dh1_d8[(g,)][i] + h2df1_d8[(g,)][i]) % 4 for i in range(2))
        rhs = tuple((act_d8(z_d8, f1_d8[(g,)])[i] - f1_d8[(g,)][i]) % 4 for i in range(2))
        require(lhs == rhs, f"Bar homotopy failed at {g} on D_8")

    print("  PASS: Continuous bar homotopy verified on Q_8 (s=0,1,2), Heis_3(F_3) (s=1), and D_8 (s=1); action & non-central controls confirmed.")


# ---------------------------------------------------------------------------
# Test 4: Finite-Stage Adams Exact-Couple Diagram Chase (Proposition 5.3)
# ---------------------------------------------------------------------------

def fp_mat_vec(M: list[list[int]], v: list[int], p: int) -> list[int]:
    return [sum(row[j] * v[j] for j in range(len(v))) % p for row in M]


def fp_in_span(basis_vecs: list[list[int]], target: list[int], p: int) -> bool:
    """Check whether `target` lies in the F_p-span of `basis_vecs` via Gaussian elimination."""
    dim = len(target)
    if not basis_vecs:
        return all(x % p == 0 for x in target)
    cols = len(basis_vecs)
    aug = [[basis_vecs[c][r] % p for c in range(cols)] + [target[r] % p] for r in range(dim)]
    row = 0
    for c in range(cols + 1):
        piv = None
        for r in range(row, dim):
            if aug[r][c] != 0:
                piv = r
                break
        if piv is None:
            continue
        if c == cols:
            return False
        aug[row], aug[piv] = aug[piv], aug[row]
        inv = pow(aug[row][c], -1, p)
        aug[row] = [(x * inv) % p for x in aug[row]]
        for r in range(dim):
            if r != row and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [(aug[r][j] - fac * aug[row][j]) % p for j in range(cols + 1)]
        row += 1
        if row == dim:
            break
    return True


def analyze_filtered_chain_map(
    f0: list[list[int]],
    f1: list[list[int]],
    del_mat: list[list[int]],
    filt_deg_0,
    filt_deg_1,
    d: int,
    p: int,
) -> tuple[bool, bool]:
    """Assert that (C_1 --del--> C_0) has strictly filtration-raising differential
    del(F^s C_1) <= F^{s+1} C_0 (so d_0 = 0 on gr(C_0) and E_1^{s,0} = K_s = gr^s(C_0)),
    and that (f0, f1) is a genuine filtered chain map (preserving filtration and commuting
    with del_mat); then return (nonzero_on_E1, vanishes_on_E2).
    """
    dim0 = len(f0)
    dim1 = len(f1)
    for c in range(dim1):
        for r in range(dim0):
            if del_mat[r][c] != 0:
                require(
                    filt_deg_0(r) > filt_deg_1(c),
                    "Differential del_mat must strictly raise filtration (d_0 = 0 so E_1 = gr(C_0))",
                )
    for c in range(dim0):
        for r in range(dim0):
            if f0[r][c] != 0:
                require(filt_deg_0(r) >= filt_deg_0(c), "f0 failed to preserve filtration")
    for c in range(dim1):
        for r in range(dim1):
            if f1[r][c] != 0:
                require(filt_deg_1(r) >= filt_deg_1(c), "f1 failed to preserve filtration")
    for c in range(dim1):
        lhs = fp_mat_vec(del_mat, [f1[r][c] for r in range(dim1)], p)
        rhs = fp_mat_vec(f0, [del_mat[r][c] for r in range(dim0)], p)
        require(lhs == rhs, "Filtered map failed chain-map commutativity del o f1 == f0 o del")

    nonzero_on_E1 = False
    vanishes_on_E2 = True
    for s in range(d):
        k_indices = [i for i in range(dim0) if filt_deg_0(i) == s]
        f_K = [[f0[r][c] for c in k_indices] for r in k_indices]
        if any(f_K[r][c] != 0 for r in range(len(k_indices)) for c in range(len(k_indices))):
            nonzero_on_E1 = True
        d1_im_K = []
        if s >= 1:
            for y_i in range(dim1):
                if filt_deg_1(y_i) == s - 1:
                    col_del = [del_mat[r][y_i] for r in range(dim0)]
                    d1_im_K.append([col_del[r] for r in k_indices])
        for col_i in range(len(k_indices)):
            col_vec = [f_K[r][col_i] for r in range(len(k_indices))]
            if not fp_in_span(d1_im_K, col_vec, p):
                vanishes_on_E2 = False
    return nonzero_on_E1, vanishes_on_E2


def test_filtration_shift_killing() -> None:
    print("[Test 4] Finite-stage Adams exact-couple diagram chase and filtration-shift killing (Proposition 5.3)...")
    # Part A: Explicit filtered chain complex (C_1 --del--> C_0) over F_p with nontrivial d_1
    for p in (2, 3, 5):
        for d in (2, 3, 4):
            dim0 = 2 * d - 1
            dim1 = d - 1

            def e_idx(s: int) -> int:
                return s

            def w_idx(s: int) -> int:
                return d + (s - 1)

            def filt_deg_0(idx: int) -> int:
                return idx if idx < d else (idx - d + 1)

            def filt_deg_1(idx: int) -> int:
                return idx

            del_mat = [[0] * dim1 for _ in range(dim0)]
            for s in range(d - 1):
                del_mat[w_idx(s + 1)][s] = 1

            f0 = [[0] * dim0 for _ in range(dim0)]
            f1 = [[0] * dim1 for _ in range(dim1)]
            for s in range(d):
                if s + 1 < d:
                    f0[e_idx(s + 1)][e_idx(s)] = 1
                if s >= 1:
                    f0[w_idx(s)][e_idx(s)] = 1

            f_nz_E1, f_zero_E2 = analyze_filtered_chain_map(f0, f1, del_mat, filt_deg_0, filt_deg_1, d, p)
            require(f_nz_E1, "f_* must be NONZERO on E_1 to test genuine E_2 diagram chase")
            require(f_zero_E2, "f_* must vanish on E_2")

            # Exact Proposition 5.3 diagram chase in H_0(I_s) for every s = 0..d-1
            for s in range(d):
                im_del_Is = [[del_mat[r][k] for r in range(dim0)] for k in range(s, dim1)]
                im_del_Iprev = [[del_mat[r][k] for r in range(dim0)] for k in range(max(0, s - 1), dim1)]
                basis_Is_next = [
                    [1 if r == i else 0 for r in range(dim0)]
                    for i in range(dim0) if filt_deg_0(i) >= s + 1
                ]
                for i_gen in range(dim0):
                    if filt_deg_0(i_gen) < s:
                        continue
                    a = [1 if r == i_gen else 0 for r in range(dim0)]
                    fa = fp_mat_vec(f0, a, p)
                    if s == 0:
                        require(fp_in_span(basis_Is_next + im_del_Is, fa, p), "Stage s=0 shift failed")
                    else:
                        coeff_ws = fa[w_idx(s)]
                        partial_b = [(coeff_ws * del_mat[r][s - 1]) % p for r in range(dim0)]
                        require(
                            fp_in_span(im_del_Iprev, partial_b, p),
                            "Exactness failed: (i_{s-1})_*(partial_{s-1}(b)) must vanish in H_0(I_{s-1})",
                        )
                        diff_vec = [(fa[r] - partial_b[r]) % p for r in range(dim0)]
                        require(
                            fp_in_span(basis_Is_next + im_del_Is, diff_vec, p),
                            f"Diagram chase failed at s={s}: fa - partial(b) not in im(i_s)",
                        )

            im_del_all = [[del_mat[r][k] for r in range(dim0)] for k in range(dim1)]
            f_dm1 = mat_pow_mod(f0, d - 1, p)
            f_d = mat_pow_mod(f0, d, p)
            col0_dm1 = [f_dm1[r][0] for r in range(dim0)]
            require(not fp_in_span(im_del_all, col0_dm1, p), "Negative control: (f_*)^{d-1} vanished early on H_0(C_*)")
            for c in range(dim0):
                col_d = [f_d[r][c] for r in range(dim0)]
                require(fp_in_span(im_del_all, col_d, p), "(f_*)^d failed to vanish on H_0(C_*)")

            # Negative control: pass f_bad through the EXACT SAME analyze_filtered_chain_map helper
            f0_bad = [[0] * dim0 for _ in range(dim0)]
            f1_bad = [[0] * dim1 for _ in range(dim1)]
            for s in range(d):
                f0_bad[e_idx(s)][e_idx(s)] = 1
                if s >= 1:
                    f0_bad[w_idx(s)][e_idx(s)] = 1
            _, fbad_zero_E2 = analyze_filtered_chain_map(f0_bad, f1_bad, del_mat, filt_deg_0, filt_deg_1, d, p)
            require(not fbad_zero_E2, "Negative control failed: f_bad must be nonzero on E_2")
            f_bad_d = mat_pow_mod(f0_bad, d, p)
            col0_bad = [f_bad_d[r][0] for r in range(dim0)]
            require(
                not fp_in_span(im_del_all, col0_bad, p),
                "Negative control failed: map nonzero on E_2 should not vanish after d iterations",
            )

        # Negative control: equal-filtration identity differential violates d_0 = 0 and must be rejected
        rejected_d0 = False
        try:
            analyze_filtered_chain_map([[1]], [[1]], [[1]], lambda _: 0, lambda _: 0, 1, p)
        except RuntimeError:
            rejected_d0 = True
        require(rejected_d0, "Negative control failed: equal-filtration differential must be rejected")

    # Part B: Nontrivial cyclic extension Z/p^d and strictly filtration-raising matrix model over (Z/p^2)^d
    for p in (2, 3, 5):
        for d in (2, 3, 4, 5):
            mod = p ** d
            f_mult = p
            for s in range(d):
                for x in range(0, mod, p ** s):
                    require((f_mult * x) % (p ** (s + 1)) == 0, "Filtration shift failed on cyclic extension")
            require(pow(f_mult, d, mod) == 0, "f^d != 0 on cyclic extension")
            require(pow(f_mult, d - 1, mod) != 0, "Negative control failed: f^{d-1} vanished prematurely")

            m2 = p * p
            mat = [[0] * d for _ in range(d)]
            for i in range(1, d):
                mat[i][i - 1] = 1
                if i >= 2:
                    mat[i][i - 2] = p
            for col in range(d):
                for row in range(col + 1):
                    require(mat[row][col] == 0, "Matrix failed strict filtration-raising condition F^s -> F^{s+1}")
            cur = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
            for step in range(1, d):
                cur = mat_mul_mod(cur, mat, m2)
                require(any(cur[i][j] != 0 for i in range(d) for j in range(d)), f"Negative control: f^{step} vanished early")
            cur = mat_mul_mod(cur, mat, m2)
            require(all(cur[i][j] == 0 for i in range(d) for j in range(d)), "f^d != 0 on filtered matrix extension")

    print("  PASS: Adams exact-couple diagram chase (nontrivial d_1, f_*|_{E_1} != 0, f_*|_{E_2} = 0), filtration-raising models, and controls verified.")


# ---------------------------------------------------------------------------
# Test 5: Independent Log-Basis Kronecker Duality (Lemma 3.1(4)) & Honda Detection (Prop 6.1)
# ---------------------------------------------------------------------------

def build_log_basis_homology_action_mod(p: int, h: int, diag_scale: Fraction, m: int) -> list[list[int]]:
    """Construct the homology action of a formal multiplication operation independently from
    the rational Honda logarithm/exponential change of basis (without bivariate FGL or M_u):
    In the logarithm basis {L(t)^k}, Psi_a^* acts diagonally by a^k, so on the dual homology
    basis {b_1, ..., b_m} the matrix of (Psi_{a^{-1}} ^ id)_* is Q^T * diag(a, a^2, ..., a^m) * P^T,
    where P expresses L(t)^k in {t^r} and Q = P^{-1} expresses E(y)^k in {y^r}.
    Here `diag_scale` is the eigenvalue `a` on degree 1 (so a = u for Psi_{u^{-1}}, a = 1/u for Psi_u).
    """
    log_c, exp_c = honda_log_exp_q(p, h, m)

    def poly_mul_q(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        out = [Fraction(0)] * (m + 1)
        for i in range(m + 1):
            ai = a[i]
            if ai == 0:
                continue
            for j in range(m + 1 - i):
                bj = b[j]
                if bj != 0:
                    out[i + j] += ai * bj
        return out

    # P[r][c] = coeff of t^(r+1) in L(t)^(c+1); Q[r][c] = coeff of y^(r+1) in E(y)^(c+1)
    P_cols = []
    Q_cols = []
    pw_l = [Fraction(1)] + [Fraction(0)] * m
    pw_e = [Fraction(1)] + [Fraction(0)] * m
    for _ in range(1, m + 1):
        pw_l = poly_mul_q(pw_l, log_c)
        pw_e = poly_mul_q(pw_e, exp_c)
        P_cols.append(pw_l[1:])
        Q_cols.append(pw_e[1:])

    # Verify Q * P == I over Q (both lower triangular)
    # Wait: P[r][c] = P_cols[c][r], Q[r][c] = Q_cols[c][r]
    for r in range(m):
        for c in range(r + 1):
            s = Fraction(0)
            for k in range(c, r + 1):
                if Q_cols[k][r] != 0 and P_cols[c][k] != 0:
                    s += Q_cols[k][r] * P_cols[c][k]
            require(s == (Fraction(1) if r == c else Fraction(0)), "Log/exp basis matrices failed Q*P == I over Q")

    # Compute H = Q^T * diag(a^1, ..., a^m) * P^T over Q:
    # H[i][j] = sum_{k} Q^T[i][k] * a^(k+1) * P^T[k][j] = sum_{k} Q_cols[i][k] * a^(k+1) * P_cols[k][j]
    # Note Q_cols[i][k] = 0 for k < i and P_cols[k][j] = 0 for j < k, so sum runs over i <= k <= j.
    a_pows = [diag_scale ** (k + 1) for k in range(m)]
    H_mod = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(i, m):
            acc = Fraction(0)
            for k in range(i, j + 1):
                q_ik = Q_cols[i][k]
                p_kj = P_cols[k][j]
                if q_ik != 0 and p_kj != 0:
                    acc += q_ik * a_pows[k] * p_kj
            if acc != 0:
                require(math.gcd(acc.denominator, p) == 1, f"Non-p-integral homology entry {acc} at ({i},{j})")
                inv_d = pow(acc.denominator % p, -1, p)
                H_mod[i][j] = (acc.numerator * inv_d) % p
    return H_mod


def test_kronecker_and_honda_detection() -> None:
    print("[Test 5] Independent log-basis Kronecker duality (Lemma 3.1(4)) and Honda detection (Proposition 6.1)...")
    # Part A: Characteristic-p Honda FGL detection + non-circular Kronecker pairing duality
    char_p_cases = [
        (2, 1, 2, 0),  # m = 4
        (2, 1, 2, 1),  # m = 8
        (2, 1, 2, 2),  # m = 16
        (2, 2, 2, 0),  # m = 16
        (3, 1, 2, 0),  # m = 9
        (3, 1, 2, 1),  # m = 27
        (5, 1, 2, 0),  # m = 25
    ]
    for p, h, N, a in char_p_cases:
        u = 1 + p ** N
        m = p ** (h * (N + a))
        fgl_p = honda_fgl_coeffs_mod(p, h, m, p)
        p_ser = fgl_n_series(fgl_p, p, m, p)
        expected_p_ser = [0] * (m + 1)
        if p ** h <= m:
            expected_p_ser[p ** h] = 1
        require(p_ser == expected_p_ser, f"[p]_Gamma != t^(p^h) for (p={p}, h={h})")

        def build_cohom_mat(series: list[int], modulus: int) -> list[list[int]]:
            cols = []
            pw = [1 % modulus] + [0] * m
            for _ in range(1, m + 1):
                pw = poly_mul_trunc(pw, series, m, modulus)
                cols.append(pw[1:])
            return [[cols[c][r] for c in range(m)] for r in range(m)]

        q_u_t = fgl_n_series(fgl_p, u, m, p)
        M_u = build_cohom_mat(q_u_t, p)

        mod_u = p ** (N + a + 2)
        u_inv = pow(u, -1, mod_u)
        q_uinv_t = fgl_n_series(fgl_p, u_inv, m, p)
        M_uinv = build_cohom_mat(q_uinv_t, p)

        # Independently construct homology action (Psi_{u^{-1}} ^ id)_* via rational log basis
        H_psi_uinv_log = build_log_basis_homology_action_mod(p, h, Fraction(u), m)

        def kronecker(f_vec: list[int], b_vec: list[int]) -> int:
            return sum(f_vec[idx] * b_vec[idx] for idx in range(m)) % p

        for i in range(m):
            f_i = [1 if k == i else 0 for k in range(m)]
            psi_uinv_fi = fp_mat_vec(M_uinv, f_i, p)
            qu_fi = fp_mat_vec(M_u, f_i, p)
            for j in range(m):
                b_j = [1 if k == j else 0 for k in range(m)]
                h_bj = fp_mat_vec(H_psi_uinv_log, b_j, p)
                # 1. Independent check of ring-map invariance <Psi_{u^{-1}}(f), H_log(b)> == <f, b>
                require(kronecker(psi_uinv_fi, h_bj) == (1 if i == j else 0), "Log-basis ring-map pairing invariance failed")
                # 2. Independent check of Lemma 3.1(4): <q_u^*(f), b> == <f, H_log(b)>
                require(kronecker(qu_fi, b_j) == kronecker(f_i, h_bj), "Kronecker duality Lemma 3.1(4) failed")

        # Negative control: replacing eigenvalue u by 1/u (i.e. Psi_u instead of Psi_{u^{-1}}) breaks Lemma 3.1(4) for odd p
        if p > 2:
            H_psi_u_wrong = build_log_basis_homology_action_mod(p, h, Fraction(1, u), m)
            mismatch = False
            f_0 = [1] + [0] * (m - 1)
            qu_f0 = fp_mat_vec(M_u, f_0, p)
            for j in range(m):
                b_j = [1 if k == j else 0 for k in range(m)]
                if kronecker(qu_f0, b_j) != kronecker(f_0, fp_mat_vec(H_psi_u_wrong, b_j, p)):
                    mismatch = True
                    break
            require(mismatch, "Negative control failed: forgetting inverse u -> u^{-1} should break Lemma 3.1(4)")

        # Honda power-series detection (1 - q_u^*)^{p^a}(t) == (-c) * t^m != 0
        T = [[((1 if r == c else 0) - M_u[r][c]) % p for c in range(m)] for r in range(m)]
        T_pa = mat_pow_mod(T, p ** a, p)
        img_t = [T_pa[r][0] for r in range(m)]
        diff = (u ** (p ** a)) - 1
        require(diff % (p ** (N + a)) == 0, "LTE divisibility failed")
        c = (diff // (p ** (N + a))) % p
        require(c != 0, "LTE unit coefficient c must be nonzero mod p")
        require(img_t == [0] * (m - 1) + [(-c) % p], f"Exact (1-q_u^*)^{p**a}(t) mismatch for (p={p}, h={h})")

        # Negative control: truncating to m - 1 kills (1 - q_u^*)^{p^a}(t)
        T_short = [[T[r][c] for c in range(m - 1)] for r in range(m - 1)]
        T_short_pa = mat_pow_mod(T_short, p ** a, p)
        require(
            all(T_short_pa[r][0] == 0 for r in range(m - 1)),
            f"Negative control failed: truncation m-1={m-1} should kill (1-q_u^*)^{p**a}(t)",
        )

    # Part B: Mixed-characteristic detection over Z/p^{i0}[t]/(t^{m+1}), lifted to Z/p^{i0+1}
    def honda_n_series_via_log_mod(p_i: int, h_i: int, n_i: int, deg_i: int, modulus: int) -> list[int]:
        """Compute [n]_F(t) = exp(n * log(t)) mod `modulus` independently via Q-logarithm reversion."""
        log_c, exp_c = honda_log_exp_q(p_i, h_i, deg_i)
        n_log = [Fraction(n_i) * c for c in log_c]
        res_q = [Fraction(0)] * (deg_i + 1)
        pw_q = [Fraction(1)] + [Fraction(0)] * deg_i
        for deg_k in range(1, deg_i + 1):
            nxt_q = [Fraction(0)] * (deg_i + 1)
            for idx_a in range(deg_i + 1):
                pa = pw_q[idx_a]
                if pa == 0:
                    continue
                for idx_b in range(deg_i + 1 - idx_a):
                    nb = n_log[idx_b]
                    if nb != 0:
                        nxt_q[idx_a + idx_b] += pa * nb
            pw_q = nxt_q
            ek = exp_c[deg_k]
            if ek != 0:
                for idx_a in range(deg_i + 1):
                    res_q[idx_a] += ek * pw_q[idx_a]
        out_mod = []
        for c in res_q:
            require(math.gcd(c.denominator, p_i) == 1, f"Non-p-integral Honda log coeff {c}")
            inv_den = pow(c.denominator % modulus, -1, modulus)
            out_mod.append((c.numerator * inv_den) % modulus)
        return out_mod

    mixed_cases = [
        # (p, h, i0, N, a, d, k) — all satisfy N == i0 >= 2 and p^a >= d * k
        (2, 1, 2, 2, 1, 2, 1),  # m = 8, mod 4 (lift mod 8)
        (2, 1, 3, 3, 2, 2, 2),  # m = 32, mod 8 (lift mod 16)
        (2, 2, 2, 2, 0, 1, 1),  # m = 16, mod 4 (lift mod 8)
        (3, 1, 2, 2, 1, 2, 1),  # m = 27, mod 9 (lift mod 27)
        (3, 1, 3, 3, 0, 1, 1),  # m = 27, mod 27 (lift mod 81)
    ]
    for p, h, i0, N, a, d, k in mixed_cases:
        require(N >= max(i0, 2) and (p ** a) >= d * k, "Mixed-char test case violates Prop 6.1 hypotheses")
        mod = p ** i0
        mod_up = p ** (i0 + 1)
        u = 1 + p ** N
        m = p ** (h * (N + a))
        fgl_up = honda_fgl_coeffs_mod(p, h, m, mod_up)
        q_u_up = fgl_n_series(fgl_up, u, m, mod_up)

        # Verify full-degree mixed-characteristic precision mod p^{i0+1} against independent
        # Q-logarithm reversion (catches dropping fgl_up, p_ser_up, or nonlinear q_u_up coeffs to mod p^i0)
        p_ser_up = fgl_n_series(fgl_up, p, m, mod_up)
        expected_p_up = honda_n_series_via_log_mod(p, h, p, m, mod_up)
        expected_qu_up = honda_n_series_via_log_mod(p, h, u, m, mod_up)
        require(p_ser_up == expected_p_up, f"[p]_F full-degree mismatch mod p^(i0+1) for (p={p}, h={h}, i0={i0})")
        require(q_u_up == expected_qu_up, f"[u]_F full-degree mismatch mod p^(i0+1) for (p={p}, h={h}, i0={i0})")
        require(
            any(c >= mod for c in p_ser_up[2:]),
            f"[p]_F nonlinear coefficients must exercise top p^i0 digit mod p^(i0+1) for (p={p}, h={h}, i0={i0})",
        )
        require(
            any(c >= mod for c in q_u_up[2:]),
            f"[u]_F nonlinear coefficients must exercise top p^i0 digit mod p^(i0+1) for (p={p}, h={h}, i0={i0})",
        )
        require(p_ser_up[1] == p % mod_up and p_ser_up[1] != 0, "[p]_F linear term must be p mod p^(i0+1)")
        require(q_u_up[1] == u % mod_up and q_u_up[1] != 1, "[u]_F linear term must retain p^N mod p^(i0+1)")
        # Verify mixed-characteristic homomorphism equations [u]_F +_F [1]_F == [u+1]_F and [u]_F +_F [u]_F == [2u]_F mod p^{i0+1}
        id_ser = [0, 1] + [0] * (m - 1)
        sum_u1 = fgl_eval_univar(fgl_up, q_u_up, id_ser, m, mod_up)
        q_u1_up = fgl_n_series(fgl_up, u + 1, m, mod_up)
        require(sum_u1 == q_u1_up, "Mixed-char FGL identity [u]_F +_F [1]_F == [u+1]_F failed mod p^(i0+1)")
        sum_2u = fgl_eval_univar(fgl_up, q_u_up, q_u_up, m, mod_up)
        q_2u_up = fgl_n_series(fgl_up, 2 * u, m, mod_up)
        require(sum_2u == q_2u_up, "Mixed-char FGL identity [u]_F +_F [u]_F == [2u]_F failed mod p^(i0+1)")

        cols_up = []
        pw = [1] + [0] * m
        for _ in range(1, m + 1):
            pw = poly_mul_trunc(pw, q_u_up, m, mod_up)
            cols_up.append(pw[1:])
        M_up = [[cols_up[c][r] for c in range(m)] for r in range(m)]
        T_up = [[((1 if r == c else 0) - M_up[r][c]) % mod_up for c in range(m)] for r in range(m)]
        require(T_up[0][0] == (-p ** N) % mod_up and T_up[0][0] != 0, "Unscaled T_up[0][0] must be -p^N mod p^(i0+1)")
        T_pa_up = mat_pow_mod(T_up, p ** a, mod_up)

        scale = p ** (i0 - 1)
        scaled_col0_mod = [(scale * T_pa_up[r][0]) % mod for r in range(m)]
        c_lte = ((u ** (p ** a) - 1) // (p ** (N + a))) % p
        expected = [0] * (m - 1) + [((-c_lte) * scale) % mod]
        require(scaled_col0_mod == expected, f"Mixed-char p^(i0-1) detection mismatch for (p={p}, h={h}, i0={i0})")
        require(scaled_col0_mod[-1] != 0, "p^(i0-1) * T^(p^a)(t) must be nonzero mod p^i0")

        lifted_col0 = [(mod * T_pa_up[r][0]) % mod_up for r in range(m)]
        require(lifted_col0[-1] != 0, "Lifted p^i0 * T^(p^a)(t) must remain nonzero mod p^(i0+1)")

        for j in range(1, k + 1):
            Tj = mat_pow_mod(T_up, d * j, mod)
            nonzero = any((scale * Tj[r][c_idx]) % mod != 0 for r in range(m) for c_idx in range(m))
            require(nonzero, f"p^(i0-1) * psi^{j} unexpectedly vanished")

        T_short_m = [[T_up[r][c] % mod for c in range(m - 1)] for r in range(m - 1)]
        T_short_pa = mat_pow_mod(T_short_m, p ** a, mod)
        require(
            all((scale * T_short_pa[r][0]) % mod == 0 for r in range(m - 1)),
            "Mixed-char negative control failed: m-1 truncation should kill p^(i0-1) * T^(p^a)(t)",
        )

    # Part C: Genuine deformed Hazewinkel bivariate quotient B = (Z/4)[u_1]/(u_1^2) at (p=2, h=2, i_0=2, i_1=2, N=2, a=0, m=16)
    m_bi = 16
    log_c0 = [Fraction(0)] * (m_bi + 1)
    log_c1 = [Fraction(0)] * (m_bi + 1)
    for j in range(3):
        if 4 ** j <= m_bi:
            log_c0[4 ** j] = Fraction(1, 2 ** j)
        if 2 * (4 ** j) <= m_bi:
            log_c1[2 * (4 ** j)] = Fraction(1, 2 ** (j + 1))

    def dual_series_mul(
        a: tuple[list[Fraction], list[Fraction]],
        b: tuple[list[Fraction], list[Fraction]],
        deg: int,
    ) -> tuple[list[Fraction], list[Fraction]]:
        a0, a1 = a
        b0, b1 = b
        r0 = [Fraction(0)] * (deg + 1)
        r1 = [Fraction(0)] * (deg + 1)
        for i in range(deg + 1):
            for j in range(deg + 1 - i):
                if a0[i] and b0[j]:
                    r0[i + j] += a0[i] * b0[j]
                if a0[i] and b1[j]:
                    r1[i + j] += a0[i] * b1[j]
                if a1[i] and b0[j]:
                    r1[i + j] += a1[i] * b0[j]
        return r0, r1

    def dual_series_compose(
        f: tuple[list[Fraction], list[Fraction]],
        g: tuple[list[Fraction], list[Fraction]],
        deg: int,
    ) -> tuple[list[Fraction], list[Fraction]]:
        f0, f1 = f
        r0 = [Fraction(0)] * (deg + 1)
        r1 = [Fraction(0)] * (deg + 1)
        pw0 = [Fraction(1)] + [Fraction(0)] * deg
        pw1 = [Fraction(0)] * (deg + 1)
        for k in range(1, deg + 1):
            pw0, pw1 = dual_series_mul((pw0, pw1), g, deg)
            if f0[k]:
                for i in range(deg + 1):
                    r0[i] += f0[k] * pw0[i]
                    r1[i] += f0[k] * pw1[i]
            if f1[k]:
                for i in range(deg + 1):
                    r1[i] += f1[k] * pw0[i]
        return r0, r1

    exp_c0 = [Fraction(0)] * (m_bi + 1)
    exp_c1 = [Fraction(0)] * (m_bi + 1)
    exp_c0[1] = Fraction(1)
    lp0, lp1 = [[Fraction(1)] + [Fraction(0)] * m_bi], [[Fraction(0)] * (m_bi + 1)]
    for _ in range(1, m_bi + 1):
        n0, n1 = dual_series_mul((lp0[-1], lp1[-1]), (log_c0, log_c1), m_bi)
        lp0.append(n0)
        lp1.append(n1)
    for n in range(2, m_bi + 1):
        s0 = Fraction(0)
        s1 = Fraction(0)
        for k in range(1, n):
            s0 += exp_c0[k] * lp0[k][n]
            s1 += exp_c0[k] * lp1[k][n] + exp_c1[k] * lp0[k][n]
        exp_c0[n] = -s0
        exp_c1[n] = -s1

    def dual_n_series(n_int: int, trunc_deg: int) -> tuple[list[int], list[int]]:
        n_log = (
            [Fraction(n_int) * c for c in log_c0[:trunc_deg + 1]],
            [Fraction(n_int) * c for c in log_c1[:trunc_deg + 1]],
        )
        s0_q, s1_q = dual_series_compose((exp_c0[:trunc_deg + 1], exp_c1[:trunc_deg + 1]), n_log, trunc_deg)
        s0_m, s1_m = [], []
        for idx in range(trunc_deg + 1):
            for coeff in (s0_q[idx], s1_q[idx]):
                require(math.gcd(coeff.denominator, 2) == 1, f"Non-2-integral deformed coeff {coeff} at t^{idx}")
            s0_m.append((s0_q[idx].numerator * pow(s0_q[idx].denominator % 4, -1, 4)) % 4)
            s1_m.append((s1_q[idx].numerator * pow(s1_q[idx].denominator % 4, -1, 4)) % 4)
        return s0_m, s1_m

    # Verify [2]_F(t) mod (4, u_1^2) starts with 2*t + 3*u_1*t^2 + t^4 (mod 2: u_1*t^2 + t^4)
    two0, two1 = dual_n_series(2, m_bi)
    require(two0[:5] == [0, 2, 0, 0, 1], f"Unexpected [2]_F constant part mod 4: {two0[:5]}")
    require(two1[:5] == [0, 0, 3, 0, 0], f"Unexpected [2]_F u_1-part mod 4: {two1[:5]}")

    # Compute 2 * (1 - q_5^*)(t) in B[t]/(t^17), B = (Z/4)[u_1]/(u_1^2)
    q5_0, q5_1 = dual_n_series(5, m_bi)
    scaled_b0 = [(2 * (((1 if idx == 1 else 0) - q5_0[idx]) % 4)) % 4 for idx in range(m_bi + 1)]
    scaled_b1 = [(2 * ((-q5_1[idx]) % 4)) % 4 for idx in range(m_bi + 1)]
    require(scaled_b0 == [0] * m_bi + [2], f"Expected 2*(1-q_5^*)(t) mod u_1 == 2*t^16, got {scaled_b0}")
    require(scaled_b1 == [0] * 8 + [2] + [0] * 8, f"Expected deformed u_1-part 2*u_1*t^8 in B, got {scaled_b1}")

    # Contrast: truncating at m - 1 = 15 leaves the deformed 2*u_1*t^8 term nonzero in B[t]/(t^16),
    # whereas specializing to u_1 = 0 kills it completely (recomputed directly at trunc_deg = 15).
    q5_short0, q5_short1 = dual_n_series(5, m_bi - 1)
    short_b0 = [(2 * (((1 if idx == 1 else 0) - q5_short0[idx]) % 4)) % 4 for idx in range(m_bi)]
    short_b1 = [(2 * ((-q5_short1[idx]) % 4)) % 4 for idx in range(m_bi)]
    require(all(x == 0 for x in short_b0), "Special-fiber u_1=0 truncation at m-1=15 must vanish")
    require(
        short_b1 == [0] * 8 + [2] + [0] * 7,
        f"Full bivariate B truncation at m-1=15 must equal exact 2*u_1*t^8, got {short_b1}",
    )

    print("  PASS: Independent log-basis Kronecker duality, Honda detection over F_p, Z/p^i0 (lifted), and (Z/4)[u_1]/(u_1^2) verified.")


# ---------------------------------------------------------------------------
# Test 6: Pirashvili-Redondo Dynamic Splitting & True SNF Hom-Cardinality (Theorem B)
# ---------------------------------------------------------------------------

def abelian_group_cokernel_size(n: int, mod: int, mat: list[list[int]]) -> int:
    """Compute |coker(mat: (Z/mod)^n -> (Z/mod)^n)| via exact Smith normal form over Z
    (enforcing and verifying the full divisibility chain d_1 | d_2 | ... | d_n).
    """
    rows = n
    cols = 2 * n
    A = [
        [mat[i][j] % mod for j in range(n)] + [mod if i == j else 0 for j in range(n)]
        for i in range(n)
    ]

    for r in range(rows):
        while True:
            best = None
            for i in range(r, rows):
                for j in range(r, cols):
                    v = abs(A[i][j])
                    if v != 0 and (best is None or v < best[0]):
                        best = (v, i, j)
            if best is None:
                break
            _, bi, bj = best
            A[r], A[bi] = A[bi], A[r]
            for i in range(rows):
                A[i][r], A[i][bj] = A[i][bj], A[i][r]
            if A[r][r] < 0:
                A[r] = [-x for x in A[r]]

            changed = True
            while changed:
                changed = False
                for i in range(r + 1, rows):
                    if A[i][r] != 0:
                        q = A[i][r] // A[r][r]
                        for j in range(r, cols):
                            A[i][j] -= q * A[r][j]
                        if A[i][r] != 0:
                            A[r], A[i] = A[i], A[r]
                            if A[r][r] < 0:
                                A[r] = [-x for x in A[r]]
                            changed = True
                            break
                if changed:
                    continue
                for j in range(r + 1, cols):
                    if A[r][j] != 0:
                        q = A[r][j] // A[r][r]
                        for i in range(r, rows):
                            A[i][j] -= q * A[i][r]
                        if A[r][j] != 0:
                            for i in range(rows):
                                A[i][r], A[i][j] = A[i][j], A[i][r]
                            if A[r][r] < 0:
                                A[r] = [-x for x in A[r]]
                            changed = True
                            break

            bad_pos = None
            for i in range(r + 1, rows):
                for j in range(r + 1, cols):
                    if A[i][j] % A[r][r] != 0:
                        bad_pos = (i, j)
                        break
                if bad_pos is not None:
                    break
            if bad_pos is None:
                break
            bi, _ = bad_pos
            for j in range(r, cols):
                A[r][j] += A[bi][j]

    diag = [abs(A[i][i]) for i in range(rows)]
    for i in range(rows - 1):
        require(diag[i] > 0 and diag[i + 1] % diag[i] == 0, f"SNF divisibility chain failed: {diag}")
    size = 1
    for d_i in diag:
        size *= d_i
    return size


def attempt_quotient_descent(
    H_C: list,
    H_A: list,
    H_SX: list,
    q_fn,
    c_fn,
    delta_fn,
    add_C,
    add_A,
    add_SX,
) -> dict | None:
    """Verify q, c, delta are genuine group homomorphisms landing in declared codomains
    with q surjective and delta o c == q, then dynamically construct the descended section
    s: H_SX -> H_A via fibers of q and verify s o q == c, delta o s == id, and additivity of s.
    Returns None if any hypothesis or fiber-uniqueness condition fails.
    """
    H_A_set = set(H_A)
    H_SX_set = set(H_SX)
    for a1 in H_A:
        if delta_fn(a1) not in H_SX_set:
            return None
        for a2 in H_A:
            if delta_fn(add_A(a1, a2)) != add_SX(delta_fn(a1), delta_fn(a2)):
                return None
    for u in H_C:
        if c_fn(u) not in H_A_set:
            return None
        if delta_fn(c_fn(u)) != q_fn(u):
            return None
    for u in H_C:
        for v in H_C:
            if q_fn(add_C(u, v)) != add_SX(q_fn(u), q_fn(v)):
                return None
            if c_fn(add_C(u, v)) != add_A(c_fn(u), c_fn(v)):
                return None

    section: dict = {}
    for y in H_SX:
        fiber_imgs = {c_fn(u) for u in H_C if q_fn(u) == y}
        if len(fiber_imgs) != 1:
            return None
        section[y] = next(iter(fiber_imgs))

    # Explicitly verify s o q == c on EVERY element u in H_C
    for u in H_C:
        if section[q_fn(u)] != c_fn(u):
            return None

    for y1 in H_SX:
        if delta_fn(section[y1]) != y1:
            return None
        for y2 in H_SX:
            if section[add_SX(y1, y2)] != add_A(section[y1], section[y2]):
                return None
    return section


def test_pirashvili_redondo_nonclassification() -> None:
    print("[Test 6] Pirashvili-Redondo dynamic quotient descent and SNF Hom-cardinality (Theorem B)...")
    # Standalone SNF divisibility-fixup test: diag(2, 3) mod 8 triggers divisibility repair to diag(1, 2)
    require(
        abelian_group_cokernel_size(2, 8, [[2, 0], [0, 3]]) == 2,
        "SNF divisibility-fixup test on diag(2, 3) mod 8 failed",
    )

    for p in (2, 3, 5):
        # Part A: Dynamic Pirashvili-Redondo splitting on finite abelian group models
        H_X = list(range(p))
        H_SX = list(range(p))
        H_C = list(range(p * p))
        H_A = [(x, y) for x in range(p) for y in range(p)]

        def add_p(a: int, b: int) -> int:
            return (a + b) % p

        def add_p2(a: int, b: int) -> int:
            return (a + b) % (p * p)

        def add_pair(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
            return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

        def j_map(x: int) -> int:
            return (p * x) % (p * p)

        def q_map(u: int) -> int:
            return u % p

        def i_map(x: int) -> tuple[int, int]:
            return (x % p, 0)

        def delta_map(a: tuple[int, int]) -> int:
            return a[1]

        def c_map(u: int) -> tuple[int, int]:
            return (0, u % p)

        require({j_map(x) for x in H_X} == {u for u in H_C if q_map(u) == 0}, "Top row not exact")
        require({i_map(x) for x in H_X} == {a for a in H_A if delta_map(a) == 0}, "Bottom row not exact")
        require(all(c_map(j_map(x)) == (0, 0) for x in H_X), "c o j must vanish when psi_* = 0")

        section = attempt_quotient_descent(H_C, H_A, H_SX, q_map, c_map, delta_map, add_p2, add_pair, add_p)
        require(section is not None, "Pirashvili-Redondo quotient descent unexpectedly failed")
        iso_imgs = {add_pair(i_map(x), section[y]) for x in H_X for y in H_SX}
        require(len(iso_imgs) == len(H_A), "Split map i + s must be a bijection onto H_A")

        # Negative control A1: non-ghost psi_* = id on non-split Z/p^2 fails quotient descent
        sec_non_ghost_ns = attempt_quotient_descent(
            H_C, H_C, H_SX, q_map, lambda u: u, q_map, add_p2, add_p2, add_p
        )
        require(sec_non_ghost_ns is None, "Negative control failed: psi_* = id on Z/p^2 should fail descent")

        # Negative control A2: non-ghost psi_* = id on ALREADY SPLIT (Z/p)^2 fails fiber representative-independence
        sec_non_ghost_split = attempt_quotient_descent(
            H_A, H_A, H_SX, delta_map, lambda a: a, delta_map, add_pair, add_pair, add_p
        )
        require(
            sec_non_ghost_split is None,
            "Negative control failed: psi_* = id on split (Z/p)^2 must fail quotient descent",
        )

        # Negative control A3: non-additive map c_bad(u) = (u^2 % p, u % p) is rejected for p > 2
        if p > 2:
            sec_non_add = attempt_quotient_descent(
                H_C, H_A, H_SX, q_map, lambda u: ((u * u) % p, u % p), delta_map, add_p2, add_pair, add_p
            )
            require(sec_non_add is None, "Negative control failed: non-additive c_bad must be rejected")

        # Negative controls A4-A5: out-of-codomain homomorphisms into proper subgroup H_sub = {(0, y)} < (Z/p)^2
        # isolating the c_fn and delta_fn codomain guards (q(u) = delta(c(u)) in H_SX then follows from delta o c == q).
        H_sub = [(0, y) for y in range(p)]
        sec_c_oob = attempt_quotient_descent(
            H_SX, H_sub, H_SX, lambda u: u, lambda u: (u, u), delta_map, add_p, add_pair, add_p
        )
        require(sec_c_oob is None, "Negative control failed: out-of-codomain c_fn must be rejected")

        sec_delta_oob = attempt_quotient_descent(
            H_sub, H_A, H_sub, lambda u: u, lambda u: u, lambda a: a, add_pair, add_pair, add_pair
        )
        require(sec_delta_oob is None, "Negative control failed: out-of-codomain delta_fn must be rejected")

        # Part B: Finite Hom-cardinality inequality on finite model End(X) = Z/p^3[psi]/(psi^3) via true SNF
        mod = p ** 3
        end_size = mod ** 3
        ext1_size = p
        mat_psi2 = [
            [0, 0, 0],
            [0, 0, 0],
            [1, 0, 0],
        ]
        coker_size = abelian_group_cokernel_size(3, mod, mat_psi2)
        require(coker_size == mod ** 2, f"Expected |coker(psi^2_*)| = {mod**2}, got {coker_size}")
        hom_B_size = end_size * ext1_size
        hom_A_upper = coker_size * ext1_size
        require(hom_A_upper < hom_B_size, "Cardinality inequality |[X, A]| < |[X, B]| must hold strictly")

        mat_zero = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
        coker_zero = abelian_group_cokernel_size(3, mod, mat_zero)
        require(coker_zero * ext1_size == hom_B_size, "Negative control failed: psi^2 = 0 should give equal Hom size")

    print("  PASS: Dynamic Pirashvili-Redondo descent (non-split/split non-ghost & non-additive controls) and true SNF Hom-cardinality verified.")


def main() -> None:
    test_lubin_tate_rigidity()
    test_uniform_pic_trivialization()
    test_bar_homotopy()
    test_filtration_shift_killing()
    test_kronecker_and_honda_detection()
    test_pirashvili_redondo_nonclassification()
    print("ALL VERIFY.PY CHECKS PASSED.")


if __name__ == "__main__":
    main()
