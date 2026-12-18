#!/usr/bin/env python3
"""
Independent 160-bit Dyadic Integer Interval-Arithmetic Verifier for the
Three-Dimensional Payne-Polya-Weinberger Eigenvalue Sum Conjecture
(ThreeDimPPWBartaCoverHolds):
    (lambda_2(Omega) + lambda_3(Omega) + lambda_4(Omega)) / lambda_1(Omega)
        <= 3 * j_{3/2,1}^2 / pi^2.

Runs under `python3 -E -B -O` using ONLY the Python standard library (exact arbitrary-precision
integers representing [lo * 2^-160, hi * 2^-160] with rigorous outward floor/ceiling shifts).
Zero IEEE-754 floating-point arithmetic in verification, zero third-party dependencies, and
zero `assert` statements; fails closed with `VERIFICATION FAILED:` on stderr and exit code 1.
"""
from __future__ import annotations

import json
from operator import itemgetter, mul
import sys
from typing import Any, Callable, Dict, List, NoReturn, Optional, Sequence, Tuple

PREC = 160
ONE_SHIFT = 1 << PREC
Iv = Tuple[int, int]
Jet1 = Tuple[Iv, Iv, Iv, Iv, Iv]  # (m, dm, I, d1, d2)


class VerificationFailure(Exception):
    pass


def fail(msg: str) -> NoReturn:
    raise VerificationFailure(msg)


# ============================================================================
# 160-bit Outward-Rounded Dyadic Integer Interval Arithmetic
# ============================================================================
IV_ZERO: Iv = (0, 0)
IV_ONE: Iv = (ONE_SHIFT, ONE_SHIFT)
IV_NEG_ONE: Iv = (-ONE_SHIFT, -ONE_SHIFT)
IV_HALF: Iv = (ONE_SHIFT >> 1, ONE_SHIFT >> 1)
IV_TWO: Iv = (2 << PREC, 2 << PREC)
IV_THREE: Iv = (3 << PREC, 3 << PREC)
IV_FOUR: Iv = (4 << PREC, 4 << PREC)
IV_SIX: Iv = (6 << PREC, 6 << PREC)
IV_EIGHT: Iv = (8 << PREC, 8 << PREC)


def iv_int(n: int) -> Iv:
    v = n << PREC
    return (v, v)


def iv_rat(num: int, den: int) -> Iv:
    if den <= 0:
        if den == 0:
            fail("Rational denominator is zero")
        num = -num
        den = -den
    s = num << PREC
    return (s // den, -((-s) // den))


def iv_dyadic(num: int, shift_pow2: int) -> Iv:
    # Exact num / 2^shift_pow2 when shift_pow2 <= PREC
    v = num << (PREC - shift_pow2)
    return (v, v)


def iv_add(a: Iv, b: Iv) -> Iv:
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a: Iv, b: Iv) -> Iv:
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a: Iv) -> Iv:
    return (-a[1], -a[0])


def iv_avg(a: Iv, b: Iv) -> Iv:
    s0 = a[0] + b[0]
    s1 = a[1] + b[1]
    return (s0 >> 1, -((-s1) >> 1))


def iv_abs_hi(a: Iv) -> int:
    x = -a[0]
    y = a[1]
    return x if x >= y else y


def iv_sym(rad_hi: int) -> Iv:
    return (-rad_hi, rad_hi)


def iv_mul(a: Iv, b: Iv) -> Iv:
    a0, a1 = a
    b0, b1 = b
    if a0 >= 0:
        if b0 >= 0:
            return ((a0 * b0) >> PREC, -((-(a1 * b1)) >> PREC))
        if b1 <= 0:
            return ((a1 * b0) >> PREC, -((-(a0 * b1)) >> PREC))
        return ((a1 * b0) >> PREC, -((-(a1 * b1)) >> PREC))
    if a1 <= 0:
        if b0 >= 0:
            return ((a0 * b1) >> PREC, -((-(a1 * b0)) >> PREC))
        if b1 <= 0:
            return ((a1 * b1) >> PREC, -((-(a0 * b0)) >> PREC))
        return ((a0 * b1) >> PREC, -((-(a0 * b0)) >> PREC))
    if b0 >= 0:
        return ((a0 * b1) >> PREC, -((-(a1 * b1)) >> PREC))
    if b1 <= 0:
        return ((a1 * b0) >> PREC, -((-(a0 * b0)) >> PREC))
    p1 = a0 * b1
    p2 = a1 * b0
    lo_p = p1 if p1 <= p2 else p2
    q1 = a0 * b0
    q2 = a1 * b1
    hi_p = q1 if q1 >= q2 else q2
    return (lo_p >> PREC, -((-hi_p) >> PREC))


def iv_mul_int(a: Iv, n: int) -> Iv:
    if n >= 0:
        return (a[0] * n, a[1] * n)
    return (a[1] * n, a[0] * n)


def iv_div_int(a: Iv, n: int) -> Iv:
    if n <= 0:
        if n == 0:
            fail("Division by zero integer")
        return ((-a[1]) // (-n), -((-(-a[0])) // (-n)))
    return (a[0] // n, -((-a[1]) // n))


def iv_sqr(a: Iv) -> Iv:
    a0, a1 = a
    if a0 >= 0:
        return ((a0 * a0) >> PREC, -((-(a1 * a1)) >> PREC))
    if a1 <= 0:
        return ((a1 * a1) >> PREC, -((-(a0 * a0)) >> PREC))
    m = -a0 if -a0 >= a1 else a1
    return (0, -((-(m * m)) >> PREC))


def _fdiv_shifted(num: int, den: int) -> int:
    if den > 0:
        return (num << PREC) // den
    return ((-num) << PREC) // (-den)


def _cdiv_shifted(num: int, den: int) -> int:
    if den > 0:
        return -((-(num << PREC)) // den)
    return -((num << PREC) // (-den))


def iv_div(a: Iv, b: Iv) -> Iv:
    b0, b1 = b
    if b0 <= 0 and b1 >= 0:
        fail("Interval division by interval containing zero")
    a0, a1 = a
    l1 = _fdiv_shifted(a0, b0)
    l2 = _fdiv_shifted(a0, b1)
    l3 = _fdiv_shifted(a1, b0)
    l4 = _fdiv_shifted(a1, b1)
    h1 = _cdiv_shifted(a0, b0)
    h2 = _cdiv_shifted(a0, b1)
    h3 = _cdiv_shifted(a1, b0)
    h4 = _cdiv_shifted(a1, b1)
    return (min(l1, l2, l3, l4), max(h1, h2, h3, h4))


def iv_intersect(a: Iv, b: Iv) -> Iv:
    lo = a[0] if a[0] >= b[0] else b[0]
    hi = a[1] if a[1] <= b[1] else b[1]
    if lo > hi:
        fail("Empty interval intersection")
    return (lo, hi)


def iv_pow(a: Iv, k: int) -> Iv:
    res = IV_ONE
    for _ in range(k):
        res = iv_mul(res, a)
    return res


def iv_to_dec(a: Iv) -> str:
    lo_f = a[0] / float(ONE_SHIFT)
    hi_f = a[1] / float(ONE_SHIFT)
    return f"[{lo_f:.15f}, {hi_f:.15f}]"


# ============================================================================
# First-Principles 160-Bit Constants (pi, j_{3/2,1}, Delta_3, ODE series & tails)
# ============================================================================
def atan_inv_int(q: int, n_terms: int) -> Iv:
    inv_q = iv_rat(1, q)
    inv_q2 = iv_sqr(inv_q)
    p = inv_q
    acc = IV_ZERO
    for k in range(n_terms):
        term = iv_div_int(p, 2 * k + 1)
        if (k & 1) == 0:
            acc = iv_add(acc, term)
        else:
            acc = iv_sub(acc, term)
        p = iv_mul(p, inv_q2)
    rem = iv_div_int(p, 2 * n_terms + 1)
    return iv_add(acc, iv_sym(rem[1]))


def compute_pi_160() -> Iv:
    return iv_sub(iv_mul_int(atan_inv_int(5, 62), 16), iv_mul_int(atan_inv_int(239, 36), 4))


def sin_iv(x: Iv) -> Iv:
    x2 = iv_sqr(x)
    p = x
    acc = IV_ZERO
    for k in range(46):
        if (k & 1) == 0:
            acc = iv_add(acc, p)
        else:
            acc = iv_sub(acc, p)
        p = iv_div_int(iv_mul(p, x2), (2 * k + 2) * (2 * k + 3))
    return iv_add(acc, iv_sym(iv_abs_hi(p)))


def cos_iv(x: Iv) -> Iv:
    x2 = iv_sqr(x)
    p = IV_ONE
    acc = IV_ZERO
    for k in range(46):
        if (k & 1) == 0:
            acc = iv_add(acc, p)
        else:
            acc = iv_sub(acc, p)
        p = iv_div_int(iv_mul(p, x2), (2 * k + 1) * (2 * k + 2))
    return iv_add(acc, iv_sym(iv_abs_hi(p)))


class Constants3D:
    def __init__(self) -> None:
        self.pi = compute_pi_160()
        self.pi2 = iv_sqr(self.pi)

        def f_pt(v_int: int) -> Iv:
            xv = (v_int, v_int)
            return iv_sub(sin_iv(xv), iv_mul(xv, cos_iv(xv)))

        lo = (44 << PREC) // 10
        hi = -((-(46 << PREC)) // 10)
        if not (f_pt(lo)[0] > 0 and f_pt(hi)[1] < 0):
            fail("Initial j_{3/2,1} bracket failed")
        for _ in range(165):
            mid = (lo + hi) >> 1
            if mid == lo or mid == hi:
                break
            fm = f_pt(mid)
            if fm[0] > 0:
                lo = mid
            elif fm[1] < 0:
                hi = mid
            else:
                break
        step = 1
        while not (f_pt(lo)[0] > 0):
            lo -= step
            step <<= 1
        step = 1
        while not (f_pt(hi)[1] < 0):
            hi += step
            step <<= 1

        three_pi_half = iv_div_int(iv_mul_int(self.pi, 3), 2)
        if not (lo > self.pi[1] and hi < three_pi_half[0]):
            fail("j_{3/2,1} bracket not inside (pi, 3*pi/2)")
        j_iv: Iv = (lo, hi)
        if not (iv_mul(j_iv, sin_iv(j_iv))[1] < 0):
            fail("Strict monotonicity of sin(x) - x*cos(x) failed")

        self.j32 = j_iv
        self.j32_2 = iv_sqr(j_iv)
        self.gamma3 = iv_neg(sin_iv(j_iv))
        if not (self.gamma3[0] > iv_rat(97, 100)[1]):
            fail("gamma3 positivity failed")
        self.Delta3 = iv_sub(self.j32_2, self.pi2)
        self.Delta3_claim = self.Delta3
        self.overclaim_delta = IV_ZERO

        # ODE series around t = 1 (u = 1 - t in [0, 1/2]), 86 terms for < 1e-12 near-1 & mid-t remainders!
        self.N_ODE = 86
        self.d_u: List[Iv] = [IV_ZERO] * (self.N_ODE + 2)
        self.n_u: List[Iv] = [IV_ZERO] * (self.N_ODE + 2)
        self.d_u[1] = IV_ONE
        self.n_u[1] = IV_ONE
        for m in range(1, self.N_ODE + 1):
            c_d = iv_sub(iv_mul_int(self.d_u[m], m * (4 * m + 2)), iv_mul(self.pi2, self.d_u[m - 1]))
            self.d_u[m + 1] = iv_div_int(c_d, 4 * m * (m + 1))
            c_n = iv_sub(iv_mul_int(self.n_u[m], m * (4 * m + 6)), iv_mul(self.j32_2, self.n_u[m - 1]))
            self.n_u[m + 1] = iv_div_int(c_n, 4 * m * (m + 1))

        ratio_D = iv_add(iv_rat(4 * 24 + 2, 4 * 24 + 4), iv_div_int(self.pi2, 4 * 24 * 25))
        rho = iv_rat(6, 5)
        ratio_N = iv_add(
            iv_div(iv_rat(4 * 24 + 6, 4 * 24 + 4), rho),
            iv_div(self.j32_2, iv_mul_int(iv_sqr(rho), 4 * 24 * 25)),
        )
        if not (ratio_D[1] < ONE_SHIFT and ratio_N[1] < ONE_SHIFT):
            fail("ODE tail induction step failed")

        d_tail_hi = max(iv_abs_hi(self.d_u[self.N_ODE]), iv_abs_hi(self.d_u[self.N_ODE + 1]))
        self.tail_CD: Iv = (d_tail_hi, d_tail_hi)

        rho_p = IV_ONE
        cd_all_hi = 0
        cn_all_hi = 0
        cn_end_hi = 0
        for m in range(1, self.N_ODE + 2):
            rho_p = iv_mul(rho_p, rho)
            dm_hi = iv_abs_hi(self.d_u[m])
            if dm_hi > cd_all_hi:
                cd_all_hi = dm_hi
            nm_hi = iv_abs_hi(self.n_u[m])
            nm_sc = iv_div((nm_hi, nm_hi), rho_p)[1]
            if nm_sc > cn_all_hi:
                cn_all_hi = nm_sc
            if m >= self.N_ODE and nm_sc > cn_end_hi:
                cn_end_hi = nm_sc
        self.tail_CN: Iv = (cn_end_hi, cn_end_hi)
        cd_all: Iv = (cd_all_hi, cd_all_hi)
        cn_all: Iv = (cn_all_hi, cn_all_hi)
        # For k >= N_RW = N_ODE - 2: (k + 3) <= (N_RW + 3) * (21/20)^(k - N_RW) <= (N_RW + 3) * (21/20)^k, (6/5)*(21/20) = 63/50
        self.N_RW = self.N_ODE - 2
        c1 = iv_sqr(cd_all)
        c2 = iv_mul(iv_sqr(iv_mul(rho, cn_all)), iv_add(iv_sqr(rho), rho))
        self.tail_Crw = iv_mul_int(iv_add(c1, c2), self.N_RW + 3)

        self.qD2_u: List[Iv] = [IV_ZERO] * (self.N_ODE + 1)
        self.qN2_u: List[Iv] = [IV_ZERO] * (self.N_ODE + 1)
        for k in range(self.N_ODE + 1):
            sd = IV_ZERO
            sn = IV_ZERO
            for a in range(k + 1):
                sd = iv_add(sd, iv_mul(self.d_u[a + 1], self.d_u[k - a + 1]))
                sn = iv_add(sn, iv_mul(self.n_u[a + 1], self.n_u[k - a + 1]))
            self.qD2_u[k] = sd
            self.qN2_u[k] = sn
        self.rw_u: List[Iv] = [
            iv_add(iv_sub(self.qD2_u[k + 2], self.qN2_u[k + 2]), self.qN2_u[k + 1])
            for k in range(self.N_RW + 1)
        ]


# ============================================================================
# 1D Radial Spherical Bessel Evaluation & 2nd-Order Taylor Jet1
# ============================================================================
J1_ZERO: Jet1 = (IV_ZERO, IV_ZERO, IV_ZERO, IV_ZERO, IV_ZERO)
J1_ONE: Jet1 = (IV_ONE, IV_ZERO, IV_ONE, IV_ZERO, IV_ZERO)


def j1_const(c: Iv) -> Jet1:
    return (c, IV_ZERO, c, IV_ZERO, IV_ZERO)


def j1_is_zero(a: Jet1) -> bool:
    return a[2] == IV_ZERO and a[3] == IV_ZERO and a[4] == IV_ZERO


def j1_add(a: Jet1, b: Jet1) -> Jet1:
    return (iv_add(a[0], b[0]), iv_add(a[1], b[1]), iv_add(a[2], b[2]), iv_add(a[3], b[3]), iv_add(a[4], b[4]))


def j1_sub(a: Jet1, b: Jet1) -> Jet1:
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]), iv_sub(a[2], b[2]), iv_sub(a[3], b[3]), iv_sub(a[4], b[4]))


def j1_neg(a: Jet1) -> Jet1:
    return (iv_neg(a[0]), iv_neg(a[1]), iv_neg(a[2]), iv_neg(a[3]), iv_neg(a[4]))


def j1_scale(s: Iv, a: Jet1) -> Jet1:
    return (iv_mul(s, a[0]), iv_mul(s, a[1]), iv_mul(s, a[2]), iv_mul(s, a[3]), iv_mul(s, a[4]))


def j1_scale_int(n: int, a: Jet1) -> Jet1:
    return (iv_mul_int(a[0], n), iv_mul_int(a[1], n), iv_mul_int(a[2], n), iv_mul_int(a[3], n), iv_mul_int(a[4], n))


def j1_mul(a: Jet1, b: Jet1) -> Jet1:
    am, adm, aI, ad1, ad2 = a
    bm, bdm, bI, bd1, bd2 = b
    if adm == IV_ZERO and ad1 == IV_ZERO and ad2 == IV_ZERO:
        if bdm == IV_ZERO and bd1 == IV_ZERO and bd2 == IV_ZERO:
            p = iv_mul(aI, bI)
            return (p, IV_ZERO, p, IV_ZERO, IV_ZERO)
        return (iv_mul(am, bm), iv_mul(am, bdm), iv_mul(aI, bI), iv_mul(aI, bd1), iv_mul(aI, bd2))
    if bdm == IV_ZERO and bd1 == IV_ZERO and bd2 == IV_ZERO:
        return (iv_mul(am, bm), iv_mul(adm, bm), iv_mul(aI, bI), iv_mul(ad1, bI), iv_mul(ad2, bI))
    return (
        iv_mul(am, bm),
        iv_add(iv_mul(adm, bm), iv_mul(am, bdm)),
        iv_mul(aI, bI),
        iv_add(iv_mul(ad1, bI), iv_mul(aI, bd1)),
        iv_add(iv_add(iv_mul(ad2, bI), iv_mul_int(iv_mul(ad1, bd1), 2)), iv_mul(aI, bd2)),
    )


def j1_sqr(a: Jet1) -> Jet1:
    am, adm, aI, ad1, ad2 = a
    return (
        iv_sqr(am),
        iv_mul_int(iv_mul(am, adm), 2),
        iv_sqr(aI),
        iv_mul_int(iv_mul(aI, ad1), 2),
        iv_mul_int(iv_add(iv_sqr(ad1), iv_mul(aI, ad2)), 2),
    )


def j1_enclose(a: Jet1, dt_c: Iv) -> Iv:
    t2 = iv_add(iv_add(a[0], iv_mul(a[1], dt_c)), iv_div_int(iv_mul(a[4], iv_sqr(dt_c)), 2))
    lo = a[2][0] if a[2][0] >= t2[0] else t2[0]
    hi = a[2][1] if a[2][1] <= t2[1] else t2[1]
    return (lo, hi)


def div_by_u_j1(a: Jet1, u: Jet1, dt_c: Iv) -> Jet1:
    qm = iv_div(a[0], u[0])
    dqm = iv_div(iv_add(a[1], qm), u[0])
    aI = j1_enclose(a, dt_c)
    qI = iv_div(aI, u[2])
    dqI = iv_div(iv_add(a[3], qI), u[2])
    d2qI = iv_div(iv_add(a[4], iv_mul_int(dqI, 2)), u[2])
    qI_t2 = iv_add(iv_add(qm, iv_mul(dqm, dt_c)), iv_div_int(iv_mul(d2qI, iv_sqr(dt_c)), 2))
    lo = qI[0] if qI[0] >= qI_t2[0] else qI_t2[0]
    hi = qI[1] if qI[1] <= qI_t2[1] else qI_t2[1]
    return (qm, dqm, (lo, hi), dqI, d2qI)


def eval_radial_raw(C: Constants3D, t: Iv) -> Dict[str, Iv]:
    u = iv_sub(IV_ONE, t)
    q_1_2 = ONE_SHIFT >> 1  # exact 0.5 * 2^160

    if t[0] >= q_1_2:
        u_hi = u[1] if u[1] > 0 else 0
        if u_hi > (ONE_SHIFT >> 1):
            fail("u_hi > 1/2 in near-1 branch")
        um_int = (u[0] + u[1]) >> 1
        Ium: Iv = (um_int, um_int)
        du = iv_sub(u, Ium)
        du2 = iv_sqr(du)
        du3 = iv_mul(du2, du)
        du4 = iv_sqr(du2)
        du5 = iv_mul(du4, du)
        du6 = iv_sqr(du3)

        def eval_u_series6(coeff_arr: Sequence[Iv], n_terms: int, offset: int, C_tail: Iv, rho_iv: Iv) -> List[Iv]:
            upm = [IV_ONE] * (n_terms + 1)
            for m in range(1, n_terms + 1):
                upm[m] = iv_mul(upm[m - 1], Ium)
            gm = [IV_ZERO] * 6
            for m in range(n_terms):
                c = coeff_arr[m + offset]
                gm[0] = iv_add(gm[0], iv_mul(c, upm[m]))
                if m >= 1:
                    gm[1] = iv_add(gm[1], iv_mul(iv_mul_int(c, m), upm[m - 1]))
                if m >= 2:
                    gm[2] = iv_add(gm[2], iv_mul(iv_mul_int(c, m * (m - 1)), upm[m - 2]))
                if m >= 3:
                    gm[3] = iv_add(gm[3], iv_mul(iv_mul_int(c, m * (m - 1) * (m - 2)), upm[m - 3]))
                if m >= 4:
                    gm[4] = iv_add(gm[4], iv_mul(iv_mul_int(c, m * (m - 1) * (m - 2) * (m - 3)), upm[m - 4]))
                if m >= 5:
                    gm[5] = iv_add(gm[5], iv_mul(iv_mul_int(c, m * (m - 1) * (m - 2) * (m - 3) * (m - 4)), upm[m - 5]))
            alpha_m = iv_mul(rho_iv, Ium)
            om_m = iv_sub(IV_ONE, alpha_m)
            if not (om_m[0] > 0):
                fail("Series radius exceeded at midpoint")
            for r in range(6):
                p_al = iv_pow(alpha_m, n_terms - r)
                rho_r = iv_pow(rho_iv, r + offset)
                comb = 1
                for i in range(r):
                    comb *= n_terms - i
                den = iv_pow(om_m, r + 1)
                err_iv = iv_div(iv_mul(iv_mul_int(iv_mul(C_tail, rho_r), comb), p_al), den)
                gm[r] = iv_add(gm[r], iv_sym(err_iv[1]))

            Iuhi: Iv = (u_hi, u_hi)
            sum6 = IV_ZERO
            up_hi = IV_ONE
            for m in range(6, n_terms):
                cm_hi = iv_abs_hi(coeff_arr[m + offset])
                fac6 = m * (m - 1) * (m - 2) * (m - 3) * (m - 4) * (m - 5)
                sum6 = iv_add(sum6, iv_mul_int(iv_mul((cm_hi, cm_hi), up_hi), fac6))
                up_hi = iv_mul(up_hi, Iuhi)
            alpha_hi = iv_mul(rho_iv, Iuhi)
            om_hi = iv_sub(IV_ONE, alpha_hi)
            if not (om_hi[0] > 0):
                fail("Series radius exceeded at u_hi")
            comb6 = 1
            for i in range(6):
                comb6 *= n_terms - i
            tail6 = iv_div(
                iv_mul(iv_mul_int(iv_mul(C_tail, iv_pow(rho_iv, 6 + offset)), comb6), iv_pow(alpha_hi, n_terms - 6)),
                iv_pow(om_hi, 7),
            )
            sum6 = iv_add(sum6, tail6)
            g6 = iv_sym(sum6[1])

            u5 = iv_add(gm[5], iv_mul(g6, du))
            u4 = iv_add(iv_add(gm[4], iv_mul(gm[5], du)), iv_div_int(iv_mul(g6, du2), 2))
            u3 = iv_add(iv_add(iv_add(gm[3], iv_mul(gm[4], du)), iv_div_int(iv_mul(gm[5], du2), 2)), iv_div_int(iv_mul(g6, du3), 6))
            u2d = iv_add(
                iv_add(iv_add(gm[2], iv_mul(gm[3], du)), iv_div_int(iv_mul(gm[4], du2), 2)),
                iv_add(iv_div_int(iv_mul(gm[5], du3), 6), iv_div_int(iv_mul(g6, du4), 24)),
            )
            u1 = iv_add(
                iv_add(iv_add(gm[1], iv_mul(gm[2], du)), iv_div_int(iv_mul(gm[3], du2), 2)),
                iv_add(iv_div_int(iv_mul(gm[4], du3), 6), iv_add(iv_div_int(iv_mul(gm[5], du4), 24), iv_div_int(iv_mul(g6, du5), 120))),
            )
            u0 = iv_add(
                iv_add(iv_add(gm[0], iv_mul(gm[1], du)), iv_div_int(iv_mul(gm[2], du2), 2)),
                iv_add(
                    iv_add(iv_div_int(iv_mul(gm[3], du3), 6), iv_div_int(iv_mul(gm[4], du4), 24)),
                    iv_add(iv_div_int(iv_mul(gm[5], du5), 120), iv_div_int(iv_mul(g6, du6), 720)),
                ),
            )
            return [u0, iv_neg(u1), u2d, iv_neg(u3), u4, iv_neg(u5)]

        qD_a = eval_u_series6(C.d_u, C.N_ODE, 1, C.tail_CD, IV_ONE)
        qN_a = eval_u_series6(C.n_u, C.N_ODE, 1, C.tail_CN, iv_rat(6, 5))
        rw_a = eval_u_series6(C.rw_u, C.N_RW, 0, C.tail_Crw, iv_rat(63, 50))

        qD, qDp, qDpp, qDppp, qD4, qD5 = qD_a
        qN, qNp, qNpp, qNppp, qN4, qN5 = qN_a

        p = iv_div(qN, qD)
        pd1 = iv_div(iv_sub(qNp, iv_mul(p, qDp)), qD)
        pd2 = iv_div(iv_sub(iv_sub(qNpp, iv_mul_int(iv_mul(pd1, qDp), 2)), iv_mul(p, qDpp)), qD)
        pd3 = iv_div(iv_sub(iv_sub(iv_sub(qNppp, iv_mul_int(iv_mul(pd2, qDp), 3)), iv_mul_int(iv_mul(pd1, qDpp), 3)), iv_mul(p, qDppp)), qD)
        pd4 = iv_div(
            iv_sub(
                iv_sub(iv_sub(qN4, iv_mul_int(iv_mul(pd3, qDp), 4)), iv_mul_int(iv_mul(pd2, qDpp), 6)),
                iv_add(iv_mul_int(iv_mul(pd1, qDppp), 4), iv_mul(p, qD4)),
            ),
            qD,
        )
        pd5 = iv_div(
            iv_sub(
                iv_sub(iv_sub(qN5, iv_mul_int(iv_mul(pd4, qDp), 5)), iv_mul_int(iv_mul(pd3, qDpp), 10)),
                iv_add(iv_mul_int(iv_mul(pd2, qDppp), 10), iv_add(iv_mul_int(iv_mul(pd1, qD4), 5), iv_mul(p, qD5))),
            ),
            qD,
        )

        Qr = iv_div(qDp, qD)
        Qrp = iv_div(iv_sub(qDpp, iv_mul(Qr, qDp)), qD)
        Qrpp = iv_div(iv_sub(iv_sub(qDppp, iv_mul_int(iv_mul(Qrp, qDp), 2)), iv_mul(Qr, qDpp)), qD)
        Qrppp = iv_div(iv_sub(iv_sub(iv_sub(qD4, iv_mul_int(iv_mul(Qrpp, qDp), 3)), iv_mul_int(iv_mul(Qrp, qDpp), 3)), iv_mul(Qr, qDppp)), qD)
        Qr4 = iv_div(
            iv_sub(
                iv_sub(iv_sub(qD5, iv_mul_int(iv_mul(Qrppp, qDp), 4)), iv_mul_int(iv_mul(Qrpp, qDpp), 6)),
                iv_add(iv_mul_int(iv_mul(Qrp, qDppp), 4), iv_mul(Qr, qD4)),
            ),
            qD,
        )
        F = iv_add(IV_NEG_ONE, iv_mul(u, Qr))
        Fp = iv_add(iv_neg(Qr), iv_mul(u, Qrp))
        Fpp = iv_add(iv_mul_int(Qrp, -2), iv_mul(u, Qrpp))
        Fppp = iv_add(iv_mul_int(Qrpp, -3), iv_mul(u, Qrppp))
        F4 = iv_add(iv_mul_int(Qrppp, -4), iv_mul(u, Qr4))

        g0 = iv_sqr(qD)
        g1 = iv_mul_int(iv_mul(qD, qDp), 2)
        g2 = iv_mul_int(iv_add(iv_sqr(qDp), iv_mul(qD, qDpp)), 2)
        g3 = iv_mul_int(iv_add(iv_mul_int(iv_mul(qDp, qDpp), 3), iv_mul(qD, qDppp)), 2)
        g4 = iv_mul_int(iv_add(iv_add(iv_mul_int(iv_sqr(qDpp), 3), iv_mul_int(iv_mul(qDp, qDppp), 4)), iv_mul(qD, qD4)), 2)
        g5 = iv_mul_int(iv_add(iv_add(iv_mul_int(iv_mul(qDpp, qDppp), 10), iv_mul_int(iv_mul(qDp, qD4), 5)), iv_mul(qD, qD5)), 2)

        Hw0 = iv_div(rw_a[0], g0)
        Hw0p = iv_div(iv_sub(rw_a[1], iv_mul(Hw0, g1)), g0)
        Hw0pp = iv_div(iv_sub(iv_sub(rw_a[2], iv_mul_int(iv_mul(Hw0p, g1), 2)), iv_mul(Hw0, g2)), g0)
        Hw0ppp = iv_div(iv_sub(iv_sub(iv_sub(rw_a[3], iv_mul_int(iv_mul(Hw0pp, g1), 3)), iv_mul_int(iv_mul(Hw0p, g2), 3)), iv_mul(Hw0, g3)), g0)
        Hw0_4 = iv_div(
            iv_sub(
                iv_sub(iv_sub(rw_a[4], iv_mul_int(iv_mul(Hw0ppp, g1), 4)), iv_mul_int(iv_mul(Hw0pp, g2), 6)),
                iv_add(iv_mul_int(iv_mul(Hw0p, g3), 4), iv_mul(Hw0, g4)),
            ),
            g0,
        )
        Hw0_5 = iv_div(
            iv_sub(
                iv_sub(iv_sub(rw_a[5], iv_mul_int(iv_mul(Hw0_4, g1), 5)), iv_mul_int(iv_mul(Hw0ppp, g2), 10)),
                iv_add(iv_mul_int(iv_mul(Hw0pp, g3), 10), iv_add(iv_mul_int(iv_mul(Hw0p, g4), 5), iv_mul(Hw0, g5))),
            ),
            g0,
        )

        u2 = iv_sqr(u)
        w0 = iv_mul(u2, Hw0)
        w0_d1 = iv_add(iv_mul_int(iv_mul(u, Hw0), -2), iv_mul(u2, Hw0p))
        w0_d2 = iv_add(iv_sub(iv_mul_int(Hw0, 2), iv_mul_int(iv_mul(u, Hw0p), 4)), iv_mul(u2, Hw0pp))
        w0_d3 = iv_add(iv_sub(iv_mul_int(Hw0p, 6), iv_mul_int(iv_mul(u, Hw0pp), 6)), iv_mul(u2, Hw0ppp))
        w0_d4 = iv_add(iv_sub(iv_mul_int(Hw0pp, 12), iv_mul_int(iv_mul(u, Hw0ppp), 8)), iv_mul(u2, Hw0_4))
        w0_d5 = iv_add(iv_sub(iv_mul_int(Hw0ppp, 20), iv_mul_int(iv_mul(u, Hw0_4), 10)), iv_mul(u2, Hw0_5))

        K0 = iv_mul(Hw0, F)
        K0p = iv_add(iv_mul(Hw0p, F), iv_mul(Hw0, Fp))
        K0pp = iv_add(iv_add(iv_mul(Hw0pp, F), iv_mul_int(iv_mul(Hw0p, Fp), 2)), iv_mul(Hw0, Fpp))
        K0ppp = iv_add(iv_add(iv_mul(Hw0ppp, F), iv_mul_int(iv_mul(Hw0pp, Fp), 3)), iv_add(iv_mul_int(iv_mul(Hw0p, Fpp), 3), iv_mul(Hw0, Fppp)))
        K0_4 = iv_add(
            iv_add(iv_mul(Hw0_4, F), iv_mul_int(iv_mul(Hw0ppp, Fp), 4)),
            iv_add(iv_mul_int(iv_mul(Hw0pp, Fpp), 6), iv_add(iv_mul_int(iv_mul(Hw0p, Fppp), 4), iv_mul(Hw0, F4))),
        )

        u0_rad = iv_mul(u, K0)
        u0_rad_p = iv_add(iv_neg(K0), iv_mul(u, K0p))
        u0_rad_pp = iv_add(iv_mul_int(K0p, -2), iv_mul(u, K0pp))
        u0_rad_ppp = iv_add(iv_mul_int(K0pp, -3), iv_mul(u, K0ppp))
        u0_rad_4 = iv_add(iv_mul_int(K0ppp, -4), iv_mul(u, K0_4))

        F2 = iv_sqr(F)
        F2_1 = iv_mul_int(iv_mul(F, Fp), 2)
        F2_2 = iv_mul_int(iv_add(iv_sqr(Fp), iv_mul(F, Fpp)), 2)
        F2_3 = iv_mul_int(iv_add(iv_mul_int(iv_mul(Fp, Fpp), 3), iv_mul(F, Fppp)), 2)
        hf2 = iv_mul(Hw0, F2)
        hf2_p = iv_add(iv_mul(Hw0p, F2), iv_mul(Hw0, F2_1))
        hf2_pp = iv_add(iv_add(iv_mul(Hw0pp, F2), iv_mul_int(iv_mul(Hw0p, F2_1), 2)), iv_mul(Hw0, F2_2))
        hf2_ppp = iv_add(iv_add(iv_mul(Hw0ppp, F2), iv_mul_int(iv_mul(Hw0pp, F2_1), 3)), iv_add(iv_mul_int(iv_mul(Hw0p, F2_2), 3), iv_mul(Hw0, F2_3)))
        p2 = iv_sqr(p)
    else:
        tm_int = (t[0] + t[1]) >> 1
        Im: Iv = (tm_int, tm_int)
        dt = iv_sub(t, Im)
        dt2 = iv_sqr(dt)
        dt3 = iv_mul(dt2, dt)
        dt4 = iv_sqr(dt2)
        dt5 = iv_mul(dt4, dt)
        dt6 = iv_sqr(dt3)

        zDm = iv_mul(C.pi2, Im)
        Dm = [IV_ZERO] * 6
        for r in range(6):
            term = iv_int(2)
            for _ in range(r):
                term = iv_neg(iv_mul(term, C.pi2))
            fac_num = 1
            for i in range(1, r + 1):
                fac_num *= i
            fac_den = 1
            for i in range(1, 2 * r + 2):
                fac_den *= i
            term = iv_mul(term, iv_rat(fac_num, fac_den))
            acc = IV_ZERO
            for m in range(28):
                acc = iv_add(acc, term)
                term = iv_neg(iv_mul(iv_mul(term, zDm), iv_rat(m + r + 1, (m + 1) * (2 * m + 2 * r + 2) * (2 * m + 2 * r + 3))))
            Dm[r] = iv_add(acc, iv_sym(iv_abs_hi(term)))

        zD_hi = iv_mul(C.pi2, (t[1], t[1]))
        tD6 = iv_mul(iv_mul_int(iv_pow(C.pi2, 6), 2), iv_rat(720, 6227020800))
        sumD6 = IV_ZERO
        for m in range(28):
            sumD6 = iv_add(sumD6, tD6)
            tD6 = iv_mul(iv_mul(tD6, zD_hi), iv_rat(m + 7, (m + 1) * (2 * m + 14) * (2 * m + 15)))
        sumD6 = iv_add(sumD6, iv_mul_int(tD6, 2))
        D6_iv = iv_sym(sumD6[1])

        D5 = iv_add(Dm[5], iv_mul(D6_iv, dt))
        D4 = iv_add(iv_add(Dm[4], iv_mul(Dm[5], dt)), iv_div_int(iv_mul(D6_iv, dt2), 2))
        D3 = iv_add(iv_add(iv_add(Dm[3], iv_mul(Dm[4], dt)), iv_div_int(iv_mul(Dm[5], dt2), 2)), iv_div_int(iv_mul(D6_iv, dt3), 6))
        D2 = iv_add(
            iv_add(iv_add(Dm[2], iv_mul(Dm[3], dt)), iv_div_int(iv_mul(Dm[4], dt2), 2)),
            iv_add(iv_div_int(iv_mul(Dm[5], dt3), 6), iv_div_int(iv_mul(D6_iv, dt4), 24)),
        )
        D1 = iv_add(
            iv_add(iv_add(Dm[1], iv_mul(Dm[2], dt)), iv_div_int(iv_mul(Dm[3], dt2), 2)),
            iv_add(iv_div_int(iv_mul(Dm[4], dt3), 6), iv_add(iv_div_int(iv_mul(Dm[5], dt4), 24), iv_div_int(iv_mul(D6_iv, dt5), 120))),
        )
        D0 = iv_add(
            iv_add(iv_add(Dm[0], iv_mul(Dm[1], dt)), iv_div_int(iv_mul(Dm[2], dt2), 2)),
            iv_add(
                iv_add(iv_div_int(iv_mul(Dm[3], dt3), 6), iv_div_int(iv_mul(Dm[4], dt4), 24)),
                iv_add(iv_div_int(iv_mul(Dm[5], dt5), 120), iv_div_int(iv_mul(D6_iv, dt6), 720)),
            ),
        )

        zNm = iv_mul(C.j32_2, Im)
        pref = iv_div(iv_mul_int(C.j32, 4), C.gamma3)
        Nm = [IV_ZERO] * 6
        for r in range(6):
            term = iv_mul_int(pref, r + 1)
            for _ in range(r):
                term = iv_neg(iv_mul(term, C.j32_2))
            fac_num = 1
            for i in range(1, r + 1):
                fac_num *= i
            fac_den = 1
            for i in range(1, 2 * r + 4):
                fac_den *= i
            term = iv_mul(term, iv_rat(fac_num, fac_den))
            acc = IV_ZERO
            for m in range(32):
                acc = iv_add(acc, term)
                term = iv_neg(iv_mul(iv_mul(term, zNm), iv_rat(m + r + 2, (m + 1) * (2 * m + 2 * r + 4) * (2 * m + 2 * r + 5))))
            Nm[r] = iv_add(acc, iv_sym(iv_abs_hi(term)))

        zN_hi = iv_mul(C.j32_2, (t[1], t[1]))
        tN6 = iv_mul(iv_mul(iv_mul_int(pref, 7), iv_pow(C.j32_2, 6)), iv_rat(720, 1307674368000))
        sumN6 = IV_ZERO
        for m in range(32):
            sumN6 = iv_add(sumN6, tN6)
            tN6 = iv_mul(iv_mul(tN6, zN_hi), iv_rat(m + 8, (m + 1) * (2 * m + 16) * (2 * m + 17)))
        sumN6 = iv_add(sumN6, iv_mul_int(tN6, 2))
        N6_iv = iv_sym(sumN6[1])

        N5 = iv_add(Nm[5], iv_mul(N6_iv, dt))
        N4 = iv_add(iv_add(Nm[4], iv_mul(Nm[5], dt)), iv_div_int(iv_mul(N6_iv, dt2), 2))
        N3 = iv_add(iv_add(iv_add(Nm[3], iv_mul(Nm[4], dt)), iv_div_int(iv_mul(Nm[5], dt2), 2)), iv_div_int(iv_mul(N6_iv, dt3), 6))
        N2 = iv_add(
            iv_add(iv_add(Nm[2], iv_mul(Nm[3], dt)), iv_div_int(iv_mul(Nm[4], dt2), 2)),
            iv_add(iv_div_int(iv_mul(Nm[5], dt3), 6), iv_div_int(iv_mul(N6_iv, dt4), 24)),
        )
        N1 = iv_add(
            iv_add(iv_add(Nm[1], iv_mul(Nm[2], dt)), iv_div_int(iv_mul(Nm[3], dt2), 2)),
            iv_add(iv_div_int(iv_mul(Nm[4], dt3), 6), iv_add(iv_div_int(iv_mul(Nm[5], dt4), 24), iv_div_int(iv_mul(N6_iv, dt5), 120))),
        )
        N0 = iv_add(
            iv_add(iv_add(Nm[0], iv_mul(Nm[1], dt)), iv_div_int(iv_mul(Nm[2], dt2), 2)),
            iv_add(
                iv_add(iv_div_int(iv_mul(Nm[3], dt3), 6), iv_div_int(iv_mul(Nm[4], dt4), 24)),
                iv_add(iv_div_int(iv_mul(Nm[5], dt5), 120), iv_div_int(iv_mul(N6_iv, dt6), 720)),
            ),
        )

        p = iv_div(N0, D0)
        pd1 = iv_div(iv_sub(N1, iv_mul(p, D1)), D0)
        pd2 = iv_div(iv_sub(iv_sub(N2, iv_mul_int(iv_mul(pd1, D1), 2)), iv_mul(p, D2)), D0)
        pd3 = iv_div(iv_sub(iv_sub(iv_sub(N3, iv_mul_int(iv_mul(pd2, D1), 3)), iv_mul_int(iv_mul(pd1, D2), 3)), iv_mul(p, D3)), D0)
        pd4 = iv_div(
            iv_sub(
                iv_sub(iv_sub(N4, iv_mul_int(iv_mul(pd3, D1), 4)), iv_mul_int(iv_mul(pd2, D2), 6)),
                iv_add(iv_mul_int(iv_mul(pd1, D3), 4), iv_mul(p, D4)),
            ),
            D0,
        )
        pd5 = iv_div(
            iv_sub(
                iv_sub(iv_sub(N5, iv_mul_int(iv_mul(pd4, D1), 5)), iv_mul_int(iv_mul(pd3, D2), 10)),
                iv_add(iv_mul_int(iv_mul(pd2, D3), 10), iv_add(iv_mul_int(iv_mul(pd1, D4), 5), iv_mul(p, D5))),
            ),
            D0,
        )

        Rd = iv_div(D1, D0)
        Rdp = iv_div(iv_sub(D2, iv_mul(Rd, D1)), D0)
        Rdpp = iv_div(iv_sub(iv_sub(D3, iv_mul_int(iv_mul(Rdp, D1), 2)), iv_mul(Rd, D2)), D0)
        Rdppp = iv_div(iv_sub(iv_sub(iv_sub(D4, iv_mul_int(iv_mul(Rdpp, D1), 3)), iv_mul_int(iv_mul(Rdp, D2), 3)), iv_mul(Rd, D3)), D0)
        Rd4 = iv_div(
            iv_sub(
                iv_sub(iv_sub(D5, iv_mul_int(iv_mul(Rdppp, D1), 4)), iv_mul_int(iv_mul(Rdpp, D2), 6)),
                iv_add(iv_mul_int(iv_mul(Rdp, D3), 4), iv_mul(Rd, D4)),
            ),
            D0,
        )

        F = iv_mul(u, Rd)
        Fp = iv_add(iv_neg(Rd), iv_mul(u, Rdp))
        Fpp = iv_add(iv_mul_int(Rdp, -2), iv_mul(u, Rdpp))
        Fppp = iv_add(iv_mul_int(Rdpp, -3), iv_mul(u, Rdppp))

        p2 = iv_sqr(p)
        p2_1 = iv_mul_int(iv_mul(p, pd1), 2)
        p2_2 = iv_mul_int(iv_add(iv_sqr(pd1), iv_mul(p, pd2)), 2)
        p2_3 = iv_mul_int(iv_add(iv_mul_int(iv_mul(pd1, pd2), 3), iv_mul(p, pd3)), 2)
        p2_4 = iv_mul_int(iv_add(iv_add(iv_mul_int(iv_sqr(pd2), 3), iv_mul_int(iv_mul(pd1, pd3), 4)), iv_mul(p, pd4)), 2)
        p2_5 = iv_mul_int(iv_add(iv_add(iv_mul_int(iv_mul(pd2, pd3), 10), iv_mul_int(iv_mul(pd1, pd4), 5)), iv_mul(p, pd5)), 2)
        w0 = iv_sub(IV_ONE, iv_mul(t, p2))
        w0_d1 = iv_neg(iv_add(p2, iv_mul(t, p2_1)))
        w0_d2 = iv_neg(iv_add(iv_mul_int(p2_1, 2), iv_mul(t, p2_2)))
        w0_d3 = iv_neg(iv_add(iv_mul_int(p2_2, 3), iv_mul(t, p2_3)))
        w0_d4 = iv_neg(iv_add(iv_mul_int(p2_3, 4), iv_mul(t, p2_4)))
        w0_d5 = iv_neg(iv_add(iv_mul_int(p2_4, 5), iv_mul(t, p2_5)))

        u2 = iv_sqr(u)
        Hw0 = iv_div(w0, u2)
        Hw0p = iv_div(iv_add(w0_d1, iv_mul_int(iv_mul(u, Hw0), 2)), u2)
        Hw0pp = iv_div(iv_sub(iv_add(w0_d2, iv_mul_int(iv_mul(u, Hw0p), 4)), iv_mul_int(Hw0, 2)), u2)

        K0 = iv_mul(Hw0, F)
        K0p = iv_add(iv_mul(Hw0p, F), iv_mul(Hw0, Fp))
        K0pp = iv_add(iv_add(iv_mul(Hw0pp, F), iv_mul_int(iv_mul(Hw0p, Fp), 2)), iv_mul(Hw0, Fpp))

        u0_rad = iv_mul(w0, Rd)
        u0_rad_p = iv_add(iv_mul(w0_d1, Rd), iv_mul(w0, Rdp))
        u0_rad_pp = iv_add(iv_add(iv_mul(w0_d2, Rd), iv_mul_int(iv_mul(w0_d1, Rdp), 2)), iv_mul(w0, Rdpp))
        u0_rad_ppp = iv_add(iv_add(iv_mul(w0_d3, Rd), iv_mul_int(iv_mul(w0_d2, Rdp), 3)), iv_add(iv_mul_int(iv_mul(w0_d1, Rdpp), 3), iv_mul(w0, Rdppp)))
        u0_rad_4 = iv_add(
            iv_add(iv_mul(w0_d4, Rd), iv_mul_int(iv_mul(w0_d3, Rdp), 4)),
            iv_add(iv_mul_int(iv_mul(w0_d2, Rdpp), 6), iv_add(iv_mul_int(iv_mul(w0_d1, Rdppp), 4), iv_mul(w0, Rd4))),
        )

        Rd2 = iv_sqr(Rd)
        Rd2_1 = iv_mul_int(iv_mul(Rd, Rdp), 2)
        Rd2_2 = iv_mul_int(iv_add(iv_sqr(Rdp), iv_mul(Rd, Rdpp)), 2)
        Rd2_3 = iv_mul_int(iv_add(iv_mul_int(iv_mul(Rdp, Rdpp), 3), iv_mul(Rd, Rdppp)), 2)
        hf2 = iv_mul(w0, Rd2)
        hf2_p = iv_add(iv_mul(w0_d1, Rd2), iv_mul(w0, Rd2_1))
        hf2_pp = iv_add(iv_add(iv_mul(w0_d2, Rd2), iv_mul_int(iv_mul(w0_d1, Rd2_1), 2)), iv_mul(w0, Rd2_2))
        hf2_ppp = iv_add(iv_add(iv_mul(w0_d3, Rd2), iv_mul_int(iv_mul(w0_d2, Rd2_1), 3)), iv_add(iv_mul_int(iv_mul(w0_d1, Rd2_2), 3), iv_mul(w0, Rd2_3)))

    h_an = iv_add(p, iv_mul(t, pd1))
    h_an_p = iv_add(iv_mul_int(pd1, 2), iv_mul(t, pd2))
    h_an_pp = iv_add(iv_mul_int(pd2, 3), iv_mul(t, pd3))
    h_an_ppp = iv_add(iv_mul_int(pd3, 4), iv_mul(t, pd4))

    S0 = iv_sub(
        iv_add(iv_add(iv_mul_int(w0_d2, 2), iv_mul_int(u0_rad_p, 4)), iv_add(iv_mul_int(hf2, 4), iv_mul_int(iv_mul(pd1, h_an), 4))),
        iv_mul(C.Delta3, p2),
    )
    S0p = iv_sub(
        iv_add(
            iv_add(iv_mul_int(w0_d3, 2), iv_mul_int(u0_rad_pp, 4)),
            iv_add(iv_mul_int(hf2_p, 4), iv_mul_int(iv_add(iv_mul(pd2, h_an), iv_mul(pd1, h_an_p)), 4)),
        ),
        iv_mul_int(iv_mul(C.Delta3, iv_mul(p, pd1)), 2),
    )
    S0pp = iv_sub(
        iv_add(
            iv_add(iv_mul_int(w0_d4, 2), iv_mul_int(u0_rad_ppp, 4)),
            iv_add(iv_mul_int(hf2_pp, 4), iv_mul_int(iv_add(iv_add(iv_mul(pd3, h_an), iv_mul_int(iv_mul(pd2, h_an_p), 2)), iv_mul(pd1, h_an_pp)), 4)),
        ),
        iv_mul_int(iv_mul(C.Delta3, iv_add(iv_sqr(pd1), iv_mul(p, pd2))), 2),
    )
    S0ppp = iv_sub(
        iv_add(
            iv_add(iv_mul_int(w0_d5, 2), iv_mul_int(u0_rad_4, 4)),
            iv_add(
                iv_mul_int(hf2_ppp, 4),
                iv_mul_int(
                    iv_add(
                        iv_add(iv_mul(pd4, h_an), iv_mul_int(iv_mul(pd3, h_an_p), 3)),
                        iv_add(iv_mul_int(iv_mul(pd2, h_an_pp), 3), iv_mul(pd1, h_an_ppp)),
                    ),
                    4,
                ),
            ),
        ),
        iv_mul_int(iv_mul(C.Delta3, iv_add(iv_mul_int(iv_mul(pd1, pd2), 3), iv_mul(p, pd3))), 2),
    )

    B0 = iv_div_int(iv_sub(iv_add(iv_sub(S0, iv_mul(iv_rat(5, 2), u)), t), iv_mul_int(iv_mul(t, F), 2)), 3)
    B0p = iv_div_int(iv_sub(iv_sub(iv_add(S0p, iv_rat(7, 2)), iv_mul_int(F, 2)), iv_mul_int(iv_mul(t, Fp), 2)), 3)
    B0pp = iv_div_int(iv_sub(iv_sub(S0pp, iv_mul_int(Fp, 4)), iv_mul_int(iv_mul(t, Fpp), 2)), 3)
    B0ppp = iv_div_int(iv_sub(iv_sub(S0ppp, iv_mul_int(Fpp, 6)), iv_mul_int(iv_mul(t, Fppp), 2)), 3)

    return {
        "p": p, "pd1": pd1, "pd2": pd2, "pd3": pd3,
        "F": F, "Fp": Fp, "Fpp": Fpp, "Fppp": Fppp,
        "Hw0": Hw0, "Hw0p": Hw0p, "Hw0pp": Hw0pp,
        "K0": K0, "K0p": K0p, "K0pp": K0pp,
        "w0": w0, "w0_d1": w0_d1, "w0_d2": w0_d2, "w0_d3": w0_d3, "w0_d4": w0_d4,
        "u0_rad": u0_rad, "u0_rad_p": u0_rad_p, "u0_rad_pp": u0_rad_pp, "u0_rad_ppp": u0_rad_ppp,
        "B0": B0, "B0p": B0p, "B0pp": B0pp, "B0ppp": B0ppp,
    }


_RADIAL_CACHE: Dict[Tuple[int, int], Dict[str, object]] = {}


def eval_radial_taylor1(C: Constants3D, ta_int: int, tb_int: int) -> Dict[str, object]:
    key = (ta_int, tb_int)
    cached = _RADIAL_CACHE.get(key)
    if cached is not None:
        return cached
    tm_int = (ta_int + tb_int) >> 1
    It: Iv = (ta_int, tb_int)
    Im: Iv = (tm_int, tm_int)
    dt = iv_sub(It, Im)
    dt2 = iv_sqr(dt)
    Rm = eval_radial_raw(C, Im)
    RI = eval_radial_raw(C, It)

    def t2_e(fm: Iv, dfm: Iv, d2fI: Iv) -> Iv:
        return iv_add(iv_add(fm, iv_mul(dfm, dt)), iv_div_int(iv_mul(d2fI, dt2), 2))

    def t1_e(fm: Iv, dfI: Iv) -> Iv:
        return iv_add(fm, iv_mul(dfI, dt))

    p_e = t2_e(Rm["p"], Rm["pd1"], RI["pd2"])
    pd1_e = t2_e(Rm["pd1"], Rm["pd2"], RI["pd3"])
    F_e = t2_e(Rm["F"], Rm["Fp"], RI["Fpp"])
    Fp_e = t2_e(Rm["Fp"], Rm["Fpp"], RI["Fppp"])
    Hw0_e = t2_e(Rm["Hw0"], Rm["Hw0p"], RI["Hw0pp"])
    K0_e = t2_e(Rm["K0"], Rm["K0p"], RI["K0pp"])
    w0_e = t2_e(Rm["w0"], Rm["w0_d1"], RI["w0_d2"])
    w0_d1_e = t2_e(Rm["w0_d1"], Rm["w0_d2"], RI["w0_d3"])
    w0_d2_e = t2_e(Rm["w0_d2"], Rm["w0_d3"], RI["w0_d4"])
    u0_e = t2_e(Rm["u0_rad"], Rm["u0_rad_p"], RI["u0_rad_pp"])
    u0_p_e = t2_e(Rm["u0_rad_p"], Rm["u0_rad_pp"], RI["u0_rad_ppp"])
    B0_e = t2_e(Rm["B0"], Rm["B0p"], RI["B0pp"])
    B0p_e = t2_e(Rm["B0p"], Rm["B0pp"], RI["B0ppp"])

    u_iv = iv_sub(IV_ONE, It)
    out: Dict[str, object] = {
        "t": It,
        "tm": Im,
        "u": u_iv,
        "dt": dt,
        "Hw0": Hw0_e,
        "jt": (Im, IV_ONE, It, IV_ONE, IV_ZERO),
        "ju": (iv_sub(IV_ONE, Im), IV_NEG_ONE, u_iv, IV_NEG_ONE, IV_ZERO),
        "jp": (Rm["p"], Rm["pd1"], p_e, pd1_e, RI["pd2"]),
        "jpd1": (Rm["pd1"], Rm["pd2"], pd1_e, t1_e(Rm["pd2"], RI["pd3"]), RI["pd3"]),
        "jF": (Rm["F"], Rm["Fp"], F_e, Fp_e, RI["Fpp"]),
        "jFp": (Rm["Fp"], Rm["Fpp"], Fp_e, t1_e(Rm["Fpp"], RI["Fppp"]), RI["Fppp"]),
        "jHw0": (Rm["Hw0"], Rm["Hw0p"], Hw0_e, t1_e(Rm["Hw0p"], RI["Hw0pp"]), RI["Hw0pp"]),
        "jK0": (Rm["K0"], Rm["K0p"], K0_e, t1_e(Rm["K0p"], RI["K0pp"]), RI["K0pp"]),
        "jw0": (Rm["w0"], Rm["w0_d1"], w0_e, w0_d1_e, RI["w0_d2"]),
        "jw0_d1": (Rm["w0_d1"], Rm["w0_d2"], w0_d1_e, w0_d2_e, RI["w0_d3"]),
        "jw0_d2": (Rm["w0_d2"], Rm["w0_d3"], w0_d2_e, t1_e(Rm["w0_d3"], RI["w0_d4"]), RI["w0_d4"]),
        "ju0_rad": (Rm["u0_rad"], Rm["u0_rad_p"], u0_e, u0_p_e, RI["u0_rad_pp"]),
        "ju0_rad_p": (Rm["u0_rad_p"], Rm["u0_rad_pp"], u0_p_e, t1_e(Rm["u0_rad_pp"], RI["u0_rad_ppp"]), RI["u0_rad_ppp"]),
        "jB0": (Rm["B0"], Rm["B0p"], B0_e, B0p_e, RI["B0pp"]),
        "jB0p": (Rm["B0p"], Rm["B0pp"], B0p_e, t1_e(Rm["B0pp"], RI["B0ppp"]), RI["B0ppp"]),
    }
    _RADIAL_CACHE[key] = out
    return out


# ============================================================================
# Pre-Indexed Homogeneous Barycentric Polynomials & NVB Bernstein Tables on Delta_2
# ============================================================================
MAX_D2_DEG = 12
N_COEFFS_D2 = [(d + 1) * (d + 2) // 2 for d in range(MAX_D2_DEG + 1)]
FACT = [1] * 16
for _i in range(1, 16):
    FACT[_i] = FACT[_i - 1] * _i


def idx_d2(d: int, i: int, j: int) -> int:
    return (i * (2 * d + 3 - i)) // 2 + j


# Precompute elevation step tables, multiplication tables, Bernstein multipliers, and NVB permutation!
ELEV1_TRIPS: List[List[Tuple[int, int, int, int]]] = [[] for _ in range(MAX_D2_DEG)]
for _d in range(MAX_D2_DEG):
    for _i in range(_d + 1):
        for _j in range(_d - _i + 1):
            ELEV1_TRIPS[_d].append(
                (idx_d2(_d, _i, _j), idx_d2(_d + 1, _i + 1, _j), idx_d2(_d + 1, _i, _j + 1), idx_d2(_d + 1, _i, _j))
            )

MUL_TRIPS: Dict[Tuple[int, int], List[Tuple[int, int, int]]] = {}
for _dA in range(MAX_D2_DEG + 1):
    for _dB in range(MAX_D2_DEG + 1 - _dA):
        _dC = _dA + _dB
        _lst: List[Tuple[int, int, int]] = []
        for _i1 in range(_dA + 1):
            for _j1 in range(_dA - _i1 + 1):
                _idA = idx_d2(_dA, _i1, _j1)
                for _i2 in range(_dB + 1):
                    for _j2 in range(_dB - _i2 + 1):
                        _lst.append((_idA, idx_d2(_dB, _i2, _j2), idx_d2(_dC, _i1 + _i2, _j1 + _j2)))
        MUL_TRIPS[(_dA, _dB)] = _lst

BERN_MULTS: List[List[int]] = [[] for _ in range(MAX_D2_DEG + 1)]
CORNER_IDS: List[Tuple[int, int, int]] = [(0, 0, 0)] * (MAX_D2_DEG + 1)
NVB_PERM_L: List[List[int]] = [[] for _ in range(MAX_D2_DEG + 1)]
NVB_PERM_R: List[List[int]] = [[] for _ in range(MAX_D2_DEG + 1)]
EDGE01_ROWS: List[List[List[int]]] = [[] for _ in range(MAX_D2_DEG + 1)]

for _d in range(MAX_D2_DEG + 1):
    _sz = N_COEFFS_D2[_d]
    _bm = [1] * _sz
    _pl = [0] * _sz
    _pr = [0] * _sz
    for _i in range(_d + 1):
        for _j in range(_d - _i + 1):
            _k = _d - _i - _j
            _id = idx_d2(_d, _i, _j)
            _bm[_id] = FACT[_d] // (FACT[_i] * FACT[_j] * FACT[_k])
            _pl[idx_d2(_d, _k, _i)] = _id
            _pr[idx_d2(_d, _j, _k)] = _id
    BERN_MULTS[_d] = _bm
    CORNER_IDS[_d] = (idx_d2(_d, _d, 0), idx_d2(_d, 0, _d), idx_d2(_d, 0, 0))
    NVB_PERM_L[_d] = _pl
    NVB_PERM_R[_d] = _pr
    _rows: List[List[int]] = []
    for _k in range(_d + 1):
        _m = _d - _k
        _rows.append([idx_d2(_d, _m - _j, _j) for _j in range(_m + 1)])
    EDGE01_ROWS[_d] = _rows


# Precompute loop-free integer DAGs for newest-vertex bisection (NVB) on Delta_2
NVB_DAG: Dict[int, Tuple[Tuple[Tuple[int, int], ...], Tuple[int, ...], Tuple[int, ...]]] = {}
for _d in range(1, MAX_D2_DEG + 1):
    _sz = N_COEFFS_D2[_d]
    _ops: List[Tuple[int, int]] = []
    _bl_idx = [0] * _sz
    _br_idx = [0] * _sz
    _nxt_id = _sz
    for _k in range(_d + 1):
        _m = _d - _k
        _r_ids = EDGE01_ROWS[_d][_k]
        _cur = list(_r_ids)
        _bl_idx[_r_ids[0]] = _cur[0]
        _br_idx[_r_ids[_m]] = _cur[_m]
        for _step in range(1, _m + 1):
            _nxt: List[int] = []
            for _j in range(_m - _step + 1):
                _ops.append((_cur[_j], _cur[_j + 1]))
                _nxt.append(_nxt_id)
                _nxt_id += 1
            _cur = _nxt
            _bl_idx[_r_ids[_step]] = _cur[0]
            _br_idx[_r_ids[_m - _step]] = _cur[_m - _step]
    _pl = NVB_PERM_L[_d]
    _pr = NVB_PERM_R[_d]
    NVB_DAG[_d] = (
        tuple(_ops),
        tuple(_bl_idx[_pl[_i]] for _i in range(_sz)),
        tuple(_br_idx[_pr[_i]] for _i in range(_sz)),
    )


def split_nvb_lo(d: int, B: List[int]) -> Tuple[List[int], List[int]]:
    ops, out_l, out_r = NVB_DAG[d]
    buf = list(B)
    ap = buf.append
    for a, b in ops:
        ap((buf[a] + buf[b]) >> 1)
    return ([buf[i] for i in out_l], [buf[i] for i in out_r])


def certify_bernstein_pos_lo(d: int, B: List[int], max_splits: int) -> bool:
    if min(B) > 0:
        return True
    c0, c1, c2 = CORNER_IDS[d]
    if B[c0] <= 0 or B[c1] <= 0 or B[c2] <= 0:
        return False
    if max_splits <= 0:
        return False
    BL, BR = split_nvb_lo(d, B)
    if BL[c2] <= 0:
        return False
    return certify_bernstein_pos_lo(d, BL, max_splits - 1) and certify_bernstein_pos_lo(d, BR, max_splits - 1)


def piv_elevate(d: int, cur: List[Iv], target_d: int) -> List[Iv]:
    while d < target_d:
        nxt = [IV_ZERO] * N_COEFFS_D2[d + 1]
        for s_id, d1, d2, d3 in ELEV1_TRIPS[d]:
            v = cur[s_id]
            if v != IV_ZERO:
                nxt[d1] = iv_add(nxt[d1], v)
                nxt[d2] = iv_add(nxt[d2], v)
                nxt[d3] = iv_add(nxt[d3], v)
        cur = nxt
        d += 1
    return cur


# ============================================================================
# Symbolic Scalar-Channel Precompiler (Separates Static Simplex Algebra from 1D Slices)
# ============================================================================
Sym = Dict[int, Iv]
PolySym = Tuple[int, List[Sym]]
FastRow = Tuple[bool, Optional[Callable[[List[int]], Tuple[int, ...]]], Tuple[int, ...], Optional[Callable[[List[int]], Tuple[int, ...]]], Tuple[int, ...]]
CompiledRow = FastRow


class SymProg:
    """Tracks distinct monomial products of 1D scalar Jet1(t) primitives."""

    __slots__ = ("monos", "mono_to_id", "ops", "mul_cache")

    def __init__(self, n_prims: int) -> None:
        self.monos: List[Tuple[int, ...]] = [()] + [(i,) for i in range(1, n_prims + 1)]
        self.mono_to_id: Dict[Tuple[int, ...], int] = {m: i for i, m in enumerate(self.monos)}
        self.ops: List[Tuple[int, int, int]] = []
        self.mul_cache: Dict[Tuple[int, int], int] = {}

    def mul_id(self, i1: int, i2: int) -> int:
        if i1 == 0:
            return i2
        if i2 == 0:
            return i1
        if i1 > i2:
            i1, i2 = i2, i1
        c = self.mul_cache.get((i1, i2))
        if c is not None:
            return c
        m = tuple(sorted(self.monos[i1] + self.monos[i2]))
        nid = self.mono_to_id.get(m)
        if nid is None:
            nid = len(self.monos)
            self.monos.append(m)
            self.mono_to_id[m] = nid
            self.ops.append((nid, i1, i2))
        self.mul_cache[(i1, i2)] = nid
        return nid

    def eval_j1(self, prims: Sequence[Jet1]) -> List[Jet1]:
        vals: List[Jet1] = [J1_ONE] + list(prims) + [J1_ZERO] * len(self.ops)
        for nid, i1, i2 in self.ops:
            vals[nid] = j1_sqr(vals[i1]) if i1 == i2 else j1_mul(vals[i1], vals[i2])
        return vals


def s_const(iv: Iv) -> Sym:
    return {} if iv == IV_ZERO else {0: iv}


def s_var(nid: int) -> Sym:
    return {nid: IV_ONE}


def s_add(a: Sym, b: Sym) -> Sym:
    if not a:
        return dict(b)
    if not b:
        return dict(a)
    out = dict(a)
    for k, v in b.items():
        cur = out.get(k)
        if cur is not None:
            s = (cur[0] + v[0], cur[1] + v[1])
            if s == IV_ZERO:
                del out[k]
            else:
                out[k] = s
        else:
            out[k] = v
    return out


def s_neg(a: Sym) -> Sym:
    return {k: (-v[1], -v[0]) for k, v in a.items()}


def s_sub(a: Sym, b: Sym) -> Sym:
    return s_add(a, s_neg(b))


def s_scale_iv(s: Iv, a: Sym) -> Sym:
    if s == IV_ZERO or not a:
        return {}
    return {k: iv_mul(s, v) for k, v in a.items()}


def s_scale_int(n: int, a: Sym) -> Sym:
    if n == 0 or not a:
        return {}
    return {k: iv_mul_int(v, n) for k, v in a.items()}


def s_mul(prog: SymProg, a: Sym, b: Sym) -> Sym:
    if not a or not b:
        return {}
    out: Dict[int, Iv] = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            nk = prog.mul_id(k1, k2)
            p = iv_mul(v1, v2)
            cur = out.get(nk)
            if cur is not None:
                s = (cur[0] + p[0], cur[1] + p[1])
                if s == IV_ZERO:
                    del out[nk]
                else:
                    out[nk] = s
            else:
                out[nk] = p
    return out


def ps_zero(d: int) -> PolySym:
    return (d, [{} for _ in range(N_COEFFS_D2[d])])


def ps_const(s: Sym) -> PolySym:
    return (0, [dict(s)])


def ps_coord(axis: int, scale: Sym) -> PolySym:
    c: List[Sym] = [{}, {}, {}]
    if axis == 0:
        c[idx_d2(1, 1, 0)] = dict(scale)
    elif axis == 1:
        c[idx_d2(1, 0, 1)] = dict(scale)
    else:
        c[idx_d2(1, 0, 0)] = dict(scale)
    return (1, c)


def ps_elevate(P: PolySym, target_d: int) -> PolySym:
    d, cur = P
    while d < target_d:
        nxt: List[Sym] = [{} for _ in range(N_COEFFS_D2[d + 1])]
        for s_id, d1, d2, d3 in ELEV1_TRIPS[d]:
            v = cur[s_id]
            if v:
                nxt[d1] = s_add(nxt[d1], v)
                nxt[d2] = s_add(nxt[d2], v)
                nxt[d3] = s_add(nxt[d3], v)
        cur = nxt
        d += 1
    return (d, cur)


def ps_add(A: PolySym, B: PolySym) -> PolySym:
    d = A[0] if A[0] >= B[0] else B[0]
    ac = ps_elevate(A, d)[1]
    bc = ps_elevate(B, d)[1]
    return (d, [s_add(ac[m], bc[m]) for m in range(N_COEFFS_D2[d])])


def ps_sub(A: PolySym, B: PolySym) -> PolySym:
    d = A[0] if A[0] >= B[0] else B[0]
    ac = ps_elevate(A, d)[1]
    bc = ps_elevate(B, d)[1]
    return (d, [s_sub(ac[m], bc[m]) for m in range(N_COEFFS_D2[d])])


def ps_neg(A: PolySym) -> PolySym:
    return (A[0], [s_neg(v) for v in A[1]])


def ps_scale_s(prog: SymProg, s: Sym, A: PolySym) -> PolySym:
    if not s:
        return ps_zero(A[0])
    return (A[0], [s_mul(prog, s, v) for v in A[1]])


def ps_scale_iv(s: Iv, A: PolySym) -> PolySym:
    if s == IV_ZERO:
        return ps_zero(A[0])
    return (A[0], [s_scale_iv(s, v) for v in A[1]])


def ps_scale_int(n: int, A: PolySym) -> PolySym:
    if n == 0:
        return ps_zero(A[0])
    return (A[0], [s_scale_int(n, v) for v in A[1]])


def ps_mul(prog: SymProg, A: PolySym, B: PolySym) -> PolySym:
    dA, ac = A
    dB, bc = B
    dC = dA + dB
    out: List[Sym] = [{} for _ in range(N_COEFFS_D2[dC])]
    for idA, idB, idC in MUL_TRIPS[(dA, dB)]:
        va = ac[idA]
        if not va:
            continue
        vb = bc[idB]
        if not vb:
            continue
        out[idC] = s_add(out[idC], s_mul(prog, va, vb))
    return (dC, out)


def _make_slot_getter(idxs: Sequence[int]) -> Optional[Callable[[List[int]], Tuple[int, ...]]]:
    n = len(idxs)
    if n == 0:
        return None
    if n == 1:
        i0 = idxs[0]
        return lambda arr: (arr[i0],)
    return itemgetter(*idxs)


def _compile_fast_row(items: Sequence[Tuple[int, Iv]], is_corner: bool) -> FastRow:
    idx_lo: List[int] = []
    c_lo: List[int] = []
    idx_hi: List[int] = []
    c_hi: List[int] = []
    for nid, (c0, c1) in items:
        b = nid << 2
        if c0 >= 0:
            idx_lo.extend((b, b + 1))
            c_lo.extend((c0, c1))
            idx_hi.extend((b + 2, b + 3))
            c_hi.extend((c1, c0))
        elif c1 <= 0:
            idx_lo.extend((b + 2, b + 3))
            c_lo.extend((c0, c1))
            idx_hi.extend((b, b + 1))
            c_hi.extend((c1, c0))
        else:
            # c0 < 0 < c1 (e.g. ~1-ULP near-zero cancelled static coefficient):
            # Since slot1 = min(x0, 0) <= 0 and slot2 = max(x1, 0) >= 0,
            # c1 * slot1 + c0 * slot2 <= min_{c in [c0,c1], x in [x0,x1]} c * x
            # and c1 * slot2 + c0 * slot1 >= max_{c in [c0,c1], x in [x0,x1]} c * x.
            idx_lo.extend((b + 1, b + 2))
            c_lo.extend((c1, c0))
            idx_hi.extend((b + 2, b + 1))
            c_hi.extend((c1, c0))
    return (is_corner, _make_slot_getter(idx_lo), tuple(c_lo), _make_slot_getter(idx_hi), tuple(c_hi))


def _unpack_4slots(vals: Sequence[Jet1], field_idx: int) -> List[int]:
    out = [0] * (len(vals) << 2)
    for i, v in enumerate(vals):
        x0, x1 = v[field_idx]
        b = i << 2
        if x0 >= 0:
            out[b] = x0
        else:
            out[b + 1] = x0
        if x1 >= 0:
            out[b + 2] = x1
        else:
            out[b + 3] = x1
    return out


def _eval_fast_row_lo(
    frow: FastRow,
    um: List[int],
    udm: List[int],
    uI: List[int],
    ud2: List[int],
    dt_c: Iv,
    dt2_0: int,
    dt2_1: int,
    label: str,
    check_refute: bool,
) -> int:
    is_corner, g_lo, c_lo, g_hi, c_hi = frow
    if g_lo is None or g_hi is None:
        if check_refute and is_corner:
            fail(f"{label}: refuted at corner")
        return 0
    sm0 = sum(map(mul, c_lo, g_lo(um))) >> PREC
    sdm0 = sum(map(mul, c_lo, g_lo(udm))) >> PREC
    sdm1 = -((-sum(map(mul, c_hi, g_hi(udm)))) >> PREC)
    sI0 = sum(map(mul, c_lo, g_lo(uI))) >> PREC
    sd20 = sum(map(mul, c_lo, g_lo(ud2))) >> PREC
    p1 = iv_mul((sdm0, sdm1), dt_c)
    p2_0 = ((sd20 * dt2_0) >> PREC) if sd20 >= 0 else ((sd20 * dt2_1) >> PREC)
    t2_0 = sm0 + p1[0] + p2_0
    lo = sI0 if sI0 >= t2_0 else t2_0
    if check_refute and is_corner:
        sm1 = -((-sum(map(mul, c_hi, g_hi(um)))) >> PREC)
        sI1 = -((-sum(map(mul, c_hi, g_hi(uI)))) >> PREC)
        sd21 = -((-sum(map(mul, c_hi, g_hi(ud2)))) >> PREC)
        p2_1 = -((-(sd21 * dt2_1)) >> PREC) if sd21 >= 0 else -((-(sd21 * dt2_0)) >> PREC)
        t2_1 = sm1 + p1[1] + p2_1
        hi = sI1 if sI1 <= t2_1 else t2_1
        if hi <= 0:
            fail(f"{label}: refuted at corner")
    return lo


def compile_bern_d2(P: PolySym) -> Tuple[int, List[CompiledRow]]:
    d, ac = P
    bm = BERN_MULTS[d]
    corners = set(CORNER_IDS[d])
    rows: List[CompiledRow] = []
    for m in range(N_COEFFS_D2[d]):
        div_m = bm[m]
        items = [(nid, iv_div_int(iv, div_m)) for nid, iv in ac[m].items()]
        rows.append(_compile_fast_row(items, m in corners))
    return (d, rows)


def eval_compiled_bern_d2_lo(
    d: int,
    rows: Sequence[CompiledRow],
    vals: Sequence[Jet1],
    dt_c: Iv,
    label: str,
    check_refute: bool = True,
) -> List[int]:
    _ = d
    dt2_0, dt2_1 = iv_div_int(iv_sqr(dt_c), 2)
    um = _unpack_4slots(vals, 0)
    udm = _unpack_4slots(vals, 1)
    uI = _unpack_4slots(vals, 2)
    ud2 = _unpack_4slots(vals, 4)
    return [_eval_fast_row_lo(frow, um, udm, uI, ud2, dt_c, dt2_0, dt2_1, label, check_refute) for frow in rows]


# ============================================================================
# Monomial Enumeration & Exact Integer Bernstein-to-Monomial Matrix
# ============================================================================
def enum_mons_3d(deg: int) -> List[Tuple[int, int, int]]:
    out: List[Tuple[int, int, int]] = []
    for d in range(deg + 1):
        for a in range(d, -1, -1):
            for b in range(d - a, -1, -1):
                out.append((a, b, d - a - b))
    return out


MONS3 = enum_mons_3d(3)


def build_T_BM_int(deg: int) -> List[List[int]]:
    mons = enum_mons_3d(deg)
    mon_idx = {m: i for i, m in enumerate(mons)}
    berns: List[Tuple[int, int, int, int]] = []
    for d0 in range(deg, -1, -1):
        for d1 in range(deg - d0, -1, -1):
            for d2 in range(deg - d0 - d1, -1, -1):
                berns.append((d0, d1, d2, deg - d0 - d1 - d2))
    T = [[0] * len(berns) for _ in range(len(mons))]
    for col, (d0, d1, d2, d3) in enumerate(berns):
        md = FACT[deg] // (FACT[d0] * FACT[d1] * FACT[d2] * FACT[d3])
        for j1 in range(d0 + 1):
            for j2 in range(d0 - j1 + 1):
                for j3 in range(d0 - j1 - j2 + 1):
                    j0 = d0 - j1 - j2 - j3
                    mj = FACT[d0] // (FACT[j0] * FACT[j1] * FACT[j2] * FACT[j3])
                    sgn = -1 if ((j1 + j2 + j3) & 1) == 1 else 1
                    T[mon_idx[(d1 + j1, d2 + j2, d3 + j3)]][col] += sgn * md * mj
    return T


# ============================================================================
# 1. Regime I Continuum Verification via Precompiled PolyHTUSym + Tensor-Bernstein
# ============================================================================
THRESH_NEAR1 = ONE_SHIFT - (ONE_SHIFT >> 12)  # exact 1 - 1/4096
BINOM8 = [[0] * 8 for _ in range(8)]
for _n in range(8):
    BINOM8[_n][0] = BINOM8[_n][_n] = 1
    for _k in range(1, _n):
        BINOM8[_n][_k] = BINOM8[_n - 1][_k - 1] + BINOM8[_n - 1][_k]


def eval_poly4_j1(c: Sequence[Iv], t: Jet1) -> Tuple[Jet1, Jet1, Jet1, Jet1]:
    t2 = j1_sqr(t)
    t3 = j1_mul(t2, t)
    t4 = j1_sqr(t2)
    p = j1_add(
        j1_add(j1_const(c[0]), j1_scale(c[1], t)),
        j1_add(j1_scale(c[2], t2), j1_add(j1_scale(c[3], t3), j1_scale(c[4], t4))),
    )
    dp = j1_add(
        j1_add(j1_const(c[1]), j1_scale_int(2, j1_scale(c[2], t))),
        j1_add(j1_scale_int(3, j1_scale(c[3], t2)), j1_scale_int(4, j1_scale(c[4], t3))),
    )
    d2p = j1_add(
        j1_const(iv_mul_int(c[2], 2)),
        j1_add(j1_scale_int(6, j1_scale(c[3], t)), j1_scale_int(12, j1_scale(c[4], t2))),
    )
    d3p = j1_add(j1_const(iv_mul_int(c[3], 6)), j1_scale_int(24, j1_scale(c[4], t)))
    return (p, dp, d2p, d3p)


def eval_poly4_sym(prog: SymProg, c: Sequence[Iv], st: Sym) -> Tuple[Sym, Sym, Sym, Sym]:
    st2 = s_mul(prog, st, st)
    st3 = s_mul(prog, st2, st)
    st4 = s_mul(prog, st2, st2)
    p = s_add(
        s_add(s_const(c[0]), s_scale_iv(c[1], st)),
        s_add(s_scale_iv(c[2], st2), s_add(s_scale_iv(c[3], st3), s_scale_iv(c[4], st4))),
    )
    dp = s_add(
        s_add(s_const(c[1]), s_scale_int(2, s_scale_iv(c[2], st))),
        s_add(s_scale_int(3, s_scale_iv(c[3], st2)), s_scale_int(4, s_scale_iv(c[4], st3))),
    )
    d2p = s_add(
        s_const(iv_mul_int(c[2], 2)),
        s_add(s_scale_int(6, s_scale_iv(c[3], st)), s_scale_int(12, s_scale_iv(c[4], st2))),
    )
    d3p = s_add(s_const(iv_mul_int(c[3], 6)), s_scale_int(24, s_scale_iv(c[4], st)))
    return (p, dp, d2p, d3p)


def eval_KB_jet1_near1(C: Constants3D, R1: Dict[str, object], ta_int: int, tb_int: int, Bp_slice: Jet1, dt_c: Iv) -> Jet1:
    E_tail = eval_radial_taylor1(C, ta_int, ONE_SHIFT)
    tt: Jet1 = E_tail["jt"]  # type: ignore[assignment]
    ut: Jet1 = E_tail["ju"]  # type: ignore[assignment]
    ut2 = j1_sqr(ut)
    P1t = eval_poly4_j1(R1["P1"], tt)  # type: ignore[arg-type]
    PAst = eval_poly4_j1(R1["PAs"], tt)  # type: ignore[arg-type]
    g1pt = j1_add(j1_scale_int(-2, j1_mul(ut, P1t[0])), j1_mul(ut2, P1t[1]))
    g1ppt = j1_add(j1_sub(j1_scale_int(2, P1t[0]), j1_scale_int(4, j1_mul(ut, P1t[1]))), j1_mul(ut2, P1t[2]))
    g1pppt = j1_add(j1_sub(j1_scale_int(6, P1t[1]), j1_scale_int(6, j1_mul(ut, P1t[2]))), j1_mul(ut2, P1t[3]))
    dPAt = j1_mul(ut, PAst[0])
    dPApt = j1_add(j1_neg(PAst[0]), j1_mul(ut, PAst[1]))
    dPAppt = j1_add(j1_scale_int(-2, PAst[1]), j1_mul(ut, PAst[2]))
    dApt = j1_add(j1_neg(dPAt), j1_mul(ut, dPApt))
    dAppt = j1_add(j1_scale_int(-2, dPApt), j1_mul(ut, dPAppt))
    Ft: Jet1 = E_tail["jF"]  # type: ignore[assignment]
    Fpt: Jet1 = E_tail["jFp"]  # type: ignore[assignment]
    F2t = j1_sqr(Ft)

    Bp_add_t = j1_scale(
        iv_rat(1, 3),
        j1_add(
            j1_sub(
                j1_add(j1_scale(C.pi2, g1pt), j1_add(j1_scale_int(9, g1ppt), j1_scale_int(2, j1_mul(tt, g1pppt)))),
                j1_add(
                    j1_scale_int(4, j1_mul(F2t, P1t[0])),
                    j1_add(j1_scale_int(8, j1_mul(tt, j1_mul(Ft, j1_mul(Fpt, P1t[0])))), j1_scale_int(4, j1_mul(tt, j1_mul(F2t, P1t[1])))),
                ),
            ),
            j1_add(
                j1_add(j1_scale_int(7, dApt), j1_scale_int(2, j1_mul(tt, dAppt))),
                j1_add(
                    j1_scale_int(4, j1_mul(Ft, dPAt)),
                    j1_add(j1_scale_int(4, j1_mul(tt, j1_mul(Fpt, dPAt))), j1_scale_int(4, j1_mul(tt, j1_mul(Ft, dPApt)))),
                ),
            ),
        ),
    )
    jp_t: Jet1 = E_tail["jp"]  # type: ignore[assignment]
    jpd1_t: Jet1 = E_tail["jpd1"]  # type: ignore[assignment]
    Bp_d1_t = j1_scale(
        iv_rat(1, 3),
        j1_sub(
            j1_scale_int(-2, j1_mul(jp_t, jpd1_t)),
            j1_scale(iv_rat(1, 6), j1_add(j1_const(iv_int(-7)), j1_add(j1_scale_int(4, Ft), j1_scale_int(4, j1_mul(tt, Fpt))))),
        ),
    )
    jB0p_t: Jet1 = E_tail["jB0p"]  # type: ignore[assignment]
    delta1: Iv = R1["delta1"]  # type: ignore[assignment]
    Bp_tail = j1_add(j1_add(jB0p_t, j1_scale(delta1, Bp_d1_t)), Bp_add_t)
    Bpp_tail = Bp_tail[3]
    Bppp_tail = Bp_tail[4]

    tm_int = (ta_int + tb_int) >> 1
    um = iv_sub(IV_ONE, (tm_int, tm_int))
    KB_m = iv_sub(
        iv_sub(iv_neg(Bp_slice[0]), iv_div_int(iv_mul(um, Bp_slice[1]), 2)),
        iv_div_int(iv_mul(iv_sqr(um), Bppp_tail), 6),
    )
    KB_dm = iv_sub(iv_neg(iv_div_int(Bp_slice[1], 2)), iv_div_int(iv_mul(um, Bppp_tail), 6))
    KB_d1 = iv_neg(iv_div_int(Bpp_tail, 2))
    KB_d2 = iv_neg(iv_div_int(Bppp_tail, 3))
    KB_I = iv_add(iv_add(KB_m, iv_mul(KB_dm, dt_c)), iv_div_int(iv_mul(KB_d2, iv_sqr(dt_c)), 2))
    return (KB_m, KB_dm, KB_I, KB_d1, KB_d2)


class PolyHTUSym:
    __slots__ = ("du", "terms")

    def __init__(self, du: int, terms: Dict[Tuple[int, int], List[Sym]]) -> None:
        self.du = du
        self.terms = terms

    @staticmethod
    def zero(du: int = 0) -> "PolyHTUSym":
        return PolyHTUSym(du, {})

    @staticmethod
    def scalar(s: Sym) -> "PolyHTUSym":
        if not s:
            return PolyHTUSym(0, {})
        return PolyHTUSym(0, {(0, 0): [dict(s)]})

    @staticmethod
    def var_h() -> "PolyHTUSym":
        return PolyHTUSym(0, {(1, 0): [s_const(IV_ONE)]})

    @staticmethod
    def var_tau() -> "PolyHTUSym":
        return PolyHTUSym(0, {(0, 1): [s_const(IV_ONE)]})

    @staticmethod
    def coord_u(axis: int, scale: Sym) -> "PolyHTUSym":
        return PolyHTUSym(1, {(0, 0): ps_coord(axis, scale)[1]})

    def elevate_u(self, target_du: int) -> "PolyHTUSym":
        if self.du == target_du:
            return self
        return PolyHTUSym(target_du, {k: ps_elevate((self.du, v), target_du)[1] for k, v in self.terms.items()})


def phtus_add(A: PolyHTUSym, B: PolyHTUSym) -> PolyHTUSym:
    du = A.du if A.du >= B.du else B.du
    Ae = A.elevate_u(du)
    Be = B.elevate_u(du)
    sz = N_COEFFS_D2[du]
    out: Dict[Tuple[int, int], List[Sym]] = {k: [dict(x) for x in v] for k, v in Ae.terms.items()}
    for k, vb in Be.terms.items():
        va = out.get(k)
        if va is None:
            out[k] = [dict(x) for x in vb]
        else:
            out[k] = [s_add(va[m], vb[m]) for m in range(sz)]
    return PolyHTUSym(du, out)


def phtus_sub(A: PolyHTUSym, B: PolyHTUSym) -> PolyHTUSym:
    du = A.du if A.du >= B.du else B.du
    Ae = A.elevate_u(du)
    Be = B.elevate_u(du)
    sz = N_COEFFS_D2[du]
    out: Dict[Tuple[int, int], List[Sym]] = {k: [dict(x) for x in v] for k, v in Ae.terms.items()}
    for k, vb in Be.terms.items():
        va = out.get(k)
        if va is None:
            out[k] = [s_neg(x) for x in vb]
        else:
            out[k] = [s_sub(va[m], vb[m]) for m in range(sz)]
    return PolyHTUSym(du, out)


def phtus_scale_s(prog: SymProg, s: Sym, A: PolyHTUSym) -> PolyHTUSym:
    if not s:
        return PolyHTUSym(A.du, {})
    return PolyHTUSym(A.du, {k: [s_mul(prog, s, v) for v in arr] for k, arr in A.terms.items()})


def phtus_scale_iv(s: Iv, A: PolyHTUSym) -> PolyHTUSym:
    if s == IV_ZERO:
        return PolyHTUSym(A.du, {})
    return PolyHTUSym(A.du, {k: [s_scale_iv(s, v) for v in arr] for k, arr in A.terms.items()})


def phtus_scale_int(n: int, A: PolyHTUSym) -> PolyHTUSym:
    if n == 0:
        return PolyHTUSym(A.du, {})
    return PolyHTUSym(A.du, {k: [s_scale_int(n, v) for v in arr] for k, arr in A.terms.items()})


def phtus_mul(prog: SymProg, A: PolyHTUSym, B: PolyHTUSym) -> PolyHTUSym:
    du = A.du + B.du
    sz = N_COEFFS_D2[du]
    out: Dict[Tuple[int, int], List[Sym]] = {}
    for (a1, b1), v1 in A.terms.items():
        for (a2, b2), v2 in B.terms.items():
            prod = ps_mul(prog, (A.du, v1), (B.du, v2))[1]
            key = (a1 + a2, b1 + b2)
            cur = out.get(key)
            if cur is None:
                out[key] = prod
            else:
                out[key] = [s_add(cur[m], prod[m]) for m in range(sz)]
    return PolyHTUSym(du, out)


TensorBernLo = List[List[List[int]]]  # [4][8][sz]
CompiledTensor = List[List[List[CompiledRow]]]  # [4][8][sz]


def compile_tensor_bern(P_raw: PolyHTUSym, target_du: int) -> CompiledTensor:
    P = P_raw.elevate_u(target_du)
    sz = N_COEFFS_D2[target_du]
    bm = BERN_MULTS[target_du]
    h_scale = (1, 8, 64, 512)
    M_uB: List[List[List[Sym]]] = [[ [{} for _ in range(sz)] for _ in range(8) ] for _ in range(4)]
    for (a, b), arr in P.terms.items():
        hs = h_scale[a]
        M_uB[a][b] = [{nid: iv_div_int(iv, bm[m] * hs) for nid, iv in arr[m].items()} for m in range(sz)]

    M_huB: List[List[List[Sym]]] = [[ [{} for _ in range(sz)] for _ in range(8) ] for _ in range(4)]
    for r in range(4):
        for b in range(8):
            acc = [{} for _ in range(sz)]
            for a in range(r + 1):
                num = BINOM8[r][a]
                den = BINOM8[3][a]
                src = M_uB[a][b]
                if num == den:
                    for m in range(sz):
                        if src[m]:
                            acc[m] = s_add(acc[m], src[m])
                else:
                    w = iv_rat(num, den)
                    for m in range(sz):
                        if src[m]:
                            acc[m] = s_add(acc[m], s_scale_iv(w, src[m]))
            M_huB[r][b] = acc

    u_corners = set(CORNER_IDS[target_du])
    empty_row: CompiledRow = (False, None, (), None, ())
    B_comp: CompiledTensor = [[[empty_row for _ in range(sz)] for _ in range(8)] for _ in range(4)]
    for r in range(4):
        for s_idx in range(8):
            acc = [{} for _ in range(sz)]
            for b in range(s_idx + 1):
                num = BINOM8[s_idx][b]
                den = BINOM8[7][b]
                src = M_huB[r][b]
                if num == den:
                    for m in range(sz):
                        if src[m]:
                            acc[m] = s_add(acc[m], src[m])
                else:
                    w = iv_rat(num, den)
                    for m in range(sz):
                        if src[m]:
                            acc[m] = s_add(acc[m], s_scale_iv(w, src[m]))
            is_edge_ij = (r == 0 or r == 3) and (s_idx == 0 or s_idx == 7)
            for m in range(sz):
                B_comp[r][s_idx][m] = _compile_fast_row(list(acc[m].items()), is_edge_ij and (m in u_corners))
    return B_comp


def eval_compiled_tensor_lo(
    B_comp: CompiledTensor,
    du: int,
    vals: Sequence[Jet1],
    dt_c: Iv,
    label: str,
) -> TensorBernLo:
    sz = N_COEFFS_D2[du]
    dt2_0, dt2_1 = iv_div_int(iv_sqr(dt_c), 2)
    um = _unpack_4slots(vals, 0)
    udm = _unpack_4slots(vals, 1)
    uI = _unpack_4slots(vals, 2)
    ud2 = _unpack_4slots(vals, 4)
    B_lo: TensorBernLo = [[[0] * sz for _ in range(8)] for _ in range(4)]
    for i in range(4):
        for j in range(8):
            row_lo = B_lo[i][j]
            row_comp = B_comp[i][j]
            for m in range(sz):
                row_lo[m] = _eval_fast_row_lo(row_comp[m], um, udm, uI, ud2, dt_c, dt2_0, dt2_1, label, True)
    return B_lo


def split_tensor_h_lo(B: TensorBernLo, sz: int) -> Tuple[TensorBernLo, TensorBernLo]:
    BL: TensorBernLo = [[[0] * sz for _ in range(8)] for _ in range(4)]
    BR: TensorBernLo = [[[0] * sz for _ in range(8)] for _ in range(4)]
    for j in range(8):
        for m in range(sz):
            r0, r1, r2, r3 = B[0][j][m], B[1][j][m], B[2][j][m], B[3][j][m]
            BL[0][j][m] = r0
            BR[3][j][m] = r3
            r0 = (r0 + r1) >> 1
            r1 = (r1 + r2) >> 1
            r2 = (r2 + r3) >> 1
            BL[1][j][m] = r0
            BR[2][j][m] = r2
            r0 = (r0 + r1) >> 1
            r1 = (r1 + r2) >> 1
            BL[2][j][m] = r0
            BR[1][j][m] = r1
            r0 = (r0 + r1) >> 1
            BL[3][j][m] = r0
            BR[0][j][m] = r0
    return (BL, BR)


def split_tensor_tau_lo(B: TensorBernLo, sz: int) -> Tuple[TensorBernLo, TensorBernLo]:
    BL: TensorBernLo = [[[0] * sz for _ in range(8)] for _ in range(4)]
    BR: TensorBernLo = [[[0] * sz for _ in range(8)] for _ in range(4)]
    for i in range(4):
        for m in range(sz):
            r0, r1, r2, r3, r4, r5, r6, r7 = (
                B[i][0][m], B[i][1][m], B[i][2][m], B[i][3][m],
                B[i][4][m], B[i][5][m], B[i][6][m], B[i][7][m],
            )
            BL[i][0][m] = r0
            BR[i][7][m] = r7
            r = [r0, r1, r2, r3, r4, r5, r6, r7]
            for s in range(1, 8):
                for j in range(8 - s):
                    r[j] = (r[j] + r[j + 1]) >> 1
                BL[i][s][m] = r[0]
                BR[i][7 - s][m] = r[7 - s]
    return (BL, BR)


def split_tensor_u_nvb_lo(B: TensorBernLo, du: int) -> Tuple[TensorBernLo, TensorBernLo]:
    BL: TensorBernLo = [[[] for _ in range(8)] for _ in range(4)]
    BR: TensorBernLo = [[[] for _ in range(8)] for _ in range(4)]
    for i in range(4):
        for j in range(8):
            bl, br = split_nvb_lo(du, B[i][j])
            BL[i][j] = bl
            BR[i][j] = br
    return (BL, BR)


def certify_tensor_bern_pos_lo(B: TensorBernLo, du: int, wh: int, wq: int, wu: int, max_splits: int) -> bool:
    sz = N_COEFFS_D2[du]
    all_pos = True
    for i in range(4):
        for j in range(8):
            if min(B[i][j]) <= 0:
                all_pos = False
                break
        if not all_pos:
            break
    if all_pos:
        return True

    c0, c1, c2 = CORNER_IDS[du]
    for i in (0, 3):
        for j in (0, 7):
            row = B[i][j]
            if row[c0] <= 0 or row[c1] <= 0 or row[c2] <= 0:
                return False
    if max_splits <= 0:
        return False

    var_h = 0
    for j in range(8):
        for m in range(sz):
            for i in range(3):
                d_lo = abs(B[i + 1][j][m] - B[i][j][m])
                if d_lo > var_h:
                    var_h = d_lo
    var_q = 0
    for i in range(4):
        for m in range(sz):
            for j in range(7):
                d_lo = abs(B[i][j + 1][m] - B[i][j][m])
                if d_lo > var_q:
                    var_q = d_lo
    var_u = 0
    for i in range(4):
        for j in range(8):
            row = B[i][j]
            sp = (max(row) - min(row)) >> 1
            if sp > var_u:
                var_u = sp

    if var_q >= var_u and var_q >= var_h and wq < 10:
        BL, BR = split_tensor_tau_lo(B, sz)
        return certify_tensor_bern_pos_lo(BL, du, wh, wq + 1, wu, max_splits - 1) and certify_tensor_bern_pos_lo(BR, du, wh, wq + 1, wu, max_splits - 1)
    if var_u >= var_h and wu < 14:
        BL, BR = split_tensor_u_nvb_lo(B, du)
        return certify_tensor_bern_pos_lo(BL, du, wh, wq, wu + 1, max_splits - 1) and certify_tensor_bern_pos_lo(BR, du, wh, wq, wu + 1, max_splits - 1)
    BL, BR = split_tensor_h_lo(B, sz)
    return certify_tensor_bern_pos_lo(BL, du, wh + 1, wq, wu, max_splits - 1) and certify_tensor_bern_pos_lo(BR, du, wh + 1, wq, wu, max_splits - 1)


def precompile_regime1(C: Constants3D, R1: Dict[str, object]) -> Tuple[SymProg, CompiledTensor, CompiledTensor]:
    # Primitives (63 exact radial Jet1 channels, zero (1-t) expansion):
    # 1:t, 2:jHw0, 3:P1_0, 4..8:P2_0..4, 9:p2, 10:u2, 11:g1, 12:g1p, 13:g1pp,
    # 14..18:f2_0..4, 19..23:f2p_0..4, 24..28:f2pp_0..4,
    # 29:AmB, 30:tB, 31:ApmBp, 32:AptBp,
    # 33..42:q2_0..9, 43..52:q2p_0..9, 53..62:Q2_0_0..9,
    # 63:PAmKB, 64:tKB, 65:F
    prog = SymProg(65)
    st = s_var(1)
    sHw0 = s_var(2)
    sP1_0 = s_var(3)
    sP2_0 = [s_var(4 + m) for m in range(5)]
    sp2 = s_var(9)
    su2 = s_var(10)
    g1 = s_var(11)
    g1p = s_var(12)
    g1pp = s_var(13)
    f2 = [s_var(14 + m) for m in range(5)]
    f2p = [s_var(19 + m) for m in range(5)]
    f2pp = [s_var(24 + m) for m in range(5)]
    AmB = s_var(29)
    tB = s_var(30)
    ApmBp = s_var(31)
    AptBp = s_var(32)
    q2 = [s_var(33 + m) for m in range(10)]
    q2p = [s_var(43 + m) for m in range(10)]
    Q2_0 = [s_var(53 + m) for m in range(10)]
    PAmKB = s_var(63)
    tKB = s_var(64)
    sF = s_var(65)

    h = PolyHTUSym.var_h()
    tau = PolyHTUSym.var_tau()
    One = PolyHTUSym.scalar(s_const(IV_ONE))
    iv_3_2 = iv_rat(3, 2)
    iv_9_2 = iv_rat(9, 2)
    e = [
        PolyHTUSym.scalar(s_const(IV_NEG_ONE)),
        phtus_sub(PolyHTUSym.scalar(s_const(IV_HALF)), phtus_scale_iv(iv_3_2, tau)),
        phtus_add(PolyHTUSym.scalar(s_const(IV_HALF)), phtus_scale_iv(iv_3_2, tau)),
    ]
    a = [
        phtus_add(One, phtus_mul(prog, h, e[0])),
        phtus_add(One, phtus_mul(prog, h, e[1])),
        phtus_add(One, phtus_mul(prog, h, e[2])),
    ]
    Sigma2 = phtus_add(PolyHTUSym.scalar(s_const(iv_3_2)), phtus_scale_iv(iv_9_2, phtus_mul(prog, tau, tau)))

    Y = [PolyHTUSym.coord_u(0, st), PolyHTUSym.coord_u(1, st), PolyHTUSym.coord_u(2, st)]
    H_poly = phtus_add(phtus_add(phtus_mul(prog, e[0], Y[0]), phtus_mul(prog, e[1], Y[1])), phtus_mul(prog, e[2], Y[2]))
    e2 = [phtus_mul(prog, e[0], e[0]), phtus_mul(prog, e[1], e[1]), phtus_mul(prog, e[2], e[2])]
    Q_poly = phtus_add(phtus_add(phtus_mul(prog, e2[0], Y[0]), phtus_mul(prog, e2[1], Y[1])), phtus_mul(prog, e2[2], Y[2]))

    I_p = [
        Sigma2,
        phtus_mul(prog, Sigma2, H_poly),
        Q_poly,
        phtus_mul(prog, H_poly, H_poly),
        phtus_mul(prog, H_poly, Q_poly),
    ]
    Hw1 = phtus_scale_s(prog, sP1_0, H_poly)
    Hw2 = PolyHTUSym.zero(2)
    for m in range(5):
        Hw2 = phtus_add(Hw2, phtus_scale_s(prog, sP2_0[m], I_p[m]))

    Hw = phtus_add(phtus_add(PolyHTUSym.scalar(sHw0), phtus_mul(prog, h, Hw1)), phtus_mul(prog, phtus_mul(prog, h, h), Hw2))

    third = iv_rat(1, 3)
    cq1: Iv = R1["cq1"]  # type: ignore[assignment]
    cq2: Iv = R1["cq2"]  # type: ignore[assignment]
    W2 = phtus_scale_s(
        prog,
        sp2,
        phtus_sub(
            phtus_add(
                phtus_scale_iv(cq1, phtus_sub(Q_poly, phtus_scale_s(prog, s_scale_iv(third, st), Sigma2))),
                phtus_scale_iv(cq2, phtus_mul(prog, Sigma2, H_poly)),
            ),
            phtus_scale_s(prog, s_scale_iv(C.overclaim_delta, st), One),
        ),
    )
    P_pi2 = phtus_scale_s(prog, s_scale_iv(C.pi2, su2), Hw2)

    P_w1_aniso = PolyHTUSym.zero(2)
    for k in range(3):
        term = phtus_add(
            phtus_add(phtus_scale_s(prog, s_scale_int(2, g1p), H_poly), phtus_scale_s(prog, s_scale_int(4, g1pp), phtus_mul(prog, Y[k], H_poly))),
            phtus_add(phtus_scale_s(prog, s_scale_int(8, g1p), phtus_mul(prog, e[k], Y[k])), phtus_scale_s(prog, s_scale_int(2, g1), e[k])),
        )
        P_w1_aniso = phtus_add(P_w1_aniso, phtus_scale_iv(IV_HALF, phtus_mul(prog, e[k], term)))

    Zero0 = PolyHTUSym.zero(0)
    P_w2 = PolyHTUSym.zero(3)
    for k in range(3):
        ek = e[k]
        ek2 = e2[k]
        ek_Yk = phtus_mul(prog, ek, Y[k])
        ek2_Yk = phtus_mul(prog, ek2, Y[k])
        ekQ_p_ek2H = phtus_add(phtus_mul(prog, ek, Q_poly), phtus_mul(prog, ek2, H_poly))
        y_dkI = [
            Zero0,
            phtus_scale_int(2, phtus_mul(prog, Sigma2, ek_Yk)),
            phtus_scale_int(2, ek2_Yk),
            phtus_scale_int(4, phtus_mul(prog, H_poly, ek_Yk)),
            phtus_scale_int(2, phtus_mul(prog, Y[k], ekQ_p_ek2H)),
        ]
        dkkI = [
            Zero0,
            phtus_scale_int(2, phtus_mul(prog, Sigma2, ek)),
            phtus_scale_int(2, ek2),
            phtus_add(phtus_scale_int(4, phtus_mul(prog, ek, H_poly)), phtus_scale_int(8, ek2_Yk)),
            phtus_add(phtus_scale_int(2, ekQ_p_ek2H), phtus_scale_int(8, phtus_mul(prog, ek, ek2_Yk))),
        ]
        acc = PolyHTUSym.zero(3)
        for m in range(5):
            c_op = phtus_add(PolyHTUSym.scalar(s_scale_int(2, f2p[m])), phtus_scale_s(prog, s_scale_int(4, f2pp[m]), Y[k]))
            acc = phtus_add(
                acc,
                phtus_add(
                    phtus_mul(prog, c_op, I_p[m]),
                    phtus_add(phtus_scale_s(prog, s_scale_int(4, f2p[m]), y_dkI[m]), phtus_scale_s(prog, f2[m], dkkI[m])),
                ),
            )
        P_w2 = phtus_add(P_w2, phtus_scale_iv(IV_HALF, phtus_mul(prog, a[k], acc)))

    P_dG1_aniso = PolyHTUSym.zero(2)
    for k in range(3):
        ek = e[k]
        t1_p = phtus_add(phtus_scale_s(prog, AmB, H_poly), phtus_scale_s(prog, tB, ek))
        t2_p = phtus_add(phtus_scale_s(prog, ApmBp, H_poly), phtus_scale_s(prog, AptBp, ek))
        P_dG1_aniso = phtus_add(P_dG1_aniso, phtus_mul(prog, ek, phtus_add(t1_p, phtus_scale_int(2, phtus_mul(prog, Y[k], t2_p)))))

    P_dG2 = PolyHTUSym.zero(3)
    P_quot_lin = PolyHTUSym.zero(3)
    P_quot_sq = PolyHTUSym.zero(5)
    H2_poly = I_p[3]
    HQ_poly = I_p[4]
    twoF = s_scale_int(2, sF)
    fourF = s_scale_int(4, sF)
    F_Hw1 = phtus_scale_s(prog, sF, Hw1)
    twoF_Hw1 = phtus_scale_s(prog, twoF, Hw1)
    F_Hw2 = phtus_scale_s(prog, sF, Hw2)
    twoF_Hw2 = phtus_scale_s(prog, twoF, Hw2)

    for k in range(3):
        ek = e[k]
        ek2 = e2[k]
        ak = a[k]
        Yk = Y[k]
        ek_Yk = phtus_mul(prog, ek, Yk)
        ek2_Yk = phtus_mul(prog, ek2, Yk)
        Yk_H = phtus_mul(prog, Yk, H_poly)
        ekQ_p_ek2H = phtus_add(phtus_mul(prog, ek, Q_poly), phtus_mul(prog, ek2, H_poly))
        Jmk = [
            Sigma2,
            phtus_mul(prog, Sigma2, ek),
            ek2,
            Q_poly,
            phtus_mul(prog, ek, H_poly),
            H2_poly,
            ek2_Yk,
            phtus_mul(prog, ek, Yk_H),
            phtus_mul(prog, ek, Q_poly),
            HQ_poly,
        ]
        y_dkJ = [
            Zero0,
            Zero0,
            Zero0,
            phtus_scale_int(2, ek2_Yk),
            phtus_scale_int(2, ek2_Yk),
            phtus_scale_int(4, phtus_mul(prog, ek, Yk_H)),
            phtus_scale_int(2, ek2_Yk),
            phtus_add(phtus_scale_int(2, phtus_mul(prog, ek, Yk_H)), phtus_scale_int(2, phtus_mul(prog, ek2_Yk, Yk))),
            phtus_scale_int(2, phtus_mul(prog, ek, ek2_Yk)),
            phtus_scale_int(2, phtus_mul(prog, Yk, ekQ_p_ek2H)),
        ]
        accG = PolyHTUSym.zero(3)
        KG2_yk = PolyHTUSym.zero(2)
        for m in range(10):
            op = phtus_add(PolyHTUSym.scalar(q2[m]), phtus_scale_s(prog, s_scale_int(2, q2p[m]), Yk))
            accG = phtus_add(accG, phtus_add(phtus_mul(prog, op, Jmk[m]), phtus_scale_s(prog, q2[m], y_dkJ[m])))
            KG2_yk = phtus_add(KG2_yk, phtus_scale_s(prog, Q2_0[m], Jmk[m]))
        P_dG2 = phtus_add(P_dG2, phtus_mul(prog, ak, accG))
        KG1_yk = phtus_add(phtus_scale_s(prog, PAmKB, H_poly), phtus_scale_s(prog, tKB, ek))
        Nk_yk = phtus_add(phtus_sub(KG1_yk, twoF_Hw1), phtus_mul(prog, h, phtus_sub(KG2_yk, twoF_Hw2)))
        P_quot_lin = phtus_add(
            P_quot_lin,
            phtus_add(
                phtus_scale_s(prog, fourF, phtus_mul(prog, ek_Yk, phtus_sub(KG1_yk, F_Hw1))),
                phtus_scale_s(prog, fourF, phtus_mul(prog, ak, phtus_mul(prog, Yk, phtus_sub(KG2_yk, F_Hw2)))),
            ),
        )
        P_quot_sq = phtus_add(P_quot_sq, phtus_mul(prog, ak, phtus_mul(prog, Yk, phtus_mul(prog, Nk_yk, Nk_yk))))

    Lin = phtus_sub(
        W2,
        phtus_add(
            phtus_add(P_pi2, P_w1_aniso),
            phtus_add(phtus_add(P_w2, P_dG1_aniso), phtus_add(P_dG2, P_quot_lin)),
        ),
    )
    Num = phtus_sub(phtus_mul(prog, Hw, Lin), P_quot_sq)
    return (prog, compile_tensor_bern(Hw, 2), compile_tensor_bern(Num, 5))


def eval_regime1_prims(C: Constants3D, R1: Dict[str, object], ta_int: int, tb_int: int) -> Tuple[Tuple[Jet1, ...], Iv]:
    E = eval_radial_taylor1(C, ta_int, tb_int)
    t: Jet1 = E["jt"]  # type: ignore[assignment]
    u: Jet1 = E["ju"]  # type: ignore[assignment]
    dt_c: Iv = E["dt"]  # type: ignore[assignment]
    u2 = j1_sqr(u)
    P1 = eval_poly4_j1(R1["P1"], t)  # type: ignore[arg-type]
    PAs = eval_poly4_j1(R1["PAs"], t)  # type: ignore[arg-type]

    g1 = j1_mul(u2, P1[0])
    g1p = j1_add(j1_scale_int(-2, j1_mul(u, P1[0])), j1_mul(u2, P1[1]))
    g1pp = j1_add(j1_sub(j1_scale_int(2, P1[0]), j1_scale_int(4, j1_mul(u, P1[1]))), j1_mul(u2, P1[2]))
    g1ppp = j1_add(j1_sub(j1_scale_int(6, P1[1]), j1_scale_int(6, j1_mul(u, P1[2]))), j1_mul(u2, P1[3]))

    dPA = j1_mul(u, PAs[0])
    dPAp = j1_add(j1_neg(PAs[0]), j1_mul(u, PAs[1]))
    dPApp = j1_add(j1_scale_int(-2, PAs[1]), j1_mul(u, PAs[2]))
    dA = j1_mul(u, dPA)
    dAp = j1_add(j1_neg(dPA), j1_mul(u, dPAp))
    dApp = j1_add(j1_scale_int(-2, dPAp), j1_mul(u, dPApp))

    F: Jet1 = E["jF"]  # type: ignore[assignment]
    Fp: Jet1 = E["jFp"]  # type: ignore[assignment]
    F2 = j1_sqr(F)
    third = iv_rat(1, 3)

    B_add = j1_scale(
        third,
        j1_add(
            j1_sub(
                j1_add(j1_scale(C.pi2, g1), j1_add(j1_scale_int(7, g1p), j1_scale_int(2, j1_mul(t, g1pp)))),
                j1_scale_int(4, j1_mul(t, j1_mul(F2, P1[0]))),
            ),
            j1_add(j1_scale_int(5, dA), j1_add(j1_scale_int(2, j1_mul(t, dAp)), j1_scale_int(4, j1_mul(t, j1_mul(F, dPA))))),
        ),
    )
    Bp_add = j1_scale(
        third,
        j1_add(
            j1_sub(
                j1_add(j1_scale(C.pi2, g1p), j1_add(j1_scale_int(9, g1pp), j1_scale_int(2, j1_mul(t, g1ppp)))),
                j1_add(
                    j1_scale_int(4, j1_mul(F2, P1[0])),
                    j1_add(j1_scale_int(8, j1_mul(t, j1_mul(F, j1_mul(Fp, P1[0])))), j1_scale_int(4, j1_mul(t, j1_mul(F2, P1[1])))),
                ),
            ),
            j1_add(
                j1_add(j1_scale_int(7, dAp), j1_scale_int(2, j1_mul(t, dApp))),
                j1_add(
                    j1_scale_int(4, j1_mul(F, dPA)),
                    j1_add(j1_scale_int(4, j1_mul(t, j1_mul(Fp, dPA))), j1_scale_int(4, j1_mul(t, j1_mul(F, dPAp)))),
                ),
            ),
        ),
    )
    jp: Jet1 = E["jp"]  # type: ignore[assignment]
    jpd1: Jet1 = E["jpd1"]  # type: ignore[assignment]
    p2 = j1_sqr(jp)
    B_d1 = j1_scale(
        third,
        j1_sub(
            j1_neg(p2),
            j1_scale(iv_rat(1, 6), j1_add(j1_sub(j1_scale_int(5, u), j1_scale_int(2, t)), j1_scale_int(4, j1_mul(t, F)))),
        ),
    )
    Bp_d1 = j1_scale(
        third,
        j1_sub(
            j1_scale_int(-2, j1_mul(jp, jpd1)),
            j1_scale(iv_rat(1, 6), j1_add(j1_const(iv_int(-7)), j1_add(j1_scale_int(4, F), j1_scale_int(4, j1_mul(t, Fp))))),
        ),
    )
    delta1: Iv = R1["delta1"]  # type: ignore[assignment]
    jB0: Jet1 = E["jB0"]  # type: ignore[assignment]
    jB0p: Jet1 = E["jB0p"]  # type: ignore[assignment]
    jHw0: Jet1 = E["jHw0"]  # type: ignore[assignment]
    B = j1_add(j1_add(jB0, j1_scale(delta1, B_d1)), B_add)
    Bp = j1_add(j1_add(jB0p, j1_scale(delta1, Bp_d1)), Bp_add)
    KB = div_by_u_j1(B, u, dt_c) if tb_int <= THRESH_NEAR1 else eval_KB_jet1_near1(C, R1, ta_int, tb_int, Bp, dt_c)

    PA = j1_add(j1_const(iv_sub(iv_rat(-1, 2), iv_div_int(delta1, 6))), dPA)
    A = j1_mul(u, PA)
    Ap = j1_add(j1_neg(PA), j1_mul(u, dPAp))

    P2_arr: List[List[Iv]] = R1["P2"]  # type: ignore[assignment]
    P2_0: List[Jet1] = []
    f2: List[Jet1] = []
    f2p: List[Jet1] = []
    f2pp: List[Jet1] = []
    for m in range(5):
        P2m = eval_poly4_j1(P2_arr[m], t)
        P2_0.append(P2m[0])
        f2.append(j1_mul(u2, P2m[0]))
        f2p.append(j1_add(j1_scale_int(-2, j1_mul(u, P2m[0])), j1_mul(u2, P2m[1])))
        f2pp.append(j1_add(j1_sub(j1_scale_int(2, P2m[0]), j1_scale_int(4, j1_mul(u, P2m[1]))), j1_mul(u2, P2m[2])))

    Q2_arr: List[List[Iv]] = R1["Q2"]  # type: ignore[assignment]
    Q2_0: List[Jet1] = []
    q2: List[Jet1] = []
    q2p: List[Jet1] = []
    for m in range(10):
        Q2m = eval_poly4_j1(Q2_arr[m], t)
        Q2_0.append(Q2m[0])
        q2.append(j1_mul(u, Q2m[0]))
        q2p.append(j1_add(j1_neg(Q2m[0]), j1_mul(u, Q2m[1])))

    AmB = j1_sub(A, B)
    tB = j1_mul(t, B)
    ApmBp = j1_sub(Ap, Bp)
    AptBp = j1_add(A, j1_mul(t, Bp))
    PAmKB = j1_sub(PA, KB)
    tKB = j1_mul(t, KB)

    prims: List[Jet1] = [t, jHw0, P1[0], *P2_0, p2, u2, g1, g1p, g1pp, *f2, *f2p, *f2pp, AmB, tB, ApmBp, AptBp, *q2, *q2p, *Q2_0, PAmKB, tKB, F]
    return (tuple(prims), dt_c)


def check_regime1_It(
    C: Constants3D,
    R1: Dict[str, object],
    r1_prog: SymProg,
    r1_Hw: CompiledTensor,
    r1_Num: CompiledTensor,
    ta_int: int,
    tb_int: int,
    max_splits: int,
) -> bool:
    prims, dt_c = eval_regime1_prims(C, R1, ta_int, tb_int)
    vals = r1_prog.eval_j1(prims)
    B_Hw = eval_compiled_tensor_lo(r1_Hw, 2, vals, dt_c, "Regime1_Hw")
    if not certify_tensor_bern_pos_lo(B_Hw, 2, 0, 0, 0, 6):
        return False
    B_Num = eval_compiled_tensor_lo(r1_Num, 5, vals, dt_c, "Regime1")
    return certify_tensor_bern_pos_lo(B_Num, 5, 0, 0, 0, max_splits)


def verify_regime1_It_recursive(
    C: Constants3D,
    R1: Dict[str, object],
    r1_prog: SymProg,
    r1_Hw: CompiledTensor,
    r1_Num: CompiledTensor,
    ta_int: int,
    tb_int: int,
    depth: int,
) -> None:
    if ta_int < THRESH_NEAR1 and tb_int > THRESH_NEAR1:
        verify_regime1_It_recursive(C, R1, r1_prog, r1_Hw, r1_Num, ta_int, THRESH_NEAR1, depth)
        verify_regime1_It_recursive(C, R1, r1_prog, r1_Hw, r1_Num, THRESH_NEAR1, tb_int, depth)
        return
    max_sp = 6 + 2 * depth
    if max_sp > 15:
        max_sp = 15
    if check_regime1_It(C, R1, r1_prog, r1_Hw, r1_Num, ta_int, tb_int, max_sp):
        return
    if depth >= 20:
        fail(f"Regime I failed on t=[{ta_int / float(ONE_SHIFT):.8f}, {tb_int / float(ONE_SHIFT):.8f}]")
    tm_int = (ta_int + tb_int) >> 1
    verify_regime1_It_recursive(C, R1, r1_prog, r1_Hw, r1_Num, ta_int, tm_int, depth + 1)
    verify_regime1_It_recursive(C, R1, r1_prog, r1_Hw, r1_Num, tm_int, tb_int, depth + 1)


# ============================================================================
# 2. Trapezoid Triangles (42 Unit-Ball + 30 Outer-Ellipsoid) Precompiled Vertices
# ============================================================================
def pq_to_a_iv(p_num: int, q_num: int, d: int) -> Tuple[Iv, Iv, Iv]:
    return (
        iv_rat(d - p_num - q_num, d),
        iv_rat(2 * d + p_num - 2 * q_num, 2 * d),
        iv_rat(2 * d + p_num + 4 * q_num, 2 * d),
    )


class StaticSymSlices:
    __slots__ = ("M", "Mk", "Mkk")

    def __init__(self, coeffs: Sequence[Iv], invR: Tuple[Iv, Iv, Iv], need_second: bool) -> None:
        invRp = [[IV_ONE, invR[k], iv_sqr(invR[k]), iv_mul(iv_sqr(invR[k]), invR[k])] for k in range(3)]
        raw_M = [[IV_ZERO] * N_COEFFS_D2[d] for d in range(4)]
        raw_Mk = [[[IV_ZERO] * N_COEFFS_D2[d] for d in range(3)] for _ in range(3)]
        raw_Mkk = [[[IV_ZERO] * N_COEFFS_D2[d] for d in range(2)] for _ in range(3)]

        for idx, (a, b, c) in enumerate(MONS3):
            ex = (a, b, c)
            d = a + b + c
            cm = coeffs[1 + idx]
            sc = iv_mul(cm, iv_mul(iv_mul(invRp[0][a], invRp[1][b]), invRp[2][c]))
            id0 = idx_d2(d, a, b)
            raw_M[d][id0] = iv_add(raw_M[d][id0], sc)
            for k in range(3):
                if ex[k] >= 1:
                    e1 = [a, b, c]
                    e1[k] -= 1
                    c1 = iv_mul(
                        iv_mul_int(cm, ex[k]),
                        iv_mul(iv_mul(invRp[0][e1[0]], invRp[1][e1[1]]), invRp[2][e1[2]]),
                    )
                    id1 = idx_d2(d - 1, e1[0], e1[1])
                    raw_Mk[k][d - 1][id1] = iv_add(raw_Mk[k][d - 1][id1], c1)
                if need_second and ex[k] >= 2:
                    e2 = [a, b, c]
                    e2[k] -= 2
                    c2 = iv_mul(
                        iv_mul_int(cm, ex[k] * (ex[k] - 1)),
                        iv_mul(iv_mul(invRp[0][e2[0]], invRp[1][e2[1]]), invRp[2][e2[2]]),
                    )
                    id2 = idx_d2(d - 2, e2[0], e2[1])
                    raw_Mkk[k][d - 2][id2] = iv_add(raw_Mkk[k][d - 2][id2], c2)

        self.M: List[PolySym] = [(3, [s_const(v) for v in piv_elevate(d, raw_M[d], 3)]) for d in range(4)]
        self.Mk: List[List[PolySym]] = [
            [(2, [s_const(v) for v in piv_elevate(d, raw_Mk[k][d], 2)]) for d in range(3)] for k in range(3)
        ]
        self.Mkk: List[List[PolySym]] = (
            [[(1, [s_const(v) for v in piv_elevate(d, raw_Mkk[k][d], 1)]) for d in range(2)] for k in range(3)]
            if need_second
            else []
        )

    def eval_M(self, prog: SymProg, tp: Sequence[Sym]) -> PolySym:
        return ps_add(
            ps_add(self.M[0], ps_scale_s(prog, tp[1], self.M[1])),
            ps_add(ps_scale_s(prog, tp[2], self.M[2]), ps_scale_s(prog, tp[3], self.M[3])),
        )

    def eval_Mk(self, prog: SymProg, k: int, tp: Sequence[Sym]) -> PolySym:
        mk = self.Mk[k]
        return ps_add(ps_add(mk[0], ps_scale_s(prog, tp[1], mk[1])), ps_scale_s(prog, tp[2], mk[2]))

    def eval_Mkk(self, prog: SymProg, k: int, tp: Sequence[Sym]) -> PolySym:
        mkk = self.Mkk[k]
        return ps_add(mkk[0], ps_scale_s(prog, tp[1], mkk[1]))


def precompile_ball_vertex(
    C: Constants3D,
    cw0: Iv,
    w_sl: StaticSymSlices,
    ai: Tuple[Iv, Iv, Iv],
    cJ0: Tuple[Iv, Iv, Iv],
    j_sl: Sequence[StaticSymSlices],
) -> Tuple[SymProg, int, List[CompiledRow]]:
    # Primitives: 1:t, 2:jHw0, 3:L0, 4:LY0, 5:LY1, 6:LY2, 7:jK0, 8:ju
    prog = SymProg(8)
    st = s_var(1)
    sHw0 = s_var(2)
    sL0 = s_var(3)
    sLY = (s_var(4), s_var(5), s_var(6))
    sK0 = s_var(7)
    su = s_var(8)

    su2 = s_mul(prog, su, su)
    st2 = s_mul(prog, st, st)
    tp = (s_const(IV_ONE), st, st2, s_mul(prog, st2, st))
    U = (ps_coord(0, s_const(IV_ONE)), ps_coord(1, s_const(IV_ONE)), ps_coord(2, s_const(IV_ONE)))
    Y = (ps_coord(0, st), ps_coord(1, st), ps_coord(2, st))

    Pw = w_sl.eval_M(prog, tp)
    W_red = ps_add(ps_const(s_scale_iv(cw0, sHw0)), Pw)
    Lin = ps_add(
        ps_const(sL0),
        ps_add(ps_add(ps_scale_s(prog, sLY[0], U[0]), ps_scale_s(prog, sLY[1], U[1])), ps_scale_s(prog, sLY[2], U[2])),
    )
    Lin = ps_sub(Lin, ps_scale_iv(C.pi2, ps_scale_s(prog, su2, Pw)))
    neg2u = s_scale_int(-2, su)
    neg4u = s_scale_int(-4, su)
    for k in range(3):
        Mk = w_sl.eval_Mk(prog, k, tp)
        Mkk = w_sl.eval_Mkk(prog, k, tp)
        dg = ps_add(ps_scale_s(prog, neg2u, Pw), ps_scale_s(prog, su2, Mk))
        d2g = ps_add(ps_add(ps_scale_int(2, Pw), ps_scale_s(prog, neg4u, Mk)), ps_scale_s(prog, su2, Mkk))
        Lin = ps_sub(Lin, ps_scale_iv(iv_div_int(ai[k], 2), ps_add(ps_scale_int(2, dg), ps_scale_int(4, ps_mul(prog, Y[k], d2g)))))

    Jsq_sum = ps_zero(7)
    for k in range(3):
        M = j_sl[k].eval_M(prog, tp)
        Mk = j_sl[k].eval_Mk(prog, k, tp)
        dJk_p = ps_add(ps_scale_s(prog, su, M), ps_scale_int(2, ps_mul(prog, Y[k], ps_add(ps_neg(M), ps_scale_s(prog, su, Mk)))))
        Lin = ps_sub(Lin, dJk_p)
        Gk_red = ps_add(ps_const(s_scale_iv(iv_mul_int(cJ0[k], 2), sK0)), M)
        Jsq_sum = ps_add(Jsq_sum, ps_scale_iv(iv_div(IV_ONE, ai[k]), ps_mul(prog, Y[k], ps_mul(prog, Gk_red, Gk_red))))

    dN, rows = compile_bern_d2(ps_sub(ps_mul(prog, W_red, Lin), Jsq_sum))
    return (prog, dN, rows)


def eval_ball_prims(
    C: Constants3D,
    cw0: Iv,
    ai: Tuple[Iv, Iv, Iv],
    cmult: Tuple[Iv, Iv, Iv],
    cJ0: Tuple[Iv, Iv, Iv],
    E: Dict[str, object],
) -> Tuple[Jet1, ...]:
    t: Jet1 = E["jt"]  # type: ignore[assignment]
    jp: Jet1 = E["jp"]  # type: ignore[assignment]
    jpd1: Jet1 = E["jpd1"]  # type: ignore[assignment]
    p2 = j1_sqr(jp)
    W_iso = j1_sub(
        j1_scale(C.Delta3_claim, j1_mul(t, p2)),
        j1_add(j1_scale_int(2, p2), j1_sqr(j1_add(jp, j1_scale_int(2, j1_mul(t, jpd1))))),
    )
    an_c = j1_scale_int(-4, j1_mul(jpd1, j1_add(jp, j1_mul(t, jpd1))))
    jw0: Jet1 = E["jw0"]  # type: ignore[assignment]
    jw0_d1: Jet1 = E["jw0_d1"]  # type: ignore[assignment]
    jw0_d2: Jet1 = E["jw0_d2"]  # type: ignore[assignment]
    ju0: Jet1 = E["ju0_rad"]  # type: ignore[assignment]
    ju0_p: Jet1 = E["ju0_rad_p"]  # type: ignore[assignment]

    L0 = j1_sub(W_iso, j1_scale(iv_mul(C.pi2, cw0), jw0))
    LY: List[Jet1] = []
    for k in range(3):
        half_ak = iv_div_int(ai[k], 2)
        L0 = j1_sub(L0, j1_add(j1_scale(iv_mul(half_ak, iv_mul_int(cw0, 2)), jw0_d1), j1_scale(iv_mul_int(cJ0[k], 2), ju0)))
        ck = j1_add(j1_scale(iv_sub(ai[k], IV_ONE), an_c), j1_scale(cmult[k], p2))
        ck = j1_sub(ck, j1_add(j1_scale(iv_mul(half_ak, iv_mul_int(cw0, 4)), jw0_d2), j1_scale(iv_mul_int(cJ0[k], 4), ju0_p)))
        LY.append(j1_mul(t, ck))
    jHw0: Jet1 = E["jHw0"]  # type: ignore[assignment]
    jK0: Jet1 = E["jK0"]  # type: ignore[assignment]
    ju: Jet1 = E["ju"]  # type: ignore[assignment]
    return (t, jHw0, L0, LY[0], LY[1], LY[2], jK0, ju)


def verify_ball_tri_recursive(
    C: Constants3D,
    prog: SymProg,
    dN: int,
    rows: Sequence[CompiledRow],
    cw0: Iv,
    ai: Tuple[Iv, Iv, Iv],
    cmult: Tuple[Iv, Iv, Iv],
    cJ0: Tuple[Iv, Iv, Iv],
    ta_int: int,
    tb_int: int,
    depth: int,
) -> None:
    E = eval_radial_taylor1(C, ta_int, tb_int)
    vals = prog.eval_j1(eval_ball_prims(C, cw0, ai, cmult, cJ0, E))
    dt_c: Iv = E["dt"]  # type: ignore[assignment]
    B_lo = eval_compiled_bern_d2_lo(dN, rows, vals, dt_c, "BallTri")
    max_sp = 8 + 2 * depth
    if max_sp > 15:
        max_sp = 15
    if certify_bernstein_pos_lo(dN, B_lo, max_sp):
        return
    if depth >= 22:
        fail(f"Ball tri failed at t=[{ta_int / float(ONE_SHIFT):.8f}, {tb_int / float(ONE_SHIFT):.8f}]")
    tm_int = (ta_int + tb_int) >> 1
    verify_ball_tri_recursive(C, prog, dN, rows, cw0, ai, cmult, cJ0, ta_int, tm_int, depth + 1)
    verify_ball_tri_recursive(C, prog, dN, rows, cw0, ai, cmult, cJ0, tm_int, tb_int, depth + 1)


def precompile_outer_zoneB_vertex(
    C: Constants3D,
    invRsq: Tuple[Iv, Iv, Iv],
    cw0: Iv,
    w_sl_B: StaticSymSlices,
    ai: Tuple[Iv, Iv, Iv],
    active_k: Tuple[bool, bool, bool],
    cJ0: Tuple[Iv, Iv, Iv],
    j_sl_B: Sequence[Optional[StaticSymSlices]],
) -> Tuple[SymProg, int, List[CompiledRow]]:
    # Primitives: 1:t, 2:jw0, 3:L0, 4:LY0, 5:LY1, 6:LY2, 7:ju0
    prog = SymProg(7)
    st = s_var(1)
    sjw0 = s_var(2)
    sL0 = s_var(3)
    sLY = (s_var(4), s_var(5), s_var(6))
    sju0 = s_var(7)

    st2 = s_mul(prog, st, st)
    tp = (s_const(IV_ONE), st, st2, s_mul(prog, st2, st))
    One = ps_const(s_const(IV_ONE))
    U = (ps_coord(0, s_const(IV_ONE)), ps_coord(1, s_const(IV_ONE)), ps_coord(2, s_const(IV_ONE)))
    Ep = (
        ps_coord(0, s_scale_iv(invRsq[0], st)),
        ps_coord(1, s_scale_iv(invRsq[1], st)),
        ps_coord(2, s_scale_iv(invRsq[2], st)),
    )
    Y = (ps_coord(0, st), ps_coord(1, st), ps_coord(2, st))
    uE = ps_sub(One, ps_add(ps_add(Ep[0], Ep[1]), Ep[2]))
    uE2 = ps_mul(prog, uE, uE)
    uE3 = ps_mul(prog, uE2, uE)

    Pw = w_sl_B.eval_M(prog, tp)
    uE3_Pw = ps_mul(prog, uE3, Pw)
    W_val = ps_add(ps_const(s_scale_iv(cw0, sjw0)), uE3_Pw)

    Lin = ps_add(
        ps_const(sL0),
        ps_add(ps_add(ps_scale_s(prog, sLY[0], U[0]), ps_scale_s(prog, sLY[1], U[1])), ps_scale_s(prog, sLY[2], U[2])),
    )
    Lin = ps_sub(Lin, ps_scale_iv(C.pi2, uE3_Pw))
    uE_Pw = ps_mul(prog, uE, Pw)
    uE2_Pw = ps_mul(prog, uE2, Pw)
    for k in range(3):
        Mk = w_sl_B.eval_Mk(prog, k, tp)
        Mkk = w_sl_B.eval_Mkk(prog, k, tp)
        dg = ps_add(ps_scale_int(-3, uE2_Pw), ps_mul(prog, uE3, Mk))
        d2g = ps_add(ps_sub(ps_scale_int(6, uE_Pw), ps_scale_int(6, ps_mul(prog, uE2, Mk))), ps_mul(prog, uE3, Mkk))
        wkk_p = ps_scale_iv(invRsq[k], ps_add(ps_scale_int(2, dg), ps_scale_int(4, ps_mul(prog, Ep[k], d2g))))
        Lin = ps_sub(Lin, ps_scale_iv(iv_div_int(ai[k], 2), wkk_p))

    Jsq_sum = ps_zero(11)
    for k in range(3):
        if not active_k[k]:
            continue
        jsl = j_sl_B[k]
        if jsl is None:
            fail("Internal missing flux slice")
        M = jsl.eval_M(prog, tp)
        Mk = jsl.eval_Mk(prog, k, tp)
        Gp = ps_mul(prog, uE2, M)
        dJk_p = ps_add(Gp, ps_scale_int(2, ps_mul(prog, Ep[k], ps_add(ps_scale_int(-2, ps_mul(prog, uE, M)), ps_mul(prog, uE2, Mk)))))
        Lin = ps_sub(Lin, dJk_p)
        Gk_tot = ps_add(ps_const(s_scale_iv(iv_mul_int(cJ0[k], 2), sju0)), Gp)
        Jsq_sum = ps_add(Jsq_sum, ps_scale_iv(iv_div(IV_ONE, ai[k]), ps_mul(prog, Y[k], ps_mul(prog, Gk_tot, Gk_tot))))

    dN, rows = compile_bern_d2(ps_sub(ps_mul(prog, W_val, Lin), Jsq_sum))
    return (prog, dN, rows)


def eval_outer_zoneB_prims(
    C: Constants3D,
    cw0: Iv,
    ai: Tuple[Iv, Iv, Iv],
    cmult: Tuple[Iv, Iv, Iv],
    active_k: Tuple[bool, bool, bool],
    cJ0: Tuple[Iv, Iv, Iv],
    E: Dict[str, object],
) -> Tuple[Jet1, ...]:
    t: Jet1 = E["jt"]  # type: ignore[assignment]
    jp: Jet1 = E["jp"]  # type: ignore[assignment]
    jpd1: Jet1 = E["jpd1"]  # type: ignore[assignment]
    p2 = j1_sqr(jp)
    W_iso = j1_sub(
        j1_scale(C.Delta3_claim, j1_mul(t, p2)),
        j1_add(j1_scale_int(2, p2), j1_sqr(j1_add(jp, j1_scale_int(2, j1_mul(t, jpd1))))),
    )
    an_c = j1_scale_int(-4, j1_mul(jpd1, j1_add(jp, j1_mul(t, jpd1))))
    jw0: Jet1 = E["jw0"]  # type: ignore[assignment]
    jw0_d1: Jet1 = E["jw0_d1"]  # type: ignore[assignment]
    jw0_d2: Jet1 = E["jw0_d2"]  # type: ignore[assignment]
    ju0: Jet1 = E["ju0_rad"]  # type: ignore[assignment]
    ju0_p: Jet1 = E["ju0_rad_p"]  # type: ignore[assignment]

    L0 = j1_sub(W_iso, j1_scale(iv_mul(C.pi2, cw0), jw0))
    LY: List[Jet1] = []
    for k in range(3):
        half_ak = iv_div_int(ai[k], 2)
        L0 = j1_sub(L0, j1_scale(iv_mul(half_ak, iv_mul_int(cw0, 2)), jw0_d1))
        if active_k[k]:
            L0 = j1_sub(L0, j1_scale(iv_mul_int(cJ0[k], 2), ju0))
        ck = j1_add(j1_scale(iv_sub(ai[k], IV_ONE), an_c), j1_scale(cmult[k], p2))
        ck = j1_sub(ck, j1_scale(iv_mul(half_ak, iv_mul_int(cw0, 4)), jw0_d2))
        if active_k[k]:
            ck = j1_sub(ck, j1_scale(iv_mul_int(cJ0[k], 4), ju0_p))
        LY.append(j1_mul(t, ck))
    return (t, jw0, L0, LY[0], LY[1], LY[2], ju0)


def verify_outer_zoneB_recursive(
    C: Constants3D,
    prog: SymProg,
    dN: int,
    rows: Sequence[CompiledRow],
    cw0: Iv,
    ai: Tuple[Iv, Iv, Iv],
    cmult: Tuple[Iv, Iv, Iv],
    active_k: Tuple[bool, bool, bool],
    cJ0: Tuple[Iv, Iv, Iv],
    ta_int: int,
    tb_int: int,
    depth: int,
) -> None:
    E = eval_radial_taylor1(C, ta_int, tb_int)
    vals = prog.eval_j1(eval_outer_zoneB_prims(C, cw0, ai, cmult, active_k, cJ0, E))
    dt_c: Iv = E["dt"]  # type: ignore[assignment]
    B_lo = eval_compiled_bern_d2_lo(dN, rows, vals, dt_c, "OuterZoneB")
    max_sp = 8 + 2 * depth
    if max_sp > 15:
        max_sp = 15
    if certify_bernstein_pos_lo(dN, B_lo, max_sp):
        return
    if depth >= 22:
        fail("Outer Zone B failed")
    tm_int = (ta_int + tb_int) >> 1
    verify_outer_zoneB_recursive(C, prog, dN, rows, cw0, ai, cmult, active_k, cJ0, ta_int, tm_int, depth + 1)
    verify_outer_zoneB_recursive(C, prog, dN, rows, cw0, ai, cmult, active_k, cJ0, tm_int, tb_int, depth + 1)


def precompile_outer_zoneA_vertex(
    C: Constants3D,
    Rsq: Tuple[Iv, Iv, Iv],
    invRsq: Tuple[Iv, Iv, Iv],
    w_sl_A: StaticSymSlices,
    ai: Tuple[Iv, Iv, Iv],
    cmult: Tuple[Iv, Iv, Iv],
    active_k: Tuple[bool, bool, bool],
    j_sl_A: Sequence[Optional[StaticSymSlices]],
) -> Tuple[SymProg, int, List[CompiledRow]]:
    # Primitives: 1:s, 2:uE (= 1 - s)
    prog = SymProg(2)
    ss = s_var(1)
    suE = s_var(2)
    suE2 = s_mul(prog, suE, suE)
    suE3 = s_mul(prog, suE2, suE)
    ss2 = s_mul(prog, ss, ss)
    sp = (s_const(IV_ONE), ss, ss2, s_mul(prog, ss2, ss))

    Ep = (ps_coord(0, ss), ps_coord(1, ss), ps_coord(2, ss))
    Y = (ps_scale_iv(Rsq[0], Ep[0]), ps_scale_iv(Rsq[1], Ep[1]), ps_scale_iv(Rsq[2], Ep[2]))
    T_poly = ps_add(ps_add(Y[0], Y[1]), Y[2])
    T2_poly = ps_mul(prog, T_poly, T_poly)

    Pw = w_sl_A.eval_M(prog, sp)
    Lw = ps_scale_iv(iv_neg(C.pi2), ps_scale_s(prog, suE3, Pw))
    neg3_uE2 = s_scale_int(-3, suE2)
    six_uE = s_scale_int(6, suE)
    neg6_uE2 = s_scale_int(-6, suE2)
    for k in range(3):
        Mk = w_sl_A.eval_Mk(prog, k, sp)
        Mkk = w_sl_A.eval_Mkk(prog, k, sp)
        dg = ps_add(ps_scale_s(prog, neg3_uE2, Pw), ps_scale_s(prog, suE3, Mk))
        d2g = ps_add(ps_add(ps_scale_s(prog, six_uE, Pw), ps_scale_s(prog, neg6_uE2, Mk)), ps_scale_s(prog, suE3, Mkk))
        wkk = ps_scale_iv(invRsq[k], ps_add(ps_scale_int(2, dg), ps_scale_int(4, ps_mul(prog, Ep[k], d2g))))
        Lw = ps_sub(Lw, ps_scale_iv(iv_div_int(ai[k], 2), wkk))

    T2_W = ps_zero(2)
    for k in range(3):
        T2_W = ps_add(
            T2_W,
            ps_add(
                ps_scale_iv(iv_add(C.Delta3_claim, cmult[k]), ps_mul(prog, T_poly, Y[k])),
                ps_scale_iv(iv_sub(ai[k], IV_THREE), Y[k]),
            ),
        )

    dJ_sum = ps_zero(4)
    Jred_sq_sum = ps_zero(7)
    neg2_uE = s_scale_int(-2, suE)
    for k in range(3):
        if not active_k[k]:
            continue
        jsl = j_sl_A[k]
        if jsl is None:
            fail("Internal missing Zone A flux slice")
        M = jsl.eval_M(prog, sp)
        Mk = jsl.eval_Mk(prog, k, sp)
        dJk = ps_add(
            ps_scale_s(prog, suE2, M),
            ps_scale_int(2, ps_mul(prog, Ep[k], ps_add(ps_scale_s(prog, neg2_uE, M), ps_scale_s(prog, suE2, Mk)))),
        )
        dJ_sum = ps_add(dJ_sum, dJk)
        Jred_sq_sum = ps_add(Jred_sq_sum, ps_scale_iv(iv_div(IV_ONE, ai[k]), ps_mul(prog, Y[k], ps_mul(prog, M, M))))

    NumA_s = ps_sub(
        ps_mul(prog, Pw, ps_add(T2_W, ps_mul(prog, T2_poly, ps_sub(Lw, dJ_sum)))),
        ps_scale_s(prog, suE, ps_mul(prog, T2_poly, Jred_sq_sum)),
    )
    dN, rows = compile_bern_d2(NumA_s)
    return (prog, dN, rows)


def certify_zoneA_subtri_lo(
    d: int,
    B_lo: List[int],
    t_lo_verts: Tuple[int, int, int],
    t_hi_verts: Tuple[int, int, int],
    max_splits: int,
) -> bool:
    if t_hi_verts[0] < ONE_SHIFT and t_hi_verts[1] < ONE_SHIFT and t_hi_verts[2] < ONE_SHIFT:
        return True
    if min(B_lo) > 0:
        return True
    c0, c1, c2 = CORNER_IDS[d]
    if (
        (t_lo_verts[0] >= ONE_SHIFT and B_lo[c0] <= 0)
        or (t_lo_verts[1] >= ONE_SHIFT and B_lo[c1] <= 0)
        or (t_lo_verts[2] >= ONE_SHIFT and B_lo[c2] <= 0)
    ):
        return False
    if max_splits <= 0:
        return False
    BL, BR = split_nvb_lo(d, B_lo)
    t_lo_mid = (t_lo_verts[0] + t_lo_verts[1]) >> 1
    t_hi_mid = -((-(t_hi_verts[0] + t_hi_verts[1])) >> 1)
    if t_lo_mid >= ONE_SHIFT and BL[c2] <= 0:
        return False
    return certify_zoneA_subtri_lo(
        d, BL, (t_lo_verts[2], t_lo_verts[0], t_lo_mid), (t_hi_verts[2], t_hi_verts[0], t_hi_mid), max_splits - 1
    ) and certify_zoneA_subtri_lo(
        d, BR, (t_lo_verts[1], t_lo_verts[2], t_lo_mid), (t_hi_verts[1], t_hi_verts[2], t_hi_mid), max_splits - 1
    )


def verify_outer_zoneA_recursive(
    prog: SymProg,
    dN: int,
    rows: Sequence[CompiledRow],
    Rsq: Tuple[Iv, Iv, Iv],
    sa_int: int,
    sb_int: int,
    depth: int,
) -> None:
    max_R2_hi = max(Rsq[0][1], Rsq[1][1], Rsq[2][1])
    if -((-(sb_int * max_R2_hi)) >> PREC) < ONE_SHIFT:
        return
    sm_int = (sa_int + sb_int) >> 1
    Is: Iv = (sa_int, sb_int)
    Ism: Iv = (sm_int, sm_int)
    ds_c = iv_sub(Is, Ism)
    s: Jet1 = (Ism, IV_ONE, Is, IV_ONE, IV_ZERO)
    uE: Jet1 = (iv_sub(IV_ONE, Ism), IV_NEG_ONE, iv_sub(IV_ONE, Is), IV_NEG_ONE, IV_ZERO)
    vals = prog.eval_j1((s, uE))
    B_lo = eval_compiled_bern_d2_lo(dN, rows, vals, ds_c, "OuterZoneA", check_refute=False)
    t_lo_v = ((sa_int * Rsq[0][0]) >> PREC, (sa_int * Rsq[1][0]) >> PREC, (sa_int * Rsq[2][0]) >> PREC)
    t_hi_v = (-((-(sb_int * Rsq[0][1])) >> PREC), -((-(sb_int * Rsq[1][1])) >> PREC), -((-(sb_int * Rsq[2][1])) >> PREC))
    max_sp = 8 + 2 * depth
    if max_sp > 15:
        max_sp = 15
    if certify_zoneA_subtri_lo(dN, B_lo, t_lo_v, t_hi_v, max_sp):
        return
    if depth >= 20:
        fail("Outer Zone A failed")
    verify_outer_zoneA_recursive(prog, dN, rows, Rsq, sa_int, sm_int, depth + 1)
    verify_outer_zoneA_recursive(prog, dN, rows, Rsq, sm_int, sb_int, depth + 1)


# ============================================================================
# CLI & Main Driver
# ============================================================================
def run_verifier(argv: Sequence[str]) -> int:
    third = iv_rat(1, 3)
    if not (third[0] < third[1] and third[1] - third[0] == 1):
        fail("160-bit dyadic outward rounding self-test failed")

    json_path = ""
    overclaim_num = 0
    overclaim_den = 1
    drop_tri_idx = -1
    zero_flux_target = ""

    i = 1
    while i < len(argv):
        arg = argv[i]
        if arg == "--tamper-overclaim-delta":
            if i + 1 >= len(argv):
                fail("Missing argument for --tamper-overclaim-delta")
            i += 1
            val = argv[i]
            if "/" in val:
                p_s, q_s = val.split("/", 1)
                overclaim_num = int(p_s)
                overclaim_den = int(q_s)
            else:
                overclaim_num = int(val)
                overclaim_den = 1
            if overclaim_num <= 0 or overclaim_den <= 0:
                fail("Invalid overclaim fraction")
        elif arg == "--tamper-drop-triangle":
            if i + 1 >= len(argv):
                fail("Missing argument for --tamper-drop-triangle")
            i += 1
            drop_tri_idx = int(argv[i])
        elif arg == "--tamper-zero-flux":
            if i + 1 >= len(argv):
                fail("Missing argument for --tamper-zero-flux")
            i += 1
            zero_flux_target = argv[i]
        elif not arg.startswith("-") and not json_path:
            json_path = arg
        else:
            fail(f"Unknown CLI argument: {arg}")
        i += 1

    if not json_path:
        json_path = "certificate_data.json"

    try:
        with open(json_path, "r", encoding="utf-8") as fh:
            root = json.load(fh)
    except Exception as exc:
        fail(f"Cannot open {json_path}: {exc}")

    C = Constants3D()
    if overclaim_num > 0:
        C.overclaim_delta = iv_rat(overclaim_num, overclaim_den)
        C.Delta3_claim = iv_sub(C.Delta3, C.overclaim_delta)

    print("[1/5] Self-certified 160-bit dyadic constants:", flush=True)
    print(f"  pi      in {iv_to_dec(C.pi)}", flush=True)
    print(f"  j_{{3/2}} in {iv_to_dec(C.j32)}", flush=True)
    print(f"  Delta_3 in {iv_to_dec(C.Delta3)}", flush=True)

    thresh_hw0 = iv_rat(693, 1000)[1]
    for b in range(256):
        Eb = eval_radial_taylor1(C, (b << PREC) >> 8, ((b + 1) << PREC) >> 8)
        hw0_iv: Iv = Eb["Hw0"]  # type: ignore[assignment]
        if not (hw0_iv[0] > thresh_hw0):
            fail(f"Hw0 > 693/1000 failed at b={b}")
    print("  Certified Hw0(t) > 0.693 on all of [0, 1].", flush=True)

    jr1 = root["regime1"]
    if jr1["h1_num"] != 1 or jr1["h1_den"] != 8:
        fail("Regime I h1 must be 1/8")
    r1_den = int(jr1["denom"])
    R1: Dict[str, object] = {
        "denom": r1_den,
        "P1": [iv_rat(int(x), r1_den) for x in jr1["c_P1"]],
        "PAs": [iv_rat(int(x), r1_den) for x in jr1["c_PAs"]],
        "P2": [[iv_rat(int(x), r1_den) for x in row] for row in jr1["c_P2"]],
        "Q2": [[iv_rat(int(x), r1_den) for x in row] for row in jr1["c_Q2"]],
        "delta1": iv_rat(int(jr1["delta1"]), r1_den),
        "cq1": iv_rat(int(jr1["c_quad1"]), r1_den),
        "cq2": iv_rat(int(jr1["c_quad2"]), r1_den),
    }
    if zero_flux_target == "regime1":
        R1["PAs"] = [IV_ZERO] * 5
        R1["Q2"] = [[IV_ZERO] * 5 for _ in range(10)]

    # Stage [2/5]: Parse & check exact 72-triangle partition and integer Bernstein-to-monomial identities
    def norm_tri_key(dg: int, verts: Sequence[Tuple[int, int]]) -> str:
        mul = 16 // dg
        if dg * mul != 16:
            fail("Unsupported pq_denom")
        pts = sorted((p * mul, q * mul) for (p, q) in verts)
        return f"{pts[0][0]},{pts[0][1]};{pts[1][0]},{pts[1][1]};{pts[2][0]},{pts[2][1]}"

    T_BM3 = build_T_BM_int(3)
    jtris = root["triangles"]
    zero_flux_tri = int(zero_flux_target) if (zero_flux_target and zero_flux_target != "regime1") else -1

    present_keys: List[str] = []
    tris: List[Dict[str, object]] = []
    for raw_ti, jt in enumerate(jtris):
        if raw_ti == drop_tri_idx:
            continue
        kind = str(jt["kind"])
        pq_denom = int(jt["pq_denom"])
        R_den = int(jt["R_den"])
        denom = int(jt["denom"])
        deg = int(jt["deg"])
        if deg != 3:
            fail("Expected deg == 3")
        verts_num = [(int(jt["verts_num"][i][0]), int(jt["verts_num"][i][1])) for i in range(3)]
        R_num = [int(jt["R_num"][i]) for i in range(3)]
        g_int = [(int(jt["g_int"][i][0]), int(jt["g_int"][i][1])) for i in range(3)]
        flux_int: List[List[List[int]]] = [[[] for _ in range(3)] for _ in range(3)]
        for i_v in range(3):
            for k in range(3):
                fk = f"{i_v}_{k}"
                if fk in jt["flux_int"]:
                    arr = [int(x) for x in jt["flux_int"][fk]]
                    if len(arr) != 21:
                        fail("Expected 21 flux coeffs")
                    if raw_ti == zero_flux_tri:
                        arr = [0] * 21
                    flux_int[i_v][k] = arr
                else:
                    p_n, q_n = verts_num[i_v]
                    if not (p_n + q_n == pq_denom and (k == 0 or (k == 1 and p_n == 0))):
                        fail("Missing active flux block")
        bw_int = [int(x) for x in jt["bw_int"]]
        cw_int = [int(x) for x in jt["cw_int"]]
        if len(bw_int) != 21 or len(cw_int) != 21:
            fail("Expected 21 weight coeffs")
        if cw_int[0] != bw_int[0]:
            fail("cw_int[0] != bw_int[0]")
        for r in range(20):
            s_val = sum(T_BM3[r][c_idx] * bw_int[1 + c_idx] for c_idx in range(20))
            if s_val != cw_int[1 + r]:
                fail("Bernstein-to-monomial integer identity failed")
        present_keys.append(norm_tri_key(pq_denom, verts_num))
        tris.append({
            "raw_ti": raw_ti,
            "kind": kind,
            "pq_denom": pq_denom,
            "R_den": R_den,
            "denom": denom,
            "verts_num": verts_num,
            "R_num": R_num,
            "g_int": g_int,
            "flux_int": flux_int,
            "bw_int": bw_int,
            "cw_int": cw_int,
        })

    required_keys: List[str] = []

    def add_req(dg: int, m_lo: int, m_hi: int) -> None:
        for m in range(m_lo, m_hi):
            for idx_i in range(m + 1):
                required_keys.append(norm_tri_key(dg, [(idx_i, m - idx_i), (idx_i + 1, m - idx_i), (idx_i, m - idx_i + 1)]))
            for idx_i in range(m):
                required_keys.append(norm_tri_key(dg, [(idx_i + 1, m - idx_i), (idx_i + 1, m - 1 - idx_i), (idx_i, m - idx_i)]))

    add_req(16, 2, 4)
    add_req(8, 2, 8)
    present_keys.sort()
    required_keys.sort()
    if present_keys != required_keys:
        fail("Trapezoid mesh partition failed exact coverage check")
    print("[2/5] Verified exact 72-triangle partition of trapezoid {1/8 <= p + q <= 1} and exact Bernstein integer identities.", flush=True)

    # Precompile Regime I & run preflight corner sanity checks near t=0, t=1/2, t=1
    r1_prog, r1_Hw, r1_Num = precompile_regime1(C, R1)
    for r1_ta, r1_tb in ((0, ONE_SHIFT >> 7), ((31 << PREC) >> 6, (32 << PREC) >> 6), ((61 << PREC) >> 6, (62 << PREC) >> 6)):
        prims_chk, dt_chk = eval_regime1_prims(C, R1, r1_ta, r1_tb)
        vals_chk = r1_prog.eval_j1(prims_chk)
        eval_compiled_tensor_lo(r1_Hw, 2, vals_chk, dt_chk, "Regime1_Hw")
        eval_compiled_tensor_lo(r1_Num, 5, vals_chk, dt_chk, "Regime1")

    tri_order = list(range(len(tris)))
    E_preflight = [
        eval_radial_taylor1(C, 0, ONE_SHIFT >> 7),
        eval_radial_taylor1(C, (60 << PREC) >> 7, (61 << PREC) >> 7),
        eval_radial_taylor1(C, (118 << PREC) >> 7, (119 << PREC) >> 7),
    ]
    unit_sc0 = (IV_ONE, IV_ONE, IV_ONE)
    for ti0 in tri_order:
        T0 = tris[ti0]
        kind0 = str(T0["kind"])
        R_num0 = T0["R_num"]  # type: ignore[assignment]
        R_den0 = int(T0["R_den"])  # type: ignore[arg-type]
        denom0 = int(T0["denom"])  # type: ignore[arg-type]
        pq_denom0 = int(T0["pq_denom"])  # type: ignore[arg-type]
        cw_int0 = T0["cw_int"]  # type: ignore[assignment]
        verts_num0 = T0["verts_num"]  # type: ignore[assignment]
        g_int0 = T0["g_int"]  # type: ignore[assignment]
        flux_int0 = T0["flux_int"]  # type: ignore[assignment]
        R_iv0 = (iv_rat(R_num0[0], R_den0), iv_rat(R_num0[1], R_den0), iv_rat(R_num0[2], R_den0))
        Rsq0 = (iv_sqr(R_iv0[0]), iv_sqr(R_iv0[1]), iv_sqr(R_iv0[2]))
        invRsq0 = (iv_div(IV_ONE, Rsq0[0]), iv_div(IV_ONE, Rsq0[1]), iv_div(IV_ONE, Rsq0[2]))
        cw0_arr = [iv_rat(cw_int0[m], denom0) for m in range(21)]
        w_sl0 = StaticSymSlices(cw0_arr, invRsq0 if kind0 == "outer" else unit_sc0, True)
        for vi0 in range(3):
            p_n0, q_n0 = verts_num0[vi0]
            ai0 = pq_to_a_iv(p_n0, q_n0, pq_denom0)
            g1_0 = iv_rat(g_int0[vi0][0], denom0)
            g2_0 = iv_rat(g_int0[vi0][1], denom0)
            cmult0 = (g1_0, g2_0, iv_neg(iv_add(g1_0, g2_0)))
            act0 = (len(flux_int0[vi0][0]) > 0, len(flux_int0[vi0][1]) > 0, len(flux_int0[vi0][2]) > 0)
            cJ_vecs0 = [[iv_rat(flux_int0[vi0][k][m], denom0) for m in range(21)] if act0[k] else [] for k in range(3)]
            cJ0_0 = (
                cJ_vecs0[0][0] if act0[0] else IV_ZERO,
                cJ_vecs0[1][0] if act0[1] else IV_ZERO,
                cJ_vecs0[2][0] if act0[2] else IV_ZERO,
            )
            if kind0 == "ball":
                jsl0 = [StaticSymSlices(cJ_vecs0[k], unit_sc0, False) for k in range(3)]
                pr0, dN0, rw0 = precompile_ball_vertex(C, cw0_arr[0], w_sl0, ai0, cJ0_0, jsl0)
                for E_mid0 in E_preflight:
                    dt_mid0: Iv = E_mid0["dt"]  # type: ignore[assignment]
                    v0 = pr0.eval_j1(eval_ball_prims(C, cw0_arr[0], ai0, cmult0, cJ0_0, E_mid0))
                    eval_compiled_bern_d2_lo(dN0, rw0, v0, dt_mid0, "BallTri")
            else:
                jslB0 = [StaticSymSlices(cJ_vecs0[k], invRsq0, False) if act0[k] else None for k in range(3)]
                pr0, dN0, rw0 = precompile_outer_zoneB_vertex(C, invRsq0, cw0_arr[0], w_sl0, ai0, act0, cJ0_0, jslB0)
                for E_mid0 in E_preflight:
                    dt_mid0 = E_mid0["dt"]  # type: ignore[assignment]
                    v0 = pr0.eval_j1(eval_outer_zoneB_prims(C, cw0_arr[0], ai0, cmult0, act0, cJ0_0, E_mid0))
                    eval_compiled_bern_d2_lo(dN0, rw0, v0, dt_mid0, "OuterZoneB")

    # Stage [3/5]: Verify Regime I corner triangle
    print("[3/5] Verifying Regime I corner triangle (0 <= p + q <= 1/8)...", flush=True)
    for it in range(63):
        verify_regime1_It_recursive(C, R1, r1_prog, r1_Hw, r1_Num, (it << PREC) >> 6, ((it + 1) << PREC) >> 6, 0)
    t_63_64 = (63 << PREC) >> 6
    t_255_256 = (255 << PREC) >> 8
    t_1023_1024 = (1023 << PREC) >> 10
    verify_regime1_It_recursive(C, R1, r1_prog, r1_Hw, r1_Num, t_63_64, t_255_256, 0)
    verify_regime1_It_recursive(C, R1, r1_prog, r1_Hw, r1_Num, t_255_256, t_1023_1024, 0)
    verify_regime1_It_recursive(C, R1, r1_prog, r1_Hw, r1_Num, t_1023_1024, THRESH_NEAR1, 0)
    verify_regime1_It_recursive(C, R1, r1_prog, r1_Hw, r1_Num, THRESH_NEAR1, ONE_SHIFT, 0)
    print("  Regime I PASSED continuum verification!", flush=True)

    # Stage [4/5]: Verify all 72 trapezoid triangles
    print("[4/5] Verifying all 72 trapezoid triangles (algebraic weight + algebraic exterior + continuum interior)...", flush=True)
    n_ball_ok = 0
    n_outer_ok = 0
    unit_scales = (IV_ONE, IV_ONE, IV_ONE)

    for ti in tri_order:
        T = tris[ti]
        kind = str(T["kind"])
        R_num = T["R_num"]  # type: ignore[assignment]
        R_den = int(T["R_den"])  # type: ignore[arg-type]
        denom = int(T["denom"])  # type: ignore[arg-type]
        pq_denom = int(T["pq_denom"])  # type: ignore[arg-type]
        bw_int = T["bw_int"]  # type: ignore[assignment]
        cw_int = T["cw_int"]  # type: ignore[assignment]
        verts_num = T["verts_num"]  # type: ignore[assignment]
        g_int = T["g_int"]  # type: ignore[assignment]
        flux_int = T["flux_int"]  # type: ignore[assignment]

        R_iv = (iv_rat(R_num[0], R_den), iv_rat(R_num[1], R_den), iv_rat(R_num[2], R_den))
        Rsq = (iv_sqr(R_iv[0]), iv_sqr(R_iv[1]), iv_sqr(R_iv[2]))
        invRsq = (iv_div(IV_ONE, Rsq[0]), iv_div(IV_ONE, Rsq[1]), iv_div(IV_ONE, Rsq[2]))

        if kind == "ball":
            if not (R_num[0] == R_den and R_num[1] == R_den and R_num[2] == R_den):
                fail("Ball cert must have R == (1, 1, 1)")
            if not (bw_int[0] > 0):
                fail("Ball bw_int[0] <= 0")
            for j in range(1, 21):
                if not (693 * bw_int[0] + 1000 * bw_int[j] > 0):
                    fail("Ball Bernstein weight positivity failed")
        elif kind == "outer":
            if not (R_num[0] > R_den and R_num[1] > R_den and R_num[2] > R_den):
                fail("Outer cert must have R_k > 1")
            if not (bw_int[0] >= 0):
                fail("Outer bw_int[0] < 0")
            for j in range(1, 21):
                if not (bw_int[j] > 0):
                    fail("Outer Bernstein weight positivity failed")
        else:
            fail(f"Unknown triangle kind: {kind}")

        cw = [iv_rat(cw_int[m], denom) for m in range(21)]
        w_sl_unit = StaticSymSlices(cw, unit_scales, True)
        w_sl_B = StaticSymSlices(cw, invRsq, True) if kind == "outer" else w_sl_unit

        for vi in range(3):
            p_n, q_n = verts_num[vi]
            if not (p_n >= 0 and q_n >= 0 and p_n + q_n <= pq_denom):
                fail("Vertex outside ordered simplex")
            ai = pq_to_a_iv(p_n, q_n, pq_denom)
            g1 = iv_rat(g_int[vi][0], denom)
            g2 = iv_rat(g_int[vi][1], denom)
            cmult = (g1, g2, iv_neg(iv_add(g1, g2)))

            for j in range(3):
                for k in range(j, 3):
                    t_jk = iv_mul(iv_add(iv_mul(iv_add(C.Delta3_claim, cmult[k]), Rsq[j]), iv_sub(ai[k], IV_THREE)), Rsq[k])
                    t_kj = iv_mul(iv_add(iv_mul(iv_add(C.Delta3_claim, cmult[j]), Rsq[k]), iv_sub(ai[j], IV_THREE)), Rsq[j])
                    M_ext = iv_add(t_jk, t_kj)
                    if not (M_ext[0] > 0):
                        fail(f"Algebraic exterior positivity failed on tri {ti}")

            act_list = [len(flux_int[vi][0]) > 0, len(flux_int[vi][1]) > 0, len(flux_int[vi][2]) > 0]
            active_k = (act_list[0], act_list[1], act_list[2])
            cJ_vecs: List[List[Iv]] = [
                [iv_rat(flux_int[vi][k][m], denom) for m in range(21)] if active_k[k] else []
                for k in range(3)
            ]
            cJ0 = (
                cJ_vecs[0][0] if active_k[0] else IV_ZERO,
                cJ_vecs[1][0] if active_k[1] else IV_ZERO,
                cJ_vecs[2][0] if active_k[2] else IV_ZERO,
            )

            if kind == "ball":
                if not (active_k[0] and active_k[1] and active_k[2]):
                    fail("Ball vertex missing active flux")
                j_sl_ball = [StaticSymSlices(cJ_vecs[k], unit_scales, False) for k in range(3)]
                prog_b, dN_b, rows_b = precompile_ball_vertex(C, cw[0], w_sl_unit, ai, cJ0, j_sl_ball)
                for it in range(128):
                    verify_ball_tri_recursive(
                        C, prog_b, dN_b, rows_b, cw[0], ai, cmult, cJ0, (it << PREC) >> 7, ((it + 1) << PREC) >> 7, 0
                    )
            else:
                j_sl_B = [StaticSymSlices(cJ_vecs[k], invRsq, False) if active_k[k] else None for k in range(3)]
                j_sl_A = [StaticSymSlices(cJ_vecs[k], unit_scales, False) if active_k[k] else None for k in range(3)]
                prog_zB, dN_zB, rows_zB = precompile_outer_zoneB_vertex(
                    C, invRsq, cw[0], w_sl_B, ai, active_k, cJ0, j_sl_B
                )
                for it in range(128):
                    verify_outer_zoneB_recursive(
                        C, prog_zB, dN_zB, rows_zB, cw[0], ai, cmult, active_k, cJ0, (it << PREC) >> 7, ((it + 1) << PREC) >> 7, 0
                    )
                prog_zA, dN_zA, rows_zA = precompile_outer_zoneA_vertex(
                    C, Rsq, invRsq, w_sl_unit, ai, cmult, active_k, j_sl_A
                )
                for is_idx in range(64):
                    verify_outer_zoneA_recursive(
                        prog_zA, dN_zA, rows_zA, Rsq, (is_idx << PREC) >> 6, ((is_idx + 1) << PREC) >> 6, 0
                    )

        if kind == "ball":
            n_ball_ok += 1
        else:
            n_outer_ok += 1

    print(
        f"[5/5] ALL CERTIFICATES PASSED CONTINUUM VERIFICATION! "
        f"(1 Regime I corner + {n_ball_ok} Unit-Ball triangles + {n_outer_ok} Outer-Ellipsoid triangles = 73/73 verified)",
        flush=True,
    )
    print("DYADIC_160BIT_CERTIFIED: ThreeDimPPW <= 3*j_{3/2,1}^2/pi^2 (regions=73)", flush=True)
    return 0


def main() -> int:
    try:
        return run_verifier(sys.argv)
    except VerificationFailure as exc:
        sys.stderr.write(f"VERIFICATION FAILED: {exc}\n")
        return 1
    except Exception as exc:
        sys.stderr.write(f"VERIFICATION FAILED: unexpected error: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
