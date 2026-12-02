#!/usr/bin/env python3
"""Independent exact rational (fractions.Fraction) certificate verifier for all four
planar opaque set lower bounds proved in TruthMines/OpaqueSets/.

Uses zero floating-point arithmetic: all trigonometric enclosures are verified via the exact
alternating Taylor polynomials proved in TruthMines/OpaqueSets/TrigBounds.lean:
  - sin_ge_poly7(x) = x - x^3/6 + x^5/120 - x^7/5040       (for x >= 0)
  - sin_le_poly5(x) = x - x^3/6 + x^5/120                  (for x >= 0)
  - cos_ge_poly6(x) = 1 - x^2/2 + x^4/24 - x^6/720         (all x)
  - cos_le_poly8(x) = 1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320  (all x)

Verifies:
  1. Unrestricted unit square:      2 + 1472 / 10^6   (2.001472)
  2. Interior unit square:          2 + 331 / 10^5    (2.003310)
  3. Unrestricted unit disk:        pi + 894 / 10^7   (pi + 8.94e-5), incl. all 3^6 = 729 vertices
  4. Unrestricted equilateral tri:  3/2 + 166 / 10^6  (1.500166), incl. all 4 tangent-dual bounds
                                    and all 11 Lagrange subinterval inequalities
"""

from fractions import Fraction
import itertools
import sys

F = Fraction


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"Certificate check FAILED: {msg}")


def sin_ge_poly7(x: Fraction) -> Fraction:
    return x - x**3 / 6 + x**5 / 120 - x**7 / 5040


def sin_le_poly5(x: Fraction) -> Fraction:
    return x - x**3 / 6 + x**5 / 120


def cos_ge_poly6(x: Fraction) -> Fraction:
    return 1 - x**2 / 2 + x**4 / 24 - x**6 / 720


def cos_le_poly8(x: Fraction) -> Fraction:
    return 1 - x**2 / 2 + x**4 / 24 - x**6 / 720 + x**8 / 40320


def verify_trig_and_radical_enclosures() -> None:
    """Verify every rational enclosure in pure exact Fraction arithmetic (no floats)."""
    pi_lo = F(3141592, 10**6)
    pi_hi = F(3141593, 10**6)
    check(F(14142135, 10**7) ** 2 < 2 < F(14142136, 10**7) ** 2, "sqrt(2) enclosure")
    check(F(17320508, 10**7) ** 2 < 3 < F(17320509, 10**7) ** 2, "sqrt(3) enclosure")

    # Triangle enclosures (zeta = 19/100, kappa = 60/100)
    check(F(1888588, 10**7) < sin_ge_poly7(F(19, 100)), "sin(0.19) lower")
    check(sin_le_poly5(F(19, 100)) < F(1888590, 10**7), "sin(0.19) upper")
    check(F(9820042, 10**7) < cos_ge_poly6(F(19, 100)), "cos(0.19) lower")
    check(cos_le_poly8(F(19, 100)) < F(9820043, 10**7), "cos(0.19) upper")
    check(cos_le_poly8(F(19, 200)) < F(9954910, 10**7), "cos(0.095) upper")
    check(F(5646424, 10**7) < sin_ge_poly7(F(60, 100)), "sin(0.60) lower")
    check(sin_le_poly5(F(60, 100)) < F(5646481, 10**7), "sin(0.60) upper")
    check(F(8253351, 10**7) < cos_ge_poly6(F(60, 100)), "cos(0.60) lower")
    check(cos_le_poly8(F(60, 100)) < F(8253357, 10**7), "cos(0.60) upper")

    # Disk enclosures (k_opp = 3483/10000, k_adj = 3535/10000)
    check(F(3412980, 10**7) < sin_ge_poly7(F(3483, 10000)), "sin(0.3483) lower")
    check(cos_le_poly8(F(3483, 10000)) < F(9399552, 10**7), "cos(0.3483) upper")
    check(F(3461816, 10**7) < sin_ge_poly7(F(3535, 10000)), "sin(0.3535) lower")
    check(cos_le_poly8(F(3535, 10000)) < F(9381676, 10**7), "cos(0.3535) upper")
    check(F(1744021, 10**7) < sin_ge_poly7(pi_lo / 6 - F(3483, 10000)), "sin(pi/6 - 0.3483) lower")
    check(sin_le_poly5(pi_hi / 6 - F(3483, 10000)) < F(1744040, 10**7), "sin(pi/6 - 0.3483) upper")
    check(F(1692795, 10**7) < sin_ge_poly7(pi_lo / 6 - F(3535, 10000)), "sin(pi/6 - 0.3535) lower")
    check(sin_le_poly5(pi_hi / 6 - F(3535, 10000)) < F(1692820, 10**7), "sin(pi/6 - 0.3535) upper")

    # Unit square enclosures (unrestricted kappa = 48/100, interior kappa = 3929/10000)
    check(F(3006727, 10**7) < sin_ge_poly7(pi_lo / 4 - F(48, 100)), "sin(pi/4 - 0.48) lower")
    check(cos_le_poly8(pi_lo / 4 - F(48, 100)) < F(9537274, 10**7), "cos(pi/4 - 0.48) upper")
    check(F(3824976, 10**7) < sin_ge_poly7(pi_lo / 4 - F(3929, 10000)), "sin(pi/4 - 0.3929) lower")
    check(cos_le_poly8(pi_lo / 4 - F(3929, 10000)) < F(9239565, 10**7), "cos(pi/4 - 0.3929) upper")
    check(F(3828690, 10**7) < sin_ge_poly7(F(3929, 10000)), "sin(0.3929) lower")
    check(cos_le_poly8(F(3929, 10000)) < F(9238027, 10**7), "cos(0.3929) upper")


def verify_unit_square_unrestricted() -> None:
    """Exact rational verification of TruthMines/OpaqueSets/UnitSquare.lean (unrestricted)."""
    sq2_lo = F(14142135, 10**7)
    sq2_hi = F(14142136, 10**7)
    pi_hi = F(3141593, 10**6)
    eta = F(1, 10**9)
    delta = F(1472, 10**6)
    mu = F(63, 4)
    c_mu = F(3596, 10000)
    t = F(5586, 10000)
    k_out = F(17995, 10**6)
    gap_lb = F(52620, 10**6)
    c_hi = delta + sq2_hi * eta

    cs_lhs = (mu + c_mu / sq2_lo - F(3006727, 10**7)) ** 2 + (c_mu / sq2_lo + F(9537274, 10**7)) ** 2
    check(cs_lhs <= mu**2, "unrestricted square Lagrange CS")

    check(
        F(2503677, 10**6) / 2
        < t**2 + F(261150, 10**6) ** 2 + ((F(2503674, 10**6) - 1) / sq2_hi) * (t + F(261150, 10**6)),
        "unrestricted square diag bound",
    )

    gap_branch = (2 * gap_lb**2 - mu * gap_lb * c_hi) / (2 * sq2_hi) - pi_hi / 2 * eta
    check(delta < gap_branch, "unrestricted square gap branch")

    a = c_mu**2 / sq2_hi
    b = -(k_out + mu * c_mu * c_hi / (2 * sq2_hi))
    c = k_out * (1 / sq2_hi - t - eta) - pi_hi / 2 * eta - delta
    check(a > 0 and 4 * a * c - b**2 > 0, "unrestricted square quadratic discriminant > 0")


def verify_unit_square_interior() -> None:
    """Exact rational verification of TruthMines/OpaqueSets/UnitSquare.lean (interior)."""
    sq2_lo = F(14142135, 10**7)
    sq2_hi = F(14142136, 10**7)
    pi_hi = F(3141593, 10**6)
    eta = F(1, 10**9)
    delta = F(331, 10**5)
    mu = F(15)
    c_mu = F(46667, 100000)
    t = F(5314, 10000)

    R_in = (1 + 4 * eta) / sq2_lo
    v_max = R_in - t
    check(R_in > 0 and 0 <= v_max < t, "interior square geometry")
    check((F(1, 2) + 2 * eta) ** 2 * 2 <= R_in**2, "interior square circumradius")

    cs_lhs = (mu + c_mu / sq2_lo - F(3824976, 10**7)) ** 2 + (c_mu / sq2_lo + F(9239565, 10**7)) ** 2
    check(cs_lhs <= mu**2, "interior square Lagrange CS")

    gap_lb = F(82276, 10**6)
    A_lb = F(81997, 10**6)
    check(gap_lb <= 2 * (t * F(3828690, 10**7) - v_max * F(9238027, 10**7)), "interior square gap")
    check(A_lb <= c_mu * (1 / sq2_hi - t - eta), "interior square A_lb")
    c_hi = delta + sq2_hi * eta
    check(mu * c_hi <= A_lb, "interior square mu*c_hi <= A_lb")
    lhs = (2 * A_lb**2 - mu * A_lb * c_hi) / (4 * R_in) - pi_hi / 2 * eta
    check(delta < lhs, "interior square final contradiction")


def verify_unit_disk() -> None:
    """Exact rational verification of TruthMines/OpaqueSets/UnitDisk.lean (all 729 vertices)."""
    R = 1 + F(335, 10**5)
    t = F(945, 1000)
    h = F(337174, 10**6)
    sq3_lo = F(17320508, 10**7)
    sq3_hi = F(17320509, 10**7)
    pi_hi = F(3141593, 10**6)
    eta = F(1, 10**9)
    delta = F(894, 10**7)

    check(R**2 <= t**2 + h**2, "disk cap chord half-width")
    check(R * sq3_hi / 2 < t, "disk 6-cap disjointness")
    check(F(1154700, 10**6) * sq3_hi <= 2, "disk 2/sqrt(3) lower bound")

    Ko = F(7578634, 10**9)
    Ka = F(9370667, 10**9)
    check(Ko <= F(1744021, 10**7) ** 2 / (4 * R), "disk Ko bound")
    check(Ka <= F(1692795, 10**7) ** 2 / (2 * (t + h * sq3_hi)), "disk Ka bound")

    # Exhaustive 3^6 = 729 extreme-point verification of diskVertVal
    mo = (0, 1154700, 1154700)
    mp = (1000000, 0, 1154700)
    mm = (1000000, 1154700, 0)
    min_val = None
    for c in itertools.product(range(3), repeat=6):
        opp = mo[c[0]] * mo[c[3]] + mo[c[1]] * mo[c[4]] + mo[c[2]] * mo[c[5]]
        adj = sum(mp[c[i]] * mm[c[(i + 1) % 6]] for i in range(6))
        val = 7578634 * opp + 9370667 * adj
        if min_val is None or val < min_val:
            min_val = val
    check(min_val == 29561643184900000000, f"disk 729-vertex minimum mismatch: {min_val}")

    Cq = F(min_val, 10**21)
    R0 = 1 - t - eta
    k_out = (R - 1) / R
    check(2 * Cq * R0 < k_out, "disk slope monotonicity in Bout")
    check(delta < Cq * R0**2 - pi_hi / 2 * eta, "disk case 2 final bound")
    check(delta < k_out * R0 - pi_hi / 2 * eta, "disk case 1 (Bout >= R0) bound")


def verify_equilateral_triangle() -> None:
    """Exact rational verification of TruthMines/OpaqueSets/EquilateralTriangle.lean:
    all 4 Pythagorean tangent-dual endpoint bounds, all 11 Lagrange subintervals, and
    the final Bout linear + negative-discriminant quadratic contradiction."""
    sq3_lo = F(17320508, 10**7)
    sq3_hi = F(17320509, 10**7)
    pi_hi = F(3141593, 10**6)
    sz_lo = F(1888588, 10**7)
    cz_lo = F(9820042, 10**7)
    sk_lo, sk_hi = F(5646424, 10**7), F(5646481, 10**7)
    ck_lo, ck_hi = F(8253351, 10**7), F(8253357, 10**7)

    # --- 1. All 4 Pythagorean tangent-dual derivations (from 3 rational unit vectors) ---
    # 1R: lower bound on p0*sk - p1*ck for p in triX1
    ux, uy = F(2419, 2581), F(900, 2581)
    check(ux**2 + uy**2 == 1, "1R unit vector")
    rD2_ub = ux * F(3, 4) + uy * (sq3_hi / 4) + (1 - (ux * sq3_lo / 2 + uy / 2) * cz_lo) / (2 * sz_lo)
    check(rD2_ub <= F(937910, 10**6), "1R disk tangent rhs")
    det_lo = -(sq3_hi / 2) * uy - F(1, 2) * ux
    det_hi = -(sq3_lo / 2) * uy - F(1, 2) * ux
    check(F(-7706017, 10**7) < det_lo <= det_hi < F(-7706016, 10**7), "1R det enclosure")
    l1_lo = (-uy * sk_lo - ux * ck_lo) / F(-7706017, 10**7)
    l2_hi = (F(1, 2) * sk_lo - (sq3_hi / 2) * ck_hi) / F(-7706016, 10**7)
    check(F(1259306, 10**6) < l1_lo and 0 < l2_hi < F(561173, 10**6), "1R multipliers")
    pR_lb = F(1259306, 10**6) * (F(92, 100) * sq3_lo / 2) - F(561173, 10**6) * F(937910, 10**6)
    check(F(477013, 10**6) <= pR_lb, "1R endpoint lower bound")

    # 2R: upper bound on q0*sk - q1*ck for q in triX2
    ux, uy = F(48, 577), F(-575, 577)
    check(ux**2 + uy**2 == 1, "2R/2L unit vector")
    rD1_ub = ux * F(1, 2) + (1 + uy * cz_lo) / (2 * sz_lo)
    check(rD1_ub <= F(98250, 10**6), "2R/2L disk tangent rhs")
    det2_hi = F(1, 2) * uy - (sq3_lo / 2) * ux
    check(det2_hi < F(-5703106, 10**7), "2R/2L det upper")
    l1_2R = (uy * sk_hi + ux * ck_lo) / F(-5703106, 10**7)
    l2_2R = (-F(1, 2) * ck_hi - (sq3_hi / 2) * sk_hi) / F(-5703106, 10**7)
    check(0 < l1_2R < F(866252, 10**6) and 0 < l2_2R < F(1581012, 10**6), "2R multipliers")
    qR_ub = F(866252, 10**6) * F(34, 100) + F(1581012, 10**6) * F(98250, 10**6)
    check(qR_ub <= F(449862, 10**6), "2R endpoint upper bound")

    # 1L: lower bound on p0*sk + p1*ck for p in triX1
    ux1L, uy1L = F(651, 4349), F(-4300, 4349)
    check(ux1L**2 + uy1L**2 == 1, "1L unit vector")
    rD1_1L = ux1L * F(1, 2) + (1 + uy1L * cz_lo) / (2 * sz_lo)
    check(rD1_1L <= F(151782, 10**6), "1L disk tangent rhs")
    det1L_lo = -(sq3_lo / 2) * uy1L - F(1, 2) * ux1L
    det1L_hi = -(sq3_hi / 2) * uy1L - F(1, 2) * ux1L
    check(F(7814231, 10**7) < det1L_lo <= det1L_hi < F(7814232, 10**7), "1L det enclosure")
    l1_1L = (-uy1L * sk_lo + ux1L * ck_lo) / F(7814232, 10**7)
    l2_1L = (F(1, 2) * sk_hi + (sq3_hi / 2) * ck_hi) / F(7814231, 10**7)
    check(F(872540, 10**6) < l1_1L and 0 < l2_1L < F(1275990, 10**6), "1L multipliers")
    pL_lb = F(872540, 10**6) * (F(92, 100) * sq3_lo / 2) - F(1275990, 10**6) * F(151782, 10**6)
    check(F(501518, 10**6) <= pL_lb, "1L endpoint lower bound")

    # 2L: upper bound on q0*sk + q1*ck for q in triX2
    l1_2L = (uy * sk_hi - ux * ck_hi) / F(-5703106, 10**7)
    l2_2L = (F(1, 2) * ck_lo - (sq3_hi / 2) * sk_hi) / F(-5703106, 10**7)
    check(0 < l1_2L < F(1108500, 10**6) and 0 < l2_2L < F(134500, 10**6), "2L multipliers")
    qL_ub = F(1108500, 10**6) * F(34, 100) + F(134500, 10**6) * F(98250, 10**6)
    check(qL_ub <= F(390105, 10**6), "2L endpoint upper bound")

    gap_use = F(2715, 10**5)
    check(F(477013, 10**6) - F(449862, 10**6) >= gap_use, "triangle right gap >= 0.02715")
    check(F(501518, 10**6) - F(390105, 10**6) >= gap_use, "triangle left gap >= 0.02715")

    # --- 2. All 11 Lagrange subinterval certificates (I2a: 2, I2b: 6, I1: 3) ---
    rhs2 = 18 + F(2158, 10000)
    # I2a piece 1 [0, pi/6] & piece 2 [pi/6, pi/2]
    check(18**2 + F(2486, 10000) ** 2 <= rhs2**2, "I2a piece 1 CS")
    check(9**2 + (81 * 3 + 18 * F(2486, 10000) * sq3_hi + F(2486, 10000) ** 2) <= rhs2**2, "I2a piece 2 CS")

    # I2b piece 1 [0, pi/6] (CS)
    check(
        (18 + F(4110, 20000)) ** 2
        + (F(4110, 20000) ** 2 * 3 + 2 * F(4110, 20000) * F(2486, 10000) * sq3_hi + F(2486, 10000) ** 2)
        <= rhs2**2,
        "I2b piece 1 CS",
    )
    # I2b piece 2 [pi/6, 0.6] (monotone box)
    check(
        ((18 + F(4110, 10000)) / 2) * (sq3_hi / 2)
        + ((18 + F(4110, 10000)) * (sq3_hi / 2) + F(2486, 10000)) * sk_hi
        <= rhs2,
        "I2b piece 2 box",
    )
    # I2b piece 3 [0.6, pi/2] (CS)
    check(
        ((18 + F(4110, 10000)) / 2 + sk_hi) ** 2
        + ((18 + F(4110, 10000)) * (sq3_hi / 2) + F(2486, 10000) - ck_lo) ** 2
        <= rhs2**2,
        "I2b piece 3 CS",
    )
    # I2b piece 4 [pi/2, pi - 0.6] (CS)
    check(
        ((-18 + F(4110, 10000)) / 2 - sk_hi) ** 2
        + ((18 + F(4110, 10000)) * (sq3_hi / 2) + F(2486, 10000) - ck_lo) ** 2
        <= rhs2**2,
        "I2b piece 4 CS",
    )
    # I2b piece 5 [pi - 0.6, 5*pi/6] (monotone box)
    check(
        ((-18 + F(4110, 10000)) / 2) * (-(sq3_hi / 2))
        + ((18 + F(4110, 10000)) * (sq3_hi / 2) + F(2486, 10000)) * sk_hi
        <= rhs2,
        "I2b piece 5 box",
    )
    # I2b piece 6 [5*pi/6, pi] (CS)
    check(
        (-(18 + F(4110, 20000))) ** 2 + (F(2486, 10000) - F(4110, 10000) * (sq3_hi / 2)) ** 2 <= rhs2**2,
        "I2b piece 6 CS",
    )

    # I1 piece 1 [0, pi/6], piece 2 [pi/6, pi/3], piece 3 [5*pi/6, pi] (all CS)
    check(
        (18 + F(4580, 10000) * (sq3_hi / 2) - (sq3_lo / 2 * ck_lo - F(1, 2) * sk_hi)) ** 2
        + (-F(4580, 20000) - (F(1, 2) * ck_hi + sq3_hi / 2 * sk_hi)) ** 2
        <= 18**2,
        "I1 piece 1 CS",
    )
    check(
        (9 + F(4580, 10000) * (sq3_hi / 2) - (sq3_lo / 2 * ck_lo + F(1, 2) * sk_lo)) ** 2
        + (9 * sq3_hi - F(4580, 20000) + (sq3_hi / 2 * sk_hi - F(1, 2) * ck_lo)) ** 2
        <= 18**2,
        "I1 piece 2 CS",
    )
    check(
        (-(18 + F(4580, 10000) * (sq3_hi / 2)) + (sq3_lo / 2 * ck_lo - F(1, 2) * sk_hi)) ** 2
        + (F(4580, 20000) + (F(1, 2) * ck_hi + sq3_hi / 2 * sk_hi)) ** 2
        <= 18**2,
        "I1 piece 3 CS",
    )

    # --- 3. Final Bout contradiction (two_D_ub = 2 * D_ub = 4 / sq3_lo folds Crofton factor 1/2) ---
    eta = F(1, 10**9)
    delta = F(166, 10**6)
    k_out = F(4509, 10**6)
    two_D_ub = 4 / sq3_lo

    check(delta < k_out * F(37, 1000) - pi_hi / 2 * eta, "triangle Bout >= 0.037 branch")

    W1_0 = (F(4580, 10000) * (F(8, 100) * sq3_lo / 2 - eta) - 18 * (delta + F(3, 2) * eta)) / 2
    W2_0 = (
        F(4110, 10000) * (F(34, 100) - eta)
        + F(2486, 10000) * (sq3_lo / 2 - eta)
        - F(2158, 10000) * (F(3, 2) + delta)
        - 18 * (delta + F(3, 2) * eta)
    )
    m1 = F(4580, 20000)
    m2 = F(4110, 10000)
    check(W1_0 - m1 * F(37, 1000) >= 0 and W2_0 - m2 * F(37, 1000) >= 0, "triangle W1,W2 >= 0")
    check(W1_0 <= gap_use, "triangle W1 <= gap_use")

    check(k_out - m1 * gap_use / two_D_ub > 0, "triangle linear branch positive slope")
    check(W1_0 * gap_use / two_D_ub - pi_hi / 2 * eta > delta, "triangle linear branch f(0) > delta")

    Aq = (m1 * m2) / two_D_ub
    Bq = k_out - (m1 * W2_0 + m2 * W1_0) / two_D_ub
    Cq = W1_0 * W2_0 / two_D_ub - pi_hi / 2 * eta - delta
    check(Aq > 0 and 4 * Aq * Cq - Bq**2 > 0, "triangle quadratic discriminant > 0")


def main() -> int:
    verify_trig_and_radical_enclosures()
    verify_unit_square_unrestricted()
    verify_unit_square_interior()
    verify_unit_disk()
    verify_equilateral_triangle()
    print(
        "OK: all 4 opaque set rational certificates verified in pure exact Fraction arithmetic "
        "(zero floats; 729 disk vertices, 4 triangle tangent duals, 11 Lagrange subintervals)."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
