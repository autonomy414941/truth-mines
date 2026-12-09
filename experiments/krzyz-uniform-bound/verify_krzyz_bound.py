#!/usr/bin/env python3
"""Independent exact-rational and numerical audit of the uniform Krzyz bound.

Verifies two layers using only the Python standard library and explicit
``raise AssertionError(...)`` checks (never ``assert`` statements, so
``python3 -O`` / ``PYTHONOPTIMIZE=1`` cannot disable any check):

1. Exact rational inequalities (via ``fractions.Fraction``) mirroring every
   numerical bound proved in ``TruthMines/KrzyzUniformBound/NumericBound.lean``:
   - 6th-order alternating cosine Taylor lower bound ``cos(69315/100000) > 10/13``
     (implying ``arccos(10/13) > 69315/100000``),
   - 4th-order alternating cosine Taylor upper bound ``cos(7/10) < 10/13``
     (implying ``arccos(10/13) < 7/10``),
   - ``8^2 < 69 < (830663/100000)^2``,
   - assuming Mathlib's ``Real.pi_gt_d6`` (``3141592/1000000 < pi``) and
     ``3141592/1000000 < pi < 3141593/1000000`` for lower-bound checks, exact
     rational verification of ``0 <= krzyzBoundExact``,
     ``1/2 + 1/pi <= krzyzBoundExact``, and ``krzyzBoundExact < 86587/100000``.
2. Floating-point numerical stress tests across 30 atomic singular inner
   configurations (including Krzyz extremals and the exact single-point sublevel
   edge case ``N = 1, m = 4, lambda = 2`` at ``theta = pi``), checking:
   - the cotangent-Cauchy-Schwarz inequality at ``lambda = m * n`` for
     ``m in (0.5, 1.0, 2.0, 100/9)``,
   - the layer-cake bound ``I(gamma) >= I(1) * sqrt(gamma)`` at ``gamma = 100/9``,
   - the sublevel oscillation loss lower bound on ``{phi' < n}``,
   - the superlevel oscillation loss lower bound on ``{phi' > n}``,
   - the exact-recurrence floating-point Taylor coefficient ``|a_n| <= krzyzBoundExact``.
"""

from __future__ import annotations

import cmath
from fractions import Fraction
import math
import random


def require(condition: bool, message: str) -> None:
    """Runtime check immune to ``python3 -O`` / ``PYTHONOPTIMIZE``."""
    if not condition:
        raise AssertionError(message)


def verify_exact_rational_certificate(
    target: Fraction = Fraction(86587, 100000),
) -> dict[str, Fraction]:
    """Verify every rational inequality used in ``NumericBound.lean`` with exact arithmetic."""
    # Rational bounds matching Mathlib's Real.pi_gt_d6 (3.141592 < pi) and Real.pi_lt_d6.
    pi_lo = Fraction(3141592, 1000000)
    pi_hi = Fraction(3141593, 1000000)

    # 1. arccos(10/13) > u_lo = 69315/100000 via 6th-order cosine Taylor lower bound:
    #    cos(u) >= 1 - u^2/2 + u^4/24 - u^6/720 > 10/13.
    u_lo = Fraction(69315, 100000)
    cos_u_lo = 1 - u_lo**2 / 2 + u_lo**4 / 24 - u_lo**6 / 720
    require(
        cos_u_lo > Fraction(10, 13),
        f"6th-order cosine lower bound failed: {float(cos_u_lo)} <= 10/13",
    )

    # 2. arccos(10/13) < u_hi = 7/10 via 4th-order cosine Taylor upper bound:
    #    cos(u) <= 1 - u^2/2 + u^4/24 < 10/13.
    u_hi = Fraction(7, 10)
    cos_u_hi = 1 - u_hi**2 / 2 + u_hi**4 / 24
    require(
        cos_u_hi < Fraction(10, 13),
        f"4th-order cosine upper bound failed: {float(cos_u_hi)} >= 10/13",
    )

    # 3. Rational enclosure for sqrt(69): 8 < sqrt(69) < 830663/100000.
    s_lo = Fraction(8, 1)
    s_hi = Fraction(830663, 100000)
    require(s_lo**2 < Fraction(69, 1), "8^2 < 69 failed")
    require(Fraction(69, 1) < s_hi**2, "69 < (830663/100000)^2 failed")

    # 4. Verify krzyzBoundExact_lt_rat using ONLY pi_lo (matching NumericBound.lean):
    #    Since 10/13 * (1 - arccos(10/13)/pi) + sqrt(69)/(13*pi) + 18/(91*pi)
    #    = 10/13 + (7*sqrt(69) + 18 - 70*arccos(10/13)) / (91*pi),
    #    and the numerator is strictly positive (7*8 + 18 - 70*(7/10) = 25 > 0),
    #    replacing pi by pi_lo strictly increases the whole expression!
    num_lo = 7 * s_lo + 18 - 70 * u_hi
    num_hi = 7 * s_hi + 18 - 70 * u_lo
    require(num_lo > 0, f"expected positive numerator lower bound, got {num_lo}")
    require(num_hi > 0, f"expected positive numerator upper bound, got {num_hi}")

    cert_upper_pi_lo_only = Fraction(10, 13) + num_hi / (91 * pi_lo)
    require(
        cert_upper_pi_lo_only < target,
        f"rational upper bound failed: {float(cert_upper_pi_lo_only)} >= {float(target)}",
    )

    # 5. Verify krzyzBoundExact_nonneg (u_hi < pi_lo => 1 - arccos(10/13)/pi > 0).
    require(u_hi < pi_lo, f"expected 7/10 < pi_lo, got {u_hi} >= {pi_lo}")

    # 6. Verify half_add_inv_pi_le_krzyzBoundExact:
    #    1/2 + 1/pi <= 10/13 + num_lo / (91*pi) <=> (91 - num_lo) / (91*pi) <= 7/26.
    #    Since 91 - num_lo = 66 > 0, using pi_lo < pi proves the inequality.
    lhs_minus_rhs_num = 91 - num_lo
    require(lhs_minus_rhs_num > 0, "unexpected sign in half_add_inv_pi comparison")
    require(
        lhs_minus_rhs_num / (91 * pi_lo) < Fraction(10, 13) - Fraction(1, 2),
        "half_add_inv_pi_le_krzyzBoundExact check failed",
    )

    # Also cross-check against pi_hi for reporting the tight lower bracket.
    cert_lower = Fraction(10, 13) + num_lo / (91 * pi_hi)
    require(cert_lower < cert_upper_pi_lo_only, "bracket inversion")

    exact_val = (
        (10.0 / 13.0) * (1.0 - math.acos(10.0 / 13.0) / math.pi)
        + math.sqrt(69.0) / (13.0 * math.pi)
        + 18.0 / (91.0 * math.pi)
    )
    ermers = 4.0 / 5.0 + (4.0 / math.pi) * math.sin(math.pi / 20.0)
    horowitz = 1.0 - 1.0 / (3.0 * math.pi) + (4.0 / math.pi) * math.sin(1.0 / 12.0)
    krzyz = 2.0 / math.e

    print("[exact-rational] PASS")
    print(f"  cos(69315/100000) 6th-order lower    : {float(cos_u_lo):.12f} > {10/13:.12f}")
    print(f"  cos(7/10) 4th-order upper            : {float(cos_u_hi):.12f} < {10/13:.12f}")
    print(f"  Exact rational upper (pi_gt_d6 only) : {float(cert_upper_pi_lo_only):.12f} < {target}")
    print(f"  Closed-form bound (gamma = 100/9)    : {exact_val:.12f}")
    print(f"  Ermers (1990) standing uniform bound : {ermers:.12f}")
    print(f"  Horowitz (1978) uniform bound        : {horowitz:.12f}")
    print(f"  Improvement ratio in (1 - C) / Ermers: {(1.0 - exact_val) / (1.0 - ermers):.2f}x")
    print(f"  Fraction of (1 - 2/e) gap closed     : {100.0 * (1.0 - exact_val) / (1.0 - krzyz):.2f}%")

    return {
        "cos_u_lo": cos_u_lo,
        "cos_u_hi": cos_u_hi,
        "cert_upper": cert_upper_pi_lo_only,
        "cert_lower": cert_lower,
    }


def verify_coupled_multiband_certificate(
    target: Fraction = Fraction(85084, 100000),
) -> dict[str, Fraction]:
    """Verify the 11-cutoff coupled multi-band certificate from ``CoupledNumericBound.lean``."""
    pi_lo = Fraction(3141592, 1000000)
    pi_hi = Fraction(3141593, 1000000)

    cutoffs = [
        Fraction(7, 2),
        Fraction(13, 4),
        Fraction(3, 1),
        Fraction(14, 5),
        Fraction(13, 5),
        Fraction(12, 5),
        Fraction(11, 5),
        Fraction(2, 1),
        Fraction(9, 5),
        Fraction(31, 20),
        Fraction(27, 20),
    ]
    for i in range(len(cutoffs) - 1):
        require(cutoffs[i + 1] < cutoffs[i], "cutoffs must be strictly decreasing")
    require(cutoffs[-1] > 1, "last cutoff must exceed 1")

    taus = [Fraction(1, 1) / (s * s - 1) for s in cutoffs]
    dtau = [taus[k] - taus[k - 1] for k in range(1, len(cutoffs))]
    freqs = [
        (cutoffs[k - 1] - 1) * (cutoffs[k] - 1) / (cutoffs[k - 1] + cutoffs[k])
        for k in range(1, len(cutoffs))
    ]
    for c in freqs:
        require(c <= 1, f"band frequency exceeds 1: {c}")

    x0 = Fraction(29753, 40000)
    require(Fraction(1, 2) <= x0 <= 1, "basepoint x0 must lie in [1/2, 1]")

    def trig_bracket(alpha: Fraction) -> tuple[Fraction, Fraction, Fraction]:
        u_lo = pi_lo * alpha
        u_hi = pi_hi * alpha
        require(0 < alpha and 0 <= u_lo and u_hi <= Fraction(3, 2), f"out-of-range alpha={alpha}")
        s_hi = u_hi - u_hi**3 / 6 + u_hi**5 / 120 - u_hi**7 / 5040 + u_hi**9 / 362880
        c_lo = 1 - u_hi**2 / 2 + u_hi**4 / 24 - u_hi**6 / 720
        c_hi = 1 - u_lo**2 / 2 + u_lo**4 / 24 - u_lo**6 / 720 + u_lo**8 / 40320
        return s_hi, c_lo, c_hi

    # Base term uses y0 = 1 - x0 so sin(pi*x0) = sin(pi*y0) and cos(pi*x0) = -cos(pi*y0).
    s0_hi, c0_lo, c0_hi = trig_bracket(1 - x0)
    band_brackets = [trig_bracket(c * x0 / 2) for c in freqs]

    linear_coeff = cutoffs[-1] / (cutoffs[-1] + 1)
    require(linear_coeff == Fraction(27, 47), f"unexpected linear coeff {linear_coeff}")

    # Upper bound on F(x0): all sine coefficients are positive, so divide by pi_lo.
    pi_num_hi = (
        taus[0]
        + (1 + taus[0]) * s0_hi
        + sum(2 * dt * s_hi for dt, (s_hi, _, _) in zip(dtau, band_brackets))
    )
    require(pi_num_hi > 0, "expected positive 1/pi numerator in F(x0)")
    f_x0_hi = linear_coeff * x0 + pi_num_hi / pi_lo

    # Derivative enclosure F'(x0) in [d_lo, d_hi]:
    #   F'(x0) = 27/47 - (1 + tau_0) * cos(pi*(1 - x0)) + sum_k dtau_k * c_k * cos(pi * c_k * x0 / 2).
    d_lo = (
        linear_coeff
        - (1 + taus[0]) * c0_hi
        + sum(dt * c * c_lo for dt, c, (_, c_lo, _) in zip(dtau, freqs, band_brackets))
    )
    d_hi = (
        linear_coeff
        - (1 + taus[0]) * c0_lo
        + sum(dt * c * c_hi for dt, c, (_, _, c_hi) in zip(dtau, freqs, band_brackets))
    )
    require(d_lo <= d_hi, "derivative bracket inverted")

    # Tangent endpoint upper bounds on [1/2, 1]:
    #   T(1/2) <= f_x0_hi + d_lo * (1/2 - x0)   since 1/2 - x0 < 0
    #   T(1)   <= f_x0_hi + d_hi * (1 - x0)     since 1 - x0 > 0
    t_half_hi = f_x0_hi + d_lo * (Fraction(1, 2) - x0)
    t_one_hi = f_x0_hi + d_hi * (1 - x0)
    cert_upper = max(t_half_hi, t_one_hi)
    require(
        cert_upper < target,
        f"coupled multi-band upper bound failed: {float(cert_upper)} >= {float(target)}",
    )

    # Floating-point check of F(x0), F'(x0), T(1/2), T(1), and historical comparisons.
    x0_f = float(x0)
    f_x0_f = (
        float(linear_coeff) * x0_f
        + float(taus[0]) / math.pi
        + float(1 + taus[0]) * math.sin(math.pi * x0_f) / math.pi
        + sum(
            2.0 * float(dt) * math.sin(0.5 * math.pi * float(c) * x0_f) / math.pi
            for dt, c in zip(dtau, freqs)
        )
    )
    fp_x0_f = (
        float(linear_coeff)
        + float(1 + taus[0]) * math.cos(math.pi * x0_f)
        + sum(
            float(dt) * float(c) * math.cos(0.5 * math.pi * float(c) * x0_f)
            for dt, c in zip(dtau, freqs)
        )
    )
    exact_val = f_x0_f + max(fp_x0_f * (0.5 - x0_f), fp_x0_f * (1.0 - x0_f))
    ermers = 4.0 / 5.0 + (4.0 / math.pi) * math.sin(math.pi / 20.0)
    krzyz = 2.0 / math.e

    print("[coupled-multiband-rational] PASS")
    print(f"  Exact rational upper T(1/2)          : {float(t_half_hi):.12f} < {target}")
    print(f"  Exact rational upper T(1)            : {float(t_one_hi):.12f} < {target}")
    print(f"  Closed-form bound (K=10 multi-band)  : {exact_val:.12f}")
    print(f"  Improvement ratio in (1 - C) / Ermers: {(1.0 - exact_val) / (1.0 - ermers):.2f}x")
    print(f"  Fraction of (1 - 2/e) gap closed     : {100.0 * (1.0 - exact_val) / (1.0 - krzyz):.2f}%")

    return {
        "f_x0_hi": f_x0_hi,
        "d_lo": d_lo,
        "d_hi": d_hi,
        "t_half_hi": t_half_hi,
        "t_one_hi": t_one_hi,
        "cert_upper": cert_upper,
    }


def atomic_taylor_coeff(masses: list[float], angles: list[float], n: int) -> complex:
    """Compute floating-point Taylor coefficient a_n via the exact ODE recurrence."""
    c0 = sum(masses)
    p_coeffs = [complex(c0, 0.0)]
    for k in range(1, n + 1):
        ck = 2.0 * sum(
            m * complex(math.cos(-k * t), math.sin(-k * t))
            for m, t in zip(masses, angles)
        )
        p_coeffs.append(ck)
    a = [complex(math.exp(-c0), 0.0)]
    for k in range(1, n + 1):
        s = sum(j * p_coeffs[j] * a[k - j] for j in range(1, k + 1))
        a.append(-s / k)
    return a[n]


def atomic_phase(masses: list[float], angles: list[float], theta: float) -> float:
    total = 0.0
    for m, t in zip(masses, angles):
        half = 0.5 * (theta - t)
        s = math.sin(half)
        require(abs(s) > 1e-12, f"grid point collided with atom angle t={t}")
        total -= m * (math.cos(half) / s)
    return total


def atomic_slope(masses: list[float], angles: list[float], theta: float) -> float:
    total = 0.0
    for m, t in zip(masses, angles):
        s = math.sin(0.5 * (theta - t))
        require(abs(s) > 1e-12, f"grid point collided with atom angle t={t}")
        total += m / (2.0 * s * s)
    return total


def sublevel_loss_lower(x: float) -> float:
    return (1.0 - x) - (1.0 / math.pi) * math.sin(min(0.5 * math.pi, math.pi * (1.0 - x)))


def superlevel_loss_lower(x: float, gamma: float) -> float:
    sqrt_g = math.sqrt(gamma)
    return x / (sqrt_g + 1.0) - (2.0 / (math.pi * (gamma - 1.0))) * math.sin(
        min(0.5 * math.pi, 0.5 * (sqrt_g - 1.0) * math.pi * x)
    )


def verify_single_point_sublevel_edge_case() -> dict[str, float]:
    """Explicitly exercise the exact single-point sublevel edge case N=1, m=4, lambda=2.

    At theta = pi, atomic_slope([4.0], [0.0], pi) = 4 / (2 * sin(pi/2)^2) = 2.0 exactly,
    so {phi' <= 2} = {pi} has measure 0 while {phi' > 2} = (0, 2*pi) \\ {pi} has measure 2*pi.
    """
    masses = [4.0]
    angles = [0.0]
    lam = 2.0
    slope_at_pi = atomic_slope(masses, angles, math.pi)
    require(
        slope_at_pi == lam,
        f"expected exact equality atomic_slope(pi) == 2.0, got {slope_at_pi}",
    )
    # Include theta = pi directly on an even grid (excluding atom theta = 0).
    num_grid = 4096
    thetas = [2.0 * math.pi * i / num_grid for i in range(1, num_grid)]
    slopes = [atomic_slope(masses, angles, th) for th in thetas]
    sublevel_hits = [s for s in slopes if s <= lam]
    require(
        len(sublevel_hits) == 1 and sublevel_hits[0] == lam,
        f"expected exact single hit at theta=pi, got {len(sublevel_hits)} hits",
    )
    lhs = sum(sublevel_hits) / num_grid
    rhs = lam * (sum(1 for s in slopes if s > lam) / num_grid)
    require(lhs <= rhs, f"single-point edge case violated inequality: {lhs} > {rhs}")
    return {"slope_at_pi": slope_at_pi, "sublevel_hits": float(len(sublevel_hits))}


def verify_numerical_stress(
    num_grid: int = 16384,
    seed: int = 20261202,
    tolerance: float = 5e-3,
) -> dict[str, float]:
    """Stress-test cotangent-CS, I(gamma)>=x*sqrt(gamma), sublevel/superlevel losses, and |a_n|."""
    edge_info = verify_single_point_sublevel_edge_case()

    rng = random.Random(seed)
    gamma = 100.0 / 9.0
    sqrt_gamma = 10.0 / 3.0
    bound_exact = (
        (10.0 / 13.0) * (1.0 - math.acos(10.0 / 13.0) / math.pi)
        + math.sqrt(69.0) / (13.0 * math.pi)
        + 18.0 / (91.0 * math.pi)
    )

    cases: list[tuple[str, int, list[float], list[float]]] = [
        ("edge_single_point_sublevel", 1, [4.0], [0.0]),
        ("krzyz_extremal_n1", 1, [1.0], [0.0]),
        ("krzyz_extremal_n3", 3, [1.0 / 3] * 3, [2 * math.pi * k / 3 for k in range(3)]),
        ("krzyz_extremal_n5", 5, [1.0 / 5] * 5, [2 * math.pi * k / 5 for k in range(5)]),
        ("heavy_single_atom", 4, [2.5], [0.7]),
        ("light_single_atom", 4, [0.08], [1.2]),
    ]
    for idx in range(24):
        n = rng.randint(1, 8)
        k_atoms = rng.randint(1, n)
        angles = sorted(rng.uniform(0.0, 2.0 * math.pi) for _ in range(k_atoms))
        scale = 10.0 ** rng.uniform(-1.5, 1.0)
        masses = [scale * rng.uniform(0.1, 2.0) / k_atoms for _ in range(k_atoms)]
        cases.append((f"random_{idx}", n, masses, angles))

    max_an = 0.0
    max_cotangent_cs_ratio = 0.0
    max_ode_ratio = 0.0
    min_sublevel_margin = float("inf")
    min_superlevel_margin = float("inf")

    for label, n, masses, angles in cases:
        an_complex = atomic_taylor_coeff(masses, angles, n)
        an = abs(an_complex)
        theta0 = cmath.phase(an_complex)
        max_an = max(max_an, an)
        require(
            an <= bound_exact + 1e-12,
            f"{label}: |a_n|={an} exceeds krzyzBoundExact={bound_exact}",
        )

        # Pick a grid offset that stays away from all atom angles in this configuration.
        dtheta = 2.0 * math.pi / num_grid
        offset = 0.3719
        while any(
            min(abs((t / dtheta - offset) % 1.0), 1.0 - abs((t / dtheta - offset) % 1.0))
            < 1e-3
            for t in angles
        ):
            offset = (offset + 0.1371) % 1.0

        thetas = [(i + offset) * dtheta for i in range(num_grid)]
        slopes = [atomic_slope(masses, angles, th) for th in thetas]
        phases = [atomic_phase(masses, angles, th) for th in thetas]

        # Check cotangent-Cauchy-Schwarz inequality at lambda = mult * n for mult in (0.5, 1, 2, gamma).
        for mult in (0.5, 1.0, 2.0, gamma):
            lam = mult * n
            lhs = sum(s for s in slopes if s <= lam) / num_grid
            rhs = lam * (sum(1 for s in slopes if s > lam) / num_grid)
            if rhs > 1e-12:
                ratio = lhs / rhs
                max_cotangent_cs_ratio = max(max_cotangent_cs_ratio, ratio)
                require(
                    ratio <= 1.0 + tolerance,
                    f"{label} mult={mult}: cotangent-CS ratio {ratio}",
                )

        # Check layer-cake inequality I(gamma) >= I(1) * sqrt(gamma).
        x_val = sum(min(1.0, s / n) for s in slopes) / num_grid
        i_gamma = sum(min(gamma, s / n) for s in slopes) / num_grid
        if i_gamma > 1e-12:
            ode_ratio = (x_val * sqrt_gamma) / i_gamma
            max_ode_ratio = max(max_ode_ratio, ode_ratio)
            require(
                ode_ratio <= 1.0 + tolerance,
                f"{label}: ODE ratio {ode_ratio}",
            )

        # Check both sublevel ({phi' < n}) and superlevel ({phi' > n}) oscillation loss bounds.
        sub_loss = (
            sum(
                1.0 - math.cos(ph - n * th - theta0)
                for th, s, ph in zip(thetas, slopes, phases)
                if s < n
            )
            / num_grid
        )
        sup_loss = (
            sum(
                1.0 - math.cos(ph - n * th - theta0)
                for th, s, ph in zip(thetas, slopes, phases)
                if s > n
            )
            / num_grid
        )
        sub_lb = sublevel_loss_lower(x_val)
        sup_lb = superlevel_loss_lower(x_val, gamma)
        sub_margin = sub_loss - sub_lb
        sup_margin = sup_loss - sup_lb
        min_sublevel_margin = min(min_sublevel_margin, sub_margin)
        min_superlevel_margin = min(min_superlevel_margin, sup_margin)
        require(
            sub_loss + tolerance >= sub_lb,
            f"{label}: sublevel loss {sub_loss} < lower bound {sub_lb} (x={x_val})",
        )
        require(
            sup_loss + tolerance >= sup_lb,
            f"{label}: superlevel loss {sup_loss} < lower bound {sup_lb} (x={x_val})",
        )

    print(f"[numerical-stress] PASS ({len(cases)} configurations, grid={num_grid})")
    print(
        f"  single-point edge case (theta=pi)    : slope={edge_info['slope_at_pi']:.1f}, "
        f"hits={int(edge_info['sublevel_hits'])}"
    )
    print(f"  max |a_n| observed                   : {max_an:.8f} <= {bound_exact:.8f}")
    print(f"  max cotangent-CS ratio (<= 1.0)      : {max_cotangent_cs_ratio:.6f}")
    print(f"  max (x*sqrt(gamma))/I(gamma) (<= 1.0): {max_ode_ratio:.6f}")
    print(f"  min sublevel loss margin (>= 0)      : {min_sublevel_margin:+.6f}")
    print(f"  min superlevel loss margin (>= 0)    : {min_superlevel_margin:+.6f}")

    return {
        "max_an": max_an,
        "max_cotangent_cs_ratio": max_cotangent_cs_ratio,
        "max_ode_ratio": max_ode_ratio,
        "min_sublevel_margin": min_sublevel_margin,
        "min_superlevel_margin": min_superlevel_margin,
    }


def main() -> None:
    verify_exact_rational_certificate()
    verify_coupled_multiband_certificate()
    verify_numerical_stress()


if __name__ == "__main__":
    main()
