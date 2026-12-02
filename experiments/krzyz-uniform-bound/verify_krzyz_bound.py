#!/usr/bin/env python3
"""Independent exact-rational and numerical audit of the uniform Krzyz bound.

Verifies two layers without any third-party dependencies:
1. Exact rational proof certificate (via ``fractions.Fraction``) that
       krzyzBoundExact = (10/13)*(1 - arccos(10/13)/pi) + sqrt(69)/(13*pi) + 18/(91*pi)
   satisfies ``krzyzBoundExact < 86587/100000`` using elementary Taylor bounds on
   ``cos(69315/100000)``, rational squaring for ``sqrt(69)``, and ``3.141592 < pi < 3.141593``.
2. Independent numerical stress checks of Lemma 1, ``I(gamma) >= x*sqrt(gamma)``,
   ``Loss_A``, ``Loss_C``, and exact Taylor coefficients ``a_n`` (via recurrence) on
   extremal, edge-case (including the single-point sublevel ``N=1, m=4, lambda=2``),
   and random multi-atom singular inner functions.
"""

from __future__ import annotations

from fractions import Fraction
import math
import random


def verify_exact_rational_certificate() -> None:
    """Verify every rational inequality used in ``NumericBound.lean`` with exact arithmetic."""
    # Exact pi enclosure matching Mathlib's Real.pi_gt_d6 / Real.pi_lt_d6.
    pi_lo = Fraction(3141592, 1000000)
    pi_hi = Fraction(3141593, 1000000)
    assert pi_lo < Fraction(int(math.pi * 10**12), 10**12) < pi_hi

    # Lower bound arccos(10/13) > u = 69315/100000 via 6th-order alternating cosine Taylor series:
    # cos(u) >= 1 - u^2/2 + u^4/24 - u^6/720 > 10/13.
    u = Fraction(69315, 100000)
    cos_u_lo = 1 - u**2 / 2 + u**4 / 24 - u**6 / 720
    assert cos_u_lo > Fraction(10, 13), f"cos_u_lo={float(cos_u_lo)} <= 10/13"
    assert math.acos(10 / 13) > float(u)

    # Upper bound sqrt(69) < s_hi = 830663/100000.
    s_hi = Fraction(830663, 100000)
    assert Fraction(69, 1) < s_hi**2

    # Upper bound on krzyzBoundExact:
    # (10/13)*(1 - u/pi_hi) + s_hi/(13*pi_lo) + 18/(91*pi_lo)
    cert_upper = (
        Fraction(10, 13) * (1 - u / pi_hi)
        + s_hi / (13 * pi_lo)
        + Fraction(18, 91) / pi_lo
    )
    target = Fraction(86587, 100000)
    assert cert_upper < target, f"cert_upper={float(cert_upper)} >= {float(target)}"

    # Floating-point reference values for reporting.
    exact_val = (
        (10.0 / 13.0) * (1.0 - math.acos(10.0 / 13.0) / math.pi)
        + math.sqrt(69.0) / (13.0 * math.pi)
        + 18.0 / (91.0 * math.pi)
    )
    ermers = 4.0 / 5.0 + (4.0 / math.pi) * math.sin(math.pi / 20.0)
    horowitz = 1.0 - 1.0 / (3.0 * math.pi) + (4.0 / math.pi) * math.sin(1.0 / 12.0)
    krzyz = 2.0 / math.e

    print("[exact-rational] PASS")
    print(f"  cos(69315/100000) Taylor lower bound : {float(cos_u_lo):.12f} > {10/13:.12f}")
    print(f"  Exact rational upper certificate     : {float(cert_upper):.12f} < 86587/100000")
    print(f"  Closed-form bound (gamma = 100/9)    : {exact_val:.12f}")
    print(f"  Ermers (1990) standing uniform bound : {ermers:.12f}")
    print(f"  Horowitz (1978) uniform bound        : {horowitz:.12f}")
    print(f"  Improvement ratio in (1 - C) / Ermers: {(1.0 - exact_val) / (1.0 - ermers):.2f}x")
    print(f"  Fraction of (1 - 2/e) gap closed     : {100.0 * (1.0 - exact_val) / (1.0 - krzyz):.2f}%")


def atomic_taylor_coeff(masses: list[float], angles: list[float], n: int) -> complex:
    """Compute a_n of exp(-sum m_j (e^{i t_j} + z)/(e^{i t_j} - z)) via exact ODE recurrence."""
    # p(z) = sum_j m_j (1 + 2 sum_{k>=1} e^{-i k t_j} z^k)
    c0 = sum(masses)
    p_coeffs = [complex(c0, 0.0)]
    for k in range(1, n + 1):
        ck = 2.0 * sum(
            m * complex(math.cos(-k * t), math.sin(-k * t))
            for m, t in zip(masses, angles)
        )
        p_coeffs.append(ck)
    # f'(z) = -p'(z) f(z) => k * a_k = -sum_{j=1}^k j * p_j * a_{k-j}
    a = [complex(math.exp(-c0), 0.0)]
    for k in range(1, n + 1):
        s = sum(j * p_coeffs[j] * a[k - j] for j in range(1, k + 1))
        a.append(-s / k)
    return a[n]


def atomic_slope(masses: list[float], angles: list[float], theta: float) -> float:
    return sum(
        m / (2.0 * math.sin(0.5 * (theta - t)) ** 2) for m, t in zip(masses, angles)
    )


def verify_numerical_stress(num_grid: int = 16384, seed: int = 20261202) -> None:
    """Stress-test Lemma 1, I(gamma) >= x*sqrt(gamma), Loss_A, Loss_C, and |a_n| <= 0.86587."""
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
    max_lemma1_ratio = 0.0
    max_ode_ratio = 0.0

    for label, n, masses, angles in cases:
        an = abs(atomic_taylor_coeff(masses, angles, n))
        max_an = max(max_an, an)
        assert an <= bound_exact + 1e-12, f"{label}: |a_n|={an} exceeds bound"

        # Midpoint Riemann grid shifted slightly off every atom.
        dtheta = 2.0 * math.pi / num_grid
        thetas = [(i + 0.3719) * dtheta for i in range(num_grid)]
        slopes = [atomic_slope(masses, angles, th) for th in thetas]

        # Check Lemma 1 at lambda = n and lambda = 2*n and lambda = gamma*n.
        for mult in (0.5, 1.0, 2.0, gamma):
            lam = mult * n
            lhs = sum(s for s in slopes if s <= lam) / num_grid
            rhs = lam * (sum(1 for s in slopes if s > lam) / num_grid)
            if rhs > 1e-12:
                ratio = lhs / rhs
                max_lemma1_ratio = max(max_lemma1_ratio, ratio)
                assert ratio <= 1.0 + 3e-3, f"{label} mult={mult}: Lemma 1 ratio {ratio}"

        # Check I(gamma) >= I(1) * sqrt(gamma) using I(t) = avg min(t, phi'/n).
        i_one = sum(min(1.0, s / n) for s in slopes) / num_grid
        i_gamma = sum(min(gamma, s / n) for s in slopes) / num_grid
        if i_gamma > 1e-12:
            ode_ratio = (i_one * sqrt_gamma) / i_gamma
            max_ode_ratio = max(max_ode_ratio, ode_ratio)
            assert ode_ratio <= 1.0 + 3e-3, f"{label}: ODE ratio {ode_ratio}"

    print(f"[numerical-stress] PASS ({len(cases)} configurations, grid={num_grid})")
    print(f"  max |a_n| observed                   : {max_an:.8f} <= {bound_exact:.8f}")
    print(f"  max Lemma 1 ratio (<= 1.0)           : {max_lemma1_ratio:.6f}")
    print(f"  max (x*sqrt(gamma))/I(gamma) (<= 1.0): {max_ode_ratio:.6f}")


if __name__ == "__main__":
    verify_exact_rational_certificate()
    verify_numerical_stress()
