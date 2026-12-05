"""Numerical checks for README.md (measures in a k-plane and the ball maximal function).

Standard library only.  Every failed check raises CheckFailed, so the file also
runs under ``python3 -O``.  Run: ``python3 -E -B -O verify.py``.
"""

import math
import random


class CheckFailed(Exception):
    pass


CHECKS = [0]


def check(condition, message):
    CHECKS[0] += 1
    if not condition:
        raise CheckFailed(message)


def expect_failure(function, label):
    """Run a check on deliberately wrong input; it must raise CheckFailed."""
    try:
        function()
    except CheckFailed:
        CHECKS[0] += 1
        return
    raise CheckFailed("mutation was not rejected: " + label)


# ---------------------------------------------------------------- basics


def log_ball_volume(n):
    return 0.5 * n * math.log(math.pi) - math.lgamma(0.5 * n + 1.0)


def ball_volume(n):
    return math.exp(log_ball_volume(n))


def log_slice_constant(n, k):
    """log of c = int_{R^k} (1+|v|^2)^(-n/2) dv = pi^(k/2) Gamma(p/2) / Gamma(n/2)."""
    p = n - k
    return 0.5 * k * math.log(math.pi) + math.lgamma(0.5 * p) - math.lgamma(0.5 * n)


def gauss_legendre(m):
    nodes, weights = [], []
    for i in range(1, m + 1):
        x = math.cos(math.pi * (i - 0.25) / (m + 0.5))
        for _ in range(100):
            p0, p1 = 1.0, x
            for j in range(2, m + 1):
                p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
            dp = m * (x * p1 - p0) / (x * x - 1.0)
            step = p1 / dp
            x -= step
            if abs(step) < 1e-16:
                break
        p0, p1 = 1.0, x
        for j in range(2, m + 1):
            p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
        dp = m * (x * p1 - p0) / (x * x - 1.0)
        nodes.append(x)
        weights.append(2.0 / ((1.0 - x * x) * dp * dp))
    return nodes, weights


GL8 = gauss_legendre(8)
GL16 = gauss_legendre(16)
GL24 = gauss_legendre(24)


def panel_nodes(a, b, panels, rule):
    """Composite Gauss-Legendre nodes and weights on [a, b]."""
    xs, ws = [], []
    width = (b - a) / panels
    for i in range(panels):
        left = a + i * width
        for x, w in zip(*rule):
            xs.append(left + 0.5 * width * (x + 1.0))
            ws.append(0.5 * width * w)
    return xs, ws


def integrate(f, a, b, panels, rule):
    xs, ws = panel_nodes(a, b, panels, rule)
    return sum(w * f(x) for x, w in zip(xs, ws))


# ------------------------------------------------- Section 1: the constants


def check_constant_identity(log_c):
    """(1.3): v_p c = (n/p) v_n for all 1 <= k < n <= 60."""
    for n in range(2, 61):
        for k in range(1, n):
            p = n - k
            lhs = log_ball_volume(p) + log_c(n, k)
            rhs = math.log(n / p) + log_ball_volume(n)
            check(abs(lhs - rhs) < 1e-11, "constant identity fails at n=%d k=%d" % (n, k))


def check_slice_constant_by_quadrature():
    """c = k v_k int_0^{pi/2} sin^(k-1) cos^(p-1), compared with the Gamma formula."""
    for n, k in [(2, 1), (3, 1), (3, 2), (5, 2), (8, 3), (12, 11), (20, 7)]:
        p = n - k
        radial = integrate(lambda t: math.sin(t) ** (k - 1) * math.cos(t) ** (p - 1), 0.0, 0.5 * math.pi, 8, GL24)
        numeric = k * ball_volume(k) * radial
        exact = math.exp(log_slice_constant(n, k))
        check(abs(numeric / exact - 1.0) < 1e-12, "slice constant n=%d k=%d" % (n, k))


def check_gaussian_mixture():
    """Lemma 4, first paragraph: P_h is the law of h Z / sqrt(2T), T ~ Gamma(p/2)."""
    for k, p in [(1, 1), (1, 2), (2, 1), (2, 3), (3, 4), (1, 7), (4, 2)]:
        n = k + p
        a = 0.5 * p
        c = math.exp(log_slice_constant(n, k))
        for h in (0.6, 1.7):
            for u in (0.0, 0.3, 1.1, 3.5):
                rate = 1.0 + (u / h) ** 2
                top = math.sqrt(80.0 / rate)
                norm = 2.0 / (math.gamma(a) * (math.pi * h * h) ** (0.5 * k))

                def integrand(s):
                    return norm * s ** (p - 1 + k) * math.exp(-rate * s * s)

                mixture = integrate(integrand, 0.0, top, 24, GL24)
                kernel = h ** p / c * (u * u + h * h) ** (-0.5 * n)
                check(abs(mixture / kernel - 1.0) < 1e-11, "mixture k=%d p=%d h=%g u=%g" % (k, p, h, u))


# --------------------------------------------------------- Lemma 4 (Fourier)


def k_scaled_integral(nu, x):
    """e^x K_nu(x) = int_0^inf exp(-x (cosh t - 1)) cosh(nu t) dt (trapezoid, even integrand)."""
    top = 0.5
    while x * (math.cosh(top) - 1.0) - nu * top < 60.0:
        top += 0.25
    steps = int(top / 0.04) + 1
    width = top / steps
    total = 0.5
    for i in range(1, steps + 1):
        t = i * width
        total += math.exp(-x * (math.cosh(t) - 1.0)) * math.cosh(nu * t)
    return total * width


def k_scaled_half_integer(m, x):
    """e^x K_{m+1/2}(x) in closed form."""
    total = 0.0
    for j in range(m + 1):
        total += math.factorial(m + j) / (math.factorial(j) * math.factorial(m - j)) * (2.0 * x) ** (-j)
    return math.sqrt(math.pi / (2.0 * x)) * total


def k_scaled(nu, x):
    twice = 2.0 * nu
    if abs(twice - round(twice)) < 1e-12 and int(round(twice)) % 2 == 1:
        return k_scaled_half_integer(int(round(nu - 0.5)), x)
    return k_scaled_integral(nu, x)


def student_ratio(nu, h, h_prime):
    """Fourier transform of Q in P_{h'} = Q * P_h: phi(h' xi) / phi(h xi), phi(t) ~ t^nu K_nu(t)."""

    def q_hat(xi):
        if xi == 0.0:
            return 1.0
        return (h_prime / h) ** nu * k_scaled(nu, h_prime * xi) / k_scaled(nu, h * xi) * math.exp(-(h_prime - h) * xi)

    return q_hat


def check_bessel_quadrature():
    for m in (0, 1, 2, 5):
        for x in (0.01, 0.3, 1.0, 5.0, 30.0):
            exact = k_scaled_half_integer(m, x)
            numeric = k_scaled_integral(m + 0.5, x)
            check(abs(numeric / exact - 1.0) < 1e-10, "Bessel quadrature m=%d x=%g" % (m, x))
    # p = 1 and p = 3 closed forms quoted in the README
    for xi in (0.05, 0.7, 3.0, 11.0):
        q1 = student_ratio(0.5, 1.0, 2.5)(xi)
        check(abs(q1 / math.exp(-1.5 * xi) - 1.0) < 1e-12, "Poisson semigroup")
        q3 = student_ratio(1.5, 1.0, 2.5)(xi)
        closed = (1.0 + 2.5 * xi) / (1.0 + xi) * math.exp(-1.5 * xi)
        check(abs(q3 / closed - 1.0) < 1e-12, "p = 3 closed form")


def check_probability_ratio(q_hat, delta, label, invert=True):
    """q_hat must be the Fourier transform of a probability measure on R and on R^3.

    Checks |q_hat| <= 1 on a grid, then inverts (cosine transform on R, radial
    sine transform on R^3) and checks that the densities are nonnegative.
    """
    for i in range(1, 400):
        xi = 0.02 * i
        value = q_hat(xi)
        check(abs(value) <= 1.0 + 1e-12, "%s: |Q^(%g)| = %g > 1" % (label, xi, value))
    if not invert:
        return
    top = 60.0 / delta
    xs, ws = panel_nodes(0.0, top, int(top / 0.5) + 1, GL16)
    values = [q_hat(x) for x in xs]
    for j in range(0, 81):
        u = 0.1 * j
        line = sum(w * v * math.cos(u * x) for x, w, v in zip(xs, ws, values)) / math.pi
        check(line > -1e-9, "%s: density on R negative at %g (%g)" % (label, u, line))
        if j > 0:
            space = sum(w * v * x * math.sin(u * x) for x, w, v in zip(xs, ws, values)) / (2.0 * math.pi ** 2 * u)
        else:
            space = sum(w * v * x * x for x, w, v in zip(xs, ws, values)) / (2.0 * math.pi ** 2)
        check(space > -1e-9, "%s: density on R^3 negative at %g (%g)" % (label, u, space))


def check_lemma_four():
    for p in (1, 2, 3, 4, 5, 7, 11):
        for h_prime in (1.5, 3.0):
            label = "Lemma 4 p=%d h'=%g" % (p, h_prime)
            check_probability_ratio(student_ratio(0.5 * p, 1.0, h_prime), h_prime - 1.0, label)


def cube_kernel_fourier(t):
    """Fourier transform at t > 0 of max(|u|,1)^-3 / 3 on R (the cube kernel for n = 3, k = 1).

    Two integrations by parts give 2 (cos t - 4 J(t)) / t^2 with
    J(t) = int_1^inf v^-5 cos(t v) dv; the tail beyond v = 100 is below 3e-9.
    """
    xs, ws = panel_nodes(1.0, 100.0, 396, GL8)
    tail_integral = sum(w * x ** -5 * math.cos(t * x) for x, w in zip(xs, ws))
    return 2.0 * (math.cos(t) - 4.0 * tail_integral) / (t * t)


def cube_kernel_fourier_direct(t):
    """The same transform from its definition: (2/3) (sin t / t + int_1^inf v^-3 cos(t v) dv).

    The integral is cut at v = 400; the tail is below 2 / (400^3 t) < 3e-8 for t >= 1.
    """
    xs, ws = panel_nodes(1.0, 400.0, 1596, GL8)
    integral = sum(w * x ** -3 * math.cos(t * x) for x, w in zip(xs, ws))
    return 2.0 / 3.0 * (math.sin(t) / t + integral)


def check_cube_kernel_has_zero():
    """Remark 10: the cube kernel's Fourier transform changes sign, so Lemma 4 has no cube analogue."""
    for t in (1.5, 2.5, 3.5):
        check(abs(cube_kernel_fourier(t) - cube_kernel_fourier_direct(t)) < 1e-6, "cube kernel transform at %g" % t)
    low, high = 2.0, 4.0
    check(cube_kernel_fourier(low) > 0.01 and cube_kernel_fourier(high) < -0.01, "cube kernel sign change")
    for _ in range(40):
        mid = 0.5 * (low + high)
        if cube_kernel_fourier(mid) > 0.0:
            low = mid
        else:
            high = mid
    zero = 0.5 * (low + high)
    check(abs(cube_kernel_fourier(1.3 * zero)) > 0.01, "scaled cube kernel shares the zero")
    return zero


# ------------------------------------------- level sets for atoms on a line


def potential_height_squared(y, atoms, n):
    """s = h*(y)^2 with sum m (d^2 + s)^(-n/2) = 1, or 0 if y is outside the level set's shadow.

    Newton's method from a lower bound; the function is convex and decreasing in s,
    so the iterates increase to the root.
    """
    d2 = [(y - q) ** 2 for q, _ in atoms]
    start = 0.0
    for (_, m), d in zip(atoms, d2):
        start = max(start, m ** (2.0 / n) - d)
    if start == 0.0:
        if min(d2) == 0.0:
            return 0.0
        if sum(m * d ** (-0.5 * n) for (_, m), d in zip(atoms, d2)) <= 1.0:
            return 0.0
    s = start
    for _ in range(200):
        value = 0.0
        slope = 0.0
        for (_, m), d in zip(atoms, d2):
            base = (d + s) ** (-0.5 * n)
            value += m * base
            slope += m * base / (d + s)
        slope *= -0.5 * n
        step = (value - 1.0) / slope
        s -= step
        if abs(step) <= 1e-14 * (1.0 + s):
            return s
    if abs(value - 1.0) < 1e-11:
        return s
    raise CheckFailed("Newton did not converge")


def maximal_height_squared(y, atoms, n):
    """sup over closed balls centred at (y, z): h^2 < m(S)^(2/n) - max_{q in S} (y-q)^2."""
    by_distance = sorted(((y - q) ** 2, m) for q, m in atoms)
    best = 0.0
    mass = 0.0
    for i, (d, m) in enumerate(by_distance):
        mass += m
        if i + 1 < len(by_distance) and by_distance[i + 1][0] == d:
            continue
        best = max(best, mass ** (2.0 / n) - d)
    return best


def potential_at_zero_height(y, atoms, n):
    total = 0.0
    for q, m in atoms:
        if y == q:
            return math.inf
        total += m * abs(y - q) ** (-n)
    return total


def shadow_intervals(atoms, n):
    """Maximal intervals of {y : sum m |y-q|^-n > 1}; the function is convex between atoms."""
    positions = sorted(q for q, _ in atoms)
    radius = sum(m for _, m in atoms) ** (1.0 / n)

    def F(y):
        return potential_at_zero_height(y, atoms, n) - 1.0

    def crossing(lo, hi):  # F(lo) and F(hi) have opposite signs
        flo = F(lo)
        for _ in range(200):
            mid = 0.5 * (lo + hi)
            if (F(mid) > 0.0) == (flo > 0.0):
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)

    points = [crossing(positions[0] - radius - 1.0, positions[0])]
    for left, right in zip(positions[:-1], positions[1:]):
        if right == left:
            continue
        lo, hi = left, right
        for _ in range(200):
            a = lo + (hi - lo) / 3.0
            b = hi - (hi - lo) / 3.0
            if F(a) < F(b):
                hi = b
            else:
                lo = a
        bottom = 0.5 * (lo + hi)
        if F(bottom) < 0.0:
            points.append(crossing(left, bottom))
            points.append(crossing(bottom, right))
    points.append(crossing(positions[-1], positions[-1] + radius + 1.0))
    return list(zip(points[0::2], points[1::2]))


def line_quotients(atoms, n, panels=32):
    """Return (potential quotient, maximal quotient) for atoms on a line in R^n.

    lambda = 1 and t = 1 / v_n.  Both quotients equal v_p int h(y)^p dy / (v_n ||mu||).
    Also checks h_M(y) <= h*(y) at every node (the pointwise step of Corollary 2).
    """
    p = n - 1
    potential = 0.0
    maximal = 0.0
    for a, b in shadow_intervals(atoms, n):
        half = 0.5 * (b - a)
        thetas, ws = panel_nodes(0.0, math.pi, panels, GL16)
        for theta, w in zip(thetas, ws):
            y = a + half * (1.0 - math.cos(theta))
            jac = half * math.sin(theta) * w
            s_pot = potential_height_squared(y, atoms, n)
            s_max = maximal_height_squared(y, atoms, n)
            check(s_max <= s_pot * (1.0 + 1e-12) + 1e-15, "maximal slice exceeds potential slice at y=%r" % y)
            potential += jac * s_pot ** (0.5 * p)
            if s_max > 0.0:
                maximal += jac * s_max ** (0.5 * p)
    scale = ball_volume(p) / (ball_volume(n) * sum(m for _, m in atoms))
    return potential * scale, maximal * scale


def check_line_configurations(seed=20261205, per_dimension=25):
    rng = random.Random(seed)
    record = {}
    for n in (2, 3, 4, 6, 10):
        q_pot, q_max = line_quotients([(0.0, 2.7)], n)
        check(abs(q_pot - 1.0) < 1e-9 and abs(q_max - 1.0) < 1e-6, "single atom n=%d: %r %r" % (n, q_pot, q_max))
        best_pot, best_max = 0.0, 0.0
        for _ in range(per_dimension):
            count = rng.randint(2, 8)
            spread = 10 ** rng.uniform(-1.0, 0.7)
            atoms = [(rng.uniform(0.0, spread * count), 10 ** rng.uniform(-1.0, 1.0)) for _ in range(count)]
            q_pot, q_max = line_quotients(atoms, n)
            bound = n / (n - 1.0)
            check(q_pot <= bound, "potential quotient %r above n/(n-1) for n=%d" % (q_pot, n))
            check(q_max <= q_pot + 1e-6, "maximal quotient above potential quotient")
            best_pot, best_max = max(best_pot, q_pot), max(best_max, q_max)
        # the bound is not vacuous: the potential quotient exceeds 1 (the k = 0 value)
        check(best_pot > 1.0, "random potential quotients never exceed 1 for n=%d" % n)
        record[n] = (best_pot, best_max)
    return record


def two_equal_atoms_quotient(n, a, panels=4):
    """Maximal quotient for unit masses at -a and a, by exact branch integration (x >= 0 half)."""
    both = 2.0 ** (1.0 / n)
    switch = (2.0 ** (2.0 / n) - 1.0) / (4.0 * a)

    def arc(radius, centre, x0, x1):
        # int_{x0}^{x1} (radius^2 - (x - centre)^2)^((n-1)/2) dx, clipped to the arc
        lo = max(x0, centre - radius)
        hi = min(x1, centre + radius)
        if hi <= lo:
            return 0.0
        t0 = math.asin(max(-1.0, min(1.0, (lo - centre) / radius)))
        t1 = math.asin(max(-1.0, min(1.0, (hi - centre) / radius)))
        return radius ** n * integrate(lambda t: math.cos(t) ** n, t0, t1, panels, GL24)

    half = arc(both, -a, 0.0, switch) + arc(1.0, a, switch, a + 1.0) if switch > 0.0 else arc(1.0, a, 0.0, a + 1.0)
    return 2.0 * half * ball_volume(n - 1) / (ball_volume(n) * 2.0)


def maximal_quotient_exact(atoms, n, panels=4):
    """t|{M_n mu > t}| / ||mu|| for point masses on a line (t v_n = 1), integrated piece by piece.

    Between consecutive atoms and midpoints the order of the distances is fixed. There the
    squared slice height is max_j (M_j^(2/n) - (y - q_j)^2) over the j nearest atoms, that is
    -y^2 plus the upper envelope of finitely many lines. Each piece of the envelope is an arc
    r^2 - (y - q)^2, whose positive part is integrated in the angle variable.
    """
    positions = sorted(set(q for q, _ in atoms))
    mass_at = {}
    for q, m in atoms:
        mass_at[q] = mass_at.get(q, 0.0) + m
    total = sum(mass_at.values())
    reach = total ** (1.0 / n)
    cuts = set(positions)
    for i, a in enumerate(positions):
        for b in positions[i + 1:]:
            cuts.add(0.5 * (a + b))
    cuts.add(positions[0] - reach)
    cuts.add(positions[-1] + reach)
    cuts = sorted(c for c in cuts if positions[0] - reach <= c <= positions[-1] + reach)

    def arc(radius, centre, x0, x1):
        lo = max(x0, centre - radius)
        hi = min(x1, centre + radius)
        if hi <= lo:
            return 0.0
        t0 = math.asin(max(-1.0, min(1.0, (lo - centre) / radius)))
        t1 = math.asin(max(-1.0, min(1.0, (hi - centre) / radius)))
        return radius ** n * integrate(lambda t: math.cos(t) ** n, t0, t1, panels, GL24)

    integral = 0.0
    for a, b in zip(cuts[:-1], cuts[1:]):
        mid = 0.5 * (a + b)
        ordered = sorted(positions, key=lambda q: abs(mid - q))
        branches = []  # (radius^2, centre): value r^2 - (y - centre)^2
        acc = 0.0
        for q in ordered:
            acc += mass_at[q]
            branches.append((acc ** (2.0 / n), q))
        # value_j(y) + y^2 = 2 q_j y + r_j^2 - q_j^2 is linear in y
        points = {a, b}
        for i, (r1, q1) in enumerate(branches):
            for r2, q2 in branches[i + 1:]:
                if q1 != q2:
                    y = ((r2 - q2 * q2) - (r1 - q1 * q1)) / (2.0 * (q1 - q2))
                    if a < y < b:
                        points.add(y)
        points = sorted(points)
        for x0, x1 in zip(points[:-1], points[1:]):
            ym = 0.5 * (x0 + x1)
            r2, q = max(branches, key=lambda br: br[0] - (ym - br[1]) ** 2)
            integral += arc(math.sqrt(r2), q, x0, x1)
    return integral * ball_volume(n - 1) / (ball_volume(n) * total)


# Remark 8: (n, a sqrt(n), claimed bound from two masses, claimed bound from a long row).
TWO_POINT_TABLE = [
    (2, 1.5922, 1.0773, 1.1546),
    (4, 1.8101, 1.0160, 1.0321),
    (10, 2.4740, 1.00061, 1.00123),
    (20, 3.3272, 1.0000075, 1.000015),
]


def row_quotient(n, spacing, count):
    return maximal_quotient_exact([(spacing * i, 1.0) for i in range(count)], n)


def check_row_bounds():
    """Remark 8: N unit masses at spacing 2a with (2a)^n >= 3 give 1 + 2(N-1)/N (Q_2 - 1)."""
    found = {}
    for n, a_root_n, _, claimed in TWO_POINT_TABLE:
        a = a_root_n / math.sqrt(n)
        check((2.0 * a) ** n >= 3.0, "spacing condition fails for n=%d" % n)
        q2 = two_equal_atoms_quotient(n, a)
        for count in (3, 5, 8):
            predicted = 1.0 + 2.0 * (count - 1) / count * (q2 - 1.0)
            q = row_quotient(n, 2.0 * a, count)
            check(abs(q - predicted) < 1e-12, "row of %d masses, n=%d: %r vs %r" % (count, n, q, predicted))
        limit = 2.0 * q2 - 1.0
        check(limit > claimed + 1e-9, "row bound n=%d: %r <= %r" % (n, limit, claimed))
        found[n] = limit
    # At spacing 1.2 < 2^(1/2) in the plane, the regions of neighbouring pairs overlap and the formula fails.
    q2 = two_equal_atoms_quotient(2, 0.6)
    check(abs(row_quotient(2, 1.2, 5) - (1.0 + 1.6 * (q2 - 1.0))) > 1e-2, "row formula at a spacing that is too small")
    return found


def check_two_atom_bounds():
    """Remark 8: lower bounds for c_{n,1} from two equal point masses at distance 2a."""
    for n, a_root_n, claimed, _ in TWO_POINT_TABLE:
        a = a_root_n / math.sqrt(n)
        exact = two_equal_atoms_quotient(n, a)
        refined = two_equal_atoms_quotient(n, a, panels=16)
        check(abs(exact - refined) < 1e-13, "two-atom branch integration not converged, n=%d" % n)
        check(exact > claimed + 1e-9, "two atoms n=%d: %r <= %r" % (n, exact, claimed))
        piecewise = maximal_quotient_exact([(-a, 1.0), (a, 1.0)], n)
        check(abs(piecewise - exact) < 1e-13, "two-atom piecewise integration n=%d: %r vs %r" % (n, piecewise, exact))
        _, by_quadrature = line_quotients([(-a, 1.0), (a, 1.0)], n, panels=96)
        check(abs(by_quadrature - exact) < 2e-5, "two-atom quadrature n=%d: %r vs %r" % (n, by_quadrature, exact))


def check_proposition_three():
    """Proposition 3: mass 1 at 0 and 2^-n at distance 3/2 give a quotient above 1."""
    for n in (2, 3):
        _, q_max = line_quotients([(0.0, 1.0), (1.5, 2.0 ** -n)], n, panels=256)
        exact = maximal_quotient_exact([(0.0, 1.0), (1.5, 2.0 ** -n)], n)
        check(abs(q_max - exact) < 1e-6, "Proposition 3 example n=%d: %r vs %r" % (n, q_max, exact))
        check(exact > 1.0 + 1e-3, "Proposition 3 example n=%d: %r" % (n, exact))


# --------------------------------------------- Remark 10: cubes and axis-parallel planes

def log_cube_plane_constant(n, k):
    """log of (n/p)^(n/2) (pi p)^(k/2) Gamma(p/2) / (2^k Gamma(n/2)), p = n - k."""
    p = n - k
    return (0.5 * n * math.log(n / p) + 0.5 * k * math.log(math.pi * p) + math.lgamma(0.5 * p)
            - k * math.log(2.0) - math.lgamma(0.5 * n))


def cube_line_constant(n):
    """(n/(n-1))^(n/2+1) sqrt(n-1) v_n / (2 v_{n-1}), the bound of Remark 10 for lines."""
    return (n / (n - 1.0)) ** (0.5 * n + 1.0) * math.sqrt(n - 1.0) * math.exp(
        log_ball_volume(n) - log_ball_volume(n - 1)) / 2.0


def cube_line_quotient(atoms, n):
    """t|{M^cube mu > t}| / ||mu|| at t = 1 for point masses on an axis-parallel line, exactly.

    The slice over the point u of the line is the cube {||z||_inf < H(u)}. A run S of consecutive
    atoms with mass m_S counts at u when every atom of S lies within rho_S = m_S^(1/n) / 2 of u, and
    H(u) is the largest such rho_S. H is constant between the endpoints of these intervals.
    """
    atoms = sorted(atoms)
    pieces = []
    for i in range(len(atoms)):
        mass = 0.0
        for j in range(i, len(atoms)):
            mass += atoms[j][1]
            rho = 0.5 * mass ** (1.0 / n)
            lo, hi = atoms[j][0] - rho, atoms[i][0] + rho
            if lo < hi:
                pieces.append((lo, hi, rho))
    ends = sorted(set(e for lo, hi, _ in pieces for e in (lo, hi)))
    volume = 0.0
    for a, b in zip(ends[:-1], ends[1:]):
        mid = 0.5 * (a + b)
        height = max([rho for lo, hi, rho in pieces if lo < mid < hi], default=0.0)
        volume += (b - a) * (2.0 * height) ** (n - 1)
    return volume / sum(m for _, m in atoms)


def check_cube_lines(seed=31, per_dimension=40):
    """Remark 10: the comparison inequality, the constants, and random point masses on a line."""
    rng = random.Random(seed)
    for n in (2, 3, 5, 10, 50):
        for k in (1, 3):
            if k >= n:
                continue
            s = 1.0 / math.sqrt(n - k)
            for _ in range(200):
                x, h = rng.uniform(0.0, 3.0), rng.uniform(1e-3, 3.0)
                lhs = max(x, h) ** -n
                rhs = (1.0 + k * s * s) ** (0.5 * n) * (k * s * s * x * x + h * h) ** (-0.5 * n)
                check(lhs <= rhs * (1.0 + 1e-12), "cube comparison fails, n=%d k=%d" % (n, k))
    check(abs(cube_line_constant(2) - math.pi) < 1e-12, "cube line constant at n=2")
    values = [cube_line_constant(n) for n in range(2, 401)]
    check(all(a > b for a, b in zip(values, values[1:])), "cube line constant not decreasing")
    limit = math.sqrt(math.pi * math.e / 2.0)
    check(abs(cube_line_constant(10 ** 6) - limit) < 1e-5, "cube line constant limit")
    for n in (2, 3, 10, 400):
        check(abs(math.exp(log_cube_plane_constant(n, 1)) - cube_line_constant(n)) < 1e-9 * cube_line_constant(n),
              "plane constant with k=1, n=%d" % n)
    for k in (1, 2, 3, 5):
        ratio = math.exp(log_cube_plane_constant(10 ** 6, k) - 0.5 * k * math.log(math.pi * math.e / 2.0))
        check(abs(ratio - 1.0) < 1e-4, "plane constant for fixed k=%d" % k)
    ratio = math.exp(log_cube_plane_constant(10 ** 5, 5 * 10 ** 4) - 2.5e4 * math.log(math.pi * math.e / 2.0))
    check(abs(ratio - math.sqrt(2.0)) < 1e-3, "plane constant for k = n/2")
    check(abs(cube_line_quotient([(0.0, 1.0)], 4) - 1.0) < 1e-12, "cube quotient of one point mass")
    best = {}
    for n in (2, 3, 5, 10):
        bound = cube_line_constant(n)
        top = 0.0
        for _ in range(per_dimension):
            count = rng.randint(2, 8)
            length = rng.uniform(0.3, 6.0)
            atoms = [(rng.uniform(0.0, length), rng.uniform(0.1, 2.0)) for _ in range(count)]
            q = cube_line_quotient(atoms, n)
            check(q <= bound, "cube bound fails for n=%d: %r > %r" % (n, q, bound))
            top = max(top, q)
        for spacing in (0.6, 0.8, 1.0, 1.2):
            q = cube_line_quotient([(spacing * i, 1.0) for i in range(30)], n)
            check(q <= bound, "cube bound fails on a row, n=%d: %r" % (n, q))
            top = max(top, q)
        check(top > 1.0, "cube quotients never exceed 1 for n=%d" % n)
        best[n] = (top, bound)
    return best


# --------------------------------------------- sharpness: a long segment


def segment_slice(n, length, y, h):
    """Psi(y, h) for Lebesgue measure on [-length, length] in R^n (k = 1)."""
    t0 = math.atan((y - length) / h)
    t1 = math.atan((y + length) / h)
    if n == 2:
        integral = t1 - t0
    elif n == 3:
        integral = math.sin(t1) - math.sin(t0)
    elif n == 5:
        integral = (math.sin(t1) - math.sin(t1) ** 3 / 3.0) - (math.sin(t0) - math.sin(t0) ** 3 / 3.0)
    else:
        raise CheckFailed("segment_slice supports n in {2, 3, 5}")
    return integral * h ** (1 - n)


def segment_quotient(n, length):
    p = n - 1
    c = math.exp(log_slice_constant(n, 1))
    ceiling = c ** (1.0 / p)

    def height(y):
        lo, hi = 0.0, ceiling
        if y > length and ((y - length) ** (1 - n) - (y + length) ** (1 - n)) / (n - 1) <= 1.0:
            return 0.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if mid > 0.0 and segment_slice(n, length, y, mid) > 1.0:
                lo = mid
            else:
                hi = mid
        return lo

    lo, hi = length, length + 3.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if ((mid - length) ** (1 - n) - (mid + length) ** (1 - n)) / (n - 1) > 1.0:
            lo = mid
        else:
            hi = mid
    end = lo
    edge = max(0.0, length - 8.0 * ceiling)
    total = integrate(lambda y: height(y) ** p, 0.0, edge, 4, GL16)
    total += integrate(lambda y: height(y) ** p, edge, length, 16, GL16)
    half = 0.5 * (end - length)
    total += integrate(lambda th: height(length + half * (1.0 - math.cos(th))) ** p * half * math.sin(th), 0.0, math.pi, 16, GL16)
    return 2.0 * total * ball_volume(p) / (ball_volume(n) * 2.0 * length)


def check_sharpness():
    """Section 4: the potential quotient of a long segment tends to n/(n-1) from below."""
    values = {}
    for n in (2, 3, 5):
        bound = n / (n - 1.0)
        quotients = [segment_quotient(n, length) for length in (20.0, 200.0, 2000.0)]
        check(quotients[0] < quotients[1] < quotients[2] < bound, "segment quotients n=%d: %r" % (n, quotients))
        # the gap is of order log(length)/length for n = 2 and 1/length for n >= 3
        check(bound - quotients[0] > 20.0 * (bound - quotients[2]), "segment gap does not shrink, n=%d" % n)
        check(bound - quotients[2] < 0.005 * bound, "segment quotient too far from n/(n-1), n=%d" % n)
        values[n] = quotients
    return values


def check_segment_maximal_constant():
    """Remark 8: the maximal quotient of a long segment tends to v_{n-1} 2 (n-1)^((n-1)/2) n^(-n/2) / v_n."""

    def limit(n):
        return math.exp(log_ball_volume(n - 1) - log_ball_volume(n)) * 2.0 * math.exp(0.5 * (n - 1) * math.log(n - 1) - 0.5 * n * math.log(n))

    for n in (2, 3, 7, 30):
        grid_max = max(math.sqrt(s * s - 1.0) * s ** (-n) for s in (1.0 + 1e-5 * i for i in range(1, 200001)))
        exact = math.exp(0.5 * (n - 1) * math.log(n - 1) - 0.5 * n * math.log(n))
        check(abs(grid_max / exact - 1.0) < 1e-7, "segment maximal profile n=%d" % n)
    check(abs(limit(2) - 2.0 / math.pi) < 1e-14, "segment constant at n=2")
    values = [limit(n) for n in range(2, 401)]
    check(all(a > b for a, b in zip(values, values[1:])), "segment constant not decreasing in n")
    check(abs(limit(10 ** 6) - 2.0 / math.sqrt(2.0 * math.pi * math.e)) < 1e-5, "segment constant limit")


# ------------------------------------------- level sets for atoms in a plane


def check_plane_configurations(seed=7, grid=150):
    """k = 2: potential and maximal quotients on a midpoint grid stay below n/(n-2)."""
    rng = random.Random(seed)
    best = {}
    for n in (3, 4, 6):
        p = n - 2
        top = 0.0
        configurations = [[((0.0, 0.0), 1.9)]]
        for _ in range(5):
            count = rng.randint(2, 6)
            spread = 10 ** rng.uniform(-0.7, 0.3)
            configurations.append([((rng.uniform(0, spread * count), rng.uniform(0, spread * count)), 10 ** rng.uniform(-1, 1)) for _ in range(count)])
        for index, atoms in enumerate(configurations):
            mass = sum(m for _, m in atoms)
            radius = mass ** (1.0 / n)
            xs = [q[0] for q, _ in atoms]
            ys = [q[1] for q, _ in atoms]
            x0, x1 = min(xs) - radius, max(xs) + radius
            y0, y1 = min(ys) - radius, max(ys) + radius
            dx, dy = (x1 - x0) / grid, (y1 - y0) / grid
            potential = maximal = 0.0
            for i in range(grid):
                px = x0 + (i + 0.5) * dx
                for j in range(grid):
                    py = y0 + (j + 0.5) * dy
                    d2 = [((px - q[0]) ** 2 + (py - q[1]) ** 2, m) for q, m in atoms]
                    s = max(0.0, max(m ** (2.0 / n) - d for d, m in d2))
                    if s == 0.0 and sum(m * d ** (-0.5 * n) for d, m in d2) <= 1.0:
                        s_pot = 0.0
                    else:
                        for _ in range(200):
                            value = sum(m * (d + s) ** (-0.5 * n) for d, m in d2)
                            slope = -0.5 * n * sum(m * (d + s) ** (-0.5 * n - 1.0) for d, m in d2)
                            step = (value - 1.0) / slope
                            s -= step
                            if abs(step) <= 1e-13 * (1.0 + s):
                                break
                        value = sum(m * (d + s) ** (-0.5 * n) for d, m in d2)
                        check(abs(value - 1.0) < 1e-10, "plane: Newton did not converge")
                        s_pot = s
                    ordered = sorted(d2)
                    acc, s_max = 0.0, 0.0
                    for d, m in ordered:
                        acc += m
                        s_max = max(s_max, acc ** (2.0 / n) - d)
                    check(s_max <= s_pot * (1.0 + 1e-10) + 1e-14, "plane: maximal slice above potential slice")
                    potential += s_pot ** (0.5 * p)
                    maximal += s_max ** (0.5 * p)
            scale = dx * dy * ball_volume(p) / (ball_volume(n) * mass)
            q_pot, q_max = potential * scale, maximal * scale
            if index == 0:
                check(abs(q_pot - 1.0) < 2e-3, "plane single atom n=%d: %r" % (n, q_pot))
            check(q_pot <= n / (n - 2.0), "plane potential quotient above n/(n-2), n=%d" % n)
            check(q_max <= q_pot + 1e-9, "plane maximal quotient above potential quotient")
            top = max(top, q_pot)
        check(top > 1.0, "plane potential quotients never exceed 1 for n=%d" % n)
        best[n] = top
    return best


# ------------------------------------------------------------------ main


def main():
    check_constant_identity(log_slice_constant)
    expect_failure(
        lambda: check_constant_identity(lambda n, k: 0.5 * k * math.log(math.pi) + math.lgamma(0.5 * (n - k + 1)) - math.lgamma(0.5 * n)),
        "slice constant with Gamma((p+1)/2)",
    )
    check_slice_constant_by_quadrature()
    check_gaussian_mixture()
    print("constants and Student kernels: ok")

    check_bessel_quadrature()
    check_lemma_four()
    expect_failure(lambda: check_probability_ratio(student_ratio(1.0, 2.0, 1.0), 1.0, "reversed", invert=False), "Lemma 4 with h' < h")
    expect_failure(
        lambda: check_probability_ratio(lambda xi: 1.0 if xi == 0.0 else cube_kernel_fourier(1.3 * xi) / cube_kernel_fourier(xi), 0.3, "cube", invert=False),
        "cube kernel ratio",
    )
    expect_failure(
        lambda: check_probability_ratio(lambda xi: math.exp(-xi ** 4), 1.0, "exp(-xi^4)"),
        "a transform with |Q^| <= 1 that is not positive definite",
    )
    zero = check_cube_kernel_has_zero()
    print("Lemma 4 (densities of Q nonnegative for p in 1,2,3,4,5,7,11): ok; cube kernel zero near %.6f" % zero)

    record = check_line_configurations()
    for n, (best_pot, best_max) in sorted(record.items()):
        print("line, n=%2d: largest potential quotient %.4f (bound %.4f), largest maximal quotient %.4f" % (n, best_pot, n / (n - 1.0), best_max))
    check_two_atom_bounds()
    check_proposition_three()
    print("two point masses: ok")
    for n, value in sorted(check_row_bounds().items()):
        print("long row of point masses, n=%2d: quotient tends to %.9f" % (n, value))

    values = check_sharpness()
    for n, quotients in sorted(values.items()):
        print("segment, n=%d: quotients %s for lengths 40, 400, 4000; bound %.5f" % (n, ", ".join("%.5f" % q for q in quotients), n / (n - 1.0)))
    check_segment_maximal_constant()

    best = check_plane_configurations()
    for n, top in sorted(best.items()):
        print("plane, n=%d: largest potential quotient %.4f (bound %.4f)" % (n, top, n / (n - 2.0)))

    for n, (top, bound) in sorted(check_cube_lines().items()):
        print("cubes, axis-parallel line, n=%2d: largest quotient %.4f (bound %.4f)" % (n, top, bound))

    print("all %d checks passed" % CHECKS[0])


if __name__ == "__main__":
    main()
