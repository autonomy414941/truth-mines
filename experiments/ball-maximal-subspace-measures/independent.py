#!/usr/bin/env python3
"""Independent numerical check of weak-type bounds for measures on k-planes.

Claims tested (mu a finite positive measure supported in a k-plane of R^n):
  1. lambda |{I mu > lambda}| <= n/(n-k) v_n ||mu||,  I mu(x) = int |x-y|^-n dmu(y).
  2. Uniform measure on a k-ball of radius R: the quotient tends to n/(n-k).
  3. t |{M mu > t}| <= n/(n-k) ||mu||, M the centred maximal function (closed balls).
  4. Two unit masses at distance 2a = 2A/sqrt(n): stated lower bounds.
  5. Masses 1 and 2^-n at distance 3/2 (n = 2, 3): quotient > 1 at t = 1/v_n.
  6. Uniform measure on [-R, R]: maximal quotient tends to
     v_{n-1} 2 (n-1)^((n-1)/2) n^(-n/2) / v_n.

Methods (standard library only):
  * Transverse reduction.  Write x = (y, z), y in the plane, z orthogonal to it.
    Then |x - q|^2 = |y - q|^2 + |z|^2 for every support point q, both I mu and
    M mu are non-increasing in |z|, and the level set is {|z|^2 < sigma(y)}.
    Its volume is the integral over the plane of v_{n-k} max(0, sigma)^{(n-k)/2}.
  * Riesz potential: sigma(y) solves sum_i m_i (h_i + sigma)^(-n/2) = lambda.
    The map s -> (sum_i m_i (h_i + s)^(-n/2))^(-2/n) is a power mean of exponent
    -n/2 of affine functions, hence concave, so Newton from the left converges
    monotonically.  Slices are integrated by adaptive Gauss-Legendre after a
    cosine substitution at the ends of each component.
  * Maximal function of point masses: with distances sorted d_1 <= d_2 <= ...
    and cumulative masses C_j, sigma(y) = max_j [(C_j/(t v_n))^(2/n) - d_j^2].
    Along a line this is an upper envelope of parabolas with leading coefficient
    -1, which is integrated exactly piece by piece.
  * Two-point maximal sets: union and lens volumes from spherical caps.
  * Segment and disc: closed-form or one-dimensional potentials.
  * Monte Carlo in R^n after a random rigid embedding, with union-of-balls
    importance sampling.  For the maximal function, membership uses the subset
    description {M mu > t} = U_S  n_{q in S} B(q, (mu(S)/(t v_n))^(1/n)).
"""

import math
import random
import time


class CheckFailed(Exception):
    """A numerical check did not hold."""


def check(cond, msg):
    """Raise CheckFailed(msg) unless cond holds.  Works under python -O."""
    if not cond:
        raise CheckFailed(msg)


# ---------------------------------------------------------------------------
# Elementary tools
# ---------------------------------------------------------------------------

def vball(n):
    """Volume of the unit ball of R^n."""
    return math.pi ** (0.5 * n) / math.gamma(0.5 * n + 1.0)


def riesz_bound(n, k):
    """The constant n/(n-k) of Theorem 1 and Corollary 2."""
    return n / (n - k)


def cos_power_integral(m, theta):
    """K_m(theta) = int_0^theta cos(phi)^m dphi, by the reduction formula."""
    c, s = math.cos(theta), math.sin(theta)
    if m % 2 == 0:
        val, j = theta, 0
    else:
        val, j = s, 1
    while j < m:
        j += 2
        val = c ** (j - 1) * s / j + (j - 1) / j * val
    return val


_GL = {}


def gauss_legendre(m):
    """Nodes and weights of the m-point Gauss-Legendre rule on [-1, 1]."""
    if m in _GL:
        return _GL[m]

    def legendre(x):
        p0, p1 = 1.0, x
        for j in range(2, m + 1):
            p0, p1 = p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j
        return p1, m * (x * p1 - p0) / (x * x - 1.0)

    xs, ws = [], []
    for i in range(1, m + 1):
        x = math.cos(math.pi * (i - 0.25) / (m + 0.5))
        for _ in range(100):
            p, dp = legendre(x)
            dx = p / dp
            x -= dx
            if abs(dx) < 1e-16:
                break
        p, dp = legendre(x)
        xs.append(x)
        ws.append(2.0 / ((1.0 - x * x) * dp * dp))
    _GL[m] = (xs, ws)
    return _GL[m]


def gl_panel(f, a, b, nodes):
    """Gauss-Legendre rule for f on [a, b]."""
    xs, ws = nodes
    h, c = 0.5 * (b - a), 0.5 * (a + b)
    return h * sum(w * f(c + h * x) for x, w in zip(xs, ws))


def integrate_adaptive(f, a, b, abs_tol, init=4, order=8, max_depth=40):
    """Adaptive Gauss-Legendre: split a panel until two halves match the whole."""
    nodes = gauss_legendre(order)
    width = b - a
    total = 0.0
    budget = 200000
    stack = []
    for j in range(init):
        x0, x1 = a + width * j / init, a + width * (j + 1) / init
        stack.append((x0, x1, gl_panel(f, x0, x1, nodes), 0))
    while stack:
        budget -= 1
        check(budget > 0, "adaptive quadrature did not converge on [%r, %r]" % (a, b))
        x0, x1, whole, depth = stack.pop()
        xm = 0.5 * (x0 + x1)
        left, right = gl_panel(f, x0, xm, nodes), gl_panel(f, xm, x1, nodes)
        diff = abs(left + right - whole)
        # The second test stops refinement that only chases rounding error.
        if diff <= abs_tol * (x1 - x0) / width or diff <= 1e-13 * (abs(left) + abs(right)) or depth >= max_depth:
            total += left + right
        else:
            stack.append((x0, xm, left, depth + 1))
            stack.append((xm, x1, right, depth + 1))
    return total


def _cos_map(f, a, b):
    c, h = 0.5 * (a + b), 0.5 * (b - a)
    return lambda th: f(c - h * math.cos(th)) * h * math.sin(th)


def integrate_cos(f, a, b, abs_tol, init=4, order=8):
    """Adaptive integral of f on [a, b] in the variable u = c - h cos(theta).

    The substitution turns square-root endpoint behaviour, which is how a slice
    of a level set vanishes at its ends, into smooth behaviour."""
    if b <= a:
        return 0.0
    return integrate_adaptive(_cos_map(f, a, b), 0.0, math.pi, abs_tol, init, order)


def composite_cos(f, a, b, panels, order):
    """Fixed composite Gauss-Legendre rule in the cosine variable."""
    if b <= a:
        return 0.0
    nodes = gauss_legendre(order)
    g = _cos_map(f, a, b)
    step = math.pi / panels
    return sum(gl_panel(g, j * step, (j + 1) * step, nodes) for j in range(panels))


def illinois(g, a, b, ga, gb, rel=1e-14, maxit=300):
    """Root of g between a and b (ga, gb of opposite sign), Illinois method."""
    side = 0
    c = a
    for _ in range(maxit):
        c = (a * gb - b * ga) / (gb - ga)
        if not min(a, b) < c < max(a, b):
            c = 0.5 * (a + b)
        gc = g(c)
        if gc == 0.0:
            return c
        if (gc > 0.0) == (ga > 0.0):
            a, ga = c, gc
            if side == -1:
                gb *= 0.5
            side = -1
        else:
            b, gb = c, gc
            if side == 1:
                ga *= 0.5
            side = 1
        if abs(b - a) <= rel * (1.0 + abs(a) + abs(b)):
            break
    return c


def log_root(g, x0=0.0):
    """Root of a decreasing function g on the real line, bracketed from x0."""
    a, ga = x0, g(x0)
    if ga == 0.0:
        return a
    step = 1.0 if ga > 0.0 else -1.0
    b, gb = a + step, g(a + step)
    while (gb > 0.0) == (ga > 0.0):
        a, ga = b, gb
        step *= 2.0
        b, gb = a + step, g(a + step)
    return illinois(g, a, b, ga, gb)


# ---------------------------------------------------------------------------
# Level sets of point masses: one line of the plane at a time
# ---------------------------------------------------------------------------
# A "slice" is a line in the support plane, parametrised by u.  Point i has
# position p_i on the line and squared offset e_i from it, so a point at
# parameter u and transverse distance sqrt(s) is at squared distance
# h_i(u) + s from mass i, with h_i(u) = e_i + (u - p_i)^2.  For k = 1 the
# slice is the support line itself (all e_i = 0) and the transverse space has
# dimension D = n - 1; for k = 2 the slice is one line of the plane and D = n - 2.

def solve_sigma(hs, ms, r2s, lam, n):
    """Signed root s of sum_i m_i (h_i + s)^(-n/2) = lam."""
    hn = 0.5 * n
    p = -2.0 / n
    target = lam ** p
    s = max(r2 - h for r2, h in zip(r2s, hs))
    scale = max(r2s)
    for _ in range(200):
        F = 0.0
        Fd = 0.0
        for h, m in zip(hs, ms):
            x = h + s
            y = m * x ** -hn
            F += y
            Fd += y / x
        G = F ** p
        step = (target - G) * F / (G * Fd)
        s += step
        if abs(step) <= 1e-14 * (abs(s) + scale):
            break
    return s


def riesz_slice_volume(ps, es, ms, lam, n, D, abs_tol, ngrid=40, init=4, order=8):
    """int du v_D max(0, sigma(u))^(D/2) for the Riesz level lam."""
    hn = 0.5 * n
    data = list(zip(ps, es, ms))
    r2s = [(m / lam) ** (2.0 / n) for m in ms]
    rb = 1.01 * (sum(ms) / lam) ** (1.0 / n)
    lo, hi = min(ps) - rb, max(ps) + rb
    sing = {p for p, e, _ in data if e == 0.0}

    def f(u):
        tot = -lam
        for p, e, m in data:
            h = e + (u - p) * (u - p)
            if h == 0.0:
                return math.inf
            tot += m * h ** -hn
        return tot

    def df(u):
        tot = 0.0
        for p, e, m in data:
            d = u - p
            h = e + d * d
            tot += m * d * h ** (-hn - 1.0)
        return -n * tot

    # Grid adapted to every bump: centres, widths sqrt(e_i), single-mass radii.
    grid = {lo + (hi - lo) * j / ngrid for j in range(1, ngrid)}
    grid.update((lo, hi))
    sp = sorted(set(ps))
    grid.update(0.5 * (a + b) for a, b in zip(sp, sp[1:]))
    for (p, e, m), r2 in zip(data, r2s):
        grid.add(p)
        se = math.sqrt(e)
        for c in (0.5, 1.0, 2.0):
            grid.add(p - c * se)
            grid.add(p + c * se)
        if r2 > e:
            w = math.sqrt(r2 - e)
            grid.add(p - w)
            grid.add(p + w)
    pts = sorted(u for u in grid if lo <= u <= hi)
    vals = [f(u) for u in pts]
    # Insert interior extrema that could hide a component or a gap.
    extra = []
    for a, b, fa, fb in zip(pts, pts[1:], vals, vals[1:]):
        da = -math.inf if a in sing else df(a)
        db = math.inf if b in sing else df(b)
        want_max = da > 0.0 > db and fa <= 0.0 and fb <= 0.0
        want_min = da < 0.0 < db and fa > 0.0 and fb > 0.0
        if want_max or want_min:
            x0, x1 = a, b
            for _ in range(60):
                xm = 0.5 * (x0 + x1)
                if not x0 < xm < x1:
                    break
                if df(xm) > 0.0:
                    x0 = xm
                else:
                    x1 = xm
            xm = 0.5 * (x0 + x1)
            fm = f(xm)
            if (want_max and fm > 0.0) or (want_min and fm <= 0.0):
                extra.append((xm, fm))
    seq = sorted(list(zip(pts, vals)) + extra)

    def root(a, b, a_inside):
        while True:
            m = 0.5 * (a + b)
            if not a < m < b:
                return m
            if (f(m) > 0.0) == a_inside:
                a = m
            else:
                b = m

    intervals = []
    start = None
    for (a, fa), (b, fb) in zip(seq, seq[1:]):
        if fa <= 0.0 < fb:
            start = root(a, b, False)
        elif fa > 0.0 >= fb:
            check(start is not None, "support detection lost the left end of a component")
            intervals.append((start, root(a, b, True)))
            start = None
    check(start is None, "support detection lost the right end of a component")

    cD, hD = vball(D), 0.5 * D

    def integrand(u):
        s = solve_sigma([e + (u - p) * (u - p) for p, e, _ in data], ms, r2s, lam, n)
        return cD * s ** hD if s > 0.0 else 0.0

    return sum(integrate_cos(integrand, a, b, abs_tol, init, order) for a, b in intervals)


def parabola_power_integral(A, p, u0, u1, D):
    """int_{u0}^{u1} max(0, A - (u - p)^2)^(D/2) du, exactly."""
    r = math.sqrt(A)
    a, b = max(u0, p - r), min(u1, p + r)
    if b <= a:
        return 0.0
    ta = math.asin(max(-1.0, min(1.0, (a - p) / r)))
    tb = math.asin(max(-1.0, min(1.0, (b - p) / r)))
    return A ** (0.5 * (D + 1)) * (cos_power_integral(D + 1, tb) - cos_power_integral(D + 1, ta))


def maximal_slice_volume(ps, es, ms, t, n, D):
    """int du v_D max(0, sigma(u))^(D/2), sigma(u) = max_j [(C_j/(t v_n))^(2/n) - h_(j)(u)].

    Between consecutive bisector points the order of the h_i is fixed, every
    candidate is a parabola A_j - (u - p_j)^2, and the upper envelope of those
    parabolas is the upper envelope of the lines A_j - p_j^2 + 2 p_j u."""
    N = len(ps)
    tv = t * vball(n)
    Rmax = 1.01 * (sum(ms) / tv) ** (1.0 / n)
    lo, hi = min(ps) - Rmax, max(ps) + Rmax
    cuts = {lo, hi}
    for i in range(N):
        for l in range(i + 1, N):
            dp = ps[l] - ps[i]
            if dp != 0.0:
                u = (es[l] - es[i] + ps[l] ** 2 - ps[i] ** 2) / (2.0 * dp)
                if lo < u < hi:
                    cuts.add(u)
    cuts = sorted(cuts)
    cD = vball(D)
    total = 0.0
    for c0, c1 in zip(cuts, cuts[1:]):
        um = 0.5 * (c0 + c1)
        order = sorted(range(N), key=lambda i: es[i] + (um - ps[i]) ** 2)
        lines = []
        C = 0.0
        for i in order:
            C += ms[i]
            A = (C / tv) ** (2.0 / n) - es[i]
            if A > 0.0:
                lines.append((2.0 * ps[i], A - ps[i] ** 2, ps[i], A))
        if not lines:
            continue
        # Walk right: the next envelope line is the steeper line whose crossing
        # with the current one comes first.  A crossing at or left of u (a tie
        # broken by rounding) means an immediate switch without integrating.
        u = c0
        best = max(lines, key=lambda L: (L[0] * u + L[1], L[0]))
        while True:
            nxt, nl = c1, None
            for L in lines:
                if L[0] > best[0]:
                    x = (best[1] - L[1]) / (L[0] - best[0])
                    if x < nxt:
                        nxt, nl = x, L
            if nxt > u:
                total += cD * parabola_power_integral(best[3], best[2], u, nxt, D)
                u = nxt
            if nl is None:
                break
            best = nl
    return total


def riesz_quotient_line(xs, ms, lam, n):
    """lambda |{I mu > lambda}| / (v_n ||mu||) for point masses on a line (k = 1)."""
    M = sum(ms)
    vol = riesz_slice_volume(xs, [0.0] * len(xs), ms, lam, n, n - 1, 1e-11 * vball(n) * M / lam)
    return lam * vol / (vball(n) * M)


def maximal_quotient_line(xs, ms, t, n):
    """t |{M mu > t}| / ||mu|| for point masses on a line (k = 1)."""
    return t * maximal_slice_volume(xs, [0.0] * len(xs), ms, t, n, n - 1) / sum(ms)


def plane_quotient(pts2, ms, level, n, kind, panels=None, order=8):
    """Quotient for point masses in a 2-plane: slices along the first plane axis.

    The slice volume has kinks where components appear, so the outer rule is a
    fine fixed composite rule (cheap for the exact maximal slices)."""
    if panels is None:
        panels = 48 if kind == "riesz" else 96
    M = sum(ms)
    vn = vball(n)
    D = n - 2
    a_s = [p[0] for p in pts2]
    b_s = [p[1] for p in pts2]
    if kind == "riesz":
        rb = (M / level) ** (1.0 / n)
    else:
        rb = (M / (level * vn)) ** (1.0 / n)
    tol = 1e-8 * vball(n - 1) * rb ** (n - 1)

    def slice_vol(y1):
        es = [(y1 - a) ** 2 for a in a_s]
        if kind == "riesz":
            return riesz_slice_volume(b_s, es, ms, level, n, D, tol, ngrid=24, init=2, order=6)
        return maximal_slice_volume(b_s, es, ms, level, n, D)

    # Beyond distance rb from every support point both level sets are empty.
    vol = composite_cos(slice_vol, min(a_s) - rb, max(a_s) + rb, panels, order)
    return level * vol / (vn * M) if kind == "riesz" else level * vol / M


# ---------------------------------------------------------------------------
# Exact geometry of two-point maximal level sets
# ---------------------------------------------------------------------------

def cap_volume(r, x, n):
    """Volume of {z in B(0, r) : z_1 > x}."""
    th = math.asin(max(-1.0, min(1.0, x / r)))
    return vball(n - 1) * r ** n * (cos_power_integral(n, 0.5 * math.pi) - cos_power_integral(n, th))


def ball_intersection_volume(r1, r2, d, n):
    """Volume of B(q1, r1) n B(q2, r2) with |q1 - q2| = d."""
    if d >= r1 + r2:
        return 0.0
    if d <= abs(r1 - r2):
        return vball(n) * min(r1, r2) ** n
    x1 = (d * d + r1 * r1 - r2 * r2) / (2.0 * d)
    return cap_volume(r1, x1, n) + cap_volume(r2, d - x1, n)


def two_point_maximal_volume(m1, m2, d, t, n, with_pair=True):
    """|{M mu > t}| for mu = m1 delta_q1 + m2 delta_q2, |q1 - q2| = d.

    The set is B1 u B2 u L with B_i = B(q_i, r_i), L = B(q1, r12) n B(q2, r12),
    r = (mass/(t v_n))^(1/n).  Since B1 n B2 lies in L, inclusion-exclusion gives
    |B1| + |B2| + |L| - |L n B1| - |L n B2|, with L n B1 = B(q1, r1) n B(q2, r12).
    with_pair=False drops L (used only by a mutation test)."""
    tv = t * vball(n)
    r1, r2, r12 = (m1 / tv) ** (1.0 / n), (m2 / tv) ** (1.0 / n), ((m1 + m2) / tv) ** (1.0 / n)
    if not with_pair:
        return vball(n) * (r1 ** n + r2 ** n) - ball_intersection_volume(r1, r2, d, n)
    return (vball(n) * (r1 ** n + r2 ** n) + ball_intersection_volume(r12, r12, d, n)
            - ball_intersection_volume(r1, r12, d, n) - ball_intersection_volume(r2, r12, d, n))


# ---------------------------------------------------------------------------
# Uniform measure on a segment [-R, R] (k = 1) or a disc of radius R (k = 2)
# ---------------------------------------------------------------------------

def segment_riesz(tau, rho, R, n):
    """I mu at axial coordinate tau and distance rho from the line."""
    if rho == 0.0:
        c = abs(tau)
        if c <= R:
            return math.inf
        return ((c - R) ** (1 - n) - (c + R) ** (1 - n)) / (n - 1)
    return rho ** (1 - n) * (cos_power_integral(n - 2, math.atan((R - tau) / rho))
                             + cos_power_integral(n - 2, math.atan((R + tau) / rho)))


def segment_maximal(tau, rho, R, n):
    """M mu for mu = Lebesgue measure on [-R, R], at (tau, rho).

    A closed ball of radius r >= rho meets the line in [tau - w, tau + w],
    w = sqrt(r^2 - rho^2), and the mass is piecewise linear in w.  On each
    piece (alpha w + beta)/(w^2 + rho^2)^(n/2) increases up to the positive
    root of alpha (n-1) w^2 + n beta w - alpha rho^2 and decreases after it."""
    c = abs(tau)
    if c < R:
        if rho == 0.0:
            return math.inf
        pieces = ((0.0, R - c, 2.0, 0.0), (R - c, R + c, 1.0, R - c), (R + c, math.inf, 0.0, 2.0 * R))
    else:
        pieces = ((c - R, c + R, 1.0, R - c), (c + R, math.inf, 0.0, 2.0 * R))
    r2 = rho * rho
    best = 0.0
    for wlo, whi, al, be in pieces:
        cands = [wlo]
        if whi < math.inf:
            cands.append(whi)
        if al > 0.0:
            w = (-n * be + math.sqrt((n * be) ** 2 + 4.0 * al * al * (n - 1) * r2)) / (2.0 * al * (n - 1))
            if wlo < w < whi:
                cands.append(w)
        for w in cands:
            den = (w * w + r2) ** (0.5 * n)
            if den > 0.0:
                best = max(best, (al * w + be) / den)
    return best / vball(n)


def disc_riesz(s, rho, R, n, abs_tol, rel_tol=1e-11):
    """I mu at in-plane distance s from the centre and height rho, mu = Lebesgue
    measure on a disc of radius R, n >= 3.  Polar coordinates around the
    projection of the point: the circle of radius r meets the disc in an arc of
    angle 2 acos((r^2 + s^2 - R^2)/(2 r s)) when |R - s| < r < R + s."""
    tot = 0.0
    if s < R:
        tot += 2.0 * math.pi * (rho ** (2 - n) - ((R - s) ** 2 + rho ** 2) ** (1.0 - 0.5 * n)) / (n - 2)
    if s > 0.0:
        # r = r0 + L sin^2(theta/2).  With a = r - r0 and b = r1 - r taken from
        # theta, 1 - z and 1 + z factor without cancellation, and
        # acos(z) = 2 atan2(sqrt(1 - z), sqrt(1 + z)) stays accurate near z = +-1.
        r0, r1 = abs(R - s), R + s
        L = r1 - r0
        outside = s > R

        def g(th):
            a = L * math.sin(0.5 * th) ** 2
            b = L * math.cos(0.5 * th) ** 2
            r = r0 + a
            if outside:
                p, q = a * b, (r + r0) * (r + r1)
            else:
                p, q = b * (r + r0), a * (r + r1)
            ang = 4.0 * math.atan2(math.sqrt(p), math.sqrt(q))
            return r * (r * r + rho * rho) ** (-0.5 * n) * ang * 0.5 * L * math.sin(th)

        nodes = gauss_legendre(8)
        coarse = sum(gl_panel(g, j * math.pi / 4, (j + 1) * math.pi / 4, nodes) for j in range(4))
        tot += integrate_adaptive(g, 0.0, math.pi, max(abs_tol, rel_tol * (tot + coarse)), init=8, order=8)
    return tot


def radial_level_volume(F, R, n, k, level, order=10):
    """|{F > level}| where F(s, rho) depends on the in-plane radius s (|tau| for
    k = 1) and the transverse distance rho, does not increase in rho, and is
    infinite at rho = 0+ for s < R."""
    D = n - k
    cD = vball(D)

    def rho_star(s):
        if s > R and F(s, 0.0) <= level:
            return 0.0
        return math.exp(log_root(lambda x: math.log(F(s, math.exp(x)) / level)))

    def dens(s):
        w = 2.0 if k == 1 else 2.0 * math.pi * s
        return w * cD * rho_star(s) ** D

    s_max = R + math.exp(log_root(lambda y: math.log(F(R + math.exp(y), 0.0) / level)))
    nodes = gauss_legendre(order)
    br = [0.0] + [R - R * 4.0 ** -j for j in range(1, 10)] + [R]
    vol = sum(gl_panel(dens, a, b, nodes) for a, b in zip(br, br[1:]))
    return vol + composite_cos(dens, R, s_max, 6, 8)


def c_nk(n, k):
    """int_{R^k} (1 + |u|^2)^(-n/2) du; with this level the bulk tube radius is 1."""
    return math.pi ** (0.5 * k) * math.gamma(0.5 * (n - k)) / math.gamma(0.5 * n)


def uniform_ball_quotient(k, n, R, kind):
    """Quotient for density-1 measure on a k-ball of radius R (Riesz: k = 1, 2;
    maximal: k = 1).  The level only fixes the scale; it is chosen so that the
    level set far from the edge is a tube of radius about 1."""
    if kind == "riesz":
        level = c_nk(n, k)
        if k == 1:
            F = lambda s, rho: segment_riesz(s, rho, R, n)
        else:
            tol = 1e-12 * level
            F = lambda s, rho: disc_riesz(s, rho, R, n, tol)
        return level * radial_level_volume(F, R, n, k, level) / (vball(n) * vball(k) * R ** k)
    level = 0.25 / vball(n)
    F = lambda s, rho: segment_maximal(s, rho, R, n)
    return level * radial_level_volume(F, R, n, 1, level) / (2.0 * R)


# ---------------------------------------------------------------------------
# Monte Carlo in the full space R^n
# ---------------------------------------------------------------------------

def random_embedding(coords, n, rng):
    """Map plane coordinates to R^n through a random origin and orthonormal frame."""
    k = len(coords[0])
    frame = []
    while len(frame) < k:
        v = [rng.gauss(0.0, 1.0) for _ in range(n)]
        for w in frame:
            d = sum(a * b for a, b in zip(v, w))
            v = [a - d * b for a, b in zip(v, w)]
        nv = math.sqrt(sum(a * a for a in v))
        if nv > 1e-6:
            frame.append([a / nv for a in v])
    origin = [rng.gauss(0.0, 1.0) for _ in range(n)]
    return [[o + sum(c * f[i] for c, f in zip(cs, frame)) for i, o in enumerate(origin)] for cs in coords]


def mc_quotient(points, ms, n, level, kind, nsamp, rng):
    """Monte Carlo estimate (value, standard error) of the quotient.

    Every point of either level set lies within R = (||mu||/L)^(1/n) of some
    support point (L = lambda, or t v_n for the maximal function).  Points are
    drawn from a uniformly chosen ball B(q_i, R) and weighted by 1/c(x), c the
    number of these balls containing x, which is unbiased for the union."""
    N = len(points)
    M = sum(ms)
    vn = vball(n)
    hn = 0.5 * n
    L = level if kind == "riesz" else level * vn
    R = (M / L) ** (1.0 / n)
    R2 = R * R
    if kind != "riesz":
        sub_r2 = [0.0] * (1 << N)
        for S in range(1, 1 << N):
            sub_r2[S] = (sum(ms[j] for j in range(N) if S >> j & 1) / L) ** (2.0 / n)
    acc = acc2 = 0.0
    for _ in range(nsamp):
        q = points[rng.randrange(N)]
        g = [rng.gauss(0.0, 1.0) for _ in range(n)]
        sc = R * rng.random() ** (1.0 / n) / math.sqrt(sum(v * v for v in g))
        x = [a + sc * b for a, b in zip(q, g)]
        d2 = [sum((a - b) * (a - b) for a, b in zip(x, p)) for p in points]
        if kind == "riesz":
            inside = sum(m * d ** -hn for m, d in zip(ms, d2)) > level
        else:
            inside = False
            maxd = [0.0] * (1 << N)
            for S in range(1, 1 << N):
                low = S & -S
                md = max(maxd[S ^ low], d2[low.bit_length() - 1])
                maxd[S] = md
                if md < sub_r2[S]:
                    inside = True
                    break
        if inside:
            w = 1.0 / sum(1 for d in d2 if d < R2)
            acc += w
            acc2 += w * w
    mean = acc / nsamp
    err = math.sqrt(max(0.0, acc2 / nsamp - mean * mean) / nsamp)
    V = N * vn * R ** n
    norm = level / (vn * M) if kind == "riesz" else level / M
    return norm * V * mean, norm * V * err


def maximal_sorted(d2, ms, n):
    """M mu(x) from squared distances: max_j C_j / (v_n d_(j)^n)."""
    best = 0.0
    C = 0.0
    for d, m in sorted(zip(d2, ms)):
        C += m
        best = max(best, C / (vball(n) * d ** (0.5 * n)))
    return best


def maximal_subset_member(d2, ms, n, t):
    """x in {M mu > t} via the subset description (independent of maximal_sorted)."""
    N = len(ms)
    for S in range(1, 1 << N):
        idx = [j for j in range(N) if S >> j & 1]
        r2 = (sum(ms[j] for j in idx) / (t * vball(n))) ** (2.0 / n)
        if max(d2[j] for j in idx) < r2:
            return True
    return False


# ---------------------------------------------------------------------------
# Configurations and level scans
# ---------------------------------------------------------------------------

def random_line_config(rng):
    N = rng.randint(2, 6)
    xs = [rng.uniform(0.0, N) for _ in range(N)]
    if rng.random() < 0.3:
        xs[-1] = xs[0] + rng.uniform(0.01, 0.1)
    xs.sort()
    if rng.random() < 0.35:
        ms = [1.0] * N
    else:
        ms = [math.exp(rng.uniform(-2.0, 2.0)) for _ in range(N)]
    return xs, ms


def random_plane_config(rng):
    N = rng.randint(2, 5)
    pts = [(rng.uniform(0.0, 2.0), rng.uniform(0.0, 2.0)) for _ in range(N)]
    if rng.random() < 0.35:
        ms = [1.0] * N
    else:
        ms = [math.exp(rng.uniform(-1.5, 1.5)) for _ in range(N)]
    return pts, ms


def radius_range(coords, ms, n):
    """Range of the cover radius r = (||mu||/L)^(1/n) over which the quotient
    moves away from its value 1 at both extremes."""
    N = len(coords)
    dists = [math.dist(coords[i], coords[j]) for i in range(N) for j in range(i + 1, N)]
    M = sum(ms)
    return 0.2 * min(dists), 3.0 * (max(dists) + min(dists)) * (M / min(ms)) ** (1.0 / n)


def scan_levels(qfun, r_lo, r_hi, ngrid, nrefine):
    """Evaluate qfun on a log grid of radii, refine the best by golden section.
    Returns the largest value seen and the radius where it was seen."""
    seen = []

    def ev(x):
        v = qfun(math.exp(x))
        seen.append((v, math.exp(x)))
        return v

    xs = [math.log(r_lo) + (math.log(r_hi) - math.log(r_lo)) * j / (ngrid - 1) for j in range(ngrid)]
    vals = [ev(x) for x in xs]
    j = max(range(ngrid), key=vals.__getitem__)
    if nrefine:
        a, b = xs[max(j - 1, 0)], xs[min(j + 1, ngrid - 1)]
        gr = 0.5 * (math.sqrt(5.0) - 1.0)
        c, d = b - gr * (b - a), a + gr * (b - a)
        fc, fd = ev(c), ev(d)
        for _ in range(nrefine):
            if fc > fd:
                b, d, fd = d, c, fc
                c = b - gr * (b - a)
                fc = ev(c)
            else:
                a, c, fc = c, d, fd
                d = a + gr * (b - a)
                fd = ev(d)
    return max(seen)


# ---------------------------------------------------------------------------
# Self-tests of the building blocks against exact or brute-force values
# ---------------------------------------------------------------------------

def golden_max(f, a, b, iters=80):
    """Maximum of a unimodal f on [a, b]: (value, argument)."""
    gr = 0.5 * (math.sqrt(5.0) - 1.0)
    c, d = b - gr * (b - a), a + gr * (b - a)
    fc, fd = f(c), f(d)
    for _ in range(iters):
        if fc > fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a)
            fc = f(c)
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a)
            fd = f(d)
    return (fc, c) if fc > fd else (fd, d)


def selftest_quadrature():
    xs, ws = gauss_legendre(8)
    check(abs(sum(ws) - 2.0) < 1e-14, "Gauss-Legendre weights do not sum to 2")
    check(abs(sum(w * x ** 14 for x, w in zip(xs, ws)) - 2.0 / 15.0) < 1e-14, "Gauss-Legendre not exact on x^14")
    for m in range(0, 22):
        wallis = math.sqrt(math.pi) * math.gamma(0.5 * (m + 1)) / (2.0 * math.gamma(0.5 * m + 1.0))
        check(abs(cos_power_integral(m, 0.5 * math.pi) - wallis) < 1e-13, "cos power integral wrong for m=%d" % m)


def selftest_single_mass():
    """A single point mass has both level sets equal to a ball: quotient 1."""
    for n in range(2, 11):
        for lam in (0.3, 2.0):
            q1 = riesz_quotient_line([0.4], [1.7], lam, n)
            q2 = maximal_quotient_line([0.4], [1.7], lam, n)
            check(abs(q1 - 1.0) < 1e-9, "single mass Riesz quotient %r != 1 (n=%d)" % (q1, n))
            check(abs(q2 - 1.0) < 1e-12, "single mass maximal quotient %r != 1 (n=%d)" % (q2, n))
    for n in (3, 4, 6):
        for kind in ("riesz", "maximal"):
            q = plane_quotient([(0.3, -0.2)], [1.3], 0.8, n, kind)
            check(abs(q - 1.0) < 1e-8, "single mass plane %s quotient %r != 1 (n=%d)" % (kind, q, n))


def selftest_uniform_potentials():
    # Segment potential against composite Gauss-Legendre in the line variable.
    nodes = gauss_legendre(10)
    for n, tau, rho, R in ((2, 0.3, 0.7, 2.0), (3, 2.5, 0.4, 2.0), (5, -1.9, 0.25, 2.0)):
        f = lambda u: ((tau - u) ** 2 + rho * rho) ** (-0.5 * n)
        br = [-R + 2.0 * R * j / 400 for j in range(401)]
        ref = sum(gl_panel(f, a, b, nodes) for a, b in zip(br, br[1:]))
        val = segment_riesz(tau, rho, R, n)
        check(abs(val - ref) <= 1e-10 * ref, "segment potential mismatch %r %r" % (val, ref))
    # Disc potential against polar coordinates about the disc centre.
    for n, s, rho, R in ((3, 1.2, 0.7, 3.0), (4, 2.9, 0.5, 3.0), (3, 3.6, 0.0, 3.0), (6, 0.0, 0.9, 3.0)):
        def f(r):
            m = 600
            return r * sum((r * r + s * s - 2 * r * s * math.cos(2 * math.pi * (j + 0.5) / m) + rho * rho) ** (-0.5 * n)
                           for j in range(m)) * 2 * math.pi / m
        br = [R * j / 60 for j in range(61)]
        ref = sum(gl_panel(f, a, b, nodes) for a, b in zip(br, br[1:]))
        val = disc_riesz(s, rho, R, n, 1e-13)
        check(abs(val - ref) <= 1e-7 * ref, "disc potential mismatch %r %r (n=%d s=%r)" % (val, ref, n, s))
    # Segment maximal function against a brute-force scan over ball radii.
    # The scan is refined by golden section around its best point, because the
    # maximum can sit at a corner (ball reaching an end of the segment).
    for n, tau, rho, R in ((2, 0.5, 0.8, 2.0), (3, 1.8, 0.3, 2.0), (5, 2.6, 0.4, 2.0), (3, 3.0, 0.0, 2.0)):
        def ratio(r):
            w = math.sqrt(max(0.0, r * r - rho * rho))
            ln = max(0.0, min(R, tau + w) - max(-R, tau - w))
            return ln / (vball(n) * r ** n)
        rs = [rho + 6.0 * j / 20000 for j in range(1, 20001)]
        j = max(range(len(rs)), key=lambda i: ratio(rs[i]))
        best = max(ratio(rs[j]), golden_max(ratio, rs[max(j - 1, 0)], rs[min(j + 1, len(rs) - 1)], 120)[0])
        val = segment_maximal(tau, rho, R, n)
        check(best <= val * (1 + 1e-12) and val <= best * (1 + 1e-9),
              "segment maximal mismatch %r %r" % (val, best))


def selftest_maximal_geometry(rng):
    # The sorted-distance formula and the subset description define the same set.
    for _ in range(3000):
        n = rng.randint(2, 6)
        N = rng.randint(1, 5)
        ms = [math.exp(rng.uniform(-1, 1)) for _ in range(N)]
        d2 = [rng.uniform(0.01, 3.0) for _ in range(N)]
        t = math.exp(rng.uniform(-2, 1))
        check((maximal_sorted(d2, ms, n) > t) == maximal_subset_member(d2, ms, n, t),
              "sorted and subset descriptions of {M > t} disagree")
    # Exact two-point volumes against the parabola-envelope integration.
    for _ in range(200):
        n = rng.randint(2, 12)
        m1, m2 = math.exp(rng.uniform(-2, 2)), math.exp(rng.uniform(-2, 2))
        d, t = rng.uniform(0.05, 4.0), math.exp(rng.uniform(-2, 1))
        v1 = two_point_maximal_volume(m1, m2, d, t, n)
        v2 = maximal_slice_volume([0.0, d], [0.0, 0.0], [m1, m2], t, n, n - 1)
        check(abs(v1 - v2) <= 1e-10 * v1, "two-point volume: caps %r vs envelope %r" % (v1, v2))
    # Scaling: (a, t) and (s a, t s^-n) give the same quotient.
    for n in (2, 5):
        qa = maximal_quotient_line([0.0, 1.3], [1.0, 2.0], 0.2, n)
        qb = maximal_quotient_line([0.0, 1.3 * 1.7], [1.0, 2.0], 0.2 * 1.7 ** -n, n)
        check(abs(qa - qb) < 1e-12, "maximal quotient is not scale invariant")
        ra = riesz_quotient_line([0.0, 1.3], [1.0, 2.0], 0.2, n)
        rb = riesz_quotient_line([0.0, 1.3 * 1.7], [1.0, 2.0], 0.2 * 1.7 ** -n, n)
        check(abs(ra - rb) < 1e-9, "Riesz quotient is not scale invariant")


# ---------------------------------------------------------------------------
# Claims 1 and 3 on point-mass configurations
# ---------------------------------------------------------------------------

def run_point_configs(rng, line_ns, n_random_line, lattice_ns, plane_ns, n_random_plane):
    """Largest Riesz and maximal quotients over levels, per configuration."""
    recs = []
    for n in line_ns:
        configs = [random_line_config(rng) for _ in range(n_random_line)]
        configs.append(([0.0, 1.0], [1.0, 1.0]))
        for xs, ms in configs:
            M = sum(ms)
            lo, hi = radius_range([(x,) for x in xs], ms, n)
            qr, rr = scan_levels(lambda r: riesz_quotient_line(xs, ms, M / r ** n, n), lo, hi, 12, 8)
            qm, rm = scan_levels(lambda r: maximal_quotient_line(xs, ms, M / (vball(n) * r ** n), n), lo, hi, 14, 10)
            recs.append({"k": 1, "n": n, "coords": [(x,) for x in xs], "ms": ms, "tag": "random",
                         "riesz": (qr, M / rr ** n), "maximal": (qm, M / (vball(n) * rm ** n))})
    for n in lattice_ns:
        xs, ms = [float(i) for i in range(30)], [1.0] * 30
        qr, rr = scan_levels(lambda r: riesz_quotient_line(xs, ms, 30.0 / r ** n, n), 1.0, 60.0, 10, 6)
        xs8, ms8 = [float(i) for i in range(8)], [1.0] * 8
        qm, rm = scan_levels(lambda r: maximal_quotient_line(xs8, ms8, 8.0 / (vball(n) * r ** n), n), 0.3, 30.0, 12, 8)
        recs.append({"k": 1, "n": n, "coords": None, "ms": ms, "tag": "lattice",
                     "riesz": (qr, 30.0 / rr ** n), "maximal": (qm, 8.0 / (vball(n) * rm ** n))})
    for n in plane_ns:
        configs = [random_plane_config(rng) for _ in range(n_random_plane)]
        configs.append(([(float(i), float(j)) for i in range(3) for j in range(3)], [1.0] * 9))
        for pts, ms in configs:
            M = sum(ms)
            lo, hi = radius_range(pts, ms, n)
            if len(pts) == 9:
                lo, hi = 0.8, 8.0
            qr, rr = scan_levels(lambda r: plane_quotient(pts, ms, M / r ** n, n, "riesz"), lo, hi, 5, 0)
            qm, rm = scan_levels(lambda r: plane_quotient(pts, ms, M / (vball(n) * r ** n), n, "maximal"),
                                 lo, hi, 7, 4)
            recs.append({"k": 2, "n": n, "coords": pts, "ms": ms, "tag": "lattice" if len(pts) == 9 else "random",
                         "riesz": (qr, M / rr ** n), "maximal": (qm, M / (vball(n) * rm ** n))})
    return recs


# Relative tolerances for the bound checks.  k = 1 volumes are exact (maximal)
# or adaptive to 1e-11 (Riesz).  k = 2 volumes use a fixed outer rule in the
# presence of kinks where components appear; main() checks that doubling the
# number of panels changes them by less than half of this tolerance.
BOUND_TOL = {1: 1e-8, 2: 1e-3}


def check_bounds(recs, kind, bound=riesz_bound):
    """Every recorded quotient lies below the bound; returns per-(n, k) maxima."""
    worst = {}
    for rec in recs:
        n, k = rec["n"], rec["k"]
        q = rec[kind][0]
        b = bound(n, k)
        check(q <= b * (1.0 + BOUND_TOL[k]),
              "%s bound violated: n=%d k=%d coords=%r masses=%r level=%r quotient=%r bound=%r"
              % (kind, n, k, rec["coords"], rec["ms"], rec[kind][1], q, b))
        worst[(n, k)] = max(worst.get((n, k), 0.0), q)
    return worst


def check_nonvacuous(recs, kind, threshold):
    best = max(rec[kind][0] for rec in recs)
    check(best > threshold, "%s: no configuration exceeds %r (best %r)" % (kind, threshold, best))
    return best


# ---------------------------------------------------------------------------
# Claims 2, 4, 5, 6
# ---------------------------------------------------------------------------

SHARPNESS_CASES = ((1, 2, (10.0, 100.0, 1000.0, 10000.0)), (1, 3, (10.0, 100.0, 1000.0, 10000.0)),
                   (1, 5, (10.0, 100.0, 1000.0, 10000.0)), (2, 3, (8.0, 32.0, 128.0, 512.0)),
                   (2, 4, (8.0, 32.0, 128.0, 512.0)))


def solve3(rows, rhs):
    """Solve a 3x3 linear system by Gaussian elimination with pivoting."""
    a = [list(r) + [v] for r, v in zip(rows, rhs)]
    for c in range(3):
        p = max(range(c, 3), key=lambda i: abs(a[i][c]))
        a[c], a[p] = a[p], a[c]
        for i in range(c + 1, 3):
            f = a[i][c] / a[c][c]
            a[i] = [x - f * y for x, y in zip(a[i], a[c])]
    x = [0.0] * 3
    for i in (2, 1, 0):
        x[i] = (a[i][3] - sum(a[i][j] * x[j] for j in range(i + 1, 3))) / a[i][i]
    return x


def extrapolate(Rs, qs, log_term):
    """Fit q(R) = q_inf + alpha/R + beta g(R) on the last three radii, g(R) =
    log(R)/R when the transverse dimension is 1 (tails of order 1/distance
    integrate to log R), else 1/R^2."""
    rows = [(1.0, 1.0 / R, math.log(R) / R if log_term else R ** -2) for R in Rs[-3:]]
    return solve3(rows, qs[-3:])[0]


def sharpness_runs():
    return [(k, n, Rs, [uniform_ball_quotient(k, n, R, "riesz") for R in Rs]) for k, n, Rs in SHARPNESS_CASES]


def sharpness_check(results, target=riesz_bound):
    out = []
    for k, n, Rs, qs in results:
        b = target(n, k)
        for R, q in zip(Rs, qs):
            check(q <= riesz_bound(n, k) * (1.0 + 1e-7),
                  "Theorem 1 fails for the uniform k-ball: k=%d n=%d R=%r quotient=%r" % (k, n, R, q))
        gaps = [b - q for q in qs]
        check(all(abs(g2) < abs(g1) for g1, g2 in zip(gaps, gaps[1:])),
              "sharpness: quotient does not approach %r monotonically (k=%d n=%d, %r)" % (b, k, n, qs))
        q_inf = extrapolate(Rs, qs, n - k == 1)
        check(abs(q_inf - b) <= 2e-3 * b, "sharpness: extrapolated limit %r != %r (k=%d n=%d)" % (q_inf, b, k, n))
        check(abs(gaps[-1]) <= 0.02 * b, "sharpness: quotient %r at R=%r still far from %r" % (qs[-1], Rs[-1], b))
        out.append((k, n, Rs, qs, q_inf, b))
    return out


LOWER_BOUND_CLAIMS = ((2, 1.5922, 1.0773), (4, 1.8101, 1.0160), (10, 2.4740, 1.00061), (20, 3.3272, 1.0000075))


def two_point_q(n, a):
    """Quotient at t = 1/v_n for unit masses at distance 2a."""
    t = 1.0 / vball(n)
    return t * two_point_maximal_volume(1.0, 1.0, 2.0 * a, t, n) / 2.0


def lower_bound_runs():
    res = []
    for n, A, claimed in LOWER_BOUND_CLAIMS:
        a = A / math.sqrt(n)
        q = two_point_q(n, a)
        q_env = maximal_quotient_line([-a, a], [1.0, 1.0], 1.0 / vball(n), n)
        q_best, A_best = golden_max(lambda x: two_point_q(n, x / math.sqrt(n)), 0.5 * A, 1.5 * A)
        res.append({"n": n, "A": A, "claimed": claimed, "q": q, "q_env": q_env, "q_best": q_best, "A_best": A_best})
    return res


def lower_bound_check(res, claims=LOWER_BOUND_CLAIMS):
    for r, (n, A, claimed) in zip(res, claims):
        check(abs(r["q"] - r["q_env"]) <= 1e-10, "two-point quotient: caps %r vs envelope %r" % (r["q"], r["q_env"]))
        check(r["q"] >= claimed, "lower bound fails: n=%d A=%r quotient=%r < %r" % (n, A, r["q"], claimed))
        check(r["q"] <= riesz_bound(n, 1), "Corollary 2 fails for two points, n=%d" % n)


def prop3_values(with_pair=True):
    out = []
    for n in (2, 3):
        t, m2 = 1.0 / vball(n), 2.0 ** -n
        q = t * two_point_maximal_volume(1.0, m2, 1.5, t, n, with_pair) / (1.0 + m2)
        q_env = maximal_quotient_line([0.0, 1.5], [1.0, m2], t, n) if with_pair else None
        out.append((n, q, q_env))
    return out


def prop3_check(vals):
    for n, q, q_env in vals:
        check(q_env is None or abs(q - q_env) <= 1e-11, "Proposition 3: caps %r vs envelope %r" % (q, q_env))
        check(q > 1.0 + 1e-9, "Proposition 3 fails: n=%d quotient=%r" % (n, q))


def remark8_limit(n, exponent=None):
    e = 0.5 * (n - 1) if exponent is None else exponent(n)
    return vball(n - 1) * 2.0 * (n - 1) ** e * n ** (-0.5 * n) / vball(n)


REMARK8_NS = (2, 3, 5, 10)
REMARK8_RS = (10.0, 100.0, 1000.0)


def remark8_runs():
    return [(n, [uniform_ball_quotient(1, n, R, "maximal") for R in REMARK8_RS]) for n in REMARK8_NS]


def remark8_check(results, exponent=None):
    out = []
    for n, qs in results:
        L = remark8_limit(n, exponent)
        for q in qs:
            check(q <= riesz_bound(n, 1), "Corollary 2 fails for the segment, n=%d" % n)
        # Far from the ends the level set is exactly the infinite-line tube, so
        # q(R) = q_inf + c/R once the two ends no longer interact.
        q_inf = (10.0 * qs[-1] - qs[-2]) / 9.0
        q_inf_prev = (10.0 * qs[-2] - qs[-3]) / 9.0
        check(abs(q_inf - L) <= 1e-6 * L, "Remark 8: extrapolated limit %r != %r (n=%d)" % (q_inf, L, n))
        check(abs(qs[-1] - L) <= 0.01 * L, "Remark 8: quotient %r at R=1000 far from %r" % (qs[-1], L))
        out.append((n, qs, q_inf, q_inf_prev, L))
    return out


def mc_compare(records, shift=1.0):
    """Quadrature agrees with Monte Carlo within 4.5 standard errors plus 2e-3."""
    for r in records:
        diff = abs(r["q"] * shift - r["q_mc"])
        check(diff <= 4.5 * r["err"] + 2e-3 * r["q"],
              "Monte Carlo mismatch (%s n=%d k=%d): quadrature %r, MC %r +- %r"
              % (r["kind"], r["n"], r["k"], r["q"] * shift, r["q_mc"], r["err"]))


def mc_runs(recs, rng, nsamp):
    """Monte Carlo in R^n for a few configurations at their worst levels."""
    chosen = []
    for k, ns in ((1, (2, 5, 10)), (2, (3, 4, 6))):
        for n in ns:
            for rec in recs:
                if rec["k"] == k and rec["n"] == n and rec["tag"] == "random" and len(rec["ms"]) <= 4:
                    chosen.append(rec)
                    break
    jobs = []
    for rec in chosen:
        for kind in ("riesz", "maximal"):
            q, level = rec[kind]
            jobs.append((kind, rec["n"], rec["k"], rec["coords"], rec["ms"], level, q))
    t2 = 1.0 / vball(2)
    jobs.append(("maximal", 2, 1, [(0.0,), (1.5,)], [1.0, 0.25], t2, prop3_values()[0][1]))
    a4 = 1.8101 / 2.0
    jobs.append(("maximal", 4, 1, [(-a4,), (a4,)], [1.0, 1.0], 1.0 / vball(4), two_point_q(4, a4)))
    out = []
    for kind, n, k, coords, ms, level, q in jobs:
        pts = random_embedding(coords, n, rng)
        q_mc, err = mc_quotient(pts, ms, n, level, kind, nsamp, rng)
        out.append({"kind": kind, "n": n, "k": k, "q": q, "q_mc": q_mc, "err": err})
    return out


def run_mutations(recs, sharp_raw, lower, rem_raw, mcrecs):
    """Each deliberately wrong statement or formula must make a check fail."""
    def wrong_vball(n):
        return math.pi ** (0.5 * n) / math.gamma(0.5 * n)

    def with_wrong_vball(fn):
        def run():
            global vball
            saved = vball
            vball = wrong_vball
            try:
                fn()
            finally:
                vball = saved
        return run

    raised = ((2, 1.5922, 1.0800),) + LOWER_BOUND_CLAIMS[1:]
    mutations = (
        ("Theorem 1 with n/(n-k) replaced by 1", lambda: check_bounds(recs, "riesz", lambda n, k: 1.0)),
        ("Corollary 2 with n/(n-k) replaced by 1", lambda: check_bounds(recs, "maximal", lambda n, k: 1.0)),
        ("v_n with Gamma(n/2) in place of Gamma(n/2+1)", with_wrong_vball(selftest_single_mass)),
        ("sharpness limit n/(n-k+1) in place of n/(n-k)",
         lambda: sharpness_check(sharp_raw, lambda n, k: n / (n - k + 1))),
        ("n=2 lower bound 1.0800 in place of 1.0773", lambda: lower_bound_check(lower, raised)),
        ("Proposition 3 maximal set without the two-point lens", lambda: prop3_check(prop3_values(with_pair=False))),
        ("Remark 8 with exponent n/2 in place of (n-1)/2", lambda: remark8_check(rem_raw, lambda n: 0.5 * n)),
        ("quadrature values shifted by 3% against Monte Carlo", lambda: mc_compare(mcrecs, 1.03)),
    )
    caught = []
    for name, fn in mutations:
        try:
            fn()
        except CheckFailed as exc:
            caught.append((name, str(exc)))
            continue
        raise CheckFailed("mutation not caught: " + name)
    return caught


def main():
    t0 = time.time()
    rng = random.Random(20261205)
    selftest_quadrature()
    selftest_single_mass()
    selftest_uniform_potentials()
    selftest_maximal_geometry(rng)
    t_self = time.time() - t0

    recs = run_point_configs(rng, (2, 3, 4, 5, 6, 8, 10), 8, (2, 3, 5, 10), (3, 4, 6), 5)
    worst_r = check_bounds(recs, "riesz")
    worst_m = check_bounds(recs, "maximal")
    best_r = check_nonvacuous(recs, "riesz", 1.2)
    best_m = check_nonvacuous(recs, "maximal", 1.05)
    # Resolution of the k = 2 outer rule: recompute with a finer rule.
    res_diff = 0.0
    for n in (3, 6):
        rec = next(r for r in recs if r["k"] == 2 and r["n"] == n and r["tag"] == "random")
        for kind in ("riesz", "maximal"):
            q, level = rec[kind]
            q_fine = plane_quotient(rec["coords"], rec["ms"], level, n, kind,
                                    panels=96 if kind == "riesz" else 192)
            res_diff = max(res_diff, abs(q_fine - q) / q)
    check(res_diff <= 0.5 * BOUND_TOL[2], "k=2 outer quadrature not resolved: relative change %r" % res_diff)
    t_points = time.time() - t0

    sharp_raw = sharpness_runs()
    sharp = sharpness_check(sharp_raw)
    lower = lower_bound_runs()
    lower_bound_check(lower)
    p3 = prop3_values()
    prop3_check(p3)
    rem_raw = remark8_runs()
    rem = remark8_check(rem_raw)
    t_special = time.time() - t0

    mc_samples = 100000
    mcrecs = mc_runs(recs, rng, mc_samples)
    mc_compare(mcrecs)
    for r in mcrecs:
        check(r["q_mc"] - 4.5 * r["err"] <= riesz_bound(r["n"], r["k"]), "Monte Carlo quotient exceeds the bound")
    caught = run_mutations(recs, sharp_raw, lower, rem_raw, mcrecs)
    t_all = time.time() - t0

    nk1 = sum(1 for r in recs if r["k"] == 1)
    nk2 = len(recs) - nk1
    print("Independent check: all checks passed (%.1f s; self-tests %.1f s, point configs %.1f s, "
          "special measures %.1f s)" % (t_all, t_self, t_points - t_self, t_special - t_points))
    print("Claim 1 (Theorem 1): %d line configs (k=1, incl. 30-point lattices), %d plane configs (k=2);"
          " max quotient / bound:" % (nk1, nk2))
    for key in sorted(worst_r):
        print("   n=%2d k=%d  %.6f / %.6f" % (key[0], key[1], worst_r[key], riesz_bound(*key)))
    for rec in recs:
        if rec["tag"] == "lattice":
            print("   lattice n=%2d k=%d: Riesz %.6f, maximal %.6f" % (rec["n"], rec["k"], rec["riesz"][0],
                                                                     rec["maximal"][0]))
    print("   largest Riesz quotient seen: %.6f (bound not vacuous)" % best_r)
    print("Claim 2 (sharpness, uniform k-ball, lambda fixed): quotient for growing R -> fitted limit vs n/(n-k)")
    for k, n, Rs, qs, q_inf, b in sharp:
        print("   k=%d n=%d R=%s: %s -> %.6f vs %.6f" % (k, n, "/".join("%g" % R for R in Rs),
                                                     " ".join("%.6f" % q for q in qs), q_inf, b))
    print("Claim 3 (Corollary 2): same configurations; max quotient / bound:")
    for key in sorted(worst_m):
        print("   n=%2d k=%d  %.7f / %.6f" % (key[0], key[1], worst_m[key], riesz_bound(*key)))
    print("   largest maximal quotient seen: %.6f" % best_m)
    print("Claim 4 (two unit masses, t = 1/v_n): quotient at stated A vs claimed; best A and its quotient")
    for r in lower:
        print("   n=%2d A=%.4f: %.9f >= %.9f (margin %.2e); best A=%.4f -> %.9f" % (
            r["n"], r["A"], r["q"], r["claimed"], r["q"] - r["claimed"], r["A_best"], r["q_best"]))
    print("Claim 5 (Proposition 3, t = 1/v_n): " + ", ".join("n=%d quotient %.9f" % (n, q) for n, q, _ in p3))
    print("Claim 6 (Remark 8, segment): quotient at R=10/100/1000 -> Richardson limit vs stated formula")
    for n, qs, q_inf, q_prev, L in rem:
        print("   n=%2d: %s -> %.9f (from 10/100: %.9f) vs %.9f" % (n, " ".join("%.7f" % q for q in qs),
                                                                q_inf, q_prev, L))
    print("Monte Carlo cross-checks in R^n (random rigid embedding, %d samples):" % mc_samples)
    for r in mcrecs:
        print("   %-7s n=%2d k=%d: quadrature %.5f, MC %.5f +- %.5f" % (r["kind"], r["n"], r["k"], r["q"],
                                                                     r["q_mc"], r["err"]))
    print("k=2 outer quadrature: relative change under refinement %.1e" % res_diff)
    print("Mutation tests (each must fail): %d of %d caught" % (len(caught), len(caught)))
    for name, msg in caught:
        print("   caught: %s -- %s" % (name, msg[:110]))


if __name__ == "__main__":
    main()
