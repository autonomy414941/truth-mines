"""Validate polynomial tubes for the vacuum ODE and the MOTS graph queries.

See README.md for the correspondence with Segment.Valid and IntervalQueries.
The two arithmetic engines share the same tests. No floating point input,
precomputed trajectory, numerical root finder or unvalidated sample is used.
"""

import argparse
import sys
from math import comb

N = 9
if "--dyadic" in sys.argv[1:]:
    from dyadic import R, Jet
else:
    from flint import arb as R, arb_series as Jet, ctx

    ctx.prec = 160
    ctx.cap = N + 1

I = range(5)
ZERO = R(0)
ONE = R(1)
MILLION = 1_000_000
PAD = R("1e-32")
UNIT_INTERVAL = ZERO.union(ONE)


def check(ok, label):
    if not ok:
        raise ValueError(label)


class Refine(Exception):
    """Reject this proposal and try two shorter intervals."""


def sym(width):
    return R(0, R(width).abs_upper())


def regime(t):
    if t <= 0:
        return "zero"
    if t >= 1:
        return "one"
    if 50 * t <= 1:
        return "left"
    if 50 * (1 - t) <= 1:
        return "right"
    if not (t > 0 and t < 1):
        raise Refine("transition")
    return "analytic"


def cutoff(x, mode, jacobian):
    # Each collar is treated as a frozen parameter for the pointwise
    # defect. The state Jacobian also needs a bound for its true slope.
    if mode in ("zero", "one"):
        return Jet([int(mode == "one")], prec=x.prec)
    if mode in ("left", "right"):
        base = ZERO if mode == "left" else ONE
        slope = x[1] * sym("1e-16") if jacobian else ZERO
        return Jet([base + sym("1e-20"), slope], prec=x.prec)
    if not (x[0] > 0 and x[0] < 1):
        raise Refine("transition")
    e = (-1 / x).exp()
    f = (-1 / (1 - x)).exp()
    if not e[0] + f[0] > 0:
        raise Refine("transition denominator")
    return e / (e + f)


def arguments(t, b):
    return ((-20 * b - 22) / 7, (-20 * b - 35) / 9,
            (-50 * t - 7) / 4, (20 * b - 30) / 9)


def ode(t, y, *, jacobian=False, modes=None):
    """axRawRHS, on jets in either normalized time or a state variable."""
    r, p, d, q, b = y
    args = arguments(t, b)
    if modes is None:
        modes = [regime(v[0]) for v in args]
    g, wo, ti, wi = (cutoff(v, m, jacobian) for v, m in zip(args, modes))
    s = (g * (-9 * b / 5 + wo * (36 + 115 * b) / 25)
         + ti * (65 + wi * (7 - 140 * b)) / 50)
    b2, s2 = b * b, s * s
    v = q + d
    j = 2 * b2 * q * v - s2 * v * v / 2
    a = (4 * b2 - s2 - 1) * q / 4 + (b2 - s2 / 2) * d
    return (
        p,
        (1 - p * p) / (2 * r) + r * j / 4,
        d / r * ((-2 * b2 + s2 / 2 - R(3) / 2) * p + 3 * b),
        ((2 * a - q) * p - b * d) / r,
        ((2 * b2 * b - b * s2 / 2 - 3 * b / 2) * p
         - b2 - s2 / 2 - 2 * s - ONE / 2) / r,
    )


def propose(x, h, y):
    # Only point coefficients leave this function. Acceptance depends
    # on the independent defect evaluation, never on the proposal method.
    c = [[v.mid()] for v in y]
    for j in range(1, N + 1):
        values = ode(Jet([x, h], prec=j), [Jet(a, prec=j) for a in c])
        for i in I:
            c[i].append((h * values[i][j - 1] / j).mid())
    check(all(v.is_exact() and v.is_finite() for a in c for v in a), "center")
    return c


def poly(c, u):
    value = c[-1]
    for a in reversed(c[:-1]):
        value = a + value * u
    return value


def shifted(c):
    # Enclose every coefficient of P(s+z) in z for any s in [0,1].
    return Jet([poly([comb(j, k) * c[j] for j in range(k, N + 1)], UNIT_INTERVAL)
                for k in range(N + 1)], prec=N + 1)


def defect(x, h, c, p):
    # Use exactly the same analytic formula or frozen parameters in
    # both Taylor evaluations. Bound the remainder by the last jet term.
    ti = Jet([x + h * UNIT_INTERVAL, h], prec=N + 1)
    modes = [regime(v[0]) for v in arguments(ti, p[4])]
    f0 = ode(Jet([x, h], prec=N + 1), [Jet(a, prec=N + 1) for a in c], modes=modes)
    fi = ode(ti, p, modes=modes)
    bounds = []
    for i in I:
        check(min(f0[i].prec, fi[i].prec) > N, "jet truncated")
        bound = (h * fi[i][N]).abs_upper()
        for j in range(N):
            bound += ((j + 1) * c[i][j + 1] - h * f0[i][j]).abs_upper()
        bounds.append(bound.upper())
    check(all(r.is_finite() for r in bounds), "nonfinite residual")
    # Subdivision proposal heuristic only: reject coarse steps early so the tube
    # stays tight. Soundness uses the certified `bounds` vector directly in `widths`.
    if any(r > R("1e-15") for r in bounds):
        raise Refine("defect")
    return bounds


def jacobian(t, h, tube):
    # Columns of d(h*F)/dy. Retain the sign of the integration step.
    columns = []
    for j in I:
        z = [Jet([tube[i], int(i == j)], prec=2) for i in I]
        values = ode(Jet([t], prec=2), z, jacobian=True)
        check(all(v.prec >= 2 for v in values), "missing slope")
        columns.append([h * v[1] for v in values])
    check(all(v.is_finite() for col in columns for v in col), "nonfinite Jacobian")
    return [[columns[j][i] for j in I] for i in I]


def widths(start, residual, w, matrix, tamper_face):
    """Propose and verify both strict affine face inequalities in each row."""
    end = []
    for i in I:
        a = start[i]
        diagonal = matrix[i][i].upper()
        upper = residual[i] + sum(matrix[i][j].abs_upper() * w[j] for j in I if j != i)
        if not diagonal < 1:
            raise Refine("positive diagonal")
        b = ((a + diagonal * a + upper).max((a + upper) / (1 - diagonal)) + PAD).upper()
        if tamper_face and i == 0:
            b = a
        check(b.is_finite() and b.is_exact() and b > 0, "end radius")
        check(b - a > diagonal * a + upper and b - a > diagonal * b + upper,
              "affine face margin")
        end.append(b)
    return end


def step(x, stop, y, tamper_face):
    h = stop - x
    c = propose(x, h, y)
    p = [shifted(a) for a in c]
    if not p[0][0] > 0:
        raise Refine("radius")
    residual = defect(x, h, c, p)
    start = [((y[i] - c[i][0]).abs_upper() + PAD).upper() for i in I]
    check(all(start[i].is_exact() and abs(y[i] - c[i][0]) < start[i] for i in I),
          "strict initial inclusion")
    w = [(R("1.0625") * (a + r + PAD)).upper() for a, r in zip(start, residual)]
    t = x.union(stop)
    for _ in range(14):
        check(all(v.is_finite() and v.is_exact() for v in w), "box width")
        tube = [p[i][0] + sym(w[i]) for i in I]
        if not (tube[0] >= R("7/50")
                and all(abs(v) <= k for v, k in zip(tube[1:], (4, 15, 30, 10)))):
            raise Refine("core")
        end = widths(start, residual, w, jacobian(t, h, tube), tamper_face)
        if all(start[i] < w[i] and end[i] < w[i] for i in I):
            out = [sum(c[i]) + sym(end[i]) for i in I]
            return out, tube, c, w
        w = [w[i].max(R("1.0625") * end[i]).upper() for i in I]
    raise Refine("tube")


def endpoint(y, sign, outer_limit):
    r, p, d, q, b = y
    m2 = r * (1 - p * p + r * r * (q + d / 3) ** 2 / 4)
    corrected = m2 + 1 / (10000 * r)
    check(r > R("9/2" if sign == 1 else "23/10"), "entry radius")
    check(R("9/10") < sign * p < 1, "entry speed")
    check(R("-59/20") < sign * b < R("-9/4"), "entry control")
    check(abs(r**4 * d) < R("1/1000"), "entry anisotropy")
    check(abs(r**3 * q) < (11 if sign == 1 else 1), "entry trace")
    check(corrected < (outer_limit if sign == 1 else R("2/5")), "entry mass")
    print("entry", sign, *[v.str(10) for v in (r, sign*p, sign*b, r**4*d, r**3*q, corrected)])


def tube_checks(a, b, tube):
    # Compare integers in millionths. Check both sides of each closed cut.
    r, p, d, q, control = tube
    if -400000 <= b and not 2 * p / r + q + d.min(0) >= R("1/50"):
        raise Refine("sphere")
    if -409620 <= b and a <= -408200 and not r >= R("39655/100000"):
        raise Refine("band")
    if -411000 <= b and a <= -400000 and not control > R("39/20"):
        raise Refine("graph regime")


def enclose(sign, outer_limit, tamper_face=False):
    y = [R("3/20"), ZERO, R(5), R(15), R("-1/2")]
    position = 0
    count = 0
    profile = []

    def move(a, b):
        nonlocal position, count, y
        check(position == a and a < b, "segment link")
        x = R(sign * a) / MILLION
        stop = R(sign * b) / MILLION
        left, right = sorted((sign * a, sign * b))
        try:
            out, tube, c, w = step(x, stop, y, tamper_face)
            tube_checks(left, right, tube)
        except Refine as exc:
            if b - a < 2:
                raise ValueError(("refinement limit", sign, a, b, exc)) from exc
            m = (a + b) // 2
            move(a, m)
            move(m, b)
            return
        if -411000 <= right and left <= -400000:
            profile.append((left, right, c, w))
        y = out
        position = b
        count += 1

    if sign == -1:
        cuts = [50000, 100000, 140000, 220000, 275000, 350000, 395000, 400000,
                407000, 408175, 408200, 409000, 409620, 410000, 411000, 419000, 500000, 700000, 1000000,
                1500000, 2000000, 2500000, 3000000]
    else:
        cuts = [50000, 100000, 110000, 120000, 130000, 140000, 150000, 160000,
                200000, 250000, 300000, 400000, 500000, 750000, 1000000, 1500000,
                2000000, 2500000, 3000000, 3500000]
    for b in cuts:
        move(position, b)
    check(position == (3000000 if sign == -1 else 3500000), "incomplete chain")
    endpoint(y, sign, outer_limit)
    print("accepted segments", sign, count, flush=True)
    return profile


def graph(y, u, v):
    """localRhs and localTrace on the graph collar, with localS affine."""
    r, p, d, q, b = y
    s = (36 - 70 * b) / 25
    a2 = (s * s - 4 * b * b - 1) / 4
    a0 = (-a2 - ONE / 2) * q + (b * b - s * s / 2) * d
    z = (1 - u * u) * v * v / (r * r)
    c = (q + s * d + (d - s * d) * u * u) / 2
    a = a0 + a2 * d * u * u
    check((1 + z[0] if isinstance(z, Jet) else 1 + z) > 0, "tilt denominator")
    tr = q + d * u * u + (z * (a - c) - 2 * (1 - u * u) * u * v * b * d / r) / (1 + z)
    w = (1 + z).sqrt()
    g = (2 + 3 * z) * p * r + u * v * z + r * r * w * w * w * tr
    return g, tr


def local_state(entry, x):
    # These segments run inward, from b to a in original coordinates.
    a, b, c, w = entry
    z = (b - MILLION * x) / (b - a)
    y = [poly(k, z) + sym(err) for k, err in zip(c, w)]
    check((y[0][0] if isinstance(y[0], Jet) else y[0]) > 0, "local radius")
    return y


def graph_bounds(profile):
    check(profile and profile[0][1] >= -400000 and profile[-1][0] <= -411000,
          "collar endpoints")
    check(all(a[0] == b[1] for a, b in zip(profile, profile[1:])), "collar gaps")
    boxes = []
    for entry in profile:
        a, b, _, _ = entry
        a, b = max(-411000, a), min(-400000, b)
        boxes.append((a, b, entry))
        if a <= -407000 < b:
            boxes.append((a, -407000, entry))

    low, high, tilt, lower_trace = ONE, ONE, ZERO, R(100)
    for a, b, entry in boxes:
        for i in range(32):
            left = R(32 * a + i * (b - a)) / (32 * MILLION)
            right = R(32 * a + (i + 1) * (b - a)) / (32 * MILLION)
            t = left.union(right)
            y = local_state(entry, t)
            check(y[4] > R("39/20") and t < R("-11/50"), "graph regime")
            yy = [Jet([s], prec=2) for s in y]
            dy = ode(Jet([t], prec=2), yy)
            y1 = [Jet([s, d[0]], prec=2) for s, d in zip(y, dy)]
            for j in range(-16, 16):
                u = (R(9 * j) / 128).union(R(9 * (j + 1)) / 128)
                v = sym("1/250")
                g, tr = graph(y1, u, v)
                check(g.prec >= 2 and tr.prec >= 1, "profile jet truncated")
                check(g[1] > 0 and tr[0] > 0, "shifted barrier")
                lower_trace = tr[0].lower().min(lower_trace)
                if b <= -407000:
                    w, _ = graph(yy, u, Jet([v, 1], prec=2))
                    check(w.prec >= 2, "tilt jet truncated")
                    check(abs(g[1] - 1) < R("3/20"), "radial slope")
                    check(abs(w[1]) < R("17/100"), "tilt slope")
                    high = g[1].upper().max(high)
                    low = g[1].lower().min(low)
                    tilt = w[1].abs_upper().max(tilt)
    print("range", low, high, tilt, lower_trace, flush=True)


def seed(u):
    z = u * u
    f = (-408252279 + z * (-1342443 + z * (20443 - 369 * z))) / 10**9
    v = u * (-2684886 + z * (81772 - 2214 * z)) / 10**9
    a = (-2684886 + z * (245316 - 11070 * z)) / 10**9
    return f, v, (1 - z) * a - 2 * u * v


def profile_error(profile, tamper_profile):
    top = ZERO
    cells = 1024
    for i in range(cells):
        u = (R(9 * i) / (8 * cells)).union(R(9 * (i + 1)) / (8 * cells))
        x, v, _ = seed(u)
        if tamper_profile:
            x += R("1/10000")
        check(R("-0.4102") <= x <= R("-0.4078") and abs(v) < R(".0035"),
              "proposal outside band")
        hits = 0
        for entry in profile:
            a, b, _, _ = entry
            if MILLION * x < a or MILLION * x > b:
                continue  # skip only a provably disjoint pair of closed intervals
            hits += 1
            # For fixed box displacement e, apply the mean value theorem
            # to localRhs(P(s(seedF(u))) + e, u, seedV(u)) - seedL(u).
            # Use the full u cell even if x crosses a segment endpoint.
            mid = u.mid()
            xm, vm, hm = seed(mid)
            uj = Jet([u, 1], prec=2)
            xj, vj, hj = seed(uj)
            if tamper_profile:
                xm += R("1/10000")
                xj += R("1/10000")
            gm, _ = graph(local_state(entry, xm), mid, vm)
            gj, _ = graph(local_state(entry, xj), uj, vj)
            check(gj.prec >= 2 and hj.prec >= 2, "residual jet truncated")
            err = gm - hm + (u - mid) * (gj[1] - hj[1])
            check(abs(err) <= R("1/1500000"), "MOTS residual")
            top = top.max(err.abs_upper())
        check(hits > 0, "seed coverage")
    print("maximum seed residual bound", top, flush=True)


def spot_check_rational_points():
    """Cross-check `ode`, `graph`, and `seed` at rational points verified in Lean."""
    ode_cases = (
        ("0", ("3/20", "0", "5", "15", "-1/2"),
         ("0", "215/24", "-50", "50/3", "-5")),
        ("1", ("2", "1/2", "1", "3", "-5/2"),
         ("1/2", "-484669/10000", "-16929/5000", "-837/125", "-27579/10000")),
        ("-2/5", ("2/5", "-1/2", "2", "4", "5/2"),
         ("-1/2", "-1235349/50000", "16929/500", "27909/500", "-27579/2000")),
    )
    for t_s, y_s, exp_s in ode_cases:
        vals = ode(Jet([R(t_s)], prec=1), [Jet([R(v)], prec=1) for v in y_s])
        for got, want_s in zip(vals, exp_s):
            check((got[0] - R(want_s)).abs_upper() < R("1e-40"), "ode spot check")
    y_g = [R(v) for v in ("2/5", "-1/2", "2", "4", "5/2")]
    g_val, tr_val = graph(y_g, R("4/5"), R("1/2"))
    check((g_val - R("-5816851/2500000")).abs_upper() < R("1e-40"), "graph rhs spot check")
    check((tr_val - R("-4535601/781250")).abs_upper() < R("1e-40"), "graph trace spot check")
    sf, sv, sl = seed(R("1/2"))
    for got, want_s in zip(
        (sf, sv, sl),
        ("-26149543541/64000000000", "-21316651/16000000000", "-20348671/32000000000"),
    ):
        check((got - R(want_s)).abs_upper() < R("1e-40"), "seed spot check")


def verify():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--dyadic", action="store_true", help="use integer interval arithmetic")
    parser.add_argument("--tamper-mass", action="store_true")
    parser.add_argument("--tamper-profile", action="store_true")
    parser.add_argument("--tamper-face", action="store_true")
    opts = parser.parse_args()
    limit = R("96/250" if opts.tamper_mass else "38551/100000")
    check((-R(48)).exp() < R("1e-20") and 2504 * (-R(48)).exp() < R("1e-16"),
          "collar bounds")
    spot_check_rational_points()
    if opts.tamper_mass:
        enclose(1, limit)
    profile = enclose(-1, limit, opts.tamper_face)
    graph_bounds(profile)
    profile_error(profile, opts.tamper_profile)
    if not opts.tamper_mass:
        enclose(1, limit)
    print("Certified compact trajectory, tail entries, spherical barrier and graph bounds.")


if __name__ == "__main__":
    try:
        verify()
    except ValueError as exc:
        print("Verification failed:", exc, file=sys.stderr)
        sys.exit(1)
