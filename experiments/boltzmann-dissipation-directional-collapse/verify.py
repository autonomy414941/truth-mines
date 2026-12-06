"""Exact affine-slab and elastic reflection checks for Theorem 1."""

from fractions import Fraction as F
from itertools import product


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def vadd(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2])


def vsub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2])


def vscale(s, x):
    return (s * x[0], s * x[1], s * x[2])


def dot(x, y):
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def norm2(x):
    return dot(x, x)


def pyth(m, k):
    # Exact rational (sin, cos) pair on the unit circle with sin > 0, cos > 0.
    require(m > k > 0, "invalid Pythagorean generators")
    d = m * m + k * k
    return F(2 * m * k, d), F(m * m - k * k, d)


# Right-handed rational orthonormal slab frames: (t1, t2, n, d0, alpha, beta).
FRAMES = (
    (
        (F(4, 5), F(0), F(-3, 5)),
        (F(0), F(1), F(0)),
        (F(3, 5), F(0), F(4, 5)),
        F(-2, 5),
        F(1, 2),
        F(3, 4),
    ),
    (
        (F(1, 3), F(-2, 3), F(2, 3)),
        (F(2, 3), F(-1, 3), F(-2, 3)),
        (F(2, 3), F(2, 3), F(1, 3)),
        F(5, 7),
        F(-1, 4),
        F(2, 3),
    ),
)


def build_collision(frame, r, slope, half_angle, azimuth, offset):
    s, cs = slope
    p, q = half_angle
    cphi, sphi = azimuth
    t1, t2, n, d0, alpha, beta = frame
    # Orthonormal triad (uhat, e1, e2) with uhat . n = s and e1 . n = cs > 0.
    uhat = vadd(vscale(cs, t1), vscale(s, n))
    e1 = vadd(vscale(-s, t1), vscale(cs, n))
    e2 = t2

    # Scattering angle from half-angle (p, q) = (sin(theta/2), cos(theta/2)).
    cos_th = q * q - p * p
    sin_th = F(2) * p * q
    tau = vadd(vscale(cphi, e1), vscale(sphi, e2))
    sigma = vadd(vscale(cos_th, uhat), vscale(sin_th, tau))

    c = vadd(
        vadd(vscale(d0 + offset, n), vscale(alpha, t1)),
        vscale(beta, t2),
    )
    half_r = F(1, 2) * r
    v = vadd(c, vscale(half_r, uhat))
    vs = vsub(c, vscale(half_r, uhat))
    vp = vadd(c, vscale(half_r, sigma))
    vsp = vsub(c, vscale(half_r, sigma))
    return v, vs, vp, vsp


def reflect_pair(x, y, omega):
    u = vsub(x, y)
    w2 = norm2(omega)
    require(w2 > 0, "degenerate collision impact vector")
    shift = vscale(dot(u, omega) / w2, omega)
    return vsub(x, shift), vadd(y, shift)


def verify_elastic_physics(v, vs, vp, vsp):
    for vec in (v, vs, vp, vsp):
        require(
            len(vec) == 3 and all(isinstance(c, F) for c in vec),
            "non-rational 3D velocity vector",
        )
    require(vadd(vp, vsp) == vadd(v, vs), "momentum conservation failed")
    require(
        norm2(vp) + norm2(vsp) == norm2(v) + norm2(vs),
        "kinetic energy conservation failed",
    )
    u = vsub(v, vs)
    up = vsub(vp, vsp)
    u2 = norm2(u)
    require(u2 > 0 and norm2(up) == u2, "relative speed conservation failed")
    require(
        dot(vsub(vp, v), vsub(vp, vs)) == 0,
        "collision-sphere orthogonality failed",
    )
    # Independent omega-reflection reconstruction and pre/post involution.
    omega = vsub(u, up)
    fwd_v, fwd_vs = reflect_pair(v, vs, omega)
    require(fwd_v == vp and fwd_vs == vsp, "forward reflection mismatch")
    rev_v, rev_vs = reflect_pair(vp, vsp, omega)
    require(rev_v == v and rev_vs == vs, "pre/post reversibility failed")
    ball_radius_squared = 1 + max(norm2(v), norm2(vs))
    require(max(norm2(vp), norm2(vsp)) < 4 * ball_radius_squared, "escaped the doubled ball")


def inspect_slab(pair, frame, delta, a):
    v, vs, vp, vsp = pair
    n, d0 = frame[2:4]
    require(norm2(n) == 1 and delta > 0 and a > 0, "invalid slab parameters")
    verify_elastic_physics(v, vs, vp, vsp)

    in_v = abs(dot(v, n) - d0)
    in_vs = abs(dot(vs, n) - d0)
    require(in_v <= delta and in_vs <= delta, "inputs outside slab")

    # Genuine oblique incidence: relative velocity crosses slab transversely.
    u = vsub(v, vs)
    up = vsub(vp, vsp)
    u2 = norm2(u)
    u_dot_n = dot(u, n)
    require(u_dot_n != 0 and dot(v, n) != dot(vs, n), "not oblique incidence")

    # Coordinate-free projections onto u^perp from raw (u, up, n) alone.
    n_perp = vsub(n, vscale(u_dot_n / u2, u))
    up_perp = vsub(up, vscale(dot(up, u) / u2, u))
    n_perp2 = norm2(n_perp)
    up_perp2 = norm2(up_perp)
    require(n_perp2 > 0 and up_perp2 > 0, "degenerate projection onto u^perp")

    speed_ok = u2 >= a * a
    h2 = norm2(vsub(up, u)) / u2
    h_lo = F(16) * delta / a
    h_hi = F(1, 2)
    chord_lo_ok = h2 >= h_lo * h_lo
    chord_hi_ok = h2 <= h_hi * h_hi

    # az_dot = |u| sin(theta) |n_perp| cos(phi); exact sign and square checks.
    az_dot = dot(up_perp, n_perp)
    same_sign = az_dot * u_dot_n > 0
    angle_ok = F(4) * az_dot * az_dot >= up_perp2 * n_perp2

    out_v = abs(dot(vp, n) - d0)
    out_vs = abs(dot(vsp, n) - d0)
    conditions = {
        "speed": speed_ok,
        "minimum chord": chord_lo_ok,
        "maximum chord": chord_hi_ok,
        "azimuth": angle_ok and same_sign,
    }
    failures = {name for name, valid in conditions.items() if not valid}
    return failures, min(out_v, out_vs), max(out_v, out_vs), h2


def main():
    positive = 0
    for frame, speed, split, angle_parameter, sign, face in product(
        FRAMES, (F(1), F(5, 4)), (F(1), F(2, 3)), (16, 32), (-1, 1), (-1, 0, 1)
    ):
        half_angle = pyth(angle_parameter, 1)
        chord = 2 * half_angle[0]
        minimum_speed = F(1)
        delta = split * chord * minimum_speed / 16
        minimum_chord = 16 * delta / minimum_speed
        slope_sine, slope_cosine = pyth(513, 1)
        slope = (sign * slope_sine, slope_cosine)
        offset = face * (delta - speed * slope_sine / 2)
        azimuth = (sign * F(33, 65), F(56, 65))
        pair = build_collision(frame, speed, slope, half_angle, azimuth, offset)
        failures, near, _, chord_squared = inspect_slab(pair, frame, delta, minimum_speed)
        require(chord_squared == chord**2, "chord reconstruction failed")
        require(minimum_chord <= chord <= 2 * minimum_chord <= F(1, 2), "outside annulus")
        require(not failures and near > delta, "both outgoing velocities must escape")
        positive += 1

    # Dropping one hypothesis at a time can leave both endpoints in the slab.
    # Each row gives the failed condition, r, delta, slope, half-angle and azimuth.
    controls = (
        ("azimuth", F(1), F(1, 128), pyth(400, 1), pyth(16, 1), pyth(100, 1)),
        ("minimum chord", F(1), F(1, 64), pyth(200, 1), pyth(300, 1), (F(1), F(0))),
        ("speed", F(3, 128), F(1, 128), pyth(7, 1), pyth(16, 1), (F(1), F(0))),
    )
    for frame, (name, speed, delta, slope, half_angle, azimuth) in product(FRAMES, controls):
        pair = build_collision(frame, speed, slope, half_angle, azimuth, F(0))
        failures, _, far, _ = inspect_slab(pair, frame, delta, F(1))
        require(failures == {name} and far <= delta, f"invalid negative control: {name}")
    print(f"PASS {positive} exact oblique collisions and {len(controls) * len(FRAMES)} negative controls")


if __name__ == "__main__":
    main()
