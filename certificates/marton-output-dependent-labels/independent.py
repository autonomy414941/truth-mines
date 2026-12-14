"""Independent rational checks of the private-label tangent, alphabets and controls."""

import math
from fractions import Fraction as Fr



ROW_DEN = 10**12
TY_INT = (  # 10^12 * P(Y = y | X = x); row x, column y
    (385361043864, 358548005177, 256090950959),
    (790302113033, 91025394735, 118672492232),
    (113168779849, 520687239901, 366143980250),
)
TZ_INT = (  # 10^12 * P(Z = z | X = x); row x, column z
    (390396602690, 207292393713, 402311003597),
    (293627666338, 40944965497, 665427368165),
    (396880111705, 507497881167, 95622007128),
)
TY = tuple(tuple(Fr(v, ROW_DEN) for v in row) for row in TY_INT)
TZ = tuple(tuple(Fr(v, ROW_DEN) for v in row) for row in TZ_INT)

# HLL gradient modulo additive constants.  The exact gradient b_true obeys
# osc(b_true - B) < 5e-22, where osc(v) = max(v) - min(v).
B = (Fr(0), Fr("0.26533808894270830145"), Fr("0.29071676800873404161"))
B_ERR = Fr(5, 10**22)

GATE_A = (Fr("0.006663085856"), Fr(1), Fr(1))  # P(F_Y = 1 | Y = y)
GATE_B = (Fr(1), Fr(0), Fr("0.917979256310"))  # P(F_Z = 1 | Z = z)
K_LAB, L_LAB = 5, 14  # label alphabet sizes on the Y side and on the Z side

RESIDUAL_TOL = Fr(1, 10**11)
INHERITED_GAP = Fr(28275, 10**10)  # two-letter minus twice concave base upper
TARGET_GAP = Fr(282, 10**8)
PRODUCT_BOUND = 70


GRID = 10**45


def round_down(x):
    return Fr(math.floor(x * GRID), GRID)


def round_up(x):
    return Fr(math.ceil(x * GRID), GRID)


def atanh_enclosure(z, terms):
    """(lo, hi) with lo <= atanh(z) <= hi for rational |z| < 1.

    atanh z = sum_{j>=0} z^(2j+1) / (2j+1); after `terms` terms the tail is
    at most |z|^(2 terms + 1) / ((2 terms + 1)(1 - z^2)) in absolute value.
    """
    z2 = z * z
    power, total = z, Fr(0)
    for j in range(terms):
        total += power / (2 * j + 1)
        power *= z2
    tail = abs(power) / ((2 * terms + 1) * (1 - z2))
    return total - tail, total + tail


_LO, _HI = atanh_enclosure(Fr(1, 3), 48)  # ln 2 = 2 atanh(1/3)
LN2 = (round_down(2 * _LO), round_up(2 * _HI))


def ln_enclosure(x):
    """(lo, hi) with lo <= ln(x) <= hi for rational x > 0."""
    x = Fr(x)
    if x <= 0:
        raise ValueError("logarithm of a non-positive number")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    m = x / Fr(2) ** k  # now 1/2 < m < 2
    if m > Fr(4, 3):
        m, k = m / 2, k + 1
    elif m < Fr(2, 3):
        m, k = m * 2, k - 1
    z = (m - 1) / (m + 1)  # |z| <= 1/5
    a_lo, a_hi = atanh_enclosure(z, 32)
    if k >= 0:
        lo, hi = k * LN2[0] + 2 * a_lo, k * LN2[1] + 2 * a_hi
    else:
        lo, hi = k * LN2[1] + 2 * a_lo, k * LN2[0] + 2 * a_hi
    return round_down(lo), round_up(hi)


LN = {n: ln_enclosure(n) for n in range(1, PRODUCT_BOUND + 1)}


def mat_vec(T, v):
    return tuple(sum((T[x][j] * v[j] for j in range(3)), Fr(0)) for x in range(3))


def column(T, j):
    return tuple(T[x][j] for x in range(3))


def quotient(w):
    """Coordinates of w in R^3 modulo constant vectors: (w1 - w0, w2 - w0)."""
    return (w[1] - w[0], w[2] - w[0])


def cross(g, v):
    return g[0] * v[1] - g[1] * v[0]


def residual_enclosure(gate_y, ky, gate_z, kz):
    """Entrywise enclosure of s = b + (T_Y gate_y) ln ky + (T_Z gate_z) ln kz."""
    u, v = mat_vec(TY, gate_y), mat_vec(TZ, gate_z)  # entries are >= 0
    lo = tuple(B[x] + LN[ky][0] * u[x] + LN[kz][0] * v[x] for x in range(3))
    hi = tuple(B[x] + LN[ky][1] * u[x] + LN[kz][1] * v[x] for x in range(3))
    return lo, hi


def osc_bounds(lo, hi):
    """Rigorous (lower, upper) bounds on max - min of any vector inside [lo, hi]."""
    return max(Fr(0), max(lo) - min(hi)), max(hi) - min(lo)


GEN_Y = tuple(quotient(column(TY, y)) for y in range(3))
GEN_Z = tuple(quotient(column(TZ, z)) for z in range(3))
TARGET = quotient(tuple(-v for v in B))  # class of -b in R^3 / R*1


def build_certificates():
    """Twelve support inequalities phi(t) <= ln K h_Y(phi) + ln L h_Z(phi).

    phi = sign * cross(g, .) for each generator g.  For gates a, c in [0,1]^3,
    phi(t) = ln K sum_y a_y phi(Y_y) + ln L sum_z c_z phi(Z_z), and each summand
    is at most its positive part, so every inequality is necessary.  Every
    edge of a planar zonotope is parallel to a generator, so the twelve
    together are also sufficient.
    """
    named = [("Y%d" % i, g) for i, g in enumerate(GEN_Y)]
    named += [("Z%d" % i, g) for i, g in enumerate(GEN_Z)]
    certs = []
    for name, g in named:
        for sign in (1, -1):
            def phi(v):
                return sign * cross(g, v)

            certs.append({
                "name": ("+" if sign > 0 else "-") + "perp(" + name + ")",
                "phi_t": phi(TARGET),
                "h_y": sum((max(Fr(0), phi(d)) for d in GEN_Y), Fr(0)),
                "h_z": sum((max(Fr(0), phi(d)) for d in GEN_Z), Fr(0)),
                # |phi(t_true - t)| <= (|g_0| + |g_1|) * osc(b_true - b)
                "b_slack": (abs(g[0]) + abs(g[1])) * B_ERR,
            })
    return certs


CERTS = build_certificates()


def classify(ky, kz):
    """Decide whether t lies in ln ky * Z_Y + ln kz * Z_Z.

    ("outside", certificate, margin): some inequality fails rigorously, even
    after absorbing the gradient tolerance.  ("inside", None, slack): all
    twelve hold strictly.  Otherwise ("undecided", None, None).
    """
    best, worst_slack = None, None
    for c in CERTS:
        rhs_hi = LN[ky][1] * c["h_y"] + LN[kz][1] * c["h_z"]
        rhs_lo = LN[ky][0] * c["h_y"] + LN[kz][0] * c["h_z"]
        margin = c["phi_t"] - rhs_hi - c["b_slack"]
        if margin > 0 and (best is None or margin > best[1]):
            best = (c["name"], margin)
        slack = rhs_lo - c["phi_t"] - c["b_slack"]
        if worst_slack is None or slack < worst_slack:
            worst_slack = slack
    if best is not None:
        return "outside", best[0], best[1]
    if worst_slack > 0:
        return "inside", None, worst_slack
    return "undecided", None, None


def label_view_joint(p_x, T, gate, flag_reads, k):
    """Joint law of the sender pair (X, W) and the receiver view V = (Y, F, S).

    W is uniform on k labels and independent of X; S = W if F = 1, else None.
    flag_reads == "output": P(F = 1 | X = x, Y = y) = gate[y]   (correct)
    flag_reads == "input":  P(F = 1 | X = x, Y = y) = gate[x]   (incorrect)
    """
    joint = {}
    for x, px in enumerate(p_x):
        for y, t in enumerate(T[x]):
            g = gate[y] if flag_reads == "output" else gate[x]
            for f, pf in ((1, g), (0, 1 - g)):
                for w in range(k):
                    p = px * t * pf / k
                    if p:
                        key = ((x, w), (y, f, w if f else None))
                        joint[key] = joint.get(key, Fr(0)) + p
    return joint


def mi_profile(joint):
    """{r: mass} with I(A;B) = sum mass * ln r exactly, r = p(a,b) / (p(a) p(b))."""
    p_a, p_b = {}, {}
    for (a, b), p in joint.items():
        p_a[a] = p_a.get(a, Fr(0)) + p
        p_b[b] = p_b.get(b, Fr(0)) + p
    profile = {}
    for (a, b), p in joint.items():
        r = p / (p_a[a] * p_b[b])
        profile[r] = profile.get(r, Fr(0)) + p
    return profile


def exp_of_multiple(profile, d):
    """exp(d * I) = prod r^(d * mass), exact when every d * mass is an integer."""
    value = Fr(1)
    for r, mass in profile.items():
        e = d * mass
        if e.denominator != 1:
            raise ValueError("d does not clear the masses")
        value *= r ** e.numerator
    return value


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def check_gradient():
    # The constant -1 in the entropy derivative cancels in the oscillation.
    p = tuple(Fr(v, ROW_DEN) for v in (704504835923, 172563088231, 122932075846))
    alpha = Fr(".546388044486")
    cost = (0, Fr("-.393210549796"), Fr("-.149290191142"))
    low = [-s-b for s, b in zip(cost, B)]
    high = low.copy()
    for channel, weight in ((TY, alpha), (TZ, 1-alpha)):
        for j in range(3):
            out = sum(p[i] * channel[i][j] for i in range(3))
            left, right = ln_enclosure(out)
            for i in range(3):
                low[i] -= weight * channel[i][j] * right
                high[i] -= weight * channel[i][j] * left
    require(osc_bounds(low, high)[1] < B_ERR, "printed tangent tolerance")


def check_flags():
    half = Fr(1, 2)
    channel = ((half, half), (half, half))
    gate = (Fr(0), Fr(1))
    profiles = [mi_profile(label_view_joint((half, half), channel, gate, rule, 5))
                for rule in ("output", "input")]
    denominator = math.lcm(*(p.denominator for profile in profiles
                             for p in profile.values()))
    legal, illegal = [exp_of_multiple(profile, denominator) for profile in profiles]
    require(legal**2 == 5**denominator, "output-read flag pays exactly half a label")
    require(illegal == legal * 2**denominator, "input-read flag conveys an extra bit")


def main():
    require(all(min(row) > 0 and sum(row) == 1 for row in TY+TZ), "channel laws")
    require(cross(GEN_Y[0], GEN_Z[2]) != 0, "two independent planar generators")
    check_gradient()
    low, high = residual_enclosure(GATE_A, K_LAB, GATE_B, L_LAB)
    spread = osc_bounds(low, high)[1] + B_ERR
    require(spread < RESIDUAL_TOL, "lifted spread")
    # The fixed-input surplus is taken from HLL's saved-bundle lower bound.
    require(INHERITED_GAP - 2 * spread > TARGET_GAP, "unconstrained surplus")
    outcomes = {(k, l): classify(k, l)[0] for k in range(1, PRODUCT_BOUND + 1)
                for l in range(1, PRODUCT_BOUND // k + 1)}
    require(len(outcomes) == 312 and sum(k*l < 70 for k, l in outcomes) == 304,
            "all ordered size pairs covered")
    for pair, outcome in outcomes.items():
        require(outcome == ("inside" if pair == (5, 14) else "outside"),
                f"incorrect tangent classification for {pair}")
    low, high = residual_enclosure(GATE_A, 14, GATE_B, 5)
    require(osc_bounds(low, high)[0] - B_ERR > Fr(1), "receiver exchange control")
    check_flags()
    print("312 label-size pairs certified; only (5, 14) permits exact cancellation")
    print("true tangent spread < 1e-11; two-letter surplus > 2.82e-6 nats")
    print("receiver exchange and input-read flag controls passed")


if __name__ == "__main__":
    main()
