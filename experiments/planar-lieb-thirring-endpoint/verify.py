"""Exact controls for the disjoint-well trial state and the angular layer estimate."""
from fractions import Fraction as F
from itertools import product


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def well(nodes, charges):
    # A positive discrete force -w'' of total mass one, with w(0)=0.
    value = lambda y: sum(c * min(-y, -x) for x, c in zip(nodes, charges))
    weights = [c / value(x) for x, c in zip(nodes, charges)]
    points = [*nodes, F(0)]
    gradient = sum((value(b) - value(a)) ** 2 / (b - a)
                   for a, b in zip(points, points[1:]))
    potential = sum(u * value(x) ** 2 for x, u in zip(nodes, weights))
    cross = sum(u * value(x) for x, u in zip(nodes, weights))
    require(gradient == potential and cross == 1, "weak equation or endpoint flux")
    require(all(0 <= value(y) <= -y for y in points), "norm majorant")
    trial = gradient + 1 - sum(u * (1 + value(x)) ** 2
                               for x, u in zip(nodes, weights))
    require(trial == -1 - sum(weights), "shifted trial energy")
    return gradient - potential, trial


def continuous_well(knots, charges):
    # Constant force -w'' on each interval, followed by a free segment to zero.
    # On the charged support w stays positive, so U=(-w'')/w is a bounded well.
    value, slope = -knots[-1], F(-1)
    gradient, potential, flux = -knots[-1], F(0), F(0)
    for left, right, charge in reversed(list(zip(knots, knots[1:], charges))):
        width = right - left
        force = charge / width
        # w(right-z) = value - slope*z - force*z^2/2 on 0 <= z <= width.
        gradient += slope**2 * width + slope * force * width**2 + force**2 * width**3 / 3
        integral_w = value * width - slope * width**2 / 2 - force * width**3 / 6
        potential += force * integral_w
        flux += force * width
        value -= slope * width + force * width**2 / 2
        slope += charge
        require(value > 0 and -1 <= slope <= 0, "concavity of the regular well")
    require(slope == 0 and flux == 1 and gradient == potential, "continuous flux and energy")
    # Dropping the nonpositive term -integral U still leaves a negative numerator.
    require(gradient - potential + 1 - 2 * flux == -1, "charged continuous trial")


def log_bounds(x):
    """Rational enclosure via the odd power series for 2 atanh."""
    z = (x - 1) / (x + 1)
    terms = 24
    summation = sum(2 * z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    error = 2 * abs(z) ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z*z))
    return summation - error, summation + error


def layer_control(values):
    ordered = sorted(values, reverse=True)
    n = len(ordered)
    ys = [F(v * n, sum(ordered)) for v in ordered]
    # Each step between successive heights has an angular tail of mass i/n.
    tail_lo = tail_hi = F(0)
    for i, (high, low) in enumerate(zip(ys, [*ys[1:], F(0)]), start=1):
        s = F(i, n)
        lo, hi = log_bounds(1 / s)
        tail_lo += (high - low) * s * (1 + lo)
        tail_hi += (high - low) * s * (1 + hi)
    # Independent integration of Y*(s) log(1/s) on probability intervals.
    primitive = [(F(0), F(0))]
    for i in range(1, n + 1):
        s = F(i, n)
        lo, hi = log_bounds(s)
        primitive.append((s * (1 - hi), s * (1 - lo)))
    rearr_lo = sum(y * (b[0] - a[1]) for y, a, b in
                   zip(ys, primitive, primitive[1:]))
    rearr_hi = sum(y * (b[1] - a[0]) for y, a, b in
                   zip(ys, primitive, primitive[1:]))
    require(max(tail_lo, rearr_lo) <= min(tail_hi, rearr_hi), "layer interchange")
    entropy_lo = sum(y * log_bounds(y)[0] / n for y in ys if y)
    bound_lo = 2 * (entropy_lo + log_bounds(F(2))[0])
    require(tail_hi <= bound_lo, "relative entropy bound")
    return tail_lo, entropy_lo


def negative_index(matrix):
    a, b, d = matrix
    det, trace = a * d - b * b, a + d
    if det < 0:
        return 1
    if trace >= 0:
        return 0
    return 1 if det == 0 else 2


def index_controls():
    # Two real symmetric forms with independent off-diagonal entries.
    forms = list(product((-2, 0, 3), repeat=3))
    count = 0
    for left, right in product(forms, repeat=2):
        combined = tuple(F(2 * x + y, 3) for x, y in zip(left, right))
        require(negative_index(combined) <= negative_index(left) + negative_index(right),
                "codimension subadditivity")
        count += 1
    # Negative square-root moments fail the convex Jensen bound, already for scalars.
    require(F(1 + 4, 2) > F(1 + 2, 2) ** 2, "trace convexity control")
    return count


def main():
    # (exp(2y) P(y))' = exp(2y)(1-y)^2. P(1) is the coefficient
    # of exp(2) in the full trial-mass majorant integrated to y=1.
    a, b, c = F(5, 4), F(-3, 2), F(1, 2)
    require((2*a + b, 2*b + 2*c, 2*c) == (1, -2, 1)
            and a + b + c == F(1, 4), "trial-mass majorant")
    wells = 0
    for positions in [(-7, -3, -1), (-10, -9, -2), (-4, -2, -1)]:
        for amounts in product(range(1, 4), repeat=3):
            unshifted, shifted = well(list(map(F, positions)),
                                      [F(i, sum(amounts)) for i in amounts])
            wells += 1
    # The zero-Dirichlet state alone cannot certify a strictly negative eigenvalue.
    require(unshifted == 0 and shifted < 0, "unshifted-state control")
    regular = 0
    for amounts in product(range(1, 4), repeat=3):
        continuous_well(list(map(F, (-9, -5, -3, -1))),
                        [F(i, sum(amounts)) for i in amounts])
        regular += 1
    cases = 0
    for ordered in product(range(4), repeat=3):
        if not sum(ordered):
            continue
        layer_control(ordered)
        cases += 1
    layer, entropy = layer_control((1, 1, 1))
    require(layer > 2 * entropy, "deleting entropy normalization must fail")
    # Negative index counts signed angular modes strictly below the threshold.
    for k in range(1, 22):
        radius = F(k, 3)
        count = sum(1 for ell in range(-10, 11) if 0 < abs(ell) < radius)
        require(count <= 2 * radius, "angular multiplicity")
    # Paying only for positive angular momenta fails at a nonintegral threshold.
    require(sum(1 for m in (-1, 1) if abs(m) < F(4, 3)) > F(4, 3),
            "lost sign control")
    forms = index_controls()
    print(f"PASS: {wells} atomic and {regular} regular wells, {cases} angular laws, "
          f"{forms} form pairs, 21 multiplicity checks and four negative controls")


if __name__ == "__main__":
    main()
