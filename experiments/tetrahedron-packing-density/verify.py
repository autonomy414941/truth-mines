"""Check the inequalities in README.md with rational inputs and Arb balls."""

from fractions import Fraction
from itertools import combinations
from math import prod

from flint import arb, ctx, fmpq


def exact(value):
    fraction = Fraction(value)
    return arb(fmpq(fraction.numerator, fraction.denominator))


def require(condition, label):
    if not condition:
        raise ValueError(f"Uncertified inequality: {label}")


def surface_lower(distance, pi):
    """Enclose the surface fraction of the wedge that opens directly away."""
    if distance >= 1:
        return arb(0)
    angle = ((1 - distance**2) / 2).sqrt().atan()
    endpoint = distance * (2 / (3 - distance**2)).sqrt()
    return (angle - distance / arb(3).sqrt() * endpoint.acos()) / pi


def cap_lower(distance, volume):
    if distance >= 1:
        return arb(0)
    if volume:
        return (1 - distance)**2 * (2 + distance) / 4
    return (1 - distance) / 2


def second_derivative_bound(edge, scale, pi, sine):
    x = scale * edge
    require(x < 1, "two radii contain the wedge's edge")
    curvature = sine + 2 * (1 / (1 - x**2).sqrt() - 1)
    return edge**2 * 3 / (2 * pi) * (curvature + x * (pi / 2 + 2 * x))


def moment_error(edge, nodes, pi):
    require(all(edge * node < 1 for node in nodes), "all five radii contain the edge")
    pos = 1 / prod(1 - edge * node for node in nodes)
    neg = 1 / prod(1 + edge * node for node in nodes)
    return edge**5 * prod(nodes) * (pos - neg) / (64 * pi)


def verify(local_gap):
    ctx.prec = 128
    pi = arb.pi()
    theta = exact("1/3").acos()
    alpha = theta / (2 * pi)
    sine = arb(8).sqrt() / 3
    cap_limit = 1 - alpha - sine / (2 * pi)
    known = {(0, 1): 1 - alpha, (1, 1): exact("1/2") - alpha,
             (0, 2): exact("1/2") - alpha}
    for caps in range(2, 5):
        known[caps, 1] = sine / (2 * pi)

    scale = exact("21/20")
    rational_nodes = tuple(Fraction(10 + j, 10) for j in range(5))
    weights = [prod(y / (y - x) for y in rational_nodes if y != x)
               for x in rational_nodes]
    for degree in range(5):
        require(sum(a * x**degree for a, x in zip(weights, rational_nodes))
                == int(degree == 0), f"moment {degree}")
    loss = exact(sum(a * x**3 for a, x in zip(weights, rational_nodes) if a > 0))
    nodes = tuple(map(exact, rational_nodes))

    def upper_distance(target, caps, wedges):
        return (target / known[caps, wedges]).root(3).upper()

    def two_radii(caps, wedges, target):
        edges = (upper_distance(target, caps + wedges - 1 - k, k + 1)
                 for k in range(wedges - 1))
        error = scale / 2 * sum(second_derivative_bound(e, scale, pi, sine)
                                for e in edges)
        return 1 - wedges * alpha - exact("1/2") * caps - error - scale / (scale - 1) * target

    def five_radii(caps, wedges, target):
        require(caps == 0, "five radii apply to wedge slots only")
        edges = (upper_distance(target, wedges - 1 - k, k + 1)
                 for k in range(wedges - 1))
        error = sum(moment_error(e, nodes, pi) for e in edges)
        return 1 - wedges * alpha - error - loss * target

    def surface(caps, wedges, target):
        margins = []
        for cap_positions in combinations(range(caps + wedges - 1), caps):
            area = alpha
            cap_volume = arb(0)
            cap_count, wedge_count = 0, 1
            for position in range(caps + wedges - 1):
                dist = upper_distance(target, cap_count, wedge_count)
                if position in cap_positions:
                    area += cap_lower(dist, volume=False)
                    cap_volume += cap_lower(dist, volume=True)
                    cap_count += 1
                else:
                    area += surface_lower(dist, pi)
                    wedge_count += 1
            margins.append(max((area - 1).lower(), (cap_volume - cap_limit).lower()))
        return min(margins)

    states = (
        (1, 2, "0.00349", two_radii), (0, 3, "0.00093", two_radii),
        (2, 2, "0.00073", surface), (1, 3, "0.00000333", surface),
        (0, 4, "0.00000058", five_radii), (3, 2, "0.00073", surface),
        (2, 3, "0.00000330", surface), (1, 4, "0.000000088", surface),
        (0, 5, "0.00000000935", five_radii), (0, 6, local_gap, surface),
    )
    for caps, wedges, value, check in states:
        target = exact(value)
        margin = check(caps, wedges, target)
        require(margin > 0, f"{caps} cap slots and {wedges} wedge slots")
        known[caps, wedges] = target
        print(f"Local state ({caps}, {wedges}): {value}, slack {float(margin.lower()):.8g}")

    edge_start = exact("39/250")
    radius = exact("27/2500")
    vertex_radius = 3 * radius
    wedge_radius = exact("2/3").sqrt() * edge_start
    require(0 < edge_start < exact("1/2"), "nonempty central edge segment")
    require(edge_start > 2 * vertex_radius, "one edge per tetrahedron near a vertex")
    require(1 / arb(2).sqrt() > 2 * vertex_radius, "opposite edges")
    require(wedge_radius - vertex_radius > vertex_radius, "vertex counting radius")
    require(wedge_radius - 2 * radius > 2 * radius, "overlap counting radius")
    max_near_vertex = 8
    max_overlapping = 6
    omega = (3 * theta - pi) / (4 * pi)
    vertex_ratio = (vertex_radius / (wedge_radius - vertex_radius)).upper()
    overlap_ratio = (2 * radius / (wedge_radius - 2 * radius)).upper()
    require(omega + (max_near_vertex + 1) * surface_lower(vertex_ratio, pi) > 1,
            "at most eight tetrahedra near a vertex")
    require(alpha + max_overlapping * surface_lower(overlap_ratio, pi) > 1,
            "at most six edges contributing at any point")
    good_length = 6 * (1 - 2 * edge_start) - 8 * max_near_vertex * vertex_radius
    require(good_length > 0, "positive length after removing bad centers")
    tetrahedron_volume = 1 / (6 * arb(2).sqrt())
    b = (exact(local_gap) * good_length * (4 * pi / 3) * radius**3 /
         (2 * radius * max_overlapping * tetrahedron_volume))
    deficit = b / (1 + b)
    require(deficit > exact("1e-12"), "packing-density deficit at least 10^-12")
    print("Verified packing-density deficit > 1e-12")
    print(f"Computed deficit bound (rounded): {float(deficit.lower()):.13g}")


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local-gap", default="1.45e-9")
    verify(parser.parse_args().local_gap)
