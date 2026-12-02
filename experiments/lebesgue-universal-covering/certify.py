"""Enclose the continuous area of Gibbs's universal cover with real Arb jets."""

from dataclasses import dataclass
from math import comb
from flint import arb, arb_series, ctx, fmpq


@dataclass(frozen=True)
class Point:
    x: object
    y: object

    def __add__(self, other):
        return Point(self.x + other.x, self.y + other.y)

    def __sub__(self, other):
        return Point(self.x - other.x, self.y - other.y)

    def times(self, scalar):
        return Point(self.x * scalar, self.y * scalar)

    def left(self):
        return Point(-self.y, self.x)

    def dot(self, other):
        return self.x * other.x + self.y * other.y

    def cross(self, other):
        return self.x * other.y - self.y * other.x


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def norm(vector):
    return vector.dot(vector).sqrt()


def left_circle_meeting(a, b):
    v = b - a
    return (a + b).times(fmpq(1, 2)) + v.left().times(
        (1 / v.dot(v) - fmpq(1, 4)).sqrt()
    )


class Line:
    def __init__(self, a, b):
        self.a = a
        self.direction = (b - a).times(1 / norm(b - a))

    def foot(self, p):
        return self.a + self.direction.times(self.direction.dot(p - self.a))

    def circle_exit(self, center):
        offset = self.direction.cross(center - self.a)
        return self.foot(center) + self.direction.times((1 - offset * offset).sqrt())

    def intersection(self, other):
        t = (other.a - self.a).cross(other.direction) / self.direction.cross(
            other.direction
        )
        return self.a + self.direction.times(t)


def rotate60(p):
    root = arb(3).sqrt()
    return Point((p.x - root * p.y) / 2, (root * p.x + p.y) / 2)


def intersections(sigma):
    def on_left(degrees):
        return Point(arb(-1) / 2, (degrees * arb.pi() / 180).tan() / 2)

    d = [on_left(15 - sigma / 2), on_left(-15 - sigma / 2)]
    for i in range(10):
        d.append(rotate60(d[i]))
    return d


def check_shortest_path(q, g, e3, m, x, tangent, w):
    """Verify the unit-disk obstacle and the admissible tangent path at A."""
    b = m.times(2) - e3
    direction = Line(q, g).direction
    inward = direction.left()
    for c, v in ((q, b), (q, e3), (g, e3), (g, b)):
        require((v - c).dot(direction) < 0 and (v - c).dot(inward) > 0,
                "contact ordering inconclusive")
        # For (G, B), reflection parallel to DC gives |G+inward-B|=|G-F3|=1.
        if c is not g or v is not b:
            delta = c + inward - v
            require(delta.dot(delta) < 1, "disk obstacle inconclusive")

    x_radius, v_radius = x - q, tangent - q
    require(
        x_radius.x < 0 and x_radius.y > 0 and v_radius.x < 0 and v_radius.y > 0
        and x_radius.cross(v_radius) > 0 and v_radius.cross(w - q) > 0
        and x_radius.cross(w - q) > 0 and x_radius.dot(w - q) > 0
        and w.x < tangent.x and w.y < tangent.y
        and (q - g).x < 0 and (q - g).y < 0,
        "tangent arc orientation inconclusive",
    )
    for a, c in ((tangent, g), (w, g), (w, e3)):
        delta = a - c
        require(delta.dot(delta) < 1, "tangent path outside a required disk")
    require(w.y - b.y > 1 and w.x > e3.x and w.y > e3.y,
            "remaining two contact inequalities inconclusive")

    def box(a, b):
        return Point(a.x.union(b.x), a.y.union(b.y))

    body = box(w, x)
    de_contact, dc_contact = box(b, e3), box(q, g)
    require((dc_contact - de_contact).cross(body - de_contact) > 0,
            "path failed the near-A intersection test")


def build(sigma):
    require(0 < sigma and sigma < 10, "slant outside Gibbs theorem")
    h = [Point(arb(-1) / 2, 1 / (2 * arb(3).sqrt()))]
    for _ in range(5):
        h.append(rotate60(h[-1]))
    d, e, z = (intersections(s) for s in (sigma, -sigma, arb(0)))
    r = Line(d[0], d[11]).intersection(Line(e[0], e[11]))
    s = Line(d[7], d[6]).circle_exit(r)
    zero_cut = Line(z[2], z[1])
    u = zero_cut.circle_exit(d[6])
    t = left_circle_meeting(s, d[8])
    j = left_circle_meeting(d[6], d[8])
    foot = Line(d[1], d[2]).foot(d[8])
    for center, start, middle, end in ((d[6], e[1], u, j), (d[8], j, t, foot)):
        first, interior, last = start - center, middle - center, end - center
        require(first.cross(interior) > 0 and interior.cross(last) > 0
                and first.dot(last) > 0 and first.cross(last) > 0,
                "convex-hull endpoint lies outside its defining arc")
    require((r - d[0]).dot(d[11] - d[0]) > 0
            and (d[11] - r).dot(d[11] - d[0]) > 0
            and d[6].y < s.y and s.y < h[4].y,
            "R or S outside its defining segment")
    require((u - d[8]).dot(u - d[8]) < 1 and (t - d[6]).dot(t - d[6]) < 1,
            "hull endpoints outside the original lens")
    # The outward normal of UT is inside the normal cones at both endpoints.
    normal = (u - t).left()
    for first, second in ((u - d[6], zero_cut.direction.left()), (t - s, t - d[8])):
        require(
            first.cross(second) > 0
            and first.cross(normal) > 0
            and normal.cross(second) > 0,
            "E-corner chord fails the supporting cone test",
        )
    g = Line(h[2], h[3]).circle_exit(d[0])
    m = (h[1] + h[2]).times(fmpq(1, 2))
    axis = Line(m, (h[4] + h[5]).times(fmpq(1, 2)))
    x = left_circle_meeting(d[2], e[5])
    w = left_circle_meeting(m, z[5])
    require((e[5] - x).dot(w - x) > 0, "A-corner tangent branch not certified")
    v = e[5] - w
    length2 = v.dot(v)
    tangent = w + (v.times(length2 - 1) + v.left().times((length2 - 1).sqrt())).times(
        1 / length2
    )
    check_shortest_path(e[5], g, d[2], m, x, tangent, w)
    de, dc, ef = Line(d[2], d[3]), Line(d[5], d[4]), Line(d[1], d[0])

    def reflect(p):
        return axis.foot(p).times(2) - p

    contacts_de = (d[2], m.times(2) - d[2])
    contacts_dc = (e[5], g)
    contacts_ef = (reflect(e[5]), reflect(g))
    for line, contacts, centers in (
        (de, contacts_de, (w, tangent)),
        (dc, contacts_dc, (w, tangent)),
        (ef, contacts_ef, contacts_dc),
    ):
        # The signed displacement is affine in the contact and the circle center.
        for contact in contacts:
            for center in centers:
                require((contact - center).dot(line.direction) > 0,
                        "admissible contact is not on the forward root")

    def image(parameter):
        p = w + (tangent - w).times(parameter)
        b = de.circle_exit(p)
        c = dc.circle_exit(p)
        body_point = left_circle_meeting(ef.circle_exit(c), b)
        return reflect(body_point)

    vertices = [
        h[0],
        e[1],
        u,
        t,
        foot,
        d[2],
        h[2],
        g,
        Line(d[5], d[6]).foot(d[0]),
        d[6],
        h[4],
        e[9],
        x,
        tangent,
        w,
        image(arb(1)),
        Line(h[5], h[0]).foot(g),
    ]
    arc_centers = {1: d[6], 3: d[8], 7: d[0], 11: d[2], 12: e[5], 15: g}
    turns = arb(0)

    def turn(a, b):
        det, dot = a.cross(b), a.dot(b)
        require(det > 0 and dot > 0, "expected an acute left turn")
        return (det / dot).atan()

    def edge_tangent(i, at_end):
        if i in arc_centers:
            return (vertices[(i + at_end) % len(vertices)] - arc_centers[i]).left()
        if i == 14:
            curve = image(arb_series([at_end, 1]))
            return Point(curve.x[1], curve.y[1])
        return vertices[(i + 1) % len(vertices)] - vertices[i]

    for i, center in arc_centers.items():
        a, b = vertices[i] - center, vertices[i + 1] - center
        # Incidences follow exactly from the construction; reject mislabeled centers.
        require(a.dot(a).contains(1) and b.dot(b).contains(1),
                "arc endpoint inconsistent with unit radius")
        turns += turn(a, b)
    for i in range(len(vertices)):
        incoming = edge_tangent((i - 1) % len(vertices), 1)
        outgoing = edge_tangent(i, 0)
        if i in (0, 2, 3, 5, 6, 7, 9, 10, 12):
            turns += turn(incoming, outgoing)
        else:
            # The underlying geometric constructions are tangent at these joins.
            require(incoming.dot(outgoing) > 0, "opposed tangent directions")
    # On the image arc dx < 0 throughout, so its turn is less than pi.
    require(turns < 3 * arb.pi(), "failed to isolate winding number one")
    return vertices, image


def segment(a, b):
    half_chord = norm(b - a) / 2
    return half_chord.asin() - half_chord * (1 - half_chord**2).sqrt()


def derivative_range(midpoint, entire, j, half):
    """Enclose the j-th divided derivative on a Taylor cell."""
    offset = arb(0, half)
    expansion = entire[j + 5] * comb(j + 5, j)
    for k in range(4, -1, -1):
        expansion = expansion * offset + midpoint[j + k] * comb(j + k, j)
    return expansion


def area_at(degrees, subdivisions=128, order=24):
    """Taylor-integrate the signed Green correction to a single chord."""
    require(
        order >= 6 and order % 2 == 0 and subdivisions > 0,
        "positive subdivision count and even Taylor order of at least six required",
    )
    ctx.prec = 192
    ctx.cap = order + 2
    points, image = build(arb(degrees))
    area = sum(p.cross(q) for p, q in zip(points, points[1:] + points[:1])) / 2
    for start in (1, 3, 7, 11, 12, 15):
        area += segment(points[start], points[start + 1])
    origin = points[14]

    def density_jet(curve):
        return (curve.x * curve.y.derivative() - curve.y * curve.x.derivative()) / 2

    half = arb(1) / (2 * subdivisions)
    for i in range(subdivisions):
        mid = (2 * i + 1) * half
        at_mid = image(arb_series([mid, 1])) - origin
        on_cell = image(arb_series([arb(mid, half), 1])) - origin
        dx, dy = (
            derivative_range(a, b, 1, half)
            for a, b in ((at_mid.x, on_cell.x), (at_mid.y, on_cell.y))
        )
        ddx, ddy = (
            derivative_range(a, b, 2, half)
            for a, b in ((at_mid.x, on_cell.x), (at_mid.y, on_cell.y))
        )
        require(
            dx < 0 and dx * ddy - dy * ddx > 0, "image curve convexity inconclusive"
        )
        jet = density_jet(at_mid)
        integral = sum(jet[k] * half**k / (k + 1) for k in range(0, order, 2))
        whole = density_jet(on_cell)
        require(whole[order].is_finite(), "unbounded Taylor remainder")
        # The even-power remainder is enclosed by the signed derivative range.
        integral += whole[order] * half**order / (order + 1)
        area += 2 * half * integral
    require(area.is_finite(), "invalid area enclosure")
    return area


CANDIDATE = "1.549400933602341879"
RADIUS = "0.000000000000000001"
REFERENCE = "1.5494"
CEILING = "0.844093594386489758783"


def certificate():
    candidate, reference = (area_at(a) for a in (CANDIDATE, REFERENCE))
    require(candidate < arb(CEILING), "rational upper bound inconclusive")
    difference = reference - candidate
    require(
        difference > arb("1.5814e-17") and difference < arb("1.5815e-17"),
        "slant comparison inconclusive",
    )
    center, radius = arb(CANDIDATE), arb(RADIUS)
    # A finite enclosure over the full slant interval verifies the analytic branch.
    area_at(arb(center, radius))
    for endpoint in ("1.549400933602341878", "1.549400933602341880"):
        # Parse each decimal separately to preserve accuracy in the parameter.
        gap = area_at(endpoint) - candidate
        require(gap > arb("6e-42"), "minimum not separated from the endpoints")
    print("Interior local minimum certified within 1e-18 degrees of the witness.")
    print(f"Candidate area at {CANDIDATE} degrees: {candidate}")
    print(f"Reference area at {REFERENCE} degrees: {reference}")
    print(f"Area decrease: {difference}")
    print(f"Universal covering area < {CEILING}")
    # Reject an over-tight ceiling and reject applying the new bound at the old slant.
    for claim, actual in [("0.844093594386489758782", candidate), (CEILING, reference)]:
        require(arb(claim) < actual, f"negative control inconclusive for {claim}")
    print("Both false upper bounds rejected by strict interval separation.")


if __name__ == "__main__":
    certificate()
