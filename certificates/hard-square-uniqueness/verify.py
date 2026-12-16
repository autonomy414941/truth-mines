"""Exact replay of a spatial mixing certificate. Uses no floating-point arithmetic."""

from fractions import Fraction
from itertools import permutations
import lzma
import sys


SCALE = 10**9
ACTIVITY = Fraction(11, 4)
RATE = Fraction(4999, 5000)
UPPER = 10**8
BACK = (-1, 0)
DIRECTIONS = ((1, 0), (0, 1), (0, -1))


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def small_log(z):
    """Enclose log(z) for 1 <= z <= 2 by the atanh series."""
    require(1 <= z <= 2, "invalid logarithm argument")
    u = (z - 1) / (z + 1)
    power = u
    lo = 0
    for i in range(1, 36, 2):
        lo += 2 * power / i
        power *= u * u
    return lo, lo + 2 * power / (37 * (1 - u * u))


def scaled_log(z):
    """Lower and upper integer bounds on SCALE * log(z)."""
    require(isinstance(z, Fraction) and z >= 1, "log argument below one")
    h = 0
    while z > 2:
        z /= 2
        h += 1
    a, b = small_log(z)
    c, d = small_log(Fraction(2))
    return (SCALE * (a + h * c)) // 1, -((-SCALE * (b + h * d)) // 1)


def fits(holes, origin, removed):
    """Try every signed permutation of the two axes about the new origin."""
    u, v = origin
    for a in (1, -1):
        for b in (1, -1):
            if all((u + a*x, v + b*y) in removed for x, y in holes):
                return True
            if all((u + a*y, v + b*x) in removed for x, y in holes):
                return True
    return False


def geometry(rows):
    require(rows[0][0] == {BACK}, "wrong initial deletion")
    edges = []
    for holes, order, children in rows:
        active = tuple(j for j, d in enumerate(DIRECTIONS) if d not in holes)
        orders = list(permutations(active))
        require(0 <= order < len(orders), "invalid order")
        for j, child in enumerate(children):
            if j in active:
                require(0 <= child < len(rows), "missing child")
            else:
                require(child == -1, "unexpected child")
        removed = holes | {(0, 0)}
        for j in orders[order]:
            target = rows[children[j]][0]
            require(fits(target, DIRECTIONS[j], removed), "false deletion")
            removed.add(DIRECTIONS[j])
        edges.append([children[j] for j in active])
    return edges


def constants(refs, q):
    """Each affine majorant is tested at both ends of a grid segment."""
    for k, r in enumerate(refs):
        ratio = Fraction(r, SCALE)
        require(0 < ratio <= ACTIVITY, "invalid reference ratio")
        xlo, xhi = scaled_log(1 + ratio)
        _, lhi = scaled_log(ACTIVITY / ratio)
        require(xlo <= r, "negative coefficient")
        yield k, r, xlo, xhi, lhi, (q * lhi) // SCALE


def check_potentials(edges, q, m, refs, table):
    require(q * scaled_log(1 + ACTIVITY)[1] <= m * SCALE, "short grid")
    grid = list(constants(refs, q))
    d = SCALE
    for i, children in enumerate(edges):
        profiles = [table[j] for j in children]
        # The sorted differences only suggest a common slope t. For every
        # choice we independently bound each child at ALL its knots.
        slopes = sorted((b - a for f in profiles for a, b in zip(f, f[1:])
                         if b > a), reverse=True)
        for k, r, xlo, xhi, lhi, slot in grid:
            t = slopes[slot] if slot < len(slopes) else 0
            c = sum(max(value - t*j for j, value in enumerate(f)) for f in profiles)
            for y in (k, k+1):
                # Divide by q*(d+r)*d to get the upper tangent at x = y/q.
                first = (q*r + y*d - q*xlo) * (c*d + q*t*lhi)
                second = q*t * (d+r) * (q*xhi - y*d)
                require((first + second)*RATE.denominator <=
                        q*(d+r)*d * table[i][y] * RATE.numerator,
                        f"contraction fails at type {i}, segment {k}, knot {y}")


def verify(path):
    with lzma.open(path, "rt", encoding="ascii") as stream:
        def line():
            return [int(x) for x in stream.readline().split()]

        n, = line()
        require(1 <= n <= 50000, "invalid type count")
        rows = []
        for _ in range(n):
            size, *data = line()
            require(1 <= size <= 64 and len(data) == 2*size + 4, "invalid row")
            holes = set(zip(data[:2*size:2], data[1:2*size:2]))
            require(len(holes) == size and BACK in holes and (0, 0) not in holes,
                    "invalid deleted set")
            rows.append((holes, data[-4], data[-3:]))
        edges = geometry(rows)
        q, m = line()
        require(1 <= q <= 100 and 1 <= m <= 150, "invalid mesh")
        refs = line()
        require(len(refs) == m, "wrong reference count")
        table = []
        for _ in rows:
            values = line()
            require(len(values) == m + 1 and min(values) >= 1 and max(values) <= UPPER // 8,
                    "invalid potential")
            table.append(values)
        require(stream.read() == "", "trailing data")

    # The unpunctured root has the four unit directions as children.
    # Rotate the single hole of type 0 back to the deleted center.
    edges.append([0] * 4)
    table.append([UPPER] * (m + 1))
    check_potentials(edges, q, m, refs, table)
    print(f"Verified {n} deletion types plus the root and {2*(n+1)*m} endpoint bounds "
          f"through activity {ACTIVITY}.")


if __name__ == "__main__":
    try:
        verify(sys.argv[1])
    except (ValueError, EOFError, OSError, lzma.LZMAError) as error:
        sys.exit(str(error))
