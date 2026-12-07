"""Exact finite checks for tolerant Radon partitions and neighborly reorientations."""

from itertools import combinations
from math import comb


def require(condition, message):
    if not condition:
        raise ValueError(message)


def volume(size, radius):
    # Successive binomial coefficients avoid repeated factorial-size divisions.
    term = 1
    total = 1
    for j in range(1, min(size, radius) + 1):
        term = term * (size - j + 1) // j
        total += term
    return total


def count_bound(n, dimension, tolerance):
    return 2 * volume(n - 1, dimension) * volume(n, tolerance)


def finite_inequalities():
    for size in range(18):
        for radius in range(size + 2):
            require(volume(size, radius) == sum(comb(size, j) for j in range(radius + 1)),
                    "binomial volume")
    for d, t, n in [(15, 3, 64), (38, 2, 117), (1000, 2, 2236), (1000, 5, 2387)]:
        require(count_bound(n, d, t) < 2**n, "strict covering bound")
        require(n < (d + 1) * (t + 1) + 1, "improvement over Soberon--Strausz")
        require(count_bound(n - 1, d, t) >= 2**(n - 1), "smaller count fails")
    for n, r, k, numerator in [
        (117, 78, 2, 148128678535017839448310688194547776),
        (64, 48, 3, 15173182817085562880),
    ]:
        d = n - r - 1
        require(count_bound(n, d, k) == numerator, "finite integer witness")
        require(n == r + (r - 1) // k + 1, "published formula comparison")
        require(comb(n, k) * volume(n - k - 1, d) > 2**(n - k - 1),
                "expected missing faces exceeds one")
    require(count_bound(3, 0, 1) == 2**3, "strict inequality equality control")
    require(count_bound(12, 2, 2) > 2**12, "insufficient criterion in the plane")


def area(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def affine_topes(points):
    # Directions immediately to either side of every projection tie suffice.
    topes = {0, (1 << len(points)) - 1}
    for p, q in combinations(points, 2):
        dx, dy = q[0] - p[0], q[1] - p[1]
        if dx == dy == 0:
            continue
        for normal in (1, -1):
            for tangent in (1, -1):
                levels = {}
                for i, (x, y) in enumerate(points):
                    key = (normal * (dy * x - dx * y), tangent * (dx * x + dy * y))
                    levels[key] = levels.get(key, 0) | (1 << i)
                mask = 0
                for key in sorted(levels):
                    mask |= levels[key]
                    topes.add(mask)
    return topes


def signed_dependencies(points):
    circuits = []
    for indices in combinations(range(len(points)), 4):
        positive = 0
        support = 0
        for j, i in enumerate(indices):
            triple = [points[h] for h in indices if h != i]
            coefficient = (-1)**j * area(*triple)
            require(coefficient != 0, "general position needed for four-point circuits")
            support |= 1 << i
            if coefficient > 0:
                positive |= 1 << i
        circuits.append((support, positive))
    return circuits


def signed_lines(points):
    lines = []
    for i, j in combinations(range(len(points)), 2):
        positive = 0
        support = 0
        for h, p in enumerate(points):
            if h in (i, j):
                continue
            side = area(points[i], points[j], p)
            require(side != 0, "line through more than two points")
            support |= 1 << h
            if side > 0:
                positive |= 1 << h
        lines.append((support, positive))
    return lines


def check_configuration(points):
    n = len(points)
    topes = affine_topes(points)
    require(len(topes) == 2 * volume(n - 1, 2), "rank-three chamber count")
    dependencies = signed_dependencies(points)
    lines = signed_lines(points)
    depth_max = -1
    least_discrepancy = n
    for z in range(1 << n):
        distance = min((z ^ s).bit_count() for s in topes)
        conformal = [support for support, positive in dependencies
                     if ((z ^ positive) & support) in (0, support)]
        # Destroy every surviving Radon circuit, directly using all deletion masks.
        first_failure = min(removed.bit_count() for removed in range(1 << n)
                            if all(removed & support for support in conformal))
        require(distance == first_failure, "direct Radon deletion tolerance")
        circuit_min = n
        for support, positive in lines:
            opposite = ((z ^ positive) & support).bit_count()
            circuit_min = min(circuit_min, opposite, support.bit_count() - opposite)
        require(distance == circuit_min, "dual signed-circuit neighborliness")
        scores = [sum(1 if (z >> j) % 2 == (s >> j) % 2 else -1 for j in range(n))
                  for s in topes]
        least_discrepancy = min(least_discrepancy, max(scores))
        depth_max = max(depth_max, first_failure - 1)
    require(2 * (depth_max + 1) == n - least_discrepancy, "signed discrepancy cutoff")
    return 1 << n


def main():
    finite_inequalities()
    examples = [[(i, i*i) for i in range(n)] for n in (5, 6, 7, 8)]
    examples.append([(0, 0), (6, 0), (7, 7), (-1, 8), (1, 2), (4, 3), (3, 5)])
    count = sum(check_configuration(points) for points in examples)
    collinear = [(i, 0) for i in range(6)]
    require(len(affine_topes(collinear)) == 12 < 2 * volume(5, 2), "degenerate count")
    repeated = affine_topes([(0, 0), (0, 0), (1, 1)])
    require(len(repeated) == 4 and all((s & 3) in (0, 3) for s in repeated),
            "coincident points always have equal separator signs")
    # With three coincident points every coloring loses one side after <= 1 deletion.
    same = affine_topes([(0, 0)] * 3)
    require(max(min((s ^ z).bit_count() for s in same) for z in range(8)) == 1,
            "equality of ball volume cannot imply tolerance")
    print(f"PASS: four universal inequalities, two McMullen comparisons, "
          f"{count} exact deletion/circuit/distance comparisons, and negative controls.")


if __name__ == "__main__":
    main()
