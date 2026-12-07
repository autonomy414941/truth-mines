"""Check the chart transports and Smith-type cover degrees by integer enumeration."""

from collections import Counter
from itertools import combinations, groupby, permutations, product
from math import gcd, prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def chart_lift(vector, target_normal, quotient_direction):
    pairing = sum(x * y for x, y in zip(target_normal, quotient_direction))
    require(pairing == 1, "quotient direction misses the target facet")
    offset = sum(x * y for x, y in zip(target_normal, vector))
    return tuple(x - offset * q for x, q in zip(vector, quotient_direction))


def check_chart_loops():
    loop_count = 0
    for rank in range(2, 7):
        dim = rank + 1
        basis = [tuple(int(i == j) for j in range(dim)) for i in range(dim)]
        normals = [tuple(-x for x in e) for e in basis]
        corner = (-1,) * dim
        for i, j in permutations(range(1, dim), 2):
            for step in (1, dim + 1):
                point = tuple(x + step * y for x, y in zip(corner, basis[i]))
                for k in range(1, dim):
                    y = chart_lift(basis[k], normals[j], corner)
                    result = chart_lift(y, normals[0], point)
                    expected = tuple(x - step * int(k == j) * b
                                     for x, b in zip(basis[k], basis[i]))
                    require(result == expected, "incorrect common-base loop")
                    if step > 1 and k == j:
                        require(result != tuple(x - b for x, b in zip(basis[k], basis[i])),
                                "coarse loop mistaken for a unit transvection")
                loop_count += 1
    return loop_count


def sublattices(index):
    """Column Hermite bases, with entries above each pivot reduced by that row."""
    for a in range(1, index + 1):
        if index % a:
            continue
        for d in range(1, index // a + 1):
            if index % (a * d):
                continue
            f = index // (a * d)
            for b, c, e in product(range(a), range(a), range(d)):
                yield ((a, b, c), (0, d, e), (0, 0, f))


def smith_type(matrix, index):
    first = gcd(*(x for row in matrix for x in row))
    pairs = tuple(combinations(range(3), 2))
    second_minor = gcd(*(matrix[i][k] * matrix[j][l] - matrix[i][l] * matrix[j][k]
                         for i, j in pairs for k, l in pairs))
    return first, second_minor // first, index // second_minor


def gaussian(dimension, subdimension, prime):
    numerator = prod(prime**dimension - prime**i for i in range(subdimension))
    denominator = prod(prime**subdimension - prime**i for i in range(subdimension))
    return numerator // denominator


def degree(smith):
    residual = list(smith)
    result = 1
    for prime in range(2, smith[-1] + 1):
        if residual[-1] % prime:
            continue
        exponents = []
        for i, value in enumerate(residual):
            exponent = 0
            while value % prime == 0:
                value //= prime
                exponent += 1
            residual[i] = value
            exponents.append(exponent)
        dimension = len(smith)
        for _, block in groupby(exponents):
            size = len(list(block))
            result *= gaussian(dimension, size, prime)
            dimension -= size
        result *= prime**sum(max(b - a - 1, 0) for a, b in combinations(exponents, 2))
    return result


def check_lattice_counts():
    total = 0
    checked_types = 0
    for index in (*range(1, 33), 36, 48, 64):
        counts = Counter(smith_type(matrix, index) for matrix in sublattices(index))
        for smith, actual in counts.items():
            require(degree(smith) == actual, f"orbit size failed for {smith}")
        total += sum(counts.values())
        checked_types += len(counts)
    require(degree((1, 1, 4)) == 28 and degree((1, 2, 4)) == 42,
            "a flag-only count missed higher digits or intermediate flags")
    require(degree((1, 2, 2)) == degree((1, 1, 2)) == 7, "wrong mod-two covers")
    require(degree((2, 2, 2)) == 1, "scalar type contributed a factor")
    return total, checked_types


def main():
    loops = check_chart_loops()
    total, types = check_lattice_counts()
    print(f"PASS: {loops} refined/coarse loops, {total} Hermite lattices "
          f"in {types} Smith types, degree and refinement controls")


if __name__ == "__main__":
    main()
