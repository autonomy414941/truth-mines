"""Recognize full Gross triples directly in arbitrary column lattice bases."""

from itertools import product
from math import gcd

from verify_holonomy_degrees import require, sublattices


X = (1, 0, 0)
Y = (0, 1, 0)
Z = (0, 0, 1)


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b*f - c*e, c*d - a*f, a*e - b*d


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def matvec(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def columns(matrix):
    return tuple(zip(*matrix))


def adjugate(matrix):
    a, b, c = matrix
    return columns((cross(b, c), cross(c, a), cross(a, b)))


def determinant(matrix):
    a, b, c = matrix
    return dot(a, cross(b, c))


def coefficients(vector, multiplier, divisor):
    entries = tuple(multiplier*x for x in vector)
    if any(x % divisor for x in entries):
        return None
    return tuple(x // divisor for x in entries)


def standard_vertex(matrix, common, directions, *, covector=False):
    """Factor the two transformed meridian differences using their primitive common part."""
    det = determinant(matrix)
    inverse_numerator = adjugate(matrix)
    if covector:
        common_factor = gcd(*matvec(columns(matrix), common))
        other_map = inverse_numerator
    else:
        common_factor = gcd(*matvec(inverse_numerator, common))
        other_map = columns(matrix)
    left, right = (coefficients(matvec(other_map, x), common_factor, det) for x in directions)
    if left is None or right is None:
        return False
    # Index in the saturated rank-two plane equals the content of the exterior product.
    return gcd(*cross(left, right)) == 1


def preserved(matrix, holonomy):
    """Test each transported basis column for lattice membership."""
    numerator = adjugate(matrix)
    det = determinant(matrix)
    return all(all(x % det == 0 for x in matvec(numerator, matvec(holonomy, col)))
               for col in columns(matrix))


def shear_basis(scale, residue):
    return ((scale, 0, residue), (0, scale, 0), (0, 0, scale))


def compare_all_lattices():
    checked = 0
    for index in (*range(1, 29), 64):
        mixed = set()
        fork = set()
        for matrix in sublattices(index):
            checked += 1
            if not standard_vertex(matrix, X, (Y, Z)):
                continue
            if not standard_vertex(matrix, Z, (X, Y), covector=True):
                continue
            mixed.add(matrix)
            if standard_vertex(matrix, Y, (X, Z), covector=True):
                fork.add(matrix)
        scale = next((s for s in range(1, 5) if s**3 == index), None)
        expected = {shear_basis(scale, j) for j in range(scale)} if scale else set()
        require(mixed == expected, f"mixed-edge classification at index {index}")
        expected_fork = {shear_basis(scale, 0)} if scale else set()
        require(fork == expected_fork, f"second opposite neighbor at index {index}")
    return checked


def check_residue_sets():
    families = 0
    for p in (2, 3, 5, 7):
        matrices = [shear_basis(p, j) for j in range(p)]
        survivors = {}
        for k in range(1, p):
            w = (k, 0, p)
            rows = (Y, (p, 0, -k))
            survivors[k] = {j for j, matrix in enumerate(matrices)
                            if standard_vertex(matrix, w, rows)}
            require(survivors[k] == set(range(p)) - {k}, "tripod primitivity failed")
        for choices in product((False, True), repeat=p-1):
            rejected = {k for k, include in enumerate(choices, 1) if include}
            actual = set(range(p)).intersection(*(survivors[k] for k in rejected))
            require(actual == set(range(p)) - rejected, "prime residue realization")
            families += 1
    for scale in range(1, 16):
        for j in range(scale):
            matrix = shear_basis(scale, j)
            sign = ((-1, 0, 0), (0, -1, 0), (0, 0, 1))
            require(preserved(matrix, sign) == (2*j % scale == 0), "sign condition")
            for m in (1, 2, 3, 5, 6, 12):
                straight = ((1, 0, 0), (m, 1, 0), (0, 0, 1))
                require(preserved(matrix, straight) == (m*j % scale == 0),
                        "finite cyclic example")
                opposite = ((1, 0, 0), (0, 1, 0), (m, 0, 1))
                denominator = scale // gcd(j, scale)
                require(preserved(matrix, opposite) == (m % denominator**2 == 0),
                        "quadratic holonomy condition")
    return families


def negative_controls():
    index_three = ((1, 0, 0), (0, 1, 0), (0, 1, 3))
    rows = (Y, Z, (0, -1, -1))
    require(all(gcd(*matvec(columns(index_three), row)) == 1 for row in rows),
            "control requires three primitive edge maps")
    require(not standard_vertex(index_three, X, (Y, Z)), "edge-only criterion passed")
    half = shear_basis(2, 1)
    require(not standard_vertex(half, (1, 0, 2), (Y, (2, 0, -1))),
            "wedge alone passed for an image vertex")
    require(not standard_vertex(half, (-2, 0, 1), (Y, (1, 0, 2)), covector=True),
            "wedge alone passed for a covector vertex")


def main():
    total = compare_all_lattices()
    families = check_residue_sets()
    negative_controls()
    print(f"PASS: {total} embedded lattices, {families} prime residue subsets, "
          "mixed and fork triples, holonomy and primitivity controls")


if __name__ == "__main__":
    main()
