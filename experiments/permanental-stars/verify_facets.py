"""Certify the radial endpoint polynomial on three faces by Bernstein subdivision."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, permutations
from math import comb
from pathlib import Path

TRIPLES = tuple(combinations_with_replacement(range(4), 3))
HALF = Fraction(1, 2)


def coordinates(permutation):
    def entry(row, col):
        return int(permutation[row] == col)

    return (1-entry(2, 2), entry(0, 2)-entry(1, 2), entry(2, 0)-entry(2, 1),
            HALF*(entry(0, 0)+entry(1, 1)-entry(0, 1)-entry(1, 0)))


def endpoint(v, r, s, h, c):
    q = h-c
    quadratic = 4*q*q-8*c*q*v+9*v*v-r*r-s*s+4*c*r*s
    cubic = -4*q*q*v+4*q*r*s+3*(r*r+s*s)*v-3*v**3
    return quadratic+2*cubic


def face_coefficients(vertices):
    @lru_cache(maxsize=None)
    def value(indices, c):
        point = (Fraction(sum(vertices[i][j] for i in indices), len(indices))
                 for j in range(4))
        return endpoint(*point, c)

    coefficients = {}
    for triple in TRIPLES:
        i, j, k = triple
        values = []
        for c in (0, Fraction(7, 16), Fraction(7, 8)):
            pairs = value((i, j), c)+value((j, k), c)+value((i, k), c)
            singles = sum(value((p,), c) for p in triple)
            values.append((27*value(triple, c)-8*pairs+singles)/6)
        low, mid, high = values
        coefficients[triple, 0] = low
        coefficients[triple, 1] = 2*mid-HALF*(low+high)
        coefficients[triple, 2] = high
    return coefficients


def replace_vertex(coefficients, i, j, weight):
    """Move vertex i toward j in the symmetric trilinear blossom."""
    child = {}
    for (triple, z) in coefficients:
        count = triple.count(i)
        fixed = [v for v in triple if v != i]
        total = 0
        for k in range(count+1):
            indices = tuple(sorted(fixed+[i]*(count-k)+[j]*k))
            total += (comb(count, k)*weight**k*(1-weight)**(count-k)
                      * coefficients[indices, z])
        child[triple, z] = total
    return child


def tetrahedron_split(coefficients, i, j, weight=HALF):
    return (replace_vertex(coefficients, i, j, weight),
            replace_vertex(coefficients, j, i, 1-weight))


def interval_split(coefficients):
    children = {}, {}
    for t in TRIPLES:
        low, mid, high = (coefficients[t, z] for z in range(3))
        first, last = HALF*(low+mid), HALF*(mid+high)
        center = HALF*(first+last)
        for child, values in zip(children, ((low, first, center), (center, last, high))):
            child.update({(t, z): value for z, value in enumerate(values)})
    return children


def check_tree(coefficients, program):
    tokens = iter(program.split())

    def visit(cell):
        token = next(tokens, None)
        if token == ".":
            if min(cell.values()) < 0:
                raise ArithmeticError("negative Bernstein coefficient")
            return 1
        if token == "c":
            children = interval_split(cell)
        elif token in ("01", "02", "03", "12", "13", "23"):
            children = tetrahedron_split(cell, int(token[0]), int(token[1]))
        else:
            raise ValueError(f"invalid or missing split: {token!r}")
        return sum(visit(child) for child in children)

    leaves = visit(coefficients)
    if next(tokens, None) is not None:
        raise ValueError("unexpected tokens after full cover")
    return leaves


def verify():
    cells = []
    for row, col in ((0, 0), (0, 1), (2, 2)):
        allowed = [p for p in permutations(range(3)) if p[row] != col]
        cell = face_coefficients([coordinates(p) for p in allowed])
        if (row, col) == (0, 1):
            i = allowed.index((0, 1, 2))
            j = allowed.index((2, 0, 1))
            cells.extend(tetrahedron_split(cell, i, j, Fraction(1, 20)))
        else:
            cells.append(cell)
    trees = Path(__file__).with_name("facet-trees.txt").read_text().splitlines()
    counts = [check_tree(cell, tree) for cell, tree in zip(cells, trees, strict=True)]
    if counts != [4, 76, 88, 4]:
        raise ArithmeticError(f"unexpected leaf counts: {counts}")
    try:
        check_tree(cells[0], ".")
    except ArithmeticError:
        pass
    else:
        raise ArithmeticError("accepted an uncertified root as a leaf")
    print(f"PASS: {counts} leaves, {60*sum(counts)} exact nonnegative coefficients")


if __name__ == "__main__":
    verify()
