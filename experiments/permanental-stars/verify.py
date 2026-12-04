"""Exact permanent witnesses and polynomial identities, using the standard library."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from verify_facets import endpoint


def equal(actual, expected, context):
    if actual != expected:
        raise ArithmeticError(f"{context}: got {actual}, expected {expected}")


def permanent(matrix):
    return sum(prod(row[j] for row, j in zip(matrix, sigma))
               for sigma in permutations(range(len(matrix))))


def chord(left, right, t):
    return [[(1-t)*a + t*b for a, b in zip(row, other)]
            for row, other in zip(left, right)]


def chord_excess(left, right, t):
    return permanent(chord(left, right, t)) - (1-t)*permanent(left) - t*permanent(right)


def doubly_stochastic(matrix):
    entries = [x for row in matrix for x in row]
    return (min(entries) >= 0 and all(sum(row) == 1 for row in matrix)
            and all(sum(col) == 1 for col in zip(*matrix)))


def row_minor(matrix, i, j):
    return [[x for k, x in enumerate(row) if k != j]
            for l, row in enumerate(matrix) if l != i]


def endpoint_test(left, right):
    mixed = sum(x*permanent(row_minor(right, i, j))
                for i, row in enumerate(left) for j, x in enumerate(row))
    return permanent(left) + 2*permanent(right) - mixed


def edge_pair(b, a):
    return ([[1-b, b, 0], [b, 1-b, 0], [0, 0, 1]],
            [[1-a, a, 0], [0, 1-a, a], [a, 0, 1-a]])


def witness():
    left, right = edge_pair(F(1, 20), F(1, 25))
    middle = chord(left, right, F(1, 2))
    for matrix in (left, right, middle):
        equal(doubly_stochastic(matrix), True, "membership")
    equal(permanent(left), F(181, 200), "first endpoint")
    equal(permanent(right), F(553, 625), "second endpoint")
    equal(permanent(middle), F(178981, 200000), "midpoint")
    equal(chord_excess(left, right, F(1, 2)), F(1, 200000), "strict failure")
    equal(endpoint_test(left, right), -F(1, 25000), "1998 boundary test")
    for t in (0, 1):
        equal(chord_excess(left, right, t), 0, "endpoint equality")


def edge_identities():
    # Four values per variable determine each polynomial of individual degree <= 3.
    knots = (F(0), F(1, 100), F(1, 90), F(1, 10))
    for s in knots:
        left, right = edge_pair(5*s, 4*s)
        equal(chord_excess(left, right, F(1, 2)), s**2*(1-90*s)/2,
              "midpoint polynomial, including sign-reversed control")
    for b, a in product(knots, repeat=2):
        equal(endpoint_test(*edge_pair(b, a)), 2*b*b-5*b*a+(3+2*b)*a*a,
              "endpoint polynomial")
    equal(endpoint_test(*edge_pair(F(1, 16), F(1, 20))), 0, "classification boundary")
    equal(endpoint_test(*edge_pair(F(1, 17), F(1, 21))), -F(2, 127449),
          "parameter just outside the interval")
    # Additional witness independently derived from the definition. The gap has degree three.
    blind_pair = edge_pair(F(1, 24), F(1, 30))
    for t in (F(0), F(1, 3), F(1, 2), F(1)):
        equal(chord_excess(*blind_pair, t), t*(1-t*t)/43200, "independent cubic")
    for b in (F(1, 32), F(1, 16), F(1, 8)):
        a = 5*b/(2*(3+2*b))
        equal(endpoint_test(*edge_pair(b, a)), b*b*(16*b-1)/(4*(3+2*b)),
              "optimized endpoint test")


def central_block():
    # The coordinates below are interpolating variables, unrestricted by positivity.
    # Each side has degree <= 3 in each of the four variables.
    for v, r, s, h in product(map(F, (-1, 0, 1, 2)), repeat=4):
        m = 2-v
        matrix = [[(m-r-s+2*h)/4, (m-r+s-2*h)/4, (v+r)/2],
                  [(m+r-s-2*h)/4, (m+r+s+2*h)/4, (v-r)/2],
                  [(v+s)/2, (v-s)/2, 1-v]]
        q = 4*h*h-r*r-s*s+9*v*v
        c = -4*h*h*v+4*h*r*s+3*(r*r+s*s)*v-3*v**3
        equal(8*permanent(matrix), 4-8*v+q+c, "central-block polynomial")
        e = 4*(1-2*v)*h*h + 8*h*r*s + (6*v-1)*(r*r+s*s) + (9-6*v)*v*v
        equal(q+2*c, e, "endpoint expansion")
        # The endpoint test is quadratic in the initial imbalance.
        for imbalance in (F(0), F(1, 2), F(7, 8)):
            base, _ = edge_pair((1-imbalance)/2, F(0))
            equal(endpoint(v, r, s, h, imbalance), 8*endpoint_test(base, matrix),
                  "facet polynomial from mixed permanental minors")
    center, end = edge_pair(F(1, 2), F(1, 25))
    if chord_excess(center, end, F(1, 2)) >= 0:
        raise ArithmeticError("central block should give a strict chord deficit here")


def cycle_curvature():
    for k in range(3, 12):
        a = F(2*k-1, k*(k-1))
        direction = []
        for i in range(k):
            transposition = 1-i if i < 2 else i
            direction.append([int(j == transposition)-int(j == i)
                              -a*(int(j == (i+1) % k)-int(j == i)) for j in range(k)])
        curvature = sum(direction[i][i]*direction[j][j]+direction[i][j]*direction[j][i]
                        for j in range(k) for i in range(j))
        equal(curvature, -F(1, 2*k*(k-1)), "cycle isolation curvature")
        for i in range(k):
            equal(sum(direction[i]), 0, "tangent row")
            equal(sum(row[i] for row in direction), 0, "tangent column")
        negative_off_diagonal = {(i, j) for i in range(k) for j in range(k)
                                 if i != j and direction[i][j] < 0}
        if not negative_off_diagonal <= {(i, (i+1) % k) for i in range(k)}:
            raise ArithmeticError("a decreased off-diagonal entry lies outside the cycle")
        if k == 3:
            positive_off_diagonal = {(i, j) for i in range(k) for j in range(k)
                                     if i != j and direction[i][j] > 0}
            if not positive_off_diagonal <= {(0, 1), (1, 0)}:
                raise ArithmeticError("the reversed direction decreases an unsupported entry")

    # Multilinearity extracts the t^2 coefficient by taking exactly two rows
    # from 2D and the others from I. One extra fixed coordinate tests padding.
    for k in range(3, 6):
        size = k+1
        unit = [[int(i == j) for j in range(size)] for i in range(size)]
        for twice_a in (0, 1, 2):
            scaled = []
            for i in range(size):
                swap = 1-i if i < 2 else i
                cycle = (i+1) % k if i < k else i
                scaled.append([2*(int(j == swap)-unit[i][j])
                               -twice_a*(int(j == cycle)-unit[i][j]) for j in range(size)])
            coefficient = sum(permanent([scaled[i] if i in rows else unit[i]
                                         for i in range(size)])
                              for rows in combinations(range(size), 2))
            a = F(twice_a, 2)
            equal(F(coefficient, 4), 2-(2*k-1)*a+k*(k-1)*a*a/2,
                  "cycle curvature from the padded permanent")


if __name__ == "__main__":
    witness()
    edge_identities()
    central_block()
    cycle_curvature()
    print("PASS: exact witness, boundary test, edge polynomials, central-block identities and cycle curvature")
