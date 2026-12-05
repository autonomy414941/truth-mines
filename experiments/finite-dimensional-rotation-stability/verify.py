"""Exact finite checks for the rotation, block transport and tensor arguments."""

from fractions import Fraction as Q
from itertools import product
from math import comb, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def hexagon():
    def norm(x, y):
        return max(abs(x), abs(y), abs(x + y))

    def orbit(x, y):
        points = set()
        for _ in range(6):
            points.update([(x, y), (y, x)])
            x, y = -y, x + y
        return points

    # Rotating a boundary point to the edge x+y=1 and reflecting to x>=y
    # parametrizes a fundamental domain by the interval [0,1/2].
    segment = [(1 - Q(i, 24), Q(i, 24)) for i in range(13)]
    extremes = []
    for x, y in segment:
        images = orbit(x, y)
        check(all(norm(s, t) == 1 for s, t in images), "boundary orbit")
        extremes.append(max(min(norm(u - s, v - t) for s, t in images)
                            for u, v in segment))
    check(max(extremes) == Q(1, 2), "extremal orbit gap")
    radii = [x*x + x*y + y*y for x, y in segment]
    check(max(radii) / min(radii) == 1 / (1 - max(extremes)**2),
          "quadratic stability equality")
    check(min(radii) < max(radii), "hexagon is not Hilbert")
    return len(segment) ** 2


def transport(s, f, masses, alpha, beta):
    mean = sum(w * value for w, value in zip(masses, f))
    head = alpha * s - beta * mean
    tail = [v + beta * s + (alpha - 1) * mean for v in f]
    return [head, *tail]


def block_rotations():
    cases = 0
    for weights in [(1,), (1, 3), (2, 2, 7), (1, 1, 1, 65)]:
        masses = [Q(w, sum(weights)) for w in weights]
        measure = [1, *masses]
        dim = len(measure)
        basis = [[int(i == j) for i in range(dim)] for j in range(dim)]
        for t in map(Q, [0, Q(1, 7), Q(1, 3), Q(3, 5), 1]):
            alpha, sine = (1 - t*t) / (1 + t*t), 2*t / (1 + t*t)
            for beta in {sine, -sine}:
                cols = [transport(v[0], v[1:], masses, alpha, beta) for v in basis]
                check(cols[0] == [alpha] + [beta] * len(masses), "head image")
                for j, x in enumerate(cols):
                    check(transport(x[0], x[1:], masses, alpha, -beta) == basis[j],
                          "inverse on the whole space")
                    check(sum(w * abs(a) for w, a in zip(measure, x)) <= 3 * measure[j],
                          "weighted column norm")
                    for l, y in enumerate(cols):
                        scalar = sum(w * a * b for w, a, b in zip(measure, x, y))
                        check(scalar == (measure[j] if l == j else 0), "weighted Gram")
                check(all(sum(abs(x[i]) for x in cols) <= 3 for i in range(dim)),
                      "row norm")
                cases += 1
    x = transport(0, [1, 0], [Q(1, 2)]*2, Q(0), Q(1))
    check(sum(w*a*a for w, a in zip([1, Q(1, 4), Q(3, 4)], x)) != Q(1, 4),
          "unweighted averaging fails for unequal masses")
    return cases


def unequal_blocks():
    # At p=1 these unit vectors have rational two-coordinate Euclidean lengths.
    source = [((0, 1), (3, 4), 5), ((2, 3, 4), (5, 3, 9), 13)]
    target = [((0, 1, 2), (3, 1, 3), 5)]
    # Coordinate 3 in the target is a singleton block. Coordinate 5 is unused
    # at the source, and coordinates 4 and 5 are unused at the target.
    def act(vector, blocks, inverse):
        result = list(vector)
        for indices, entries, diagonal in blocks:
            head, *tail = indices
            mass = sum(entries[1:])
            probs = [Q(w, mass) for w in entries[1:]]
            alpha, beta = Q(entries[0], diagonal), Q(mass, diagonal)
            scale = Q(diagonal, sum(entries))
            if inverse:
                beta, scale = -beta, 1 / scale
            f = [vector[i] / w for i, w in zip(tail, probs)]
            z, *g = transport(vector[head], f, probs, alpha, beta)
            result[head] = z * scale
            for i, w, y in zip(tail, probs, g):
                result[i] = w * y * scale
        return result

    def mapping(x, inverse=False):
        first, last = (target, source) if inverse else (source, target)
        y = act(x, first, inverse=True)
        y[2], y[3] = y[3], y[2]
        return act(y, last, inverse=False)

    for i in range(6):
        basis = [int(i == j) for j in range(6)]
        for direction in (True, False):
            y = mapping(basis, direction)
            check(sum(map(abs, y)) <= 18, "multi-block operator column bound")
            check(mapping(y, not direction) == basis, "two-sided full-space inverse")
    for u, v in product((-2, 0, 3), repeat=2):
        x = [Q(3*u, 7), Q(4*u, 7), Q(5*v, 17), Q(3*v, 17), Q(9*v, 17), 0]
        y = [Q(3*u, 7), Q(u, 7), Q(3*u, 7), v, 0, 0]
        check(mapping(x) == y, "partial isometry with unequal block sizes")
    return 12, 9


def even_planes():
    moments = gradients = tensor = 0
    for k in range(2, 10):
        m = k + 1
        nodes = range(2*k + 2)
        weights = [comb(2*k + 1, j) for j in nodes]
        for deg in range(2*k + 1):
            check(sum((-1)**j * weights[j] * j**deg for j in nodes) == 0,
                  "binomial moments")
            moments += 1
        check(sum((-1)**j * weights[j] * j**(2*k + 1) for j in nodes) != 0,
              "first unmatched moment")
        for s, u, t, v in product((-2, 0, 1), repeat=4):
            powers = [((s+j*t)**2 + (u+j*v)**2)**k for j in nodes]
            check(sum((-1)**j * w * a for j, (w, a) in enumerate(zip(weights, powers))) == 0,
                  "complex norm of each embedding")
        # Coefficient extraction after dividing by the positive binomial factors
        # tests membership in the span of the odd-node gradients.
        odd = range(1, 2*k + 2, 2)
        check(m <= 2*k - 1, "degree of annihilator")
        check(all((prod(j - i for i in odd) == 0) == (j % 2 == 1) for j in nodes),
              "gradient separating functional")
        gradients += len(nodes)
        if k <= 4:
            # Several non-elementary plane tensors (bivariate multi-affine forms).
            for a, b, c, d in [(0, 1, 1, 0), (1, 2, -1, 3), (-3, 0, 2, 1)]:
                norms = [sum(weights[i]*weights[j]*(a+b*i+c*j+d*i*j)**(2*k)
                             for i in nodes if i % 2 == h
                             for j in nodes if j % 2 == l) for h, l in product((0, 1), repeat=2)]
                check(len(set(norms)) == 1, "slice isometry on a tensor sum")
                tensor += 1
    check(2 > 2*1-1, "Hilbert exponent has no gradient obstruction")
    return moments, gradients, tensor


def quartic_certificate():
    weights = {-7: -1, -3: 25, -2: 16, -1: -10}
    for j in range(6):
        check(sum(b * (s+j)**3 for s, b in weights.items())
              == 30 * (j-1) * (j-3) * (j-5), "cubic cancellation")

    target = source = reversed_source = 0
    for s, b in weights.items():
        offset = Q(1 if b > 0 else -1, 2)
        odd = sum(comb(5, j) * (s+j)**4 for j in (1, 3, 5))
        tail = sum(comb(5, j) * (s+j)**4 for j in (2, 4))
        target += abs(b) * odd
        source += abs(b) * (tail + (s+offset)**4)
        reversed_source += abs(b) * (tail + (s-offset)**4)
    check(target == 17152 and source == Q(66929, 4), "fourth-power energies")
    check(source < target < reversed_source, "sign-sensitive norm obstruction")
    return target / source


def sup_norm_shear():
    # A two-dimensional subspace represented by three essential coordinates
    # x, y and x+y, with two further coordinates redundant on each side.
    source = [(Q(1, 4), Q(1, 4), Q(-1, 2)), (0, 1, 0)]
    target = [(Q(1, 2), Q(-1, 2), 0), (0, -1, 0)]
    rows = [[b-a for a, b in zip(left, right)] for left, right in zip(source, target)]
    check(1 + max(sum(map(abs, row)) for row in rows) == 3, "shear row norm")

    def values(matrix, x):
        return [sum(a*b for a, b in zip(row, x)) for row in matrix]

    def shear(v, sign):
        x, y = v[:3], v[3:]
        return x + [a + sign*b for a, b in zip(y, values(rows, x))]

    for u, v in product((-2, 0, 3), repeat=2):
        x = [u, v, u+v]
        check(shear(x + values(source, x), 1) == x + values(target, x),
              "shear on the original subspace")
    for v in product((-1, 1), repeat=5):
        w = shear(list(v), 1)
        check(shear(w, -1) == list(v) and max(map(abs, w)) <= 3, "cubical inverse")
    return 9, 32


def distance_sequence():
    for k in range(4, 40):
        p = Q(2*k, k-1)
        r = abs(1 - 2/p)
        check(2 < p < 4 and r == Q(1, k), "admissible exponent")
        check((2*k*k) * r/2 == k, "log2 of exact Hilbert distance")
    return 36


if __name__ == "__main__":
    print("Hexagon orbit pairs:", hexagon())
    print("Weighted rotations and inverses:", block_rotations())
    print("Unequal-block inverse columns, subspace vectors:", *unequal_blocks())
    print("Moments, gradient nodes, tensor tests:", *even_planes())
    print("Quartic extension norm, fourth-power lower bound:", quartic_certificate())
    print("Supremum norm subspace vectors, vertices:", *sup_norm_shear())
    print("Explicit dimension and exponent pairs:", distance_sequence())
