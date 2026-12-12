"""Exact verifier for seven points with an interior point in the unit disk.

The input contains only local orientation assumptions and multipliers.
Reconstruct all quadratic forms and exhaust the orientation cases here.
Run with standard Python, including with optimization enabled.
"""

from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def triples(n):
    return list(combinations(range(n), 3))


def alternating(t):
    """Return the increasing index triple and the sign of its permutation."""
    i, j, k = t
    return tuple(sorted(t)), (-1) ** ((i > j) + (i > k) + (j > k))


# Small polynomials, with a monomial represented by a sorted tuple of indices.
def linear(*terms):
    out = Counter()
    for c, p in terms:
        for index, value in p.items():
            out[index] += c * value
    return {i: x for i, x in out.items() if x}


def multiply(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            out[tuple(sorted(i + j))] += x * y
    return linear((1, out))


def square(a):
    return multiply(a, a)


def variable(i):
    return {(i,): 1}


def twice_area(i, j, k):
    """Twice the signed area in independent coordinates (x_i, y_i)."""
    def diff(r, axis):
        return linear((1, variable(2*r + axis)), (-1, variable(2*i + axis)))

    return linear((1, multiply(diff(j, 0), diff(k, 1))),
                  (-1, multiply(diff(k, 0), diff(j, 1))))


def check_moment_identity(weights):
    """Expand the weighted covariance determinant in independent x,y coordinates."""
    n = len(weights)
    total = sum(weights)
    x = [variable(2*i) for i in range(n)]
    y = [variable(2*i+1) for i in range(n)]

    def moment(v):
        return linear(*zip(weights, v))

    def entry(a, b):
        return linear((total, moment(list(map(multiply, a, b)))),
                      (-1, multiply(moment(a), moment(b))))

    xx, xy, yy = entry(x, x), entry(x, y), entry(y, y)
    trace = linear((1, xx), (1, yy))
    # 0 <= trace <= total^2, given the disk inequalities.
    for v, diagonal in [(x, xx), (y, yy)]:
        require(diagonal == linear(*(
            (weights[i] * weights[j], square(linear((1, v[i]), (-1, v[j]))))
            for i, j in combinations(range(n), 2))), "variance identity")
    unit = {(): 1}
    slack = [linear((1, unit), (-1, square(a)), (-1, square(b))) for a, b in zip(x, y)]
    require(linear((total**2, unit), (-1, trace)) ==
            linear((total, moment(slack)), (1, square(moment(x))), (1, square(moment(y)))),
            "disk identity")
    determinant = linear((1, multiply(xx, yy)), (-1, square(xy)))
    require(linear((1, square(trace)), (-4, determinant)) ==
            linear((1, square(linear((1, xx), (-1, yy)))), (4, square(xy))),
            "trace identity")

    rhs = linear(*((weights[i] * weights[j] * weights[k],
                    square(twice_area(i, j, k))) for i, j, k in triples(n)))
    require(determinant == linear((total, rhs)), "weighted area identity")
    # Hence 16 sum w_i w_j w_k [ijk]^2 <= total^3.
    return linear((total**3, unit), (-4, rhs))


def check_expansion(matrix, n, ts, cert, moment_slack):
    """Substitute actual coordinates into the matrix, clearing denominators by 50."""
    z = [{(): 50}] + [linear((101, twice_area(n-1, i, j)))
                      for i, j in combinations(range(n-1), 2)]
    lhs = linear(*((c, multiply(z[i], z[j])) for i, row in enumerate(matrix)
                   for j, c in enumerate(row) if c))
    # Expand the slacks directly from the three points in each triangle.
    # Plücker multiples must disappear identically.
    areas = [twice_area(*t) for t in ts]
    slacks = [z[0]] + [linear((101, a), (-1, z[0])) for a in areas]
    slacks += [linear((21, z[0]), (-404, a)) for a in areas]
    rhs = linear((2 * (50*101)**2 * cert["covariance"], moment_slack),
                 *((2*c, multiply(slacks[i], slacks[j])) for i, j, c in cert["products"]))
    require(lhs == rhs, "coordinate expansion")


def positive_definite(matrix):
    """Sylvester's criterion via symmetric fraction-free elimination."""
    require(matrix == list(map(list, zip(*matrix))), "asymmetric matrix")
    prev = 1
    while matrix:
        pivot = matrix[0][0]
        if pivot <= 0:
            return False
        rest = []
        for row in matrix[1:]:
            new = []
            for x, y in zip(row[1:], matrix[0][1:]):
                q, r = divmod(pivot * x - row[0] * y, prev)
                require(not r, "non-exact Bareiss division")
                new.append(q)
            rest.append(new)
        prev, matrix = pivot, rest
    return True


def check_certificate(cert):
    h = cert["hull"]
    require(type(h) is int and h in (3, 5, 6), "unsupported hull")
    n = 5 if h == 3 else 7
    ts = [tuple(map(int, t)) for t in cert["triangles"]]
    require(all(len(t) == 3 and len(set(t)) == 3 and set(t) <= set(range(n))
                for t in ts), "bad triangle")
    require(len({tuple(sorted(t)) for t in ts}) == len(ts), "repeated triangle")
    w = cert["weights"]
    require(len(w) == h and all(type(x) is int and x > 0 for x in w), "bad weights")
    moment_slack = check_moment_identity(w)
    require(27 * 101**2 <= 21**2 * 25**2, "area cutoff")
    # Homogeneous variables z=(1, [n-1,i,j] / (25/101) for i<j<n-1).
    # All products below contribute twice their polynomial to z^T M z.
    pairs = list(combinations(range(n-1), 2))
    one = variable(0)

    def edge(i, j):
        if n-1 in (i, j):
            return {}
        index = 1 + pairs.index((min(i, j), max(i, j)))
        return {(index,): 1 if i < j else -1}

    def area(i, j, k):
        return linear((1, edge(i, j)), (1, edge(j, k)), (1, edge(k, i)))

    signed = [area(*t) for t in ts]
    forms = ([one] + [linear((1, a), (-1, one)) for a in signed] +
             [linear((21, one), (-4, a)) for a in signed])
    dim = 1 + len(pairs)
    matrix = [[0] * dim for _ in range(dim)]

    def add(c, a, b):
        require(type(c) is int, "nonintegral multiplier")
        for (i,), x in a.items():
            for (j,), y in b.items():
                matrix[i][j] += c * x * y
                matrix[j][i] += c * x * y

    for i, j, c in cert["products"]:
        require(0 <= i <= j < len(forms) and c >= 0, "bad product")
        add(c, forms[i], forms[j])
    r = cert["covariance"]
    require(type(r) is int and r >= 0, "bad covariance multiplier")
    add(r * 10201 * sum(w)**3, one, one)
    for i, j, k in triples(h):
        a = area(i, j, k)
        add(-r * 10000 * w[i] * w[j] * w[k], a, a)
    for (i, j, k, l), c in zip(combinations(range(n-1), 4), cert["plucker"], strict=True):
        add(c, edge(i, j), edge(k, l))
        add(-c, edge(i, k), edge(j, l))
        add(c, edge(i, l), edge(j, k))
    check_expansion(matrix, n, ts, cert, moment_slack)
    # Every summand is nonnegative or zero at a feasible point. Negative
    # definiteness contradicts this because z[0] = 1.
    require(positive_definite([[-x for x in row] for row in matrix]),
            f"failed definiteness test at {ts}")
    return h, ts


def sign_mask(ts, n):
    result = [0, 0]
    for t in ts:
        u, s = alternating(t)
        result[s < 0] |= 1 << triples(n).index(u)
    require(not (result[0] & result[1]), "conflicting signs")
    return tuple(result)


def covers(mask, positive):
    yes, no = mask
    return yes & positive == yes and not no & positive


def relabel(ts, h, n):
    for shift in range(h):
        for other in permutations(range(h, n)):
            mapping = [(i+shift) % h for i in range(h)] + list(other)
            yield sign_mask([tuple(mapping[i] for i in t) for t in ts], n)


def impossible(signs, n):
    def s(i, j, k):
        t, parity = alternating((i, j, k))
        return signs[t] * parity

    for o in range(n):
        for i, j, k, l in combinations([a for a in range(n) if a != o], 4):
            if (s(o, i, j) * s(o, k, l) == -s(o, i, k) * s(o, j, l)
                    == s(o, i, l) * s(o, j, k)):
                return True  # all three Plücker summands have the same strict sign
    return False


# The 15 oriented hypotheses of alternating_triangle_product, with p = 6.
ALTERNATING = [(6, i, j) for i, j in [
    (0, 1), (4, 1), (4, 5), (2, 5), (2, 3), (0, 3),
    (4, 0), (5, 1), (2, 4), (3, 5), (0, 2), (1, 3),
    (5, 0), (1, 2), (3, 4)]]


def hull_conditions(h, n):
    """CCW hull triples and each remaining point left of every hull edge."""
    return triples(h) + [(i, (i+1) % h, p) for i in range(h) for p in range(h, n)]


def check_quadrilateral():
    """Some two points are in the same half cut out by the diagonal 02."""
    for sides in product((1, -1), repeat=3):
        fixed = hull_conditions(4, 7) + [
            (0, 2, i) if s == 1 else (2, 0, i) for i, s in enumerate(sides, 4)]
        known = dict(map(alternating, fixed))

        def contains_pair(vertices):
            return all(known.get(t) == s for t, s in
                       (alternating(tuple(vertices[i] for i in triple))
                        for triple in hull_conditions(3, 5)))

        require(any(contains_pair(half + pair) for half in ((0, 1, 2), (0, 2, 3))
                    for pair in combinations(range(4, 7), 2)), "diagonal split")


def exhaust(h, checked):
    n = 5 if h == 3 else 7
    fixed = hull_conditions(h, n)
    signs = dict(map(alternating, fixed))
    free = [t for t in triples(n) if t not in signs]
    masks = {mask for k, ts in checked if k == h for mask in relabel(ts, h, n)}
    exceptional = set(relabel(ALTERNATING, h, n)) if h == 6 else set()
    count = Counter()
    for choice in product((1, -1), repeat=len(free)):
        signs.update(zip(free, choice))
        positive = sum(1 << i for i, t in enumerate(triples(n)) if signs[t] == 1)
        if any(covers(mask, positive) for mask in exceptional):
            count["alternating"] += 1
        elif any(covers(mask, positive) for mask in masks):
            count["negative definite"] += 1
        elif impossible(signs, n):
            count["Plücker"] += 1
        else:
            raise ValueError(f"uncovered assignment: {signs}")
    require(count["alternating"] == (2 if h == 6 else 0), "exceptional count")
    require(sum(count.values()) == {3: 8, 5: 32768, 6: 512}[h], "case count")
    print(f"Hull {h}, {n} points, {sum(count.values())} assignments, {dict(count)}")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("orientations.json").read_text())
    certificates = list(map(check_certificate, data))
    check_quadrilateral()
    for hull in (3, 5, 6):
        exhaust(hull, certificates)
