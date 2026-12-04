"""Check the 12-point example of README.md with the Python standard library alone.

    python3 verify.py

In exact arithmetic (integer polynomials in s and t, and fractions.Fraction), it checks that:
  1. points 5 and 6 lie on the line through 1 and 2, and each of the points 7 to 12 is, as a polynomial vector in s
     and t, exactly the cross product (a x b) x (c x d) of the two lines ab and cd that define it;
  2. the brackets of the 13 lines vanish identically;
  3. [2, 11, 12] = (s - 1)^2 (s^2 - t + 1) (st - s + 1);
  4. the integer matrices X1 and X2 are positive column multiples of the vectors at (s, t) = (-1, 3/2) and (-1, 5/2);
  5. X1 and X2 have the same chirotope, whose zero brackets are exactly the 16 brackets of the 13 lines, with the
     signs that steps 1 to 3 of the proof in README.md use: chi(1, 2, 3), chi(1, 2, 4), chi(2, 3, 4) > 0,
     chi(1, 3, 4) < 0, chi(2, 3, 5), chi(2, 3, 6) != 0, and for every point defined by lines ab and cd, the lines
     are distinct lines through distinct points (chi(a, b, c) or chi(a, b, d) != 0, and chi(c, d, a) or
     chi(c, d, b) != 0);
  6. st - s + 1 is 1/2 at the first point and -1/2 at the second;
  7. no permutation of the 12 points other than the identity preserves the chirotope, even up to a global sign.
Any failure raises RuntimeError.
"""
import itertools
from fractions import Fraction


def poly(terms):
    """A polynomial in s and t: a dict from exponent pairs (i, j) of s^i t^j to nonzero integer coefficients."""
    return {e: c for e, c in terms.items() if c}


def add(p, q, sign=1):
    out = dict(p)
    for e, c in q.items():
        out[e] = out.get(e, 0) + sign * c
    return poly(out)


def mul(p, q):
    out = {}
    for (a, b), c in p.items():
        for (d, e), f in q.items():
            out[(a + d, b + e)] = out.get((a + d, b + e), 0) + c * f
    return poly(out)


def value(p, s, t):
    return sum(c * s ** i * t ** j for (i, j), c in p.items())


ONE, S, T = poly({(0, 0): 1}), poly({(1, 0): 1}), poly({(0, 1): 1})


def lin(*terms):
    """Sum of coefficient * polynomial pairs."""
    out = {}
    for c, p in terms:
        out = add(out, {e: c * v for e, v in p.items()})
    return out


def prod(*ps):
    out = ONE
    for p in ps:
        out = mul(out, p)
    return out


def cross(u, v):
    return [add(mul(u[1], v[2]), mul(u[2], v[1]), -1), add(mul(u[2], v[0]), mul(u[0], v[2]), -1),
            add(mul(u[0], v[1]), mul(u[1], v[0]), -1)]


def det(u, v, w):
    def minor(a, b, c, d):
        return add(mul(a, d), mul(b, c), -1)
    return add(add(mul(u[0], minor(v[1], v[2], w[1], w[2])), mul(u[1], minor(v[0], v[2], w[0], w[2])), -1),
               mul(u[2], minor(v[0], v[1], w[0], w[1])))


def int_det(u, v, w):
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
            + u[2] * (v[0] * w[1] - v[1] * w[0]))


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


s1 = lin((-1, ONE), (1, S))  # s - 1
P = {
    1: [ONE, {}, {}],
    2: [{}, ONE, {}],
    3: [{}, {}, ONE],
    4: [ONE, ONE, ONE],
    5: [ONE, S, {}],
    6: [ONE, T, {}],
    7: [ONE, {}, ONE],
    8: [lin((-1, ONE)), lin((-1, S)), lin((-1, S))],
    9: [{}, S, s1],
    10: [S, S, lin((-1, mul(s1, s1)))],
    11: [lin((1, mul(S, S)), (-1, S), (1, ONE)),
         lin((1, prod(S, S, T)), (1, mul(S, S)), (-2, mul(S, T)), (1, T)),
         mul(s1, lin((1, S), (-1, T)))],
    12: [lin((-1, prod(S, s1, lin((1, S), (-1, T))))),
         lin((-1, mul(S, lin((1, prod(S, S, T)), (-2, mul(S, T)), (2, T), (-1, ONE))))),
         lin((-1, prod(s1, s1, lin((1, mul(S, T)), (-1, T), (1, ONE)))))],
}
DEFINED_BY = {7: [(1, 3), (2, 4)], 8: [(1, 4), (3, 5)], 9: [(2, 3), (7, 8)],
              10: [(3, 4), (5, 9)], 11: [(4, 5), (6, 9)], 12: [(4, 9), (6, 10)]}
LINES = [{1, 2, 5, 6}, {1, 3, 7}, {1, 4, 8}, {2, 3, 9}, {2, 4, 7}, {3, 4, 10}, {3, 5, 8}, {4, 5, 11}, {4, 9, 12},
         {5, 9, 10}, {6, 9, 11}, {6, 10, 12}, {7, 8, 9}]
X1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, -1, 0), (2, 3, 0), (1, 0, 1), (-1, 1, 1), (0, -1, -2),
      (-1, -1, -4), (3, 7, 5), (10, 13, 16)]
X2 = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1), (1, -1, 0), (2, 5, 0), (1, 0, 1), (-1, 1, 1), (0, -1, -2),
      (-1, -1, -4), (3, 11, 7), (14, 23, 32)]
POINTS = [(Fraction(-1), Fraction(3, 2)), (Fraction(-1), Fraction(5, 2))]


def main():
    for k in (5, 6):
        require(det(P[1], P[2], P[k]) == {}, "point %d is not on the line through 1 and 2" % k)
    for k, ((a, b), (c, d)) in DEFINED_BY.items():
        require(P[k] == cross(cross(P[a], P[b]), cross(P[c], P[d])),
                "point %d is not the intersection (%d x %d) x (%d x %d)" % (k, a, b, c, d))
    line_triples = {tuple(sorted(t)) for line in LINES for t in itertools.combinations(sorted(line), 3)}
    require(len(line_triples) == 16, "the 13 lines should give 16 vanishing brackets")
    for t in line_triples:
        require(det(*(P[i] for i in t)) == {}, "bracket %s does not vanish identically" % (t,))
    bracket = det(P[2], P[11], P[12])
    factored = prod(s1, s1, lin((1, mul(S, S)), (-1, T), (1, ONE)), lin((1, mul(S, T)), (-1, S), (1, ONE)))
    require(bracket == factored, "[2, 11, 12] is not (s - 1)^2 (s^2 - t + 1) (st - s + 1)")

    chirotopes = []
    for X, (s, t) in zip((X1, X2), POINTS):
        for k in range(1, 13):
            v = [value(c, s, t) for c in P[k]]
            x = X[k - 1]
            ratio = [Fraction(xi) / vi for xi, vi in zip(x, v) if vi != 0]
            require(all(xi == 0 for xi, vi in zip(x, v) if vi == 0) and ratio and min(ratio) == max(ratio) > 0,
                    "column %d is not a positive multiple of the vector at (s, t) = (%s, %s)" % (k, s, t))
        chi = {}
        for t3 in itertools.combinations(range(1, 13), 3):
            d = int_det(*(X[i - 1] for i in t3))
            chi[t3] = (d > 0) - (d < 0)
        require({t3 for t3, sg in chi.items() if sg == 0} == line_triples,
                "the zero brackets at (s, t) = (%s, %s) are not those of the lines" % (s, t))
        chirotopes.append(chi)
        require(value(bracket, s, t) != 0, "[2, 11, 12] vanishes at (s, t) = (%s, %s)" % (s, t))
    require(chirotopes[0] == chirotopes[1], "X1 and X2 have different chirotopes")
    chi = chirotopes[0]
    require([chi[(1, 2, 3)], chi[(1, 2, 4)], chi[(2, 3, 4)], chi[(1, 3, 4)]] == [1, 1, 1, -1],
            "the frame signs are not those of e1, e2, e3, e1 + e2 + e3")
    require(chi[(2, 3, 5)] != 0 and chi[(2, 3, 6)] != 0, "point 5 or 6 lies on the line through 2 and 3")
    for k, ((a, b), (c, d)) in DEFINED_BY.items():
        sign = lambda x, y, z: chi[tuple(sorted((x, y, z)))]
        require((sign(a, b, c) or sign(a, b, d)) and (sign(c, d, a) or sign(c, d, b)),
                "the lines defining point %d are not distinct lines through distinct points" % k)
    f = [value(lin((1, mul(S, T)), (-1, S), (1, ONE)), s, t) for s, t in POINTS]
    require(f == [Fraction(1, 2), Fraction(-1, 2)], "st - s + 1 is not 1/2 and -1/2 at the two points")

    chi = {}
    for t3 in itertools.permutations(range(1, 13), 3):
        sg = chirotopes[0][tuple(sorted(t3))]
        inversions = sum(1 for a, b in itertools.combinations(t3, 2) if a > b)
        chi[t3] = -sg if inversions % 2 else sg
    automorphisms = []

    def extend(image, eps):
        k = len(image) + 1
        if k == 13:
            automorphisms.append(tuple(image))
            return
        for c in range(1, 13):
            if c not in image and all(chi[(image[i - 1], image[j - 1], c)] == eps * chi[(i, j, k)]
                                      for i, j in itertools.combinations(range(1, k), 2)):
                extend(image + [c], eps)

    for eps in (1, -1):
        extend([], eps)
    require(automorphisms == [tuple(range(1, 13))], "the chirotope has a nontrivial automorphism")

    print("points 7 to 12 are the cross products of their defining lines; the 16 brackets of the 13 lines vanish")
    print("[2, 11, 12] = (s - 1)^2 (s^2 - t + 1) (st - s + 1)")
    print("X1 and X2 realize the same chirotope with exactly those 16 zero brackets")
    print("st - s + 1 is 1/2 at X1 and -1/2 at X2")
    print("the chirotope has no automorphism other than the identity, even up to sign")


if __name__ == "__main__":
    main()
