#!/usr/bin/env python3
"""Check the character facts behind the orbit theorem on explicit curves.

For a finite group H of automorphisms of a curve X of genus g, Lemma 1 of statement.md says:

  (a) chi(s) = 2 - F(s) for s != 1, where chi is the character of H on H^1(X, Q)
      and F(s) is the number of fixed points of s (Lefschetz);
  (b) the matrix A = (chi(s^-1 t) / 2g) is symmetric and positive semidefinite with unit
      diagonal and all other entries at most 1/g; if H^1 contains the irreducible
      representations of degrees d with multiplicities m, the nonzero eigenvalues of A are
      the numbers n m / (2 g d), each taken d^2 times;
  (c) X/H has genus 0 exactly when the sum of chi over H is 0.

For five hyperelliptic curves over Q the script computes chi from the action on the
differentials x^i dx / y and F from the equations, independently and in exact arithmetic,
and checks (a), (b), (c). The pairs (d, m) of each curve are entered by hand from the
representation theory of its group; the script checks their number against the number of
different constituents of chi, which it computes, and the spectrum they predict against
the spectrum of A.

For the plane quartic x^4 + y^4 + z^4 + t(x^2y^2 + y^2z^2 + z^2x^2) = 0 with the 24
rotations of the cube, chi(s) = 2 tr(s) is taken from the canonical embedding (proof.md,
Section 9). The script checks that the 24 matrices preserve the equation, that the curve
is smooth modulo the primes used, and that 2 - 2 tr(s) is the number of fixed points of s
modulo these primes. The table of tau(2, 2, n) is compared in floating point.

It also checks that a 16 x 16 matrix with unit diagonal and other entries +-1/3 is
positive semidefinite of rank 6. This is the Gram matrix of 16 unit vectors in R^6; with
their negatives they are 32 unit vectors with pairwise inner products at most 1/3, so the
rank condition of Garcia-Fritz and Pasten fails for (g, r, n) = (3, 6, 24) (Proposition 9).

The lines marked "control" are checks on wrong input, which must fail and do. One of
them is of another kind: the count of fixed points is shown to depend on the equation,
with an equation that the map does not preserve. Exit status 0 means every check passed.
"""

import math
import sys
import time
from fractions import Fraction

from orbit_algebra import (closure, gram_of_class_function, identity, is_zero, multiply,
                           rank, scale, subtract, trace)

# ---------------------------------------------------------------- polynomials over Q


def poly(*coefficients):
    """Polynomial from coefficients, lowest degree first."""
    return trim([Fraction(c) for c in coefficients])


def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_add(p, q):
    size = max(len(p), len(q))
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(size)])


def poly_mul(p, q):
    if not p or not q:
        return []
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def poly_pow(p, exponent):
    out = [Fraction(1)]
    for _ in range(exponent):
        out = poly_mul(out, p)
    return out


def poly_mod(p, q):
    p, q = poly(*p), poly(*q)
    if not q:
        raise ZeroDivisionError("division by the zero polynomial")
    while len(p) >= len(q) and p:
        factor = p[-1] / q[-1]
        shift = len(p) - len(q)
        for i, c in enumerate(q):
            p[i + shift] -= factor * c
        p = trim(p)
    return p


def poly_gcd(p, q):
    while q:
        p, q = q, poly_mod(p, q)
    return p


def poly_div_exact(p, q):
    p, q = poly(*p), poly(*q)
    if not q:
        raise ZeroDivisionError("division by the zero polynomial")
    out = [Fraction(0)] * max(len(p) - len(q) + 1, 0)
    while len(p) >= len(q) and p:
        factor = p[-1] / q[-1]
        shift = len(p) - len(q)
        out[shift] = factor
        for i, c in enumerate(q):
            p[i + shift] -= factor * c
        p = trim(p)
    if p:
        raise ValueError("the division is not exact")
    return trim(out)


def derivative(p):
    return trim([i * c for i, c in enumerate(p)][1:])


def degree(p):
    return len(p) - 1


# ------------------------------------------------- automorphisms of y^2 = f(x)
#
# The pair (M, e), M = ((a, b), (c, d)), stands for
#     (x, y) -> ((a x + b)/(c x + d),  e y / (c x + d)^(g+1)).
# (t M, e) and (M, e / t^(g+1)) are the same map, so M is kept primitive with its first
# nonzero entry positive.


def normalise(matrix, e, genus):
    (a, b), (c, d) = matrix
    entries = [a, b, c, d]
    common = Fraction(0)
    for entry in entries:
        common = Fraction(math.gcd(common.numerator * entry.denominator,
                                   entry.numerator * common.denominator),
                          common.denominator * entry.denominator) if common else abs(entry)
    first = next(entry for entry in entries if entry != 0)
    if first < 0:
        common = -common
    matrix = tuple(tuple(entry / common for entry in row) for row in matrix)
    return matrix, e / common ** (genus + 1)


def compose(left, right, genus):
    (a, b), (c, d) = left[0]
    (p, q), (r, s) = right[0]
    product = ((a * p + b * r, a * q + b * s), (c * p + d * r, c * q + d * s))
    return normalise(product, left[1] * right[1], genus)


def invert(element, genus):
    (a, b), (c, d) = element[0]
    det = a * d - b * c
    return normalise(((d, -b), (-c, a)), det ** (genus + 1) / element[1], genus)


def is_automorphism(element, f, genus):
    """True when ad - bc and e are not 0, f is not 0 and has degree at most 2g + 2, and
    f((ax+b)/(cx+d)) (cx+d)^(2g+2) = e^2 f(x)."""
    f = poly(*f)
    (a, b), (c, d) = element[0]
    if a * d - b * c == 0 or element[1] == 0:
        return False
    if not f or degree(f) > 2 * genus + 2:
        return False
    top, bottom = poly(b, a), poly(d, c)
    total = []
    for i, coefficient in enumerate(f):
        term = poly_mul(poly_pow(top, i), poly_pow(bottom, 2 * genus + 2 - i))
        total = poly_add(total, [coefficient * t for t in term])
    return total == trim([element[1] ** 2 * coefficient for coefficient in f])


def trace_on_differentials(element, genus):
    """Trace of the pull-back on the basis x^i dx / y, i = 0..g-1."""
    (a, b), (c, d) = element[0]
    factor = (a * d - b * c) / element[1]
    total = Fraction(0)
    for i in range(genus):
        image = poly_mul(poly_pow(poly(b, a), i), poly_pow(poly(d, c), genus - 1 - i))
        total += factor * (image[i] if i < len(image) else 0)
    return total


def fixed_points(element, f, genus):
    """Number of geometric fixed points on the smooth projective model of y^2 = f(x)."""
    (a, b), (c, d) = element[0]
    e = element[1]
    q = poly(-b, d - a, c)                  # fixed points of the Moebius map on the line
    if not q:                               # the map is the identity on the x-line
        if e == a ** (genus + 1):
            raise ValueError("the identity has no finite fixed-point count")
        return 2 * genus + 2                # the hyperelliptic involution: branch points
    count = 0
    branch = poly_gcd(q, f)
    count += degree(branch)                 # one point above a fixed branch point
    rest = poly_div_exact(q, branch)
    lift = poly_add(poly_pow(poly(d, c), genus + 1), poly(-e))
    count += 2 * degree(poly_gcd(rest, lift)) if lift else 2 * degree(rest)
    if c == 0:                              # infinity is fixed on the x-line
        if degree(f) == 2 * genus + 1:
            count += 1
        elif e == a ** (genus + 1):
            count += 2
    return count


def hyperelliptic_group(f, genus, generators):
    generators = [normalise(matrix, Fraction(e), genus) for matrix, e in generators]
    for generator in generators:
        if not is_automorphism(generator, f, genus):
            raise ValueError("a generator is not an automorphism")
    return closure(generators, lambda s, t: compose(s, t, genus), lambda s: s)


def m2(a, b, c, d):
    return ((Fraction(a), Fraction(b)), (Fraction(c), Fraction(d)))


IDENTITY = (m2(1, 0, 0, 1), Fraction(1))

# ---------------------------------------------------------------- spectrum of A


def characteristic_roots(matrix, candidates):
    """Multiplicity of each candidate as an eigenvalue of a symmetric rational matrix."""
    size = len(matrix)
    found = {}
    for value in candidates:
        multiplicity = size - rank(subtract(matrix, scale(identity(size), value)))
        if multiplicity:
            found[value] = multiplicity
    return found


def conjugacy_classes(elements, compose_fn, inverse_fn):
    classes, seen = [], set()
    for g in elements:
        if g not in seen:
            orbit = {compose_fn(compose_fn(s, g), inverse_fn(s)) for s in elements}
            classes.append(sorted(orbit))
            seen |= orbit
    return classes


def number_of_constituents(elements, compose_fn, inverse_fn, chi):
    """Number of different irreducible constituents of the character chi.

    For a conjugacy class K put v_K(s) = sum of chi(s^-1 g) over g in K. With
    chi = sum of m_rho chi_rho this is the sum over rho of m_rho w_rho(K) chi_rho(s^-1),
    where w_rho(K) = |K| chi_rho(K) / d_rho is the central character. The matrix
    (w_rho(K)) is invertible and the chi_rho are independent, so the rank of the family
    (v_K) is the number of rho with m_rho != 0.
    """
    rows = [[sum(Fraction(chi(compose_fn(inverse_fn(s), g))) for g in cls) for s in elements]
            for cls in conjugacy_classes(elements, compose_fn, inverse_fn)]
    return rank(rows)


def analyse(name, elements, compose_fn, inverse_fn, chi, genus):
    """The matrix A of a group with character chi on H^1, and what the checks need of it.

    "positive_semidefinite" holds when A is symmetric and its n eigenvalues, counted with
    multiplicity, all lie in the set {0} and {n m / (2 g d)} of nonnegative rationals.
    """
    n = len(elements)
    gram = gram_of_class_function(elements, compose_fn, inverse_fn,
                                  lambda s: Fraction(chi(s), 2 * genus))
    candidates = {Fraction(0)} | {Fraction(n * m, 2 * genus * d)
                                  for m in range(1, 2 * genus + 1)
                                  for d in range(1, 2 * genus + 1)}
    roots = characteristic_roots(gram, candidates)
    nonzero = {value: mult for value, mult in roots.items() if value != 0}
    symmetric = all(gram[i][j] == gram[j][i] for i in range(n) for j in range(n))
    off_diagonal = [gram[i][j] for i in range(n) for j in range(n) if i != j]
    return {
        "name": name, "n": n, "genus": genus,
        "sum_chi": sum(chi(s) for s in elements),
        "constituents": number_of_constituents(elements, compose_fn, inverse_fn, chi),
        "symmetric": symmetric,
        "positive_semidefinite": symmetric and sum(roots.values()) == n,
        "eigenvalues": sorted(nonzero.items()),
        "rank": rank(gram),
        "unit_diagonal": all(gram[i][i] == 1 for i in range(n)),
        "largest_off_diagonal": max(off_diagonal),
        "least_eigenvalue": min(nonzero) if nonzero else None,
    }


def predicted_spectrum(n, genus, constituents):
    """Nonzero eigenvalues of A by Lemma 1, from the pairs (degree, multiplicity) of H^1."""
    spectrum = {}
    for d, m in constituents:
        if d < 1 or m < 1:
            raise ValueError("degrees and multiplicities are positive")
        value = Fraction(n * m, 2 * genus * d)
        spectrum[value] = spectrum.get(value, 0) + d * d
    return sorted(spectrum.items())


def tau_rank_two(genus, n):
    """tau(g, 2, n) of Garcia-Fritz and Pasten: cos(2 pi / n) - 1/g."""
    return math.cos(2 * math.pi / n) - 1 / genus


# ---------------------------------------------------------------- the curves

ANHARMONIC = poly(1, -1, 1)                       # x^2 - x + 1


def anharmonic_sextic(c):
    """(x^2 - x + 1)^3 - c x^2 (x - 1)^2, invariant under x -> 1/x and x -> 1 - x."""
    square = poly_mul(poly(0, 0, 1), poly_pow(poly(-1, 1), 2))
    return poly_add(poly_pow(ANHARMONIC, 3), [-c * t for t in square])


# "constituents" lists (degree, multiplicity) for the irreducible representations of the
# group in H^1, from its character table: the faithful representation of degree 2 of the
# dihedral groups of order 8 and 12, and characters of degree 1. The script checks the
# number of pairs and the spectrum they predict; together these determine the pairs for
# the curves below.
CURVES = [
    {
        "name": "y^2 = x^6 + x^4 + x^2 + 1",
        "f": poly(1, 0, 1, 0, 1, 0, 1), "genus": 2,
        "generators": [(m2(1, 0, 0, 1), -1), (m2(-1, 0, 0, 1), 1), (m2(0, 1, 1, 0), 1)],
        "order": 8, "constituents": [(2, 2)],
    },
    {
        "name": "y^2 = x^6 - 3x^5 - x^4 + 7x^3 - x^2 - 3x + 1",
        "f": anharmonic_sextic(7), "genus": 2,
        "generators": [(m2(1, 0, 0, 1), -1), (m2(0, 1, 1, 0), 1), (m2(-1, 1, 0, 1), 1)],
        "order": 12, "constituents": [(2, 2)],
    },
    {
        "name": "y^2 = x^10 + x^8 + 3x^6 + 3x^4 + x^2 + 1",
        "f": poly(1, 0, 1, 0, 3, 0, 3, 0, 1, 0, 1), "genus": 4,
        "generators": [(m2(1, 0, 0, 1), -1), (m2(-1, 0, 0, 1), 1), (m2(0, 1, 1, 0), 1)],
        "order": 8, "constituents": [(2, 4)],
    },
    {
        "name": "y^2 = ((x^2-x+1)^3 - 7x^2(x-1)^2) ((x^2-x+1)^3 - x^2(x-1)^2)",
        "f": poly_mul(anharmonic_sextic(7), anharmonic_sextic(1)), "genus": 5,
        "generators": [(m2(1, 0, 0, 1), -1), (m2(0, 1, 1, 0), 1), (m2(-1, 1, 0, 1), 1)],
        "order": 12, "constituents": [(1, 2), (2, 4)],
    },
    {
        "name": "y^2 = x^6 - 12x^4 + 6x^3 - 284x^2 + 1488x - 1815",
        "f": poly(-1815, 1488, -284, 6, -12, 0, 1), "genus": 2,
        "generators": [(m2(1, 0, 0, 1), -1), (m2(8, -21, 3, -8), 1)],
        "order": 4, "constituents": [(1, 2), (1, 2)],
    },
]


def check_hyperelliptic(curve):
    f, genus = curve["f"], curve["genus"]
    ok = True
    if degree(poly_gcd(f, derivative(f))) != 0 or degree(f) not in (2 * genus + 1, 2 * genus + 2):
        print("FAIL  %s: the equation is not a smooth curve of genus %d" % (curve["name"], genus))
        return False, None
    group = hyperelliptic_group(f, genus, curve["generators"])
    chi = {s: 2 * trace_on_differentials(s, genus) for s in group}
    lefschetz = sum(1 for s in group if s != IDENTITY and chi[s] != 2 - fixed_points(s, f, genus))
    summary = analyse(curve["name"], group, lambda s, t: compose(s, t, genus),
                      lambda s: invert(s, genus), lambda s: chi[s], genus)
    n = summary["n"]
    constituents = curve["constituents"]
    checks = [
        ("the group has %d elements, all automorphisms of the curve" % curve["order"],
         n == curve["order"] and all(is_automorphism(s, f, genus) for s in group)),
        ("chi(s) = 2 - F(s) for the %d elements s != 1" % (n - 1), lefschetz == 0),
        ("sum of chi over H is 0, so X/H has genus 0", summary["sum_chi"] == 0),
        ("A is symmetric and positive semidefinite with unit diagonal",
         summary["positive_semidefinite"] and summary["unit_diagonal"]),
        ("H^1 has %d different irreducible constituents, and the nonzero eigenvalues of A "
         "are the numbers n m/(2g d), d^2 times each, for (d, m) in %s"
         % (summary["constituents"], constituents),
         summary["constituents"] == len(constituents)
         and summary["eigenvalues"] == predicted_spectrum(n, genus, constituents)),
        ("every entry of A off the diagonal is at most 1/g (largest: %s)"
         % summary["largest_off_diagonal"],
         summary["largest_off_diagonal"] <= Fraction(1, genus)),
    ]
    print("%s   (g = %d, n = %d)" % (curve["name"], genus, n))
    for text, passed in checks:
        ok = ok and passed
        print("  %s  %s" % ("PASS" if passed else "FAIL", text))
    parts = ", ".join("%s with multiplicity %d" % (value, mult)
                      for value, mult in summary["eigenvalues"])
    print("        nonzero eigenvalues of A: %s;  R_H = %d;  least eigenvalue %s"
          % (parts, summary["rank"], summary["least_eigenvalue"]))
    fixed = sorted({fixed_points(s, f, genus) for s in group if s != IDENTITY})
    print("        fixed-point counts that occur: %s" % fixed)
    tau = tau_rank_two(genus, n)
    print("        Garcia-Fritz--Pasten: tau(g, 2, n) = %.4f; by Theorem 2 tau(g, r, n) <= 0 "
          "for every r >= %d" % (tau, summary["rank"]))
    return ok, summary


def check_rejected_map():
    """Control: x -> 2x is not an automorphism of the first curve."""
    curve = CURVES[0]
    candidate = normalise(m2(2, 0, 0, 1), Fraction(1), curve["genus"])
    return not is_automorphism(candidate, curve["f"], curve["genus"])


def check_branch_point_control():
    """Control for the fixed point count: it depends on the equation, not only on the map.

    On y^2 = x^6 + x^4 + x^2 + 1 the map (x, y) -> (-x, y) has the two fixed points above
    x = 0. With the equation y^2 = x^6 + x, which this map does not preserve, the same
    count gives 1, because x = 0 is a branch point there.
    """
    flip = normalise(m2(-1, 0, 0, 1), Fraction(1), 2)
    return (fixed_points(flip, CURVES[0]["f"], 2) == 2
            and fixed_points(flip, poly(0, 1, 0, 0, 0, 0, 1), 2) == 1)


def check_tau_table():
    """The table of tau(2, 2, n), n = 3..12, printed in the paper (two decimals, truncated)."""
    printed = [-1, -0.5, -0.19, 0, 0.12, 0.20, 0.26, 0.30, 0.34, 0.36]
    computed = [math.trunc(100 * tau_rank_two(2, n) + (1e-9 if tau_rank_two(2, n) > 0 else -1e-9))
                / 100 for n in range(3, 13)]
    return all(abs(a - b) < 1e-12 for a, b in zip(printed, computed)), computed


# ------------------------------------------------- 16 equiangular lines in R^6

EVEN_WORDS = [w for w in range(32) if bin(w).count("1") % 2 == 0]


def at_distance_four(u, v):
    return bin(u ^ v).count("1") == 4


def with_equal_first_letter(u, v):
    return (u ^ v) & 1 == 0


def seidel_matrix(joined):
    """Seidel matrix on the 16 even words of length 5: -1 for joined pairs, +1 otherwise."""
    size = len(EVEN_WORDS)
    matrix = [[Fraction(0)] * size for _ in range(size)]
    for i, u in enumerate(EVEN_WORDS):
        for j, v in enumerate(EVEN_WORDS):
            if i != j:
                matrix[i][j] = Fraction(-1 if joined(u, v) else 1)
    return matrix


def is_gram_of_rank_six(s, sign=1):
    """True when S = sign * s is symmetric with zero diagonal and other entries +-1, and
    (S - 5)(S + 3) = 0, tr S = 0 and I + S/3 has rank 6.

    Then S has the eigenvalues 5 and -3, so I + S/3 has the eigenvalues 8/3 and 0: it is
    positive semidefinite of rank 6 with unit diagonal and other entries +-1/3.
    """
    size = len(s)
    if any(len(row) != size for row in s):
        return False
    s = [[Fraction(sign * entry) for entry in row] for row in s]
    seidel = all(s[i][i] == 0 and all(s[i][j] == s[j][i] and s[i][j] in (-1, 1)
                                       for j in range(size) if j != i) for i in range(size))
    if not seidel:
        return False
    product = multiply(subtract(s, scale(identity(size), 5)),
                       [[a + (3 if i == j else 0) for j, a in enumerate(row)]
                        for i, row in enumerate(s)])
    gram = [[(1 if i == j else 0) + s[i][j] / 3 for j in range(size)] for i in range(size)]
    return is_zero(product) and trace(s) == 0 and rank(gram) == 6


# ------------------------------------------------- the plane quartic with 24 automorphisms


def rotations_of_the_cube():
    """The 24 signed permutation matrices of determinant 1."""
    out = []
    for perm in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)):
        for signs in ((a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)):
            matrix = [[0] * 3 for _ in range(3)]
            for i in range(3):
                matrix[i][perm[i]] = signs[i]
            det = (matrix[0][0] * (matrix[1][1] * matrix[2][2] - matrix[1][2] * matrix[2][1])
                   - matrix[0][1] * (matrix[1][0] * matrix[2][2] - matrix[1][2] * matrix[2][0])
                   + matrix[0][2] * (matrix[1][0] * matrix[2][1] - matrix[1][1] * matrix[2][0]))
            if det == 1:
                out.append(tuple(tuple(row) for row in matrix))
    return out


def quartic_is_invariant(matrix, t):
    """True when the monomial matrix maps the quartic polynomial to itself."""
    terms = {(4, 0, 0): 1, (0, 4, 0): 1, (0, 0, 4): 1, (2, 2, 0): t, (0, 2, 2): t, (2, 0, 2): t}
    image = {}
    for exponents, coefficient in terms.items():
        moved = [0, 0, 0]
        for i, power in enumerate(exponents):
            (j, entry), = [(j, entry) for j, entry in enumerate(matrix[i]) if entry != 0]
            moved[j] += power                      # the i-th coordinate becomes entry * x_j
            coefficient *= entry ** power
        image[tuple(moved)] = image.get(tuple(moved), 0) + coefficient
    return image == terms


def quartic_has_singular_point(t, p):
    """True when the quartic has a singular point with coordinates in F_p, p odd.

    For p odd, 4F = x F_x + y F_y + z F_z, so a point where the three partial derivatives
    vanish lies on the curve.
    """
    points = [(1, y, z) for y in range(p) for z in range(p)]
    points += [(0, 1, z) for z in range(p)] + [(0, 0, 1)]
    for x, y, z in points:
        squares = (x * x, y * y, z * z)
        gradient = [2 * (x, y, z)[i] * (2 * squares[i] + t * (sum(squares) - squares[i])) % p
                    for i in range(3)]
        if not any(gradient):
            return True
    return False


def quartic_is_smooth(t, p):
    """True when the quartic is smooth over the algebraic closure of F_p, p odd.

    With X = x^2, Y = y^2, Z = z^2 the partial derivatives are 2x(2X + t(Y + Z)) and so on.
    A singular point with xyz != 0 exists exactly when det((2, t, t), (t, 2, t), (t, t, 2)) =
    2 (t + 1)(t - 2)^2 is 0; one with exactly one coordinate 0 exactly when 4 - t^2 = 0; one
    with two coordinates 0 does not exist. So the curve is singular exactly for t = -1, 2,
    -2. Here the kernel contains (1, 1, 1) for t = -1 and vectors with XYZ != 0 for t = 2.
    In each of these cases there is a singular point with coordinates in F_p: (1, 1, 1) for
    t = -1, (1, 1, 0) for t = -2, and for t = 2 any F_p-point of the conic
    x^2 + y^2 + z^2 = 0, which exists. The function requires that the direct search agrees.
    """
    if p == 2:
        return False
    by_criterion = (t - 2) * (t + 2) * (t + 1) % p != 0
    if by_criterion == quartic_has_singular_point(t, p):
        raise ValueError("the criterion and the search for singular points disagree")
    return by_criterion


def quartic(point, t, p):
    x, y, z = point
    return (pow(x, 4, p) + pow(y, 4, p) + pow(z, 4, p)
            + t * (x * x * y * y + y * y * z * z + z * z * x * x)) % p


def kernel_mod_p(matrix, p):
    """A basis of the kernel of a 3x3 matrix modulo p."""
    rows = [[entry % p for entry in row] for row in matrix]
    pivots = []
    r = 0
    for column in range(3):
        pivot = next((i for i in range(r, 3) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inverse = pow(rows[r][column], p - 2, p)
        rows[r] = [entry * inverse % p for entry in rows[r]]
        for i in range(3):
            if i != r and rows[i][column]:
                factor = rows[i][column]
                rows[i] = [(a - factor * b) % p for a, b in zip(rows[i], rows[r])]
        pivots.append(column)
        r += 1
    basis = []
    for free in (c for c in range(3) if c not in pivots):
        vector = [0, 0, 0]
        vector[free] = 1
        for i, column in enumerate(pivots):
            vector[column] = (-rows[i][free]) % p
        basis.append(vector)
    return basis


def roots_of_binary_quartic(u, v, t, p):
    """Number of points of the line through u and v on the quartic, over the algebraic closure.

    Returns None when the line meets the curve with multiplicity.
    """
    # q(s) = F(u + s v) as a polynomial in s modulo p, by interpolation at 0..4
    values = [quartic([(a + s * b) % p for a, b in zip(u, v)], t, p) for s in range(5)]
    coefficients = interpolate(values, p)
    leading_at_infinity = quartic(v, t, p)       # the point s = infinity is v itself
    q = trim_mod(coefficients, p)
    count = 0 if leading_at_infinity else 1
    if not q:
        return None
    g = gcd_mod(q, derivative_mod(q, p), p)
    if len(g) > 1:
        return None
    if leading_at_infinity == 0 and len(q) - 1 < 3:
        return None                               # a multiple point at infinity
    return count + len(q) - 1


def interpolate(values, p):
    """Coefficients (low first) of the polynomial of degree < len(values) with these values at 0, 1, ..."""
    size = len(values)
    if p < size:
        raise ValueError("the prime is too small for the interpolation")
    coefficients = [0] * size
    for i, value in enumerate(values):
        numerator = [1]
        denominator = 1
        for j in range(size):
            if j != i:
                numerator = [(a - j * b) % p for a, b in zip([0] + numerator, numerator + [0])]
                denominator = denominator * (i - j) % p
        factor = value * pow(denominator, p - 2, p) % p
        for k, c in enumerate(numerator):
            coefficients[k] = (coefficients[k] + factor * c) % p
    return coefficients


def trim_mod(q, p):
    q = [c % p for c in q]
    while q and q[-1] == 0:
        q.pop()
    return q


def derivative_mod(q, p):
    return trim_mod([i * c for i, c in enumerate(q)][1:], p)


def gcd_mod(a, b, p):
    while b:
        while len(a) >= len(b) and a:
            factor = a[-1] * pow(b[-1], p - 2, p) % p
            shift = len(a) - len(b)
            a = trim_mod([c - factor * (b[i - shift] if 0 <= i - shift < len(b) else 0)
                          for i, c in enumerate(a)], p)
        a, b = b, a
    return a


def fixed_points_on_quartic(matrix, t, p):
    """Geometric fixed points of a projective linear map on the quartic, modulo p.

    Returns None when an eigenvalue of the matrix is not in F_p or a line of fixed points
    meets the curve with multiplicity. A scalar matrix is refused.
    """
    total = 0
    dimension = 0
    for eigenvalue in range(1, p):
        shifted = [[(matrix[i][j] - (eigenvalue if i == j else 0)) % p for j in range(3)]
                   for i in range(3)]
        basis = kernel_mod_p(shifted, p)
        dimension += len(basis)
        if len(basis) == 3:
            raise ValueError("a scalar matrix fixes every point")
        if len(basis) == 1:
            total += 1 if quartic(basis[0], t, p) == 0 else 0
        elif len(basis) == 2:
            on_line = roots_of_binary_quartic(basis[0], basis[1], t, p)
            if on_line is None:
                return None
            total += on_line
    return total if dimension == 3 else None


def check_quartic(t, primes):
    """Count the pairs (rotation s != 1, prime p) with F(s) != 2 - 2 tr(s) modulo p.

    F(s) is the number of fixed points of s on x^4 + y^4 + z^4 + t(x^2y^2 + y^2z^2 + z^2x^2) = 0.
    """
    failures = 0
    for matrix in rotations_of_the_cube():
        tr = matrix[0][0] + matrix[1][1] + matrix[2][2]
        if tr == 3:
            continue
        for p in primes:
            count = fixed_points_on_quartic(matrix, t, p)
            if count is None:
                raise ValueError("the fixed points could not be counted modulo %d" % p)
            if count != 2 - 2 * tr:
                failures += 1
    return failures


REFLECTION = ((0, 1, 0), (1, 0, 0), (0, 0, 1))        # exchanges x and y; determinant -1


def check_reflection_control(t, primes):
    """Control: for a reflection the count is not 2 - 2 tr.

    The reflection preserves the quartic but changes the sign of the form Omega of
    proof.md, Section 9, so its character is -2 tr = -2 and it has 4 fixed points, on the
    line x = y, while 2 - 2 tr = 0.
    """
    return all(quartic_is_invariant(REFLECTION, t)
               and fixed_points_on_quartic(REFLECTION, t, p) == 4 for p in primes)


def cube_summary():
    group = rotations_of_the_cube()

    def compose3(a, b):
        return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3))
                     for i in range(3))

    def inverse3(a):
        return tuple(tuple(a[j][i] for j in range(3)) for i in range(3))

    return analyse("plane quartic", group, compose3, inverse3,
                   lambda a: 2 * (a[0][0] + a[1][1] + a[2][2]), 3)


QUARTIC_CONSTITUENTS = [(3, 2)]          # H^1 is twice the representation on R^3


def main():
    start = time.time()
    ok = True

    for curve in CURVES:
        passed, _ = check_hyperelliptic(curve)
        ok = ok and passed

    passed = check_rejected_map()
    ok = ok and passed
    print("%s  control: x -> 2x is rejected as an automorphism of the first curve"
          % ("PASS" if passed else "FAIL"))
    passed = check_branch_point_control()
    ok = ok and passed
    print("%s  control: for x -> -x the count of fixed points is 2 on the first curve and 1 "
          "with the equation y^2 = x^6 + x, where x = 0 is a branch point (the map does not "
          "preserve that curve)" % ("PASS" if passed else "FAIL"))

    passed, table = check_tau_table()
    ok = ok and passed
    print("%s  tau(2, 2, n) for n = 3..12 equals the table of the paper: %s"
          % ("PASS" if passed else "FAIL", " ".join("%.2f" % value for value in table)))

    summary = cube_summary()
    quartic_ok = (summary["n"] == 24 and summary["sum_chi"] == 0 and summary["rank"] == 9
                  and summary["positive_semidefinite"] and summary["unit_diagonal"]
                  and summary["constituents"] == len(QUARTIC_CONSTITUENTS)
                  and summary["eigenvalues"] == predicted_spectrum(24, 3, QUARTIC_CONSTITUENTS)
                  and summary["eigenvalues"] == [(Fraction(8, 3), 9)]
                  and summary["largest_off_diagonal"] <= Fraction(1, 3))
    ok = ok and quartic_ok
    print("plane quartic x^4 + y^4 + z^4 + t(x^2y^2 + y^2z^2 + z^2x^2) = 0   (g = 3, n = 24)")
    print("  %s  for chi = 2 tr: the sum of chi is 0; A is positive semidefinite of rank 9 with "
          "the single nonzero eigenvalue 8/3; entries off the diagonal are at most 1/3"
          % ("PASS" if quartic_ok else "FAIL"))
    primes = (13, 37, 61)
    passed = (all(quartic_is_invariant(matrix, 3) for matrix in rotations_of_the_cube())
              and all(quartic_is_smooth(3, p) for p in primes))
    ok = ok and passed
    print("  %s  the 24 matrices preserve the equation for t = 3, and the curve is smooth "
          "modulo %s" % ("PASS" if passed else "FAIL", ", ".join(map(str, primes))))
    passed = (not quartic_is_invariant(((2, 0, 0), (0, 1, 0), (0, 0, 1)), 3)
              and not quartic_is_smooth(3, 5) and not quartic_is_smooth(2, 13))
    ok = ok and passed
    print("  %s  control: diag(2, 1, 1) does not preserve the equation; the curve is found "
          "singular for t = 3 modulo 5 and for t = 2 modulo 13" % ("PASS" if passed else "FAIL"))
    failures = check_quartic(3, primes)
    passed = failures == 0
    ok = ok and passed
    print("  %s  chi(s) = 2 - F(s) for the 23 elements s != 1, t = 3, modulo %s"
          % ("PASS" if passed else "FAIL", ", ".join(map(str, primes))))
    passed = check_reflection_control(3, primes)
    ok = ok and passed
    print("  %s  control: the reflection that exchanges x and y has 4 fixed points modulo "
          "each prime, not 2 - 2 tr = 0" % ("PASS" if passed else "FAIL"))

    clebsch = seidel_matrix(at_distance_four)
    passed = is_gram_of_rank_six(clebsch)
    ok = ok and passed
    print("%s  for the 16 even words of length 5, with -1/3 at distance four and 1/3 at "
          "distance two, I + S/3 is positive semidefinite of rank 6: the Gram matrix of 16 "
          "unit vectors in R^6" % ("PASS" if passed else "FAIL"))
    print("        with their negatives, 32 unit vectors with inner products at most 1/3; "
          "hence cos theta(6, 24) <= 1/3 and tau(3, 6, 24) <= 0, while 6 < R_H = 9")
    other = seidel_matrix(with_equal_first_letter)
    passed = not is_gram_of_rank_six(other) and not is_gram_of_rank_six(other, sign=-1)
    ok = ok and passed
    print("%s  control: joining the words with equal first letter gives no such matrix, "
          "with either sign" % ("PASS" if passed else "FAIL"))

    print("time: %.1f s" % (time.time() - start))
    print("RESULT: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
