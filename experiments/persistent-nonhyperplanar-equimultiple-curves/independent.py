#!/usr/bin/env python3
"""Clean-room verifier for two identities behind a resolution obstruction.

Usage: python3 -E -B -O independent.py   (no arguments, standard library only)

Every check is an explicit conditional and none relies on assert, so -O
changes nothing.  Exit status 0 means that all checks and all negative
controls behaved as described below.  Each failure is printed with its label.

(i)  Weighted monomial curve and a p-th power hypersurface.
     Take p in {2, 3}, d in {3, 4}, and pairwise coprime l_1..l_d with
     l_i > d*p and p not dividing l_i.  Put M = prod l_i, a_i = M/l_i and
     b = (d-1)M - sum a_i.  A coin dynamic programme over the a_i shows that:
     b is not a nonnegative combination (a gap); b+1 .. b+min(a) are all
     combinations, so b is the largest gap; and no a_i is a combination of
     the others.  For each nonzero r in [0, p)^d with a.r = 0 (mod p), the
     same table gives beta_r in N^d with a.beta_r = b - a.r/p.
     Put G = -sum_r x^(r + p beta_r) and f = z^p - G.  Expand f(P + h) at
     P = (t^a, t^b) by the binomial theorem.  The coefficient of h^gamma is
     the Hasse derivative D^gamma f(P), a polynomial in t over F_p.  Every
     such coefficient with |gamma| < p is the zero polynomial, and the
     coefficient of h_z^p is 1.  So f has order exactly p at every point of
     the curve with t != 0.
     Controls: deleting any single monomial of G gives order 0; the same
     construction with d = 2 gives order p - 1; adding a redundant weight is
     reported as a non-minimal generating set.

(ii) Intermediate rings of a square-zero extension over F_2.
     A_0 = F_2[x]/(x^2), M = A_0 e_1 + ... + A_0 e_n (n = 1, 2, 3), and
     B = A_0 + M with M*M = 0.  Every F_2-subspace A with
     A_0 + xM <= A <= B is listed, one for each subspace of B/(A_0 + xM).
     The total is matched against the Gaussian binomials.  Each A is tested
     for closure under multiplication, and its maximal ideal m is computed
     intrinsically as the set of nilpotent elements.  Every A is local with
     residue field F_2 and dim m/m^2 = 1 + n.  This includes the subspaces
     that are not spanned by coordinate directions e_j.
     Controls (n = 3): if one cyclic summand has no tail (x e_3 = 0), or if A
     only has to contain x e_1 and x e_2, then some intermediate ring has
     dim m/m^2 != 1 + n.  In the second case some subspaces are not rings.
"""

import collections
import itertools
import math
import sys
import types


class Report:
    """Named pass/fail checks written as plain conditionals (safe under -O)."""

    def __init__(self):
        self.passed = 0
        self.failed = []

    def check(self, condition, label):
        if condition:
            self.passed += 1
            return True
        self.failed.append(label)
        print("  FAIL:", label)
        return False


# =====================================================================
# (i) The curve t -> (t^a, t^b) and the hypersurface z^p - G
# =====================================================================

MAIN_CURVES = [
    (2, (7, 9, 11)),
    (2, (7, 11, 15)),
    (2, (9, 11, 13, 17)),
    (3, (10, 11, 13)),
    (3, (11, 13, 14)),
    (3, (13, 14, 17, 19)),
]
DIMENSION_TWO_CONTROLS = [(2, (5, 7)), (3, (7, 8))]


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def hypotheses_hold(p, degrees):
    """The l_i are pairwise coprime, prime to p, and larger than d*p."""
    d = len(degrees)
    coprime = all(math.gcd(u, v) == 1 for u, v in itertools.combinations(degrees, 2))
    return coprime and all(l > d * p and l % p != 0 for l in degrees)


def coin_table(weights, limit):
    """via[n] for 0 <= n <= limit.  It is the index of the last weight in one
    way of writing n as a nonnegative combination of the weights, -1 for
    n = 0, or None when n has no such representation."""
    via = [None] * (limit + 1)
    via[0] = -1
    for n in range(1, limit + 1):
        for i, w in enumerate(weights):
            if w <= n and via[n - w] is not None:
                via[n] = i
                break
    return via


def representation(via, weights, n):
    """A vector beta in N^d with weights . beta = n read off the table, or None."""
    if not 0 <= n < len(via) or via[n] is None:
        return None
    beta = [0] * len(weights)
    while n > 0:
        i = via[n]
        beta[i] += 1
        n -= weights[i]
    return tuple(beta)


def is_minimal_generating_set(weights):
    """No weight is a nonnegative combination of the other weights."""
    for i, w in enumerate(weights):
        others = weights[:i] + weights[i + 1:]
        if coin_table(others, w)[w] is not None:
            return False
    return True


def kernel_residues(weights, p):
    """All nonzero r in [0, p)^d with weights . r = 0 (mod p)."""
    return [r for r in itertools.product(range(p), repeat=len(weights))
            if any(r) and dot(weights, r) % p == 0]


def build_curve_case(p, degrees):
    """The weights, the gap, the coin table, and the exponents r + p*beta_r of G."""
    d = len(degrees)
    big_m = math.prod(degrees)
    a = tuple(big_m // l for l in degrees)
    b = (d - 1) * big_m - sum(a)
    via = coin_table(a, b + min(a))
    residues = kernel_residues(a, p)
    exponents, missing = [], []
    for r in residues:
        beta = representation(via, a, b - dot(a, r) // p)
        if beta is None:
            missing.append(r)
        else:
            exponents.append(tuple(ri + p * bi for ri, bi in zip(r, beta)))
    return types.SimpleNamespace(d=d, a=a, b=b, via=via, residues=residues,
                                 exponents=exponents, missing=missing)


def hypersurface(g_exponents, d, p):
    """f = z^p - G over F_p with G = -sum_e x^e, as {exponent: coefficient}
    in the variables (x_1, ..., x_d, z)."""
    g = {}
    for e in g_exponents:
        key = tuple(e) + (0,)
        g[key] = (g.get(key, 0) - 1) % p
    f = {(0,) * d + (p,): 1}
    for key, c in g.items():
        f[key] = (f.get(key, 0) - c) % p
    return {key: c for key, c in f.items() if c}


def hasse_expansion_on_curve(f, curve_weights, p, max_order):
    """Expand f(P + h) at P = (t^w_1, ..., t^w_n) by the binomial theorem.

    Returns {gamma: {e: c}} for |gamma| <= max_order.  Here sum_e c*t^e is
    the coefficient of h^gamma, which is the Hasse derivative D^gamma f at P,
    with the binomial coefficients reduced mod p."""
    gammas = [g for g in itertools.product(range(max_order + 1), repeat=len(curve_weights))
              if sum(g) <= max_order]
    expansion = {g: {} for g in gammas}
    for m, c in f.items():
        for g in gammas:
            coefficient = c
            for mi, gi in zip(m, g):
                coefficient = coefficient * math.comb(mi, gi) % p
            if coefficient:
                e = sum(w * (mi - gi) for w, mi, gi in zip(curve_weights, m, g))
                poly = expansion[g]
                poly[e] = (poly.get(e, 0) + coefficient) % p
    return {g: {e: c for e, c in poly.items() if c} for g, poly in expansion.items()}


def order_from_expansion(expansion, max_order):
    """Return (k, everywhere).  k is the least |gamma| <= max_order whose
    coefficient is not identically zero on the curve (None if there is none).
    everywhere is True when one of those coefficients is a single term c*t^e.
    Such a term vanishes at no t != 0, so the order is exactly k at every such
    point."""
    for k in range(max_order + 1):
        nonzero = [poly for g, poly in expansion.items() if sum(g) == k and poly]
        if nonzero:
            return k, any(len(poly) == 1 for poly in nonzero)
    return None, False


def order_on_punctured_curve(f, curve_weights, p, max_order):
    return order_from_expansion(hasse_expansion_on_curve(f, curve_weights, p, max_order), max_order)


def check_main_curve(report, p, degrees):
    tag = f"p={p} l={degrees}"
    case = build_curve_case(p, degrees)
    a, b, d = case.a, case.b, case.d
    report.check(hypotheses_hold(p, degrees), f"{tag}: hypotheses on the l_i")
    report.check(case.via[b] is None, f"{tag}: b={b} is a gap")
    report.check(all(case.via[n] is not None for n in range(b + 1, len(case.via))),
                 f"{tag}: b+1 .. b+min(a) are represented, so b is the largest gap")
    report.check(is_minimal_generating_set(a), f"{tag}: a={a} generates minimally")
    report.check(len(case.residues) == p ** (d - 1) - 1,
                 f"{tag}: {p ** (d - 1) - 1} nonzero residue vectors r")
    report.check(not case.missing, f"{tag}: b - a.r/p represented for every r, missing {case.missing}")
    report.check(all(dot(a, e) == p * b for e in case.exponents),
                 f"{tag}: every monomial of G has curve weight p*b")

    curve = a + (b,)
    expansion = hasse_expansion_on_curve(hypersurface(case.exponents, d, p), curve, p, p)
    report.check(not expansion[(0,) * (d + 1)], f"{tag}: z^p - G vanishes on the curve")
    report.check(all(not poly for g, poly in expansion.items() if 0 < sum(g) < p),
                 f"{tag}: every Hasse derivative of order 1 .. p-1 vanishes on the curve")
    report.check(expansion[(0,) * d + (p,)] == {0: 1}, f"{tag}: coefficient of h_z^p is 1")
    order, everywhere = order_from_expansion(expansion, p)
    order_ok = report.check(order == p and everywhere,
                            f"{tag}: order exactly p at every t != 0 (found {order})")

    # Negative controls.
    detected = 0
    for e in case.exponents:
        rest = [x for x in case.exponents if x != e]
        reduced_order, _ = order_on_punctured_curve(hypersurface(rest, d, p), curve, p, p)
        detected += reduced_order != p
    report.check(len(case.exponents) > 0 and detected == len(case.exponents),
                 f"{tag}: control, deleting any one monomial of G destroys order p")
    report.check(not is_minimal_generating_set(a + (a[0] + a[1],)),
                 f"{tag}: control, the extra weight a_1 + a_2 is reported as redundant")
    print(f"  {tag}: a={a} b={b}; {len(case.exponents)} monomials in G; order {order} at t != 0; "
          f"{detected}/{len(case.exponents)} single deletions detected")
    return len(case.exponents), order_ok


def check_dimension_two_control(report, p, degrees):
    tag = f"p={p} l={degrees} (d=2 control)"
    case = build_curve_case(p, degrees)
    report.check(hypotheses_hold(p, degrees) and len(case.exponents) > 0 and not case.missing,
                 f"{tag}: construction available")
    order, _ = order_on_punctured_curve(hypersurface(case.exponents, case.d, p),
                                        case.a + (case.b,), p, p)
    report.check(order == p - 1, f"{tag}: order drops to p-1 (found {order})")
    print(f"  {tag}: {len(case.exponents)} monomials in G; order {order} at t != 0")


# =====================================================================
# (ii) Intermediate rings  A_0 + xM <= A <= A_0 + M  over F_2
# =====================================================================

def echelon(vectors):
    """Echelon basis over F_2 of bitmask vectors, as {leading bit: row}."""
    rows = {}
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead not in rows:
                rows[lead] = v
                break
            v ^= rows[lead]
    return rows


def in_span(rows, v):
    while v:
        lead = v.bit_length() - 1
        if lead not in rows:
            return False
        v ^= rows[lead]
    return True


def span_elements(basis):
    elements = [0]
    for v in basis:
        elements += [e ^ v for e in elements]
    return elements


def set_bits(v):
    return [i for i in range(v.bit_length()) if v >> i & 1]


class SquareZeroExtension:
    """B = A_0 + M over F_2, with A_0 = F_2[x]/(x^2) and M a direct sum of
    cyclic A_0-modules A_0 e_j.  tails[j-1] is True when the summand is free
    (basis e_j, x e_j) and False when x e_j = 0 (basis e_j).  M*M = 0.
    Elements are bitmasks over the basis 1, x, e_1, [x e_1], e_2, ..."""

    def __init__(self, tails):
        self.names = ["1", "x"]
        for j, tail in enumerate(tails, start=1):
            self.names.append(f"e{j}")
            if tail:
                self.names.append(f"xe{j}")
        self.position = {name: i for i, name in enumerate(self.names)}
        self.dim = len(self.names)
        self.one = self.vector("1")
        self.table = [[self.basis_product(u, v) for v in self.names] for u in self.names]

    def vector(self, *names):
        v = 0
        for name in names:
            v ^= 1 << self.position[name]
        return v

    def basis_product(self, u, v):
        if u == "1":
            return self.vector(v)
        if v == "1":
            return self.vector(u)
        for s, e in ((u, v), (v, u)):
            if s == "x" and e.startswith("e") and "x" + e in self.position:
                return self.vector("x" + e)
        return 0  # x*x, x*(x e_j), x*e_j for a summand without tail, M*M

    def mul(self, u, v):
        out = 0
        for i in set_bits(u):
            row = self.table[i]
            for j in set_bits(v):
                out ^= row[j]
        return out


def all_subspaces(q):
    """Every subspace of F_2^q as a frozenset of bitmasks.  Each one is
    reached from {0} by adding one vector at a time."""
    zero = frozenset([0])
    found = {zero}
    frontier = [zero]
    while frontier:
        grown_spaces = []
        for space in frontier:
            for v in range(1, 1 << q):
                if v not in space:
                    grown = space | {s ^ v for s in space}
                    if grown not in found:
                        found.add(grown)
                        grown_spaces.append(grown)
        frontier = grown_spaces
    return list(found)


def gaussian_subspace_count(q):
    """Number of subspaces of F_2^q, summed from the Gaussian binomials."""
    total = 0
    for k in range(q + 1):
        numerator = denominator = 1
        for i in range(k):
            numerator *= 2 ** (q - i) - 1
            denominator *= 2 ** (i + 1) - 1
        total += numerator // denominator
    return total


def is_subalgebra(algebra, rows):
    basis = list(rows.values())
    return in_span(rows, algebra.one) and all(
        in_span(rows, algebra.mul(u, v)) for u in basis for v in basis)


def power_kind(algebra, a, limit):
    power = a
    for _ in range(limit):
        if power == 0:
            return "nilpotent"
        if power == algebra.one:
            return "unit"
        power = algebra.mul(power, a)
    return "neither"


def cotangent_dimension(algebra, rows):
    """dim m/m^2 for the subalgebra spanned by rows.  m is the set of its
    nilpotent elements, and m^2 is spanned by the products of pairs from m.
    Returns None unless the subalgebra is local with residue field F_2, that
    is: every element is nilpotent or a unit, and the nilpotents form an
    ideal of codimension one."""
    basis = list(rows.values())
    elements = span_elements(basis)
    nilpotents = []
    for a in elements:
        kind = power_kind(algebra, a, len(elements) + 1)
        if kind == "neither":
            return None
        if kind == "nilpotent":
            nilpotents.append(a)
    m_rows = echelon(nilpotents)
    m_basis = list(m_rows.values())
    if len(nilpotents) != 2 ** len(m_basis) or len(m_basis) != len(basis) - 1:
        return None
    if not all(in_span(m_rows, algebra.mul(u, v)) for u in basis for v in m_basis):
        return None
    m_squared = echelon([algebra.mul(u, v) for u in m_basis for v in m_basis])
    return len(m_basis) - len(m_squared)


Intermediate = collections.namedtuple("Intermediate", "space coordinate closed cotangent")


def lift(w, complement):
    v = 0
    for i, c in enumerate(complement):
        if w >> i & 1:
            v ^= c
    return v


def survey_intermediates(algebra, floor):
    """One record for each subspace A with span(floor) <= A <= B.  The
    quotient B/span(floor) gets the standard basis vectors outside the floor
    as coordinates.  'coordinate' says that A/floor is spanned by coordinate
    vectors."""
    floor_rows = echelon(floor)
    spanned = dict(floor_rows)
    complement = []
    for i in range(algebra.dim):
        if not in_span(spanned, 1 << i):
            complement.append(1 << i)
            spanned = echelon(list(spanned.values()) + [1 << i])
    records = []
    for space in all_subspaces(len(complement)):
        rows = echelon(list(floor_rows.values()) + [lift(w, complement) for w in space])
        axis_vectors = [w for w in space if w and w & (w - 1) == 0]
        coordinate = len(echelon(axis_vectors)) == len(echelon(space))
        closed = is_subalgebra(algebra, rows)
        cotangent = cotangent_dimension(algebra, rows) if closed else None
        records.append(Intermediate(space, coordinate, closed, cotangent))
    return complement, records


def floor_vectors(algebra, tail_count):
    """Basis of A_0 + span(x e_1, ..., x e_tail_count)."""
    names = ["1", "x"] + [f"xe{j}" for j in range(1, tail_count + 1)]
    return [algebra.vector(name) for name in names]


def cotangent_counts(records):
    counts = collections.Counter(r.cotangent for r in records if r.closed)
    ordered = sorted(counts.items(), key=lambda kv: (kv[0] is None, kv[0] or 0))
    return "{" + ", ".join(f"{value}: {count}" for value, count in ordered) + "}"


def check_free_module(report, n):
    tag = f"M = A_0^{n}"
    algebra = SquareZeroExtension([True] * n)
    complement, records = survey_intermediates(algebra, floor_vectors(algebra, n))
    mixed = [r for r in records if not r.coordinate]
    report.check(len(complement) == n, f"{tag}: dim M/xM = {n}")
    report.check(len(records) == gaussian_subspace_count(n),
                 f"{tag}: all {gaussian_subspace_count(n)} subspaces of M/xM listed")
    report.check(all(r.closed for r in records), f"{tag}: every intermediate subspace is a subring")
    report.check(all(r.cotangent == 1 + n for r in records),
                 f"{tag}: dim m/m^2 = 1 + {n} for every intermediate ring")
    report.check(len(mixed) == len(records) - 2 ** n,
                 f"{tag}: {len(records) - 2 ** n} intermediates not spanned by coordinate directions")
    if n >= 2:
        report.check(len(mixed) > 0 and all(r.cotangent == 1 + n for r in mixed),
                     f"{tag}: noncoordinate intermediates exist and have dim m/m^2 = 1 + {n}")
    print(f"  {tag}: {len(records)} intermediate rings ({len(mixed)} noncoordinate); "
          f"dim m/m^2 counts {cotangent_counts(records)}")
    return len(records)


def check_missing_tail_controls(report, n):
    expected = 1 + n

    # The last cyclic summand of M has no tail: x e_n = 0.
    algebra = SquareZeroExtension([True] * (n - 1) + [False])
    _, records = survey_intermediates(algebra, floor_vectors(algebra, n - 1))
    tag = f"control, x e_{n} = 0 in M"
    report.check(len(records) == gaussian_subspace_count(n), f"{tag}: all subspaces listed")
    report.check(all(r.closed and r.cotangent is not None for r in records),
                 f"{tag}: every intermediate is a local ring")
    report.check(any(r.cotangent != expected for r in records),
                 f"{tag}: some dim m/m^2 differs from 1 + {n}")
    print(f"  {tag}: {len(records)} intermediate rings; dim m/m^2 counts {cotangent_counts(records)}")

    # M is free, but A only has to contain x e_1 .. x e_(n-1).
    algebra = SquareZeroExtension([True] * n)
    _, records = survey_intermediates(algebra, floor_vectors(algebra, n - 1))
    rings = [r for r in records if r.closed]
    tag = f"control, A need not contain x e_{n}"
    report.check(len(records) == gaussian_subspace_count(n + 1), f"{tag}: all subspaces listed")
    report.check(0 < len(rings) < len(records), f"{tag}: some subspaces are not rings")
    report.check(all(r.cotangent is not None for r in rings), f"{tag}: every ring found is local")
    report.check(any(r.cotangent != expected for r in rings),
                 f"{tag}: some dim m/m^2 differs from 1 + {n}")
    print(f"  {tag}: {len(records)} subspaces, {len(rings)} rings; "
          f"dim m/m^2 counts {cotangent_counts(records)}")


# =====================================================================

def main():
    report = Report()

    print("(i) order of z^p - G along t -> (t^a, t^b), t != 0")
    curves_ok = 0
    monomials = 0
    for p, degrees in MAIN_CURVES:
        count, ok = check_main_curve(report, p, degrees)
        monomials += count
        curves_ok += ok
    for p, degrees in DIMENSION_TWO_CONTROLS:
        check_dimension_two_control(report, p, degrees)

    print("(ii) cotangent spaces of rings A_0 + xM <= A <= A_0 + M over F_2")
    rings = sum(check_free_module(report, n) for n in (1, 2, 3))
    check_missing_tail_controls(report, 3)

    print("Summary")
    print(f"  (i)  {curves_ok}/{len(MAIN_CURVES)} curves (p = 2, 3; d = 3, 4) with order exactly p "
          f"at t != 0; {monomials} monomials of G built from coin representations")
    print(f"  (ii) {rings} intermediate rings over A_0^n (n = 1, 2, 3) checked for dim m/m^2 = 1 + n")
    print(f"  checks passed: {report.passed}, failed: {len(report.failed)}")
    print("RESULT:", "FAIL" if report.failed else "PASS")
    return 1 if report.failed else 0


if __name__ == "__main__":
    sys.exit(main())
