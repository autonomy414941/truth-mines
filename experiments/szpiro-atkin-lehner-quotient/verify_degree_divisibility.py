"""Check the Atkin-Lehner refinement of the modular degree bound on X_0(N).

For every rational newform f of level N in the range, the program computes

* the modular degree delta of the optimal elliptic curve attached to f, as
  the square root of the index of L_f + L_f^perp in L = H_1(X_0(N), Z);
* the group W_f of Atkin-Lehner involutions that fix f, and the sublattice of
  L fixed by W_f, whose rank is twice the genus g' of X_0(N)/W_f;
* for primes p not dividing N, the integer r_p = product of a_p(f) - a_p(g)
  over the Hecke eigen-systems g other than f that occur in the forms fixed
  by W_f, counted with multiplicity;
* the product of a_p(f) - a_p(g) over the same systems g, each taken at the
  first prime p where g differs from f.

It then checks the consequences of Theorem 1 of proof.md that the height
bound uses:

    delta divides |W_f| * r_p   whenever r_p is not zero,
    delta divides |W_f| * (the product at the first separating primes),

together with the count |W_f| (g' - 1) <= g - 1 used to bound the number of
factors.  Controls: the same divisibilities without the factor |W_f|, and
with half of it, must fail somewhere in the range.

The modular degrees and the systems are compared with an outside table,
optimal_curve_degrees.txt (from Cremona's ecdata): each curve of the table must
have the point counts of exactly one system, and the same degree.  For genus
at least 2 the program checks that no Atkin-Lehner involution other than 1
acts as the identity on homology.

It also checks the variant of Remark 3.2: with W the whole Atkin-Lehner group
and the product taken only over the systems that occur in the forms on which
W acts with the same signs as on f,

    delta divides |W| * (the product at the first separating primes),

with the same two controls.

The option --large adds thirteen levels between 102 and 210 with three or
four prime factors (about four minutes more).
"""

import os
import sys
import time
from fractions import Fraction
from math import gcd, isqrt

from modular_symbols import (
    CuspidalSymbols,
    apply,
    combine,
    determinant,
    exact_prime_powers,
    genus_formula,
    integer_kernel,
    is_prime,
    kernel_of_all,
    minus_scalar,
    multiply,
    rational_newforms,
    rational_nullspace,
    saturation,
)

LEVELS = range(11, 101)
LARGE_LEVELS = (102, 105, 110, 114, 130, 138, 154, 170, 182, 186, 190, 195, 210)
SPLITTING_PRIMES = [p for p in range(2, 30) if is_prime(p)]
TABLE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "optimal_curve_degrees.txt")


def independent_columns(rows):
    chosen = []
    for j in range(len(rows[0])):
        trial = chosen + [j]
        columns = [[row[k] for row in rows] for k in trial]
        if len(rational_nullspace(columns, len(rows))) == len(rows) - len(trial):
            chosen = trial
        if len(chosen) == len(rows):
            break
    return chosen


class Restriction:
    """Determinants of operators on the span of a basis that they preserve."""

    def __init__(self, basis):
        self.basis = basis
        if basis:
            self.columns = independent_columns(basis)
            self.volume = determinant([[row[k] for k in self.columns] for row in basis])

    def determinant(self, operator):
        if not self.basis:
            return Fraction(1)
        images = [apply(operator, row) for row in self.basis]
        return determinant([[row[k] for k in self.columns] for row in images]) / self.volume


def other_systems_lattice(lattice, hecke, system):
    """Saturated lattice spanned by the eigen-systems other than the given one."""
    size = len(lattice[0])
    vectors = []
    for p, a in system.items():
        shifted = minus_scalar(hecke[p], a)
        vectors.extend(apply(shifted, row) for row in lattice)
    vectors = [v for v in vectors if any(v)]
    return saturation(vectors, size) if vectors else []


def modular_degree(symbols, hecke, system, eigen_lattice):
    complement = other_systems_lattice(
        [[int(i == j) for j in range(symbols.rank)] for i in range(symbols.rank)], hecke, system
    )
    if len(complement) != symbols.rank - 2:
        raise ValueError("the complement of the eigen-lattice has the wrong rank")
    index = abs(determinant(eigen_lattice + complement))
    if index.denominator != 1 or isqrt(int(index)) ** 2 != int(index):
        raise ValueError("the index is not a perfect square")
    return isqrt(int(index))


def difference_products(lattice, hecke, system):
    """For each p, |product of a_p(f) - a_p(g)| over the other systems g in a Hecke stable lattice."""
    others = other_systems_lattice(lattice, hecke, system)
    if len(others) != len(lattice) - 2:
        raise ValueError("the eigen-lattice is not a rank 2 summand")
    restriction = Restriction(others)
    products = {}
    for p in hecke:
        value = restriction.determinant(minus_scalar(hecke[p], system[p]))
        if value.denominator != 1 or value < 0 or isqrt(int(value)) ** 2 != int(value):
            raise ValueError("the determinant is not the square of an integer")
        products[p] = isqrt(int(value))
    return products


def first_difference_product(lattice, hecke, system):
    """Product over the other systems g of |a_p(f) - a_p(g)| at the first p where g differs from f.

    Returns the product and the rank of the part that agrees with f at every prime used.
    """
    size = len(lattice[0])
    current = other_systems_lattice(lattice, hecke, system)
    product = 1
    for p in sorted(hecke):
        if not current:
            break
        shifted = minus_scalar(hecke[p], system[p])
        images = [apply(shifted, row) for row in current]
        moved = [vector for vector in images if any(vector)]
        if not moved:
            continue
        value = Restriction(saturation(moved, size)).determinant(shifted)
        if value.denominator != 1 or value <= 0 or isqrt(int(value)) ** 2 != int(value):
            raise ValueError("the determinant is not the square of a positive integer")
        product *= isqrt(int(value))
        constraints = [[images[i][j] for i in range(len(current))] for j in range(size)]
        current = [combine(y, current) for y in integer_kernel(constraints, len(current))]
    return product, len(current)


def sign_character(symbols, eigen_lattice):
    """The involutions w_q for the exact prime powers q of the level, each with its sign on the eigen-lattice."""
    signed = []
    for q in exact_prime_powers(symbols.level):
        w = symbols.atkin_lehner(q)
        image = apply(w, eigen_lattice[0])
        if image == eigen_lattice[0]:
            signed.append((w, 1))
        elif image == [-x for x in eigen_lattice[0]]:
            signed.append((w, -1))
        else:
            raise ValueError("the newform is not an Atkin-Lehner eigenvector")
    return signed


def fixing_group(symbols, eigen_lattice):
    """Generators of the Atkin-Lehner involutions that fix the eigen-lattice."""
    signed = sign_character(symbols, eigen_lattice)
    plus = [w for w, sign in signed if sign == 1]
    minus = [w for w, sign in signed if sign == -1]
    return plus + [multiply(minus[0], w) for w in minus[1:]]


def analyse(level):
    symbols = CuspidalSymbols(level)
    genus, cusps = genus_formula(level)
    if symbols.rank != 2 * genus or symbols.cusp_count != cusps:
        raise ValueError("rank or cusp count disagrees with the genus formula")
    hecke = {p: symbols.hecke(p) for p in SPLITTING_PRIMES if level % p}
    size = symbols.rank
    identity = [[int(i == j) for j in range(size)] for i in range(size)]
    involutions = [symbols.atkin_lehner(q) for q in exact_prime_powers(level)]
    operators_behave = (
        all(multiply(w, w) == identity for w in involutions)
        and all(multiply(u, w) == multiply(w, u) for u in involutions for w in involutions)
        and all(multiply(w, t) == multiply(t, w) for w in involutions for t in hecke.values())
    )
    products = [identity]
    for w in involutions:
        products += [multiply(u, w) for u in products]
    trivial_elements = sum(1 for u in products[1:] if u == identity)
    results = []
    for system, eigen_lattice in rational_newforms(symbols, hecke):
        degree = modular_degree(symbols, hecke, system, eigen_lattice)
        generators = fixing_group(symbols, eigen_lattice)
        order = 2 ** len(generators)
        fixed = kernel_of_all([minus_scalar(w, 1) for w in generators], size) if generators else identity
        quotient_genus = len(fixed) // 2
        refined = full = 0
        for value in difference_products(fixed, hecke, system).values():
            refined = gcd(refined, value)
        for value in difference_products(identity, hecke, system).values():
            full = gcd(full, value)
        first, agreeing_rank = first_difference_product(fixed, hecke, system)
        signed = sign_character(symbols, eigen_lattice)
        same_signs = kernel_of_all([minus_scalar(w, sign) for w, sign in signed], size)
        sign_first, sign_agreeing_rank = first_difference_product(same_signs, hecke, system)
        results.append({
            "level": level, "system": system, "genus": genus, "degree": degree,
            "order": order, "quotient_genus": quotient_genus, "refined": refined, "full": full,
            "first": first, "agreeing_rank": agreeing_rank, "operators_behave": operators_behave,
            "full_order": 2 ** len(signed), "sign_genus": len(same_signs) // 2,
            "trivial_elements": trivial_elements,
            "sign_first": sign_first, "sign_agreeing_rank": sign_agreeing_rank,
        })
    return results


def read_table(path):
    """Rows (conductor, class, [a1, a2, a3, a4, a6], degree) of the table of curves."""
    rows = []
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            if line.strip() and not line.startswith("#"):
                parts = line.split()
                rows.append((int(parts[0]), parts[1], [int(x) for x in parts[2:7]], int(parts[7])))
    return rows


def weierstrass(coefficients):
    a1, a2, a3, a4, a6 = coefficients
    return lambda x, y, p: (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % p


def count_points(equation, p):
    return 1 + sum(1 for x in range(p) for y in range(p) if equation(x, y, p) == 0)


def compare_with_table(curves, table):
    """Match each table curve with the systems that have its point counts; return the pairs and the control."""
    pairs, shifted_matches = [], 0
    for level, name, coefficients, degree in table:
        equation = weierstrass(coefficients)
        counted = {p: p + 1 - count_points(equation, p) for p in SPLITTING_PRIMES if level % p}
        shifted = dict(counted)
        shifted[min(shifted)] += 1
        here = [c for c in curves if c["level"] == level]
        pairs.append((level, name, degree, [c for c in here if c["system"] == counted]))
        shifted_matches += sum(1 for c in here if c["system"] == shifted)
    return pairs, shifted_matches


def main():
    start = time.time()
    ok = True
    levels = list(LEVELS) + (list(LARGE_LEVELS) if "--large" in sys.argv[1:] else [])
    curves = []
    for level in levels:
        curves.extend(analyse(level))
    print("level  a_2 a_3 a_5 a_7   g  g'  |W_f|  degree  |W_f|*gcd r_p  gcd without W_f")
    for c in curves:
        eigen = " ".join("%3s" % c["system"].get(p, ".") for p in (2, 3, 5, 7))
        print("%5d  %s  %2d  %2d  %5d  %6d  %13d  %15d" % (
            c["level"], eigen, c["genus"], c["quotient_genus"], c["order"], c["degree"],
            c["order"] * c["refined"], c["full"]))

    nonzero = [c for c in curves if c["refined"]]
    divides = all((c["order"] * c["refined"]) % c["degree"] == 0 for c in nonzero)
    print("curves found: %d, with a non-zero product at some prime: %d" % (len(curves), len(nonzero)))
    print("delta divides |W_f| * gcd_p r_p for every curve: %s" % ("PASS" if divides and len(nonzero) == len(curves) else "FAIL"))
    ok &= divides and len(nonzero) == len(curves) and len(curves) >= 50

    behave = all(c["operators_behave"] for c in curves)
    print("on homology the Atkin-Lehner operators square to the identity and commute with each other and with every T_p: %s" % ("PASS" if behave else "FAIL"))
    ok &= behave
    high = [c for c in curves if c["genus"] >= 2]
    faithful = all(c["trivial_elements"] == 0 for c in high)
    genus_one = sorted({c["level"] for c in curves if c["genus"] == 1 and c["trivial_elements"]})
    print("for genus >= 2 no Atkin-Lehner involution other than 1 acts as the identity on homology (%d curves): %s" % (
        len(high), "PASS" if faithful and high else "FAIL"))
    print("for genus 1 some involution acts as the identity on homology (a translation) at the levels %s" % (
        " ".join(str(level) for level in genus_one) or "-"))
    ok &= faithful and bool(high)

    separated = all(c["agreeing_rank"] == 0 for c in curves)
    first_divides = all((c["order"] * c["first"]) % c["degree"] == 0 for c in curves)
    print("delta divides |W_f| * (product of the differences at the first prime that separates each system): %s" % ("PASS" if separated and first_divides else "FAIL"))
    ok &= separated and first_divides
    first_without = [c for c in curves if c["first"] % c["degree"]]
    print("control: the same product without the factor |W_f| fails for %d curves: %s" % (len(first_without), "PASS" if first_without else "FAIL"))
    ok &= bool(first_without)

    sign_divides = all(
        c["sign_agreeing_rank"] == 0 and (c["full_order"] * c["sign_first"]) % c["degree"] == 0 for c in curves
    )
    print("delta divides |W| * (the same product over the systems in the forms on which W acts with the signs of f): %s" % (
        "PASS" if sign_divides else "FAIL"))
    ok &= sign_divides
    sign_without = [c for c in curves if c["sign_first"] % c["degree"]]
    sign_half = [c for c in curves if (c["full_order"] // 2 * c["sign_first"]) % c["degree"]]
    print("control: without the factor |W| this fails for %d curves, and with |W|/2 for %d curves: %s" % (
        len(sign_without), len(sign_half), "PASS" if sign_without and sign_half else "FAIL"))
    ok &= bool(sign_without) and bool(sign_half)
    sign_smaller = [c for c in curves if c["full_order"] * c["sign_first"] < c["order"] * c["first"]]
    sign_larger = [c for c in curves if c["full_order"] * c["sign_first"] > c["order"] * c["first"]]
    sign_exact = [c for c in curves if c["full_order"] * c["sign_first"] == c["degree"]]
    print("the bound with the signs is smaller than the bound with W_f for %d curves, larger for %d, and equals the degree for %d" % (
        len(sign_smaller), len(sign_larger), len(sign_exact)))
    sign_count = all(c["sign_genus"] <= c["quotient_genus"] for c in curves)
    print("the forms with the signs of f have dimension at most g' for every curve: %s" % ("PASS" if sign_count else "FAIL"))
    ok &= sign_count

    hurwitz = all(c["order"] * (c["quotient_genus"] - 1) <= c["genus"] - 1 for c in curves)
    print("|W_f| (g' - 1) <= g - 1 for every curve: %s" % ("PASS" if hurwitz else "FAIL"))
    ok &= hurwitz

    full_divides = all(c["full"] % c["degree"] == 0 for c in curves if c["full"])
    print("delta divides the product over all systems of X_0(N) (the bound without W_f): %s" % ("PASS" if full_divides else "FAIL"))
    ok &= full_divides

    sharper = [c for c in curves if c["full"] and c["order"] * c["refined"] < c["full"]]
    weaker = [c for c in curves if c["full"] and c["order"] * c["refined"] > c["full"]]
    equal_degree = [c for c in curves if c["order"] * c["refined"] == c["degree"]]
    print("the refined bound is smaller than the unrefined one for %d curves, larger for %d, and equals the degree for %d curves" % (
        len(sharper), len(weaker), len(equal_degree)))
    ok &= len(sharper) >= 10 and len(equal_degree) >= 10

    no_factor = [c for c in curves if c["refined"] % c["degree"]]
    print("control: without the factor |W_f| the divisibility fails for %d curves, first at level %s: %s" % (
        len(no_factor), no_factor[0]["level"] if no_factor else "-", "PASS" if no_factor else "FAIL"))
    ok &= bool(no_factor)
    half_factor = [c for c in curves if c["order"] > 1 and (c["order"] // 2 * c["refined"]) % c["degree"]]
    print("control: with |W_f|/2 in place of |W_f| it fails for %d curves, first at level %s: %s" % (
        len(half_factor), half_factor[0]["level"] if half_factor else "-", "PASS" if half_factor else "FAIL"))
    ok &= bool(half_factor)

    table = [row for row in read_table(TABLE) if row[0] in levels]
    pairs, shifted_matches = compare_with_table(curves, table)
    matched = [id(c) for _, _, _, found in pairs for c in found]
    bijection = (
        all(len(found) == 1 for _, _, _, found in pairs)
        and len(set(matched)) == len(curves) == len(table)
    )
    print("table of curves: %d classes at these levels; each has the point counts of exactly one system at the primes below 30 not dividing N, and every system is met: %s" % (
        len(table), "PASS" if bijection else "FAIL"))
    ok &= bijection
    same_degree = bijection and all(found[0]["degree"] == degree for _, _, degree, found in pairs)
    print("the computed modular degree equals the degree in the table for every curve: %s" % ("PASS" if same_degree else "FAIL"))
    ok &= same_degree
    print("control: after adding 1 to a_p at the least good prime, %d table curves match a system: %s" % (
        shifted_matches, "PASS" if shifted_matches == 0 else "FAIL"))
    ok &= shifted_matches == 0
    doubled = sum(1 for _, _, degree, found in pairs if len(found) == 1 and found[0]["degree"] == 2 * degree)
    print("control: the computed degree equals twice the table degree for %d curves: %s" % (doubled, "PASS" if doubled == 0 else "FAIL"))
    ok &= doubled == 0

    print("time: %.1f s" % (time.time() - start))
    print("RESULT: %s" % ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
