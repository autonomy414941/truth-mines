"""Check the certificate of root_smith_six.py (standard library only).

The script rebuilds the 156 classes of graphs on six vertices, the monotonicity conditions
and the Euler characteristic conditions of the listed groups from their generators, checks
every homology clause by linear algebra, and then searches the whole system: it must have no
solution. It also tests the numbers that the README states: 50 different groups, 39 equations,
11 congruences, 2 homology clauses, and 2 solutions when the homology clauses are left out.

A homology clause names a group P of order a power of p, a size k, classes "inside" and
classes "outside". It says: if every class of "inside" is a face and no class of "outside"
is, then the fixed complex of P has reduced homology modulo p. The check finds a cycle on
the sets of k orbits whose union lies in a class of "inside" that is no combination of the
boundaries of the sets of k + 1 orbits whose union lies in no class of "outside".

Usage: verify_root_smith_six.py [CERTIFICATE.json]
"""
import json
import os
import sys

import finite_system
import mod_p_homology
import permutation_groups as groups
import root_smith_six as six


def clause_holds(classes, prime, size, inside, outside):
    orbits = (len(classes) - 1).bit_length()
    by_size = {size: [], size + 1: []}
    for subset in range(len(classes)):
        weight = bin(subset).count("1")
        if weight == size and classes[subset] in inside:
            by_size[size].append(subset)
        if weight == size + 1 and classes[subset] not in outside:
            by_size[size + 1].append(subset)
    if orbits < size:
        return False
    image = mod_p_homology.span_of_boundaries(by_size[size + 1], prime)
    return any(not image.contains(cycle) for cycle in mod_p_homology.cycles(by_size[size], prime))


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "root-smith-six.json")
    certificate = json.load(open(path))
    if certificate["n"] != six.N:
        raise SystemExit("the certificate is not for six vertices")
    class_of, representatives = six.class_table()
    if len(representatives) != 156:
        raise SystemExit("the number of classes is not 156")
    implications = six.monotone_pairs(class_of, representatives)
    fixed = {class_of[0]: 1, class_of[(1 << len(six.PAIRS)) - 1]: 0}
    equalities, congruences, lattice = [], [], []
    elements = set()
    for entry in certificate["groups"]:
        generators = [groups.perm_of(g) for g in entry["generators"]]
        elements.add(frozenset(groups.closure(generators, six.N, 1000)))
        classes = six.union_classes(six.orbit_masks(generators), class_of)
        lattice.append((generators, classes))
        equation = six.euler_equation(classes)
        for rule in entry["rules"]:
            modulus = groups.rule_modulus(generators, rule, six.N)
            if modulus == 0:
                equalities.append(equation)
            else:
                congruences.append((equation, modulus))
    clauses = []
    for record in certificate["homology"]:
        if type(record["group"]) is not int or not 0 <= record["group"] < len(lattice):
            raise SystemExit("a homology clause names no listed group")
        generators, classes = lattice[record["group"]]
        prime = record["prime"]
        order = len(groups.closure(generators, six.N, 1000))
        if prime < 2 or any(prime % d == 0 for d in range(2, prime)) or order == 1 \
                or not groups.is_power(order, prime):
            raise SystemExit("a homology clause names a group that is no p-group")
        if not clause_holds(classes, prime, record["size"], set(record["inside"]),
                            set(record["outside"])):
            raise SystemExit("a homology clause does not hold")
        clauses.append([(c, 0) for c in record["inside"]] + [(c, 1) for c in record["outside"]])
    without = finite_system.System(implications, equalities, congruences, fixed).solutions(2000)
    solution = finite_system.solve(implications, equalities, congruences, fixed, clauses)
    print(f"classes {len(representatives)}, inclusions {len(implications)}, groups "
          f"{len(certificate['groups'])}, equations {len(equalities)}, congruences "
          f"{len(congruences)}, homology clauses {len(clauses)}")
    print(f"solutions without the homology clauses: {len(without)}"
          + (" or more" if len(without) == 2000 else ""))
    found = (len(implications), len(certificate["groups"]), len(elements), len(equalities),
             len(congruences), len(clauses), len(without))
    if found != (571, 50, 50, 39, 11, 2, 2):
        raise SystemExit(f"the numbers {found} are not those that the README states")
    if solution is not None:
        raise SystemExit("the system has a solution")
    print("solutions with the homology clauses: 0")
    print("OK: no nonevasive nontrivial graph complex on six vertices passes these conditions")


if __name__ == "__main__":
    main()
