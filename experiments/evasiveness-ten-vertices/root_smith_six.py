"""Six vertices: the fixed complexes of the whole complex alone refute nonevasiveness.

Variables: x_c in {0, 1} for the 156 isomorphism classes c of graphs on six vertices
(x_c = 1 when the graphs of the class are faces). Conditions:

  * the empty graph is a face, the complete graph is not, and x is monotone;
  * for every group of the list to which a fixed-point rule applies, the Euler
    characteristic of the fixed complex is 1 (or 1 modulo q);
  * for every group P of order a power of a prime p, the fixed complex has no reduced
    homology modulo p (Smith).

The script adds the third kind of condition as clauses, one for every violated test of the
current solution, until no solution is left. It writes the groups and the clauses to OUTPUT.

Usage: root_smith_six.py SUBGROUPS.jsonl OUTPUT.json
"""
import itertools
import json
import sys

import finite_system
import mod_p_homology
import permutation_groups as groups

N = 6
PAIRS = list(itertools.combinations(range(N), 2))
BIT = {pair: 1 << i for i, pair in enumerate(PAIRS)}


def image(mask, permutation):
    result = 0
    for (a, b), bit in BIT.items():
        if mask & bit:
            c, d = permutation[a], permutation[b]
            result |= BIT[(c, d) if c < d else (d, c)]
    return result


def class_table():
    """(class of every edge mask, representative mask of every class). The classes are
    numbered in increasing order of their smallest mask."""
    swap = (1, 0, 2, 3, 4, 5)
    rotate = (1, 2, 3, 4, 5, 0)
    class_of = [None] * (1 << len(PAIRS))
    representatives = []
    for start in range(1 << len(PAIRS)):
        if class_of[start] is not None:
            continue
        ident = len(representatives)
        representatives.append(start)
        class_of[start] = ident
        stack = [start]
        while stack:
            mask = stack.pop()
            for permutation in (swap, rotate):
                other = image(mask, permutation)
                if class_of[other] is None:
                    class_of[other] = ident
                    stack.append(other)
    return class_of, representatives


def monotone_pairs(class_of, representatives):
    """Pairs (a, b) of classes with x_a <= x_b: b is a with one edge removed."""
    result = set()
    for ident, mask in enumerate(representatives):
        for bit in BIT.values():
            if mask & bit:
                result.add((ident, class_of[mask ^ bit]))
    return sorted(result)


def orbit_masks(generators):
    return [sum(BIT[pair] for pair in orbit) for orbit in groups.pair_orbits(generators, N)]


def union_classes(masks, class_of):
    """The class of the union of every set of orbits (index: bit set of orbits)."""
    union = [0] * (1 << len(masks))
    for subset in range(1, 1 << len(masks)):
        low = subset & -subset
        union[subset] = union[subset ^ low] | masks[low.bit_length() - 1]
    return [class_of[mask] for mask in union]


def euler_equation(classes):
    """The sum over all sets U of orbits of (-1)^|U| x(union of U), as (class, coefficient)."""
    coefficient = {}
    for subset, ident in enumerate(classes):
        sign = -1 if bin(subset).count("1") % 2 else 1
        coefficient[ident] = coefficient.get(ident, 0) + sign
    return sorted((c, v) for c, v in coefficient.items() if v)


def prime_of(order):
    """The prime p when order = p^k with k >= 1, otherwise 0."""
    for p in range(2, order + 1):
        if order % p == 0:
            return p if groups.is_power(order, p) else 0
    return 0


def main():
    source, target = sys.argv[1], sys.argv[2]
    class_of, representatives = class_table()
    implications = monotone_pairs(class_of, representatives)
    fixed = {class_of[0]: 1, class_of[(1 << len(PAIRS)) - 1]: 0}
    entries, equalities, congruences, tests = [], [], [], []
    for line in open(source):
        record = json.loads(line)
        rules = groups.rules_of(record)
        prime = prime_of(record["order"])
        if not rules and not prime:
            continue
        generators = [tuple(g) for g in record["gens"]]
        for rule in rules:
            generators += groups.rule_generators(rule)
        classes = union_classes(orbit_masks(generators), class_of)
        equation = euler_equation(classes)
        for rule in rules:
            modulus = groups.rule_modulus(generators, rule, N)
            if modulus == 0:
                equalities.append(equation)
            else:
                congruences.append((equation, modulus))
        if prime:
            if len(groups.closure(generators, N, 1000)) != record["order"]:
                raise ValueError("the order of a group of prime power order is wrong")
            tests.append((len(entries), prime, classes))
        entries.append({"generators": [groups.perm_text(g) for g in generators], "rules": rules})
    clauses, records, rounds = [], [], 0
    while True:
        rounds += 1
        solution = finite_system.solve(implications, equalities, congruences, fixed, clauses)
        if solution is None:
            break
        added = 0
        for index, prime, classes in tests:
            vertices = (len(classes) - 1).bit_length()
            found = mod_p_homology.nonbounding_cycle(
                vertices, lambda subset: solution[classes[subset]] == 1, prime)
            if found is None:
                continue
            size, cycle = found
            inside = sorted({classes[subset] for subset in cycle})
            outside = sorted({classes[subset] for subset in range(len(classes))
                              if bin(subset).count("1") == size + 1
                              and solution[classes[subset]] == 0})
            record = {"group": index, "prime": prime, "size": size, "inside": inside,
                      "outside": outside}
            if record in records:
                raise RuntimeError("a clause did not exclude its solution")
            records.append(record)
            clauses.append([(c, 0) for c in inside] + [(c, 1) for c in outside])
            added += 1
        print(f"round {rounds}: solution with {sum(solution.values())} classes inside, "
              f"{added} new clauses", flush=True)
        if added == 0:
            raise RuntimeError("a solution passes every test")
    with open(target, "w") as handle:
        json.dump({"n": N, "groups": entries, "homology": records}, handle, indent=1)
    print(f"classes {len(representatives)}, groups {len(entries)}, equations {len(equalities)}, "
          f"congruences {len(congruences)}, tests {len(tests)}, rounds {rounds}, "
          f"clauses {len(clauses)}: no solution")


if __name__ == "__main__":
    main()
