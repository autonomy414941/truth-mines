"""Write the level-one system of the groups with few orbits as a certificate (standard
library only).

Input: the list of subgroup_classes.py. For every group with at most MAX_ORBITS orbits on
the pairs to which a fixed-point rule applies, the system has

  * the equation of the root (the fixed complex of the whole complex), and
  * for every edge that the group fixes, the equations of the link and of the deletion of
    that edge.

Equal equations are kept once, with the first group that gives them. The script also finds
the order "is a subgraph of" between the classes that occur, and writes everything in the
form that fixed_point_certificate.py describes.

Usage: level_one_system.py N SUBGROUPS.jsonl MAX_ORBITS OUTPUT.json
"""
import json
import sys

import fixed_point_certificate as certificates
import graph_tools
import permutation_groups as groups


def subgraph_order(n, representatives, active):
    """The covering pairs [big, small, permutation] of the order "is a subgraph of" between
    the active classes."""
    by_edges = sorted(active, key=lambda c: len(representatives[c]))
    below = {c: set() for c in active}
    witness = {}
    for position, big in enumerate(by_edges):
        refused = set()
        for small in by_edges[:position]:
            if len(representatives[small]) == len(representatives[big]):
                break
            if small in refused:
                continue
            permutation = graph_tools.embedding(n, representatives[small],
                                                representatives[big], False)
            if permutation is None:
                # Nothing that contains small is inside big.
                refused.update(c for c in by_edges[:position] if small in below[c])
            else:
                below[big].add(small)
                witness[(big, small)] = permutation
    covers = []
    for big in sorted(active):
        inner = set()
        for small in below[big]:
            inner |= below[small]
        covers += [[big, small, groups.perm_text(witness[(big, small)])]
                   for small in sorted(below[big] - inner)]
    return covers


def main():
    n, source, max_orbits, target = (int(sys.argv[1]), sys.argv[2], int(sys.argv[3]),
                                     sys.argv[4])
    classes = graph_tools.Classes(n)
    empty, _ = classes.find([])
    complete, _ = classes.find(graph_tools.pairs_of(n))
    entries, equations, seen, considered = [], [], set(), 0
    for line in open(source):
        record = json.loads(line)
        rules = groups.rules_of(record)
        if len(record["orbits"]) > max_orbits or not rules:
            continue
        considered += 1
        generators = [tuple(g) for g in record["gens"]]
        for rule in rules:
            generators += groups.rule_generators(rule)
        moduli = tuple(groups.rule_modulus(generators, rule, n) for rule in rules)
        orbits = groups.pair_orbits(generators, n)
        if sorted(map(len, orbits)) != sorted(map(len, record["orbits"])):
            raise ValueError("the generators of the rules change the orbits")
        states = [("root", None)]
        for orbit in orbits:
            if len(orbit) == 1:
                states += [("link", orbit[0]), ("deletion", orbit[0])]
        own = []
        for state, edge in states:
            entry = certificates.equation_entry(classes, len(entries), orbits, state, edge)
            signature = (state, moduli, tuple(certificates.row_of(entry)))
            if signature not in seen:
                seen.add(signature)
                own.append(entry)
        if own:
            entries.append({"generators": [groups.perm_text(g) for g in generators],
                            "rules": rules})
            equations += own
    active = {empty, complete} | {c for e in equations for c, _ in certificates.row_of(e)}
    covers = subgraph_order(n, classes.representatives, active)
    with open(target, "w") as handle:
        json.dump({"n": n,
                   "classes": [certificates.text_of(r) for r in classes.representatives],
                   "groups": entries, "equations": equations, "homology": [],
                   "covers": covers, "assume": []}, handle, separators=(",", ":"))
    print(f"groups considered {considered}, groups kept {len(entries)}, classes "
          f"{len(classes.representatives)} ({len(active)} in the system), equations "
          f"{len(equations)}, covers {len(covers)}")


if __name__ == "__main__":
    main()
