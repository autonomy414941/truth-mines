"""Turn a core of find_refutation_core.py into a certificate (standard library only).

The core names its equations and homology clauses by the line of their group in the list of
subgroup_classes.py and by class numbers of the large system. This script rebuilds every
item from the generators of its group, finds the permutations that the certificate needs,
checks the result with fixed_point_certificate.py and requires that the system of the
certificate has no solution.

Usage: write_refutation_certificate.py CORE.json SUBGROUPS.jsonl OUTPUT.json
"""
import copy
import itertools
import json
import sys

import fixed_point_certificate as certificates
import graph_tools
import mod_p_homology
import permutation_groups as groups


def candidates(orbits, state):
    if state == "root":
        return [("root", None)]
    return [(state, orbit[0]) for orbit in orbits if len(orbit) == 1]


def homology_entry(classes, group_index, orbits, state, edge, item, number):
    """The entry of a homology clause for one choice of the state, or None when the clause
    does not hold there."""
    base, free = certificates.state_orbits(orbits, state, edge)
    size, prime = item["size"], item["p"]
    wanted = {"inside": {number[c] for c in item["inside"]},
              "outside": {number[c] for c in item["outside"]}}
    lists = {"inside": [], "outside": []}
    for key, weight in (("inside", size), ("outside", size + 1)):
        for chosen in itertools.combinations(range(len(free)), weight):
            subset = sum(1 << i for i in chosen)
            ident, permutation = classes.find(certificates.graph_of(base, free, subset), False)
            if ident in wanted[key]:
                lists[key].append([subset, ident, groups.perm_text(permutation)])
    proven = {subset for subset, _, _ in lists["outside"]}
    larger = [sum(1 << i for i in chosen)
              for chosen in itertools.combinations(range(len(free)), size + 1)]
    image = mod_p_homology.span_of_boundaries([s for s in larger if s not in proven], prime)
    support = sorted(subset for subset, _, _ in lists["inside"])
    if all(image.contains(cycle) for cycle in mod_p_homology.cycles(support, prime)):
        return None
    return {"group": group_index, "state": state, "edge": list(edge) if edge else None,
            "prime": prime, "size": size, "inside": lists["inside"],
            "outside": lists["outside"]}


def main():
    core = json.load(open(sys.argv[1]))
    records = [json.loads(line) for line in open(sys.argv[2])]
    target = sys.argv[3]
    n = core["n"]
    pairs = graph_tools.pairs_of(n)
    used = sorted(int(c) for c in core["masks"])
    number = {c: i for i, c in enumerate(used)}
    classes = graph_tools.Classes(
        n, [[pairs[i] for i in range(len(pairs)) if core["masks"][str(c)] >> i & 1]
            for c in used])
    entries, index_of, equations, homology = [], {}, [], []
    for item in core["items"]:
        record = records[item["group"]]
        rules = groups.rules_of(record)
        generators = [tuple(g) for g in record["gens"]]
        for rule in rules:
            generators += groups.rule_generators(rule)
        if item["group"] not in index_of:
            index_of[item["group"]] = len(entries)
            entries.append({"generators": [groups.perm_text(g) for g in generators],
                            "rules": rules})
        group_index = index_of[item["group"]]
        orbits = groups.pair_orbits(generators, n)
        found = None
        for state, edge in candidates(orbits, item["state"]):
            if item["kind"] == "equation":
                trial = copy.deepcopy(classes)
                entry = certificates.equation_entry(trial, group_index, orbits, state, edge)
                wanted = sorted((number[c], v) for c, v in item["coef"])
                if certificates.row_of(entry) == wanted:
                    classes, found = trial, entry
                    break
            else:
                found = homology_entry(classes, group_index, orbits, state, edge, item, number)
                if found is not None:
                    break
        if found is None:
            raise RuntimeError(f"an item of the core could not be rebuilt: group {item['group']}")
        (equations if item["kind"] == "equation" else homology).append(found)
    covers = []
    for big, small in core["inclusions"]:
        permutation = graph_tools.embedding(n, classes.representatives[number[small]],
                                            classes.representatives[number[big]], False)
        if permutation is None:
            raise RuntimeError("an inclusion of the core is none")
        covers.append([number[big], number[small], groups.perm_text(permutation)])
    certificate = {"n": n,
                   "classes": [certificates.text_of(r) for r in classes.representatives],
                   "groups": entries, "equations": equations, "homology": homology,
                   "covers": covers,
                   "assume": sorted([number[int(c)], v] for c, v in core["force"].items())}
    checked = certificates.Checked(certificate)
    if checked.system().solve() is not None:
        raise RuntimeError("the system of the certificate has a solution")
    with open(target, "w") as handle:
        json.dump(certificate, handle, separators=(",", ":"))
    print(f"classes {len(certificate['classes'])}, groups {len(entries)}, equations "
          f"{len(equations)} (terms {sum(len(e['terms']) for e in equations)}), homology "
          f"clauses {len(homology)}, covers {len(covers)}: no solution")


if __name__ == "__main__":
    main()
