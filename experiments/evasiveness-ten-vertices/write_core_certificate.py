"""Write the part of a certificate that forces given values (standard library only).

For every named graph the script finds a small set of equations, congruences and
inclusions of the certificate that forces the value of its class (forced_value_cores.py).
The output is a certificate with these equations, the classes and groups that they use,
and the inclusions as covers, each with a permutation that maps the smaller representative
into the larger one. Its key "forced" lists the forced values as [class, value].

Usage: write_core_certificate.py CERTIFICATE.json OUTPUT.json NAME=VALUE ...
       (NAME is a name of transitive_graphs.py, such as 24 for the circulant graph with
       the jumps 2 and 4)
"""
import json
import sys

import fixed_point_certificate as certificates
import forced_value_cores
import graph_tools
import permutation_groups as groups
import transitive_graphs


def main():
    certificate = json.load(open(sys.argv[1]))
    checked = certificates.Checked(certificate)
    n = checked.n
    classes = graph_tools.Classes(n, [certificates.edges_of(text)
                                      for text in certificate["classes"]])
    targets = []
    for word in sys.argv[3:]:
        name, value = word.split("=")
        ident, _ = classes.find(transitive_graphs.named_graph(name), False)
        if ident is None:
            raise ValueError(f"the graph {name} is in no class of the certificate")
        targets.append((ident, int(value)))
    rows, pairs = set(), set()
    for ident, value in targets:
        equalities, congruences, implications = forced_value_cores.core_of(
            checked, {**checked.fixed, ident: 1 - value})
        rows |= {(0, tuple(row)) for row in equalities}
        rows |= {(q, tuple(row)) for row, q in congruences}
        pairs |= set(implications)
    entries = []
    for entry in certificate["equations"]:
        moduli = checked.group_data[entry["group"]][2]
        row = tuple(certificates.row_of(entry))
        found = [(q, row) for q in ([0] if 0 in moduli else moduli) if (q, row) in rows]
        if found:
            rows -= set(found)
            entries.append(entry)
    if rows:
        raise ValueError("a row of a core is no equation of the certificate")
    used = sorted({checked.empty, checked.complete} | {ident for ident, _ in targets}
                  | {ident for entry in entries for ident, _ in entry["terms"]}
                  | {ident for pair in pairs for ident in pair})
    number = {ident: index for index, ident in enumerate(used)}
    group_number = {g: index for index, g in
                    enumerate(sorted({entry["group"] for entry in entries}))}
    covers = []
    for big, small in sorted(pairs):
        permutation = graph_tools.embedding(n, sorted(checked.representatives[small]),
                                            sorted(checked.representatives[big]), False)
        covers.append([number[big], number[small], groups.perm_text(permutation)])
    result = {
        "n": n,
        "classes": [certificate["classes"][ident] for ident in used],
        "groups": [certificate["groups"][g] for g in sorted(group_number)],
        "equations": [{"group": group_number[entry["group"]], "state": entry["state"],
                       "edge": entry["edge"],
                       "terms": [[number[ident], text] for ident, text in entry["terms"]]}
                      for entry in entries],
        "homology": [],
        "covers": covers,
        "forced": [[number[ident], value] for ident, value in targets],
    }
    core = certificates.Checked(result)
    for ident, value in result["forced"]:
        system = core.system()
        system.fixed[ident] = 1 - value
        if system.solve() is not None:
            raise ValueError("the core does not force a value")
    with open(sys.argv[2], "w") as handle:
        json.dump(result, handle, separators=(",", ":"))
        handle.write("\n")
    print(f"classes {len(used)}, groups {len(group_number)}, equations {len(entries)}, "
          f"covers {len(covers)}, forced values {len(targets)}")


if __name__ == "__main__":
    main()
