"""Check the certificates for ten vertices and the statements drawn from them (standard
library only).

The script checks every certificate with fixed_point_certificate.py, searches each system
completely, and compares the outcome with the numbers that the README states: the level-one
system and its solutions, the group of Lemma T4 of Engström, the core of four equations
for 2K_5 and K_{5,5}, and the three refutation certificates that leave only the columns B
and B*. It also tests how the forced values and the columns follow from the statements of
karp10-partial (karp10-partial-patterns.json).

The assumed values of a certificate are part of its claim. The script therefore fixes them
itself: none for the level-one system and for the core of four equations, and the values of
transitive_graphs.REFUTATIONS for the three refutation certificates.

Usage: verify_ten_vertices.py
"""
import json
import os

import fixed_point_certificate as certificates
import graph_tools
import permutation_groups as groups
import transitive_graphs as transitive

HERE = os.path.dirname(os.path.abspath(__file__))
N = transitive.N


def load(name):
    return json.load(open(os.path.join(HERE, name)))


def named_classes(certificate):
    """The class of every named graph in a certificate; None when it is not listed."""
    classes = graph_tools.Classes(N, [certificates.edges_of(text)
                                      for text in certificate["classes"]])
    return {name: classes.find(transitive.named_graph(name), False)[0]
            for name in transitive.NAMES}


def value(equation, solution, named):
    coefficients, right = equation
    return sum(c * solution[named[name]] for name, c in coefficients.items()) - right


def different_classes(certificate):
    """The number of listed representatives; an error when two of them are isomorphic."""
    classes = graph_tools.Classes(N)
    for position, text in enumerate(certificate["classes"]):
        if classes.find(certificates.edges_of(text))[0] != position:
            raise SystemExit("two listed representatives are isomorphic")
    return len(certificate["classes"])


def without_assumptions(file, certificate):
    expect(f"{file}: assumed values, homology entries",
           (len(certificate.get("assume", [])), len(certificate.get("homology", []))), (0, 0))


def connected(edges):
    reached, stack = {0}, [0]
    while stack:
        v = stack.pop()
        for a, b in edges:
            for here, there in ((a, b), (b, a)):
                if here == v and there not in reached:
                    reached.add(there)
                    stack.append(there)
    return len(reached) == N


def expect(what, found, wanted):
    if found != wanted:
        raise SystemExit(f"{what}: found {found}, the README states {wanted}")
    print(f"{what}: {found}")


def level_one():
    certificate = load("level-one-ten.json")
    without_assumptions("level-one-ten.json", certificate)
    checked = certificates.Checked(certificate)
    solutions = checked.system().solutions(100000)
    expect("level-one system: groups", len(certificate["groups"]), 63)
    expect("level-one system: different groups, most orbits of a group",
           (len({frozenset(groups.closure(generators, N, 1000))
                 for generators, _, _ in checked.group_data}),
            max(len(orbits) for _, orbits, _ in checked.group_data)), (63, 5))
    expect("level-one system: equations", len(checked.equalities), 51)
    expect("level-one system: congruences", len(checked.congruences), 50)
    expect("level-one system: inclusions, different inclusions",
           (len(checked.implications), len(set(checked.implications))), (965, 965))
    expect("level-one system: listed classes, no two isomorphic",
           different_classes(certificate), 202)
    expect("level-one system: classes that occur in the system", len(solutions[0]), 202)
    expect("level-one system: solutions", len(solutions), 650)
    forced = {c: solutions[0][c] for c in solutions[0]
              if all(s[c] == solutions[0][c] for s in solutions)}
    expect("classes with the same value in every solution", len(forced), 122)
    expect("  of these, faces", sum(forced.values()), 61)
    named = named_classes(certificate)
    if None in named.values():
        raise SystemExit("a transitive graph is missing from the level-one system")
    expect("2K_5 is a face in every solution", forced.get(named[transitive.TWO_K5]), 1)
    expect("K_{5,5} is a face in no solution", forced.get(named[transitive.K55]), 0)
    columns = {}
    for solution in solutions:
        column = "".join(str(solution[named[name]]) for name in transitive.NAMES)
        columns[column] = columns.get(column, 0) + 1
    known = {column: name for name, column in transitive.COLUMNS.items()}
    table = sorted((known.get(column, "new"), column, count)
                   for column, count in columns.items())
    for name, column, count in table:
        print(f"  column {name:3s} {column} in {count} solutions")
    expect("solutions by column (B, B*, C, C* and the two columns outside the table)",
           {known.get(column, column): count for column, count in columns.items()},
           transitive.SOLUTIONS_BY_COLUMN)
    rows = [line.rstrip("\n").split("\t")
            for line in open(os.path.join(HERE, "column-outcomes.tsv"))]
    wanted = [(name, column, columns.get(column, 0))
              for name, column in transitive.COLUMNS.items()]
    wanted += [("not in the table of Engstrom", column, columns[column])
               for column in transitive.OUTSIDE_TABLE]
    expect("column-outcomes.tsv: its first three columns give these columns and numbers",
           rows[0][:3] == ["column", "values on the 20 transitive graphs",
                           "level-one solutions"]
           and sorted((row[0], row[1], int(row[2])) for row in rows[1:]) == sorted(wanted),
           True)
    for name, equation in transitive.LEMMAS.items():
        failing = [s for s in solutions if value(equation, s, named) != 0]
        expect(f"solutions that violate Lemma {name} as printed", len(failing),
               170 if name == "T4" else 0)
        if name == "T4":
            outside = [s for s in solutions
                       if "".join(str(s[named[graph]]) for graph in transitive.NAMES)
                       in transitive.OUTSIDE_TABLE]
            expect("  these are the solutions with a column outside the table",
                   failing == outside, True)
    expect("solutions that violate Lemma T4 with P and its complement",
           sum(1 for s in solutions if value(transitive.T4_CORRECTED, s, named) != 0), 0)
    earlier_work(checked, forced)
    return certificate, named, {column: name for name, column, _ in table}


def earlier_work(checked, forced):
    """How the forced values and the columns follow from the statements of karp10-partial:
    every disconnected graph is a face, no graph with a disconnected complement is one, and
    the values on 32 classes form one of eight patterns. The classes of pattern 1 are its
    nine graphs; they are in every pattern, and their complements are in none."""
    data = load("karp10-partial-patterns.json")
    graph_of_label = {c["label"]: sorted(tuple(e) for e in c["edges"])
                      for c in data["classes"]}
    patterns = {int(k): set(labels) for k, labels in data["patterns"].items()}
    expect("karp10-partial: class records, different labels, patterns, patterns that name "
           "no label twice",
           (len(data["classes"]), len(graph_of_label), len(patterns),
            all(len(labels) == len(set(labels)) for labels in data["patterns"].values())),
           (32, 32, 8, True))
    expect("karp10-partial: labels of the classes, patterns that name only these labels",
           (sorted(graph_of_label) == list(range(1, 33)),
            all(labels <= set(graph_of_label) for labels in patterns.values())), (True, True))
    expect("karp10-partial: sizes of the patterns 1 to 8",
           [len(patterns.get(k, ())) for k in range(1, 9)], [9, 11, 11, 13, 19, 21, 21, 23])
    nine = [graph_of_label[label] for label in sorted(patterns[1])]
    expect("karp10-partial: graphs of pattern 1 that are in every pattern",
           sum(1 for label in patterns[1] if all(label in p for p in patterns.values())), 9)
    labels = sorted(graph_of_label)
    thirty_two = graph_tools.Classes(N)
    for position, label in enumerate(labels):
        if thirty_two.find(graph_of_label[label])[0] != position:
            raise SystemExit("two of the 32 classes are isomorphic")
    for graph in nine:
        ident, _ = thirty_two.find(transitive.complement(graph), False)
        if ident is None or any(labels[ident] in p for p in patterns.values()):
            raise SystemExit("the complement of one of the nine graphs is in a pattern")
    reasons = {}
    for ident, value in forced.items():
        edges = sorted(checked.representatives[ident])
        rest = transitive.complement(edges)
        if value == 1 and not connected(edges):
            reason = "face, disconnected"
        elif value == 1 and any(graph_tools.embedding(N, edges, g, False) for g in nine):
            reason = "face, inside one of the nine graphs"
        elif value == 0 and not connected(rest):
            reason = "no face, complement disconnected"
        elif value == 0 and any(graph_tools.embedding(N, transitive.complement(g), edges, False)
                                for g in nine):
            reason = "no face, contains the complement of one of the nine graphs"
        else:
            reason = "not implied"
        reasons[reason] = reasons.get(reason, 0) + 1
    expect("forced values that follow from karp10-partial", reasons,
           {"face, disconnected": 57, "face, inside one of the nine graphs": 4,
            "no face, complement disconnected": 57,
            "no face, contains the complement of one of the nine graphs": 4})
    # The column of a pattern: the values of the 20 transitive graphs.
    for k in sorted(patterns):
        column = ""
        for name in transitive.NAMES:
            edges = transitive.named_graph(name)
            if not connected(edges):
                column += "1"
            elif not connected(transitive.complement(edges)):
                column += "0"
            else:
                ident, _ = thirty_two.find(edges, False)
                if ident is None:
                    raise SystemExit(f"G_{name} is not among the 32 classes")
                column += "1" if labels[ident] in patterns[k] else "0"
        expect(f"karp10-partial: column of pattern {k}", column,
               transitive.COLUMNS["B" if k <= 4 else "B*"])


def core():
    """The four equations and seven covers that force the values of 2K_5 and K_{5,5}."""
    file = "two-k5-core.json"
    certificate = load(file)
    without_assumptions(file, certificate)
    checked = certificates.Checked(certificate)
    named = named_classes(certificate)
    different_classes(certificate)
    expect(f"{file}: equations, covers",
           (len(certificate["equations"]), len(certificate["covers"])), (4, 7))
    expect(f"{file}: exact equations, congruences",
           (len(checked.equalities), len(checked.congruences)), (4, 0))
    expect(f"{file}: orders of the groups of the four equations",
           sorted(groups.group_order(checked.group_data[equation["group"]][0], N)
                  for equation in certificate["equations"]), [56, 80, 100, 192])
    expect(f"{file}: the forced values are 2K_5 = 1 and K_{{5,5}} = 0",
           sorted(map(tuple, certificate["forced"]))
           == sorted([(named[transitive.TWO_K5], 1), (named[transitive.K55], 0)]), True)
    for ident, value in certificate["forced"]:
        system = checked.system()
        system.fixed[ident] = 1 - value
        expect(f"{file}: solutions with x = {1 - value} for class {ident}",
               0 if system.solve() is None else 1, 0)


def refutations(columns):
    """Checks the three refutation certificates and removes the columns that they exclude.
    columns: the columns of the level-one solutions with their names."""
    remaining = dict(columns)
    for file, (assumed, sizes) in transitive.REFUTATIONS.items():
        certificate = load(file)
        checked = certificates.Checked(certificate)
        named = named_classes(certificate)
        stated = sorted((named[name], value) for name, value in assumed.items())
        text = ", ".join(f"i_{name} = {value}" for name, value in assumed.items())
        expect(f"{file}: the assumed values are {text}",
               sorted(map(tuple, certificate["assume"])) == stated, True)
        expect(f"{file}: equations, homology entries, classes, covers",
               (len(certificate["equations"]), len(certificate.get("homology", [])),
                different_classes(certificate), len(certificate["covers"])), sizes)
        order = [groups.group_order(generators, N) for generators, _, _ in checked.group_data]
        expect(f"{file}: equations as (order of the group, state); orders of the groups of "
               "the homology entries",
               (sorted((order[e["group"]], e["state"]) for e in certificate["equations"]),
                sorted({order[h["group"]] for h in certificate.get("homology", [])})),
               transitive.REFUTATION_EQUATIONS[file])
        of_order_five = {e["group"] for e in certificate["equations"] if order[e["group"]] == 5}
        expect(f"{file}: every homology entry is for the root state of the group of order 5 "
               "that has the root equation",
               all(h["state"] == "root" and h["group"] in of_order_five
                   for h in certificate.get("homology", [])), True)
        expect(f"{file}: solutions", 0 if checked.system().solve() is None else 1, 0)
        excluded = [column for column in remaining
                    if all(column[transitive.NAMES.index(graph)] == str(value)
                           for graph, value in assumed.items())]
        print(f"  excluded columns: {', '.join(sorted(remaining[c] for c in excluded))}")
        for column in excluded:
            del remaining[column]
    expect("columns that remain", sorted(remaining.values()), ["B", "B*"])


def order_twenty_group(certificate, named):
    """The group of Lemma T4 as printed: its orbits and its equation."""
    generators = [transitive.permutation_of_cycles(c) for c in transitive.T4_GENERATORS]
    expect("Lemma T4: order of the printed group", groups.group_order(generators, N), 20)
    orbits = groups.pair_orbits(generators, N)
    stated = sorted(transitive.circulant(j) for j in ([1, 3], [2], [4], [5]))
    expect("Lemma T4: the orbits are G_{1,3}, G_2, G_4, G_5", orbits == stated, False)
    expect("Lemma T4: orbit sizes", sorted(map(len, orbits)), [5, 10, 10, 20])

    def inside(jump, parity):
        return [(a, b) for a, b in transitive.circulant([jump]) if a % 2 == parity == b % 2]

    # The paper numbers the vertices 1, ..., 10: its odd vertices are 0, 2, 4, 6, 8 here.
    mixed = [sorted(inside(2, 0) + inside(4, 1)), sorted(inside(4, 0) + inside(2, 1))]
    expect("Lemma T4: the orbits are G_{1,3}, G_5, and a pentagon on the odd vertices with a "
           "pentagram on the even ones and the reverse",
           orbits == sorted([transitive.circulant([1, 3]), transitive.circulant([5])] + mixed),
           True)
    expect("Lemma T4: unions of G_5 with one of these two orbits that are Petersen graphs",
           sum(1 for orbit in mixed
               if graph_tools.embedding(N, sorted(orbit + transitive.circulant([5])),
                                        transitive.petersen(), True) is not None), 2)
    moved = transitive.circulant([2])
    image = certificates.moved(moved, generators[1])
    expect("Lemma T4: the second generator keeps G_2", image == frozenset(moved), False)
    classes = graph_tools.Classes(N, [certificates.edges_of(t) for t in certificate["classes"]])
    row = {}
    for subset in range(1 << len(orbits)):
        ident, _ = classes.find(certificates.graph_of([], orbits, subset), False)
        if ident is None:
            raise SystemExit("a union of orbits of the printed group is in no listed class")
        row[ident] = row.get(ident, 0) + (-1 if bin(subset).count("1") % 2 else 1)
    wanted = {}
    coefficients, _ = transitive.T4_CORRECTED
    for name, c in coefficients.items():
        wanted[named[name]] = wanted.get(named[name], 0) - c
    # The equation of the group has the further terms 1 - i_5 - i_1234 + i_12345.
    for ident, c in ((certificates.Checked(certificate).empty, 1), (named["5"], -1),
                     (named["1234"], -1), (certificates.Checked(certificate).complete, 1)):
        wanted[ident] = wanted.get(ident, 0) + c
    expect("Lemma T4: the Euler characteristic of the printed group gives the corrected "
           "equation", {k: v for k, v in row.items() if v} == {k: v for k, v in wanted.items()
                                                               if v}, True)
    # Every permutation that keeps G_2 and G_5 keeps G_1: no group has the stated orbits.
    g2, g5, g1 = (set(transitive.circulant(j)) for j in ([2], [5], [1]))
    keeping = []

    def extend(partial):
        position = len(partial)
        if position == N:
            keeping.append(tuple(partial))
            return
        for target in range(N):
            if target in partial:
                continue
            fits = True
            for other in range(position):
                pair = (other, position)
                image = (min(partial[other], target), max(partial[other], target))
                if (pair in g2) != (image in g2) or (pair in g5) != (image in g5):
                    fits = False
                    break
            if fits:
                extend(partial + [target])

    extend([])
    expect("permutations that keep G_2 and G_5", len(keeping), 20)
    expect("  of these, permutations that keep G_1",
           sum(1 for p in keeping if certificates.moved(g1, p) == frozenset(g1)), 20)


def main():
    certificate, named, columns = level_one()
    order_twenty_group(certificate, named)
    core()
    refutations(columns)
    print("OK")


if __name__ == "__main__":
    main()
