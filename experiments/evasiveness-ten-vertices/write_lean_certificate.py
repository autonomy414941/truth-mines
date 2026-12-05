"""Write a certificate with refutation trees as a Lean file (standard library only).

The Lean file defines a `Certificate` of TruthMines/EvasivenessTenVertices/
GraphComplex.lean (graphs on ten vertices as numbers: bit 10 a + b is set when a and b
are adjacent; permutations as numbers: digit a, counted from the last one, is the image
of a), one refutation tree for every forced value, and the theorems that test the trees
and name the graphs with forced values.

The forced values are the entries of the key "forced" of the certificate when it has this
key, the opposite of its single assumed value when it has one, and otherwise the values
that all solutions share. The trees prove them one after the other (`checkAll`), and the
Lean file keeps only the covers and states that a tree names.

Usage: write_lean_certificate.py CERTIFICATE.json NAME OUTPUT.lean
       (NAME is the Lean name of the certificate, such as levelOne)
"""
import json
import sys
import textwrap

import fixed_point_certificate as certificates
import permutation_groups as groups
import refutation_trees

WIDTH = 100


def mask_of(edges):
    return sum(1 << (10 * a + b) | 1 << (10 * b + a) for a, b in edges)


def number_of(permutation):
    return sum(image * 10 ** vertex for vertex, image in enumerate(permutation))


def lean_data(certificate, checked):
    """(representatives, covers, states) as the Lean file lists them, and the conditions
    of Certificate.conditions in the same order."""
    reps = [mask_of(edges) for edges in checked.representatives]
    covers = [(big, small, number_of(groups.perm_of(text)))
              for big, small, text in certificate["covers"]]
    conditions = [("eq", 1, [(1, checked.empty)]), ("eq", 0, [(1, checked.complete)])]
    conditions += [("le", big, small) for big, small, _ in covers]
    states = []
    for entry in certificate["equations"]:
        _, orbits, moduli = checked.group_data[entry["group"]]
        base, free = certificates.state_orbits(orbits, entry["state"], entry["edge"])
        # The terms in the order of `collect` of the Lean file: it reads the terms from
        # the last to the first and puts a new class at the end.
        coefficient = {}
        for subset in reversed(range(len(entry["terms"]))):
            ident = entry["terms"][subset][0]
            sign = -1 if bin(subset).count("1") % 2 else 1
            coefficient[ident] = coefficient.get(ident, 0) + sign
        terms = [(value, ident) for ident, value in coefficient.items()]
        for q in ([0] if 0 in moduli else moduli):
            # eulerSum splits on the first orbit of its list, and the terms of an entry
            # are in the order of the bit masks, where the last free orbit is the highest
            # bit; so the orbits are listed from the last to the first.
            states.append((q, mask_of(base), [mask_of(orbit) for orbit in reversed(free)],
                           [(ident, number_of(groups.perm_of(text)))
                            for ident, text in entry["terms"]]))
            conditions.append(("mod", q, 0, terms) if q else ("eq", 0, terms))
    return reps, covers, states, conditions


def forced_values(certificate, checked):
    if "forced" in certificate:
        return [tuple(pair) for pair in certificate["forced"]]
    assumed = certificate.get("assume", [])
    if len(assumed) == 1:
        return [(assumed[0][0], 1 - assumed[0][1])]
    if assumed:
        raise ValueError("a certificate with several assumed values names no forced value")
    solutions = checked.system().solutions(1000000)
    return [(c, solutions[0][c]) for c in sorted(solutions[0])
            if all(solution[c] == solutions[0][c] for solution in solutions)]


def lean_tree(tree):
    if tree[0] == "leaf":
        return f".leaf {tree[1]}"
    if tree[0] == "chain":
        steps = ", ".join(f"({c}, {'true' if b else 'false'}, {i})" for c, b, i in tree[1])
        return f".chain [{steps}] ({lean_tree(tree[2])})"
    return f".node {tree[1]} ({lean_tree(tree[2])}) ({lean_tree(tree[3])})"


def lean_condition(condition):
    if condition[0] == "le":
        return f".le {condition[1]} {condition[2]}"
    terms = "[" + ", ".join(f"({k}, {c})" for k, c in condition[-1]) + "]"
    if condition[0] == "eq":
        return f".eq {condition[1]} {terms}"
    return f".mod {condition[1]} {condition[2]} {terms}"


def wrapped(text, indent):
    return textwrap.fill(text, WIDTH, initial_indent=" " * indent,
                         subsequent_indent=" " * indent, break_long_words=False,
                         break_on_hyphens=False)


def lean_list(items, indent, last="]"):
    """The items of a list, several on a line, without a break inside an item."""
    lines, line = [], " " * indent + "["
    for position, item in enumerate(items):
        item += last if position + 1 == len(items) else ","
        if len(line) + 1 + len(item) > WIDTH and line.strip() not in ("", "["):
            lines.append(line)
            line = " " * indent + item
        else:
            line += item if line.endswith("[") else " " + item
    if not items:
        line += last
    return "\n".join(lines + [line])


def lean_text(source, name):
    """(text of the Lean file, one line that describes it)."""
    certificate = json.load(open(source))
    if certificate["n"] != 10:
        raise ValueError("the Lean file is for graphs on ten vertices")
    checked = certificates.Checked(certificate)
    reps, covers, states, conditions = lean_data(certificate, checked)
    entries = refutation_trees.sequence(conditions, forced_values(certificate, checked))
    # Only the covers and states that a tree names stay in the Lean file.
    used = {0, 1}
    for _, _, tree in entries:
        used |= refutation_trees.used_conditions(tree)
    kept = sorted(used)
    number = {index: position for position, index in enumerate(kept)}
    covers = [cover for position, cover in enumerate(covers) if 2 + position in used]
    first_state = len(conditions) - len(states)
    states = [state for position, state in enumerate(states) if first_state + position in used]
    conditions = [conditions[index] for index in kept]
    entries = [(c, v, refutation_trees.renumbered(tree, number)) for c, v, tree in entries]
    if not refutation_trees.check_sequence(conditions, entries):
        raise ValueError("the trees do not pass the test")
    sizes = [refutation_trees.size(tree) for _, _, tree in entries]
    leaves, steps = sum(a for a, _ in sizes), sum(b for _, b in sizes)
    solution = certificates.Checked({**certificate, "assume": []}).system().solve()
    if solution is None or not all(
            refutation_trees.satisfied(condition, solution) for condition in conditions):
        raise ValueError("the conditions without the assumed values have no solution")
    out = [
        "import TruthMines.EvasivenessTenVertices.GraphComplex",
        "",
        "/-!",
        f"# The certificate `{name}` (data)",
        "",
        "This file is written by `experiments/evasiveness-ten-vertices/"
        "write_lean_certificate.py`",
        f"from `{source.rsplit('/', 1)[-1]}`: {len(reps)} classes, {len(covers)} covers, "
        f"{len(states)} states, and",
        f"{len(entries)} refutation trees with {leaves} leaves and {steps} steps in all.",
        "-/",
        "",
        "namespace TruthMines.EvasivenessTenVertices",
        "",
        "/-- The representatives of the classes. -/",
        f"def {name}Reps : List Nat :=",
        lean_list([str(mask) for mask in reps], 2),
        "",
        "/-- The covers `(big, small, map of small into big)`. -/",
        f"def {name}Covers : List (Nat × Nat × Nat) :=",
        lean_list([f"({big}, {small}, {p})" for big, small, p in covers], 2),
    ]
    for position, (q, base, orbits, terms) in enumerate(states):
        out += ["", f"/-- State {position}. -/", f"def {name}State{position} : State where",
                f"  modulus := {q}", f"  base := {base}", "  orbits :=",
                lean_list([str(orbit) for orbit in orbits], 4), "  terms :=",
                lean_list([f"({c}, {p})" for c, p in terms], 4)]
    out += [
        "",
        "/-- The data of the certificate. -/",
        f"def {name} : Certificate where",
        f"  reps := {name}Reps",
        f"  empty := {checked.empty}",
        f"  complete := {checked.complete}",
        f"  covers := {name}Covers",
        "  states :=",
        lean_list([f"{name}State{position}" for position in range(len(states))], 4),
    ]
    out += ["", "/-- The conditions of the certificate, as `Certificate.conditions` computes them. -/",
            f"def {name}Conditions : List Cond :=",
            lean_list([lean_condition(condition) for condition in conditions], 2),
            "",
            f"theorem {name}Conditions_eq : {name}.conditions = {name}Conditions := by",
            "  decide +kernel"]
    for ident, value, tree in entries:
        if tree[0] != "leaf":
            out += ["", f"/-- A tree that refutes the value {1 - value} of class {ident}. -/",
                    f"def {name}Tree{ident} : Tree :=", wrapped(lean_tree(tree), 2)]
    out += [
        "",
        "/-- The forced values `(class, value, tree)`, in the order in which `checkAll` proves",
        "them. -/",
        f"def {name}Trees : List (Nat × Bool × Tree) :=",
        lean_list([f"({c}, {'true' if v else 'false'}, "
                   + (f".leaf {tree[1]})" if tree[0] == "leaf" else f"{name}Tree{c})")
                   for c, v, tree in entries], 2),
        "",
        "/-- The trees pass the test. -/",
        f"theorem {name}_checked : checkAll {name}Conditions {name}Trees = true := by",
        "  decide +kernel",
        "",
        "/-- The graphs with forced values: `(graph, whether it is a face)`. -/",
        f"def {name}Decided : List (Nat × Bool) :=",
        lean_list([f"({reps[c]}, {'true' if v else 'false'})" for c, v, _ in entries], 2),
        "",
        f"theorem {name}Decided_eq :",
        f"    {name}Decided = {name}Trees.map fun e => ({name}.reps.getD e.1 0, e.2.1) := by",
        "  decide +kernel",
        "",
        "/-- One solution of the conditions: the value of every class. -/",
        f"def {name}Solution : List Bool :=",
        lean_list(["true" if solution.get(c) else "false" for c in range(len(reps))], 2),
        "",
        "/-- The conditions have a solution, so the forced values do not come from",
        "contradictory conditions. -/",
        f"theorem {name}_satisfiable : Sat {name}Conditions (valuesOf {name}Solution) :=",
        "  sat_of_test (by decide +kernel)",
        "",
        "end TruthMines.EvasivenessTenVertices",
        "",
    ]
    return "\n".join(out), (f"classes {len(reps)}, covers {len(covers)}, states {len(states)}, "
                            f"trees {len(entries)}, leaves {leaves}, steps {steps}")


def main():
    text, summary = lean_text(sys.argv[1], sys.argv[2])
    with open(sys.argv[3], "w") as handle:
        handle.write(text)
    print(summary)


if __name__ == "__main__":
    main()
