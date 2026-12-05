"""Small cores for the forced values of a certified system (standard library only).

For every class c that has the same value v in all solutions, the script looks for a small
set of equations, congruences and inclusions of the system that has no solution with
x_c = 1 - v. It removes conditions while the rest still has no such solution; the result
is a core in which every condition is needed.

Usage: forced_value_cores.py CERTIFICATE.json OUTPUT.json
"""
import json
import sys

import finite_system
import fixed_point_certificate as certificates


def minimize(items, still_refutes):
    """Drop items, the first ones first, while the rest still refutes."""
    core = list(items)
    chunk = max(1, len(core) // 2)
    while True:
        position = 0
        while position < len(core):
            trial = core[:position] + core[position + chunk:]
            if still_refutes(trial):
                core = trial
            else:
                position += chunk
        if chunk == 1:
            return core
        chunk = max(1, chunk // 2)


def core_of(checked, fixed):
    """A core of the system of a checked certificate under the fixed values: lists of
    equalities, congruences and implications."""
    rows = ([("equality", row) for row in checked.equalities]
            + [("congruence", pair) for pair in checked.congruences])
    # Long rows first: they are dropped when shorter ones suffice.
    rows.sort(key=lambda item: -len(item[1] if item[0] == "equality" else item[1][0]))

    def refutes(chosen_rows, implications):
        return finite_system.solve(
            implications, [row for kind, row in chosen_rows if kind == "equality"],
            [pair for kind, pair in chosen_rows if kind == "congruence"], fixed) is None

    if not refutes(rows, checked.implications):
        raise ValueError("the system has a solution with these values")
    rows = minimize(rows, lambda chosen: refutes(chosen, checked.implications))
    used = set(fixed)
    for kind, row in rows:
        used |= {c for c, _ in (row if kind == "equality" else row[0])}
    # Only inclusions between classes of the kept rows can matter after closing the order.
    closure = transitive_pairs(checked.implications, used)
    implications = minimize(closure, lambda chosen: refutes(rows, chosen))
    return ([row for kind, row in rows if kind == "equality"],
            [pair for kind, pair in rows if kind == "congruence"], implications)


def path_of_covers(implications, start, goal):
    """The implications along a shortest path from start to goal."""
    after = {}
    for a, b in implications:
        after.setdefault(a, []).append(b)
    before = {start: None}
    frontier = [start]
    while frontier and goal not in before:
        following = []
        for a in frontier:
            for b in after.get(a, []):
                if b not in before:
                    before[b] = a
                    following.append(b)
        frontier = following
    if goal not in before:
        raise ValueError("no path of inclusions")
    path = []
    while before[goal] is not None:
        path.append((before[goal], goal))
        goal = before[goal]
    return path[::-1]


def transitive_pairs(implications, used):
    """All pairs (a, b) of used classes with a path a -> ... -> b of implications."""
    after = {}
    for a, b in implications:
        after.setdefault(a, []).append(b)
    result = []
    for start in sorted(used):
        seen, stack = set(), [start]
        while stack:
            for following in after.get(stack.pop(), []):
                if following not in seen:
                    seen.add(following)
                    stack.append(following)
        result += [(start, other) for other in sorted(seen & used)]
    return result


def main():
    checked = certificates.Checked(json.load(open(sys.argv[1])))
    solutions = checked.system().solutions(1000000)
    forced = {c: solutions[0][c] for c in sorted(solutions[0])
              if all(s[c] == solutions[0][c] for s in solutions)}
    cores = []
    for ident, value in forced.items():
        if ident in checked.fixed:
            continue
        fixed = dict(checked.fixed)
        fixed[ident] = 1 - value
        equalities, congruences, implications = core_of(checked, fixed)
        covers = sorted({pair for a, b in implications
                         for pair in path_of_covers(checked.implications, a, b)})
        cores.append({"class": ident, "value": value, "equalities": equalities,
                      "congruences": congruences, "implications": implications,
                      "covers": covers})
        print(f"class {ident} = {value}: {len(equalities)} equations, {len(congruences)} "
              f"congruences, {len(implications)} inclusions", flush=True)
    with open(sys.argv[2], "w") as handle:
        json.dump({"empty": checked.empty, "complete": checked.complete, "cores": cores},
                  handle, separators=(",", ":"))


if __name__ == "__main__":
    main()
