"""Find a small set of equations, homology clauses and inclusions that refutes an assumption.

The search uses the states with at most DEPTH edges, DEPTH in {0, 1}: the root, the link of
one edge and the deletion of one edge. These states need no choice of a decision tree. With
SMITH=1 the fixed complexes of the groups of prime power order are tested as well, and every
violated test becomes a clause that remembers its group.

Usage: find_refutation_core.py DIR DEPTH OUTPUT.json     (env FORCE="name=value,...", SMITH=1)
"""
import json
import os
import subprocess
import sys
import time

import numpy as np
from ortools.sat.python import cp_model

import relaxation_solver as base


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


def main():
    folder, depth, target = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    use_homology = os.environ.get("SMITH") == "1"
    data = json.load(open(os.path.join(folder, "states.json")))
    states, n = data["states"], data["n"]
    count = int(open(os.path.join(folder, "classes.txt")).readline().split()[1])
    cover_pairs = [tuple(map(int, line.split())) for line in open(os.path.join(folder, "covers.txt"))]
    root = data["root"]
    name_of = {root: "root"}
    if depth >= 1:
        choices = states[root]["choices"]
        if len(choices) != 1:
            raise RuntimeError("the root has more than one kind of edge")
        name_of[choices[0]["yes"]] = "link"
        name_of[choices[0]["no"]] = "deletion"
    lookup = base.class_lookup(folder, n)
    forced = {}
    for item in os.environ.get("FORCE", "").split(","):
        if item:
            name, value = item.split("=")
            forced[lookup(base.named_graph(name, n))] = int(value)
    orbit_count = {}
    for index, line in enumerate(open(os.environ["GROUPS"])):
        orbit_count[index] = len(json.loads(line)["orbits"])

    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(count)]
    for big, small in cover_pairs:
        model.AddImplication(x[big], x[small])
    model.Add(x[data["complete"]] == 0)
    model.Add(x[states[root]["face"]] == 1)
    for ident, value in forced.items():
        model.Add(x[ident] == value)
    items = []          # every item: a dict with its literal "lit" and its cost
    for key, name in name_of.items():
        for equation in states[key]["equations"]:
            lit = model.NewBoolVar("e")
            expression = sum(c * x[i] for i, c in equation["coef"])
            if not equation["mod"]:
                model.Add(expression == 0).OnlyEnforceIf(lit)
            else:
                bound = sum(abs(c) for _, c in equation["coef"])
                for q in equation["mod"]:
                    k = model.NewIntVar(-bound, bound, "k")
                    model.Add(expression == q * k).OnlyEnforceIf(lit)
            items.append({"kind": "equation", "state": name, "group": equation["group"],
                          "mod": equation["mod"], "coef": equation["coef"], "lit": lit,
                          "cost": orbit_count[equation["group"]]})
    pairs = []
    lattices = {}
    if use_homology:
        for index, pair in enumerate(data["homology"]):
            if pair["state"] not in name_of:
                continue
            pair["index"] = index
            pairs.append(pair)
            if pair["group"] not in lattices:
                lattices[pair["group"]] = np.load(
                    os.path.join(folder, "lat", f"{pair['group']}.npy")).astype(np.int64)
            ids = lattices[pair["group"]]
            blocked = pair["yes"] | pair["no"]
            vertices = sorted({int(ids[1 << j | pair["yes"]]) for j in range(pair["m"])
                               if not blocked >> j & 1})
            face = states[pair["state"]]["face"]
            lit = model.NewBoolVar("h")
            model.AddBoolOr([x[face].Not()] + [x[c] for c in vertices]).OnlyEnforceIf(lit)
            items.append({"kind": "homology", "state": name_of[pair["state"]],
                          "group": pair["group"], "p": pair["p"], "size": 0, "inside": [face],
                          "outside": vertices, "lit": lit, "cost": pair["m"]})

    def run(active, seconds, workers=2):
        model.ClearAssumptions()
        model.AddAssumptions([item["lit"] for item in active])
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = seconds
        solver.parameters.num_workers = workers
        status = solver.Solve(model)
        return status, solver

    started = time.time()
    seen = set()
    rounds = 0
    while True:
        rounds += 1
        status, solver = run(items, 1200)
        if status == cp_model.INFEASIBLE:
            break
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print("status UNKNOWN in the first phase", flush=True)
            return
        values = np.array([solver.Value(v) for v in x], dtype=np.int64)
        added = 0
        if use_homology:
            lines, selected_of = [], {}
            for pair in pairs:
                if not values[states[pair["state"]]["face"]]:
                    continue
                ids = lattices[pair["group"]]
                masks = np.arange(1 << pair["m"], dtype=np.int64)
                selected = masks[(masks & (pair["yes"] | pair["no"])) == 0]
                flags = values[ids[selected | pair["yes"]]].astype(np.uint8)
                free = pair["m"] - bin(pair["yes"] | pair["no"]).count("1")
                lines.append(f"{pair['index']} {free} {pair['p']} "
                             f"{np.packbits(flags, bitorder='little').tobytes().hex()}")
                selected_of[pair["index"]] = (selected, flags)
            result = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                  "fixed_complex_homology")], input="\n".join(lines) + "\n",
                                    capture_output=True, text=True, check=True).stdout
            for line in result.splitlines():
                fields = line.split()
                if fields[1] == "OK":
                    continue
                pair = data["homology"][int(fields[0])]
                size = int(fields[2])
                ids = lattices[pair["group"]]
                selected, flags = selected_of[pair["index"]]
                face = states[pair["state"]]["face"]
                inside = sorted({int(ids[int(selected[int(s)]) | pair["yes"]])
                                 for s in fields[4:]} | {face})
                local = np.arange(len(selected), dtype=np.int64)
                weight = np.zeros(len(selected), dtype=np.int64)
                for j in range(len(selected).bit_length()):
                    weight += (local >> j) & 1
                new_faces = selected[(weight == size + 1) & (flags == 0)]
                outside = sorted({int(c) for c in np.unique(ids[new_faces | pair["yes"]])})
                signature = (pair["index"], size, tuple(inside), tuple(outside))
                if signature in seen:
                    continue
                seen.add(signature)
                lit = model.NewBoolVar("h")
                model.AddBoolOr([x[c].Not() for c in inside] + [x[c] for c in outside]
                                ).OnlyEnforceIf(lit)
                items.append({"kind": "homology", "state": name_of[pair["state"]],
                              "group": pair["group"], "p": pair["p"], "size": size,
                              "inside": inside, "outside": outside, "lit": lit,
                              "cost": pair["m"]})
                added += 1
        print(f"round {rounds}: solution with {int(values.sum())} classes inside, "
              f"new clauses {added}, seconds {time.time() - started:.1f}", flush=True)
        if added == 0:
            print("status FEASIBLE: the assumption is not refuted", flush=True)
            return
    print(f"refuted after {rounds} rounds with {len(items)} items, "
          f"seconds {time.time() - started:.1f}", flush=True)

    # The assumptions that one single-threaded run needed, then a small model of them.
    status, solver = run(items, 3600, 1)
    if status != cp_model.INFEASIBLE:
        raise RuntimeError("the single-threaded run does not refute")
    wanted = set(solver.SufficientAssumptionsForInfeasibility())
    first = [item for item in items if item["lit"].Index() in wanted]
    print(f"assumptions that the solver used: {len(first)}, "
          f"seconds {time.time() - started:.1f}", flush=True)
    masks = [int(line) for line in open(os.path.join(folder, "classes.txt")).read().split("\n")[1:]
             if line]
    by_size = sorted(range(count), key=lambda c: bin(masks[c]).count("1"))
    below_of = {}
    for big, small in cover_pairs:
        below_of.setdefault(big, []).append(small)

    def classes_of(chosen):
        return sorted({states[root]["face"], data["complete"]} | set(forced)
                      | {c for item in chosen if item["kind"] == "equation"
                         for c, _ in item["coef"]}
                      | {c for item in chosen if item["kind"] == "homology"
                         for c in item["inside"] + item["outside"]})

    def induced_covers(used):
        position = {c: i for i, c in enumerate(used)}
        reach = {}          # class -> bit set of the used classes strictly below it
        for c in by_size:
            bits = 0
            for small in below_of.get(c, []):
                bits |= reach[small]
                if small in position:
                    bits |= 1 << position[small]
            reach[c] = bits
        induced = []
        for c in used:
            below = reach[c]
            inner = 0
            rest = below
            while rest:
                low = rest & -rest
                inner |= reach[used[low.bit_length() - 1]]
                rest ^= low
            rest = below & ~inner
            while rest:
                low = rest & -rest
                induced.append((c, used[low.bit_length() - 1]))
                rest ^= low
        return induced

    def small_model_of(chosen, used, induced):
        """A model of the chosen items alone, with a literal for every item and cover."""
        small = cp_model.CpModel()
        y = {c: small.NewBoolVar(f"y{c}") for c in used}
        small.Add(y[data["complete"]] == 0)
        small.Add(y[states[root]["face"]] == 1)
        for ident, value in forced.items():
            small.Add(y[ident] == value)
        item_lit = []
        for item in chosen:
            lit = small.NewBoolVar("i")
            if item["kind"] == "equation":
                expression = sum(c * y[i] for i, c in item["coef"])
                if not item["mod"]:
                    small.Add(expression == 0).OnlyEnforceIf(lit)
                else:
                    bound = sum(abs(c) for _, c in item["coef"])
                    for q in item["mod"]:
                        small.Add(expression == q * small.NewIntVar(-bound, bound, "k")
                                  ).OnlyEnforceIf(lit)
            else:
                small.AddBoolOr([y[c].Not() for c in item["inside"]]
                                + [y[c] for c in item["outside"]]).OnlyEnforceIf(lit)
            item_lit.append(lit)
        cover_lit = []
        for big, small_class in induced:
            lit = small.NewBoolVar("c")
            small.AddImplication(y[big], y[small_class]).OnlyEnforceIf(lit)
            cover_lit.append(lit)
        return small, item_lit, cover_lit

    def refuted(small, literals):
        small.ClearAssumptions()
        small.AddAssumptions(literals)
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 300
        solver.parameters.num_workers = 2
        return solver.Solve(small) == cp_model.INFEASIBLE

    # The items with many orbits are tried first, so that they are dropped when possible.
    first.sort(key=lambda item: -item["cost"])
    used = classes_of(first)
    induced = induced_covers(used)
    small, item_lit, cover_lit = small_model_of(first, used, induced)
    if not refuted(small, item_lit + cover_lit):
        raise RuntimeError("the small model does not refute the assumption")
    kept = minimize(list(range(len(first))),
                    lambda chosen: refuted(small, [item_lit[i] for i in chosen] + cover_lit))
    core = [first[i] for i in kept]
    print(f"core: {sum(1 for i in core if i['kind'] == 'equation')} equations, "
          f"{sum(1 for i in core if i['kind'] == 'homology')} homology clauses, orbit counts "
          f"{sorted(i['cost'] for i in core)}, seconds {time.time() - started:.1f}", flush=True)

    # The inclusions between the classes of the core that are needed.
    used = classes_of(core)
    induced = induced_covers(used)
    print(f"classes of the core {len(used)}, inclusions between them {len(induced)}", flush=True)
    small, item_lit, cover_lit = small_model_of(core, used, induced)
    if not refuted(small, item_lit + cover_lit):
        raise RuntimeError("the core with its inclusions does not refute the assumption")
    needed = [induced[i] for i in minimize(
        list(range(len(induced))),
        lambda chosen: refuted(small, item_lit + [cover_lit[i] for i in chosen]))]
    print(f"inclusions needed {len(needed)}, seconds {time.time() - started:.1f}", flush=True)
    for item in core:
        del item["lit"]
    with open(target, "w") as handle:
        json.dump({"n": n, "folder": os.path.basename(folder.rstrip("/")), "depth": depth,
                   "force": {str(c): v for c, v in forced.items()},
                   "empty": states[root]["face"], "complete": data["complete"],
                   "items": core, "inclusions": needed,
                   "masks": {str(c): masks[c] for c in used}}, handle)


if __name__ == "__main__":
    main()
