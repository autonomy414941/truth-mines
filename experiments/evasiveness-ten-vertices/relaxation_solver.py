"""Stage C: is there a nontrivial monotone graph property whose complex passes every test?

Variables: x_c for the classes (x_c = 1: the graphs of class c are faces), ne_s for the
states (ne_s = 1: the function of state s is treated as nonevasive).

Conditions:
  * x is monotone (covering pairs from stage B), the empty graph is a face, K_n is not;
  * ne(root) = 1;
  * ne_s implies every equation of s (the equations also hold when the yes-edges of s are no
    face, because then every term is 0);
  * ne_s implies, for a state with listed choices: the yes-edges of s are no face (the
    function of s is constant), or some choice has both children nonevasive;
  * with SMITH=1, for every pair (state s, group P of order a power of p): if ne_s and the
    yes-edges of s are a face, the fixed complex of P on the complex of s has no reduced
    homology modulo p. The condition "it has a vertex" is added at the start; the others are
    added as clauses when a solution breaks them, and the model is solved again.

ENUMERATE=m lists the solutions projected to the classes of level at most m (see
level.txt): after every solution its values on these classes are forbidden. The homology
clauses are kept in DIR/homology_clauses-DIGEST.jsonl and read again by later searches; DIGEST
is a hash of states.json and classes.txt, so clauses for other states or classes are not
read. A stored clause is not tested again when it is read. A wrong one can only remove
solutions: a solution is reported only after the homology program has answered "no homology"
for every complex of its nonevasive states. So an answer "no solution" depends on the stored
clauses. With VALUES the stored clauses are neither read nor written.
MAXDEPTH=d treats the states with d edges as final (no choice below them). PROPERTY=name
fixes every x to the value of a well-known property (see known_properties.py).
VALUES=file fixes every x to the values "x" of a JSON file; with a list "classes" of edge
masks in the file, the values belong to these representatives.
FORCE="name=value,..." adds conditions x(name) = value for the graphs k55, 2k5, petersen,
the circulant graphs circ-JUMPS (for example circ-1-3) on n vertices, and the graphs
edges-AB-CD-... that list the two ends of every edge as digits.

Usage: relaxation_solver.py DIR SECONDS [WORKERS]
"""
import hashlib
import json
import os
import subprocess
import sys
import time

import numpy as np
from ortools.sat.python import cp_model

import homology_answers


def named_graph(name, n):
    half = n // 2
    if name == "k55":
        return [(a, b) for a in range(half) for b in range(half, n)]
    if name == "2k5":
        return [(a, b) for a in range(n) for b in range(a + 1, n) if (a < half) == (b < half)]
    if name == "petersen":
        return ([(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
                + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
    if name.startswith("circ-"):
        jumps = [int(j) for j in name.split("-")[1:]]
        return sorted({tuple(sorted((v, (v + j) % n))) for v in range(n) for j in jumps})
    if name.startswith("edges-"):
        return [(int(word[0]), int(word[1])) for word in name.split("-")[1:]]
    raise ValueError(name)


def class_lookup(folder, n):
    """The class number of a graph that is given by its edges."""
    import itertools
    import pynauty
    pairs = list(itertools.combinations(range(n), 2))

    def certificate(edges):
        adjacency = {v: [] for v in range(n)}
        for a, b in edges:
            adjacency[min(a, b)].append(max(a, b))
        return pynauty.certificate(pynauty.Graph(n, adjacency_dict=adjacency))

    table = {}
    with open(os.path.join(folder, "classes.txt")) as handle:
        handle.readline()
        for ident, line in enumerate(handle):
            mask = int(line)
            table[certificate([pairs[i] for i in range(len(pairs)) if mask >> i & 1])] = ident
    return lambda edges: table[certificate(edges)]


def main():
    folder, seconds = sys.argv[1], float(sys.argv[2])
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    use_homology = os.environ.get("SMITH") == "1"
    max_depth = int(os.environ.get("MAXDEPTH", "99"))
    data = json.load(open(os.path.join(folder, "states.json")))
    states, n = data["states"], data["n"]
    count = int(open(os.path.join(folder, "classes.txt")).readline().split()[1])
    model = cp_model.CpModel()
    x = [model.NewBoolVar(f"x{i}") for i in range(count)]
    covers = 0
    for line in open(os.path.join(folder, "covers.txt")):
        big, small = map(int, line.split())
        model.AddImplication(x[big], x[small])
        covers += 1
    model.Add(x[data["complete"]] == 0)
    model.Add(x[states[data["root"]]["face"]] == 1)
    ne = {key: model.NewBoolVar(f"ne{i}") for i, key in enumerate(states)}
    model.Add(ne[data["root"]] == 1)
    equations = 0
    both_of = {}
    for key, state in states.items():
        active = ne[key]
        for equation in state["equations"]:
            expression = sum(c * x[i] for i, c in equation["coef"])
            equations += 1
            if not equation["mod"]:
                model.Add(expression == 0).OnlyEnforceIf(active)
            else:
                bound = sum(abs(c) for _, c in equation["coef"])
                for q in equation["mod"]:
                    k = model.NewIntVar(-bound, bound, "k")
                    model.Add(expression == q * k).OnlyEnforceIf(active)
        if state["choices"] and len(state["yes"]) + len(state["no"]) < max_depth:
            alternatives = [x[state["face"]].Not()]
            both_of[key] = []
            for choice in state["choices"]:
                both = model.NewBoolVar("both")
                model.AddImplication(both, ne[choice["yes"]])
                model.AddImplication(both, ne[choice["no"]])
                alternatives.append(both)
                both_of[key].append(both)
            model.AddBoolOr(alternatives).OnlyEnforceIf(active)
    known_property = os.environ.get("PROPERTY")
    if known_property:
        import known_properties as known
        with open(os.path.join(folder, "classes.txt")) as handle:
            handle.readline()
            for ident, line in enumerate(handle):
                inside = known.FACES[known_property](n, known.adjacency(n, int(line)))
                model.Add(x[ident] == int(inside))
    if os.environ.get("VALUES"):
        # The value of every class is given; only the nonevasive states are searched.
        given = json.load(open(os.environ["VALUES"]))
        values = given["x"]
        if "classes" in given:
            # The file names its own representatives, as edge masks in the form of
            # classes.txt; the classes of the folder may have another order.
            import itertools
            lookup = class_lookup(folder, n)
            pairs = list(itertools.combinations(range(n), 2))
            values = [None] * count
            for mask, value in zip(given["classes"], given["x"]):
                values[lookup([pairs[i] for i in range(len(pairs)) if mask >> i & 1])] = value
        if len(values) != count or None in values:
            raise ValueError("the given values do not fit the classes")
        for variable, value in zip(x, values):
            model.Add(variable == int(value))
    forced = [item for item in os.environ.get("FORCE", "").split(",") if item]
    if forced:
        lookup = class_lookup(folder, n)
        for item in forced:
            name, value = item.split("=")
            model.Add(x[lookup(named_graph(name, n))] == int(value))

    pairs_by_state = {}
    lattices = {}
    if use_homology:
        for index, pair in enumerate(data["homology"]):
            pair["index"] = index
            pairs_by_state.setdefault(pair["state"], []).append(pair)
            if pair["group"] not in lattices:
                lattices[pair["group"]] = np.load(
                    os.path.join(folder, "lat", f"{pair['group']}.npy")).astype(np.int64)
            ids = lattices[pair["group"]]
            blocked = pair["yes"] | pair["no"]
            vertices = {int(ids[1 << j | pair["yes"]]) for j in range(pair["m"])
                        if not blocked >> j & 1}
            model.AddBoolOr([ne[pair["state"]].Not(), x[states[pair["state"]]["face"]].Not()]
                            + [x[c] for c in sorted(vertices)])
    digest = hashlib.sha256()
    for name in ("states.json", "classes.txt"):
        digest.update(open(os.path.join(folder, name), "rb").read())
    cache = os.path.join(folder, f"homology_clauses-{digest.hexdigest()[:16]}.jsonl")
    known_clauses = {}
    stored = use_homology and not os.environ.get("VALUES")
    if stored and os.path.exists(cache):
        for line in open(cache):
            state_key, cycle, outside = json.loads(line)
            if state_key not in ne or not cycle or not all(
                    type(c) is int and 0 <= c < count for c in cycle + outside):
                raise ValueError("a stored homology clause does not fit the system")
            known_clauses[(state_key, tuple(cycle), tuple(outside))] = 0
            model.AddBoolOr([ne[state_key].Not()] + [x[c].Not() for c in cycle]
                            + [x[c] for c in outside])
    core = []
    if os.environ.get("ENUMERATE"):
        levels = [int(line) for line in open(os.path.join(folder, "level.txt"))]
        core = [i for i, value in enumerate(levels) if value <= int(os.environ["ENUMERATE"])]
    projections = []
    print(f"clauses read {len(known_clauses)}, core classes {len(core)}", flush=True)
    print(f"classes {count}, covers {covers}, states {len(states)}, equations {equations}, "
          f"homology pairs {len(data['homology']) if use_homology else 0}", flush=True)

    started = time.time()
    rounds = 0
    clauses = 0
    while True:
        rounds += 1
        left = seconds - (time.time() - started)
        if left <= 0:
            print("status UNKNOWN (time limit between rounds)", flush=True)
            break
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = left
        solver.parameters.num_workers = workers
        solver.parameters.log_search_progress = bool(os.environ.get("LOG"))
        status = solver.Solve(model)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print("status", solver.StatusName(status), f"round {rounds}, clauses {clauses}, "
                  f"seconds {time.time() - started:.1f}", flush=True)
            if core:
                fixed = sum(1 for i in range(len(core))
                            if len({p[i] for p in projections}) == 1)
                print(f"core solutions {len(projections)}, core classes with one value "
                      f"{fixed} of {len(core)}", flush=True)
            break
        values = np.array([solver.Value(v) for v in x], dtype=np.int64)
        live = {key: solver.Value(v) for key, v in ne.items()}
        # The states of one decision tree that the solution describes.
        needed, stack = [], [data["root"]]
        while stack:
            key = stack.pop()
            if key in needed:
                continue
            needed.append(key)
            state = states[key]
            if key in both_of and values[state["face"]]:
                chosen = next(choice for choice, both in zip(state["choices"], both_of[key])
                              if solver.Value(both))
                stack.extend([chosen["yes"], chosen["no"]])
        added = broken = 0
        if use_homology:
            lines, selected_of, vertices_of = [], {}, {}
            # Every state whose yes-edges are a face is tested, also outside the tree: its
            # clauses start with "the state is not nonevasive" and hold for every solution.
            for key in pairs_by_state:
                if not values[states[key]["face"]]:
                    continue
                if len(states[key]["yes"]) + len(states[key]["no"]) > max_depth:
                    continue
                for pair in pairs_by_state.get(key, []):
                    ids = lattices[pair["group"]]
                    masks = np.arange(1 << pair["m"], dtype=np.int64)
                    selected = masks[(masks & (pair["yes"] | pair["no"])) == 0]
                    flags = values[ids[selected | pair["yes"]]].astype(np.uint8)
                    free = pair["m"] - bin(pair["yes"] | pair["no"]).count("1")
                    lines.append(f"{pair['index']} {free} {pair['p']} "
                                 f"{np.packbits(flags, bitorder='little').tobytes().hex()}")
                    selected_of[pair["index"]] = (selected, flags)
                    vertices_of[str(pair["index"])] = free
            result = subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                  "fixed_complex_homology")], input="\n".join(lines) + "\n",
                                    capture_output=True, text=True, check=True).stdout
            answers = homology_answers.read(result, vertices_of)
            for ident, size, sets in ((ident, size, sets) for ident, found in answers.items()
                                      for size, sets in found):
                pair = data["homology"][int(ident)]
                ids = lattices[pair["group"]]
                selected, flags = selected_of[pair["index"]]
                cycle = {int(ids[int(s_local_to_global(selected, s)) | pair["yes"]])
                         for s in sets}
                local = np.arange(len(selected), dtype=np.int64)
                weight = np.zeros(len(selected), dtype=np.int64)
                for j in range(len(selected).bit_length()):
                    weight += (local >> j) & 1
                new_faces = selected[(weight == size + 1) & (flags == 0)]
                outside = {int(c) for c in np.unique(ids[new_faces | pair["yes"]])}
                if not all(values[c] for c in cycle) or any(values[c] for c in outside):
                    raise RuntimeError("a homology clause does not exclude the solution")
                signature = (pair["state"], tuple(sorted(cycle)), tuple(sorted(outside)))
                if signature in known_clauses:
                    if live[pair["state"]] and known_clauses[signature] < rounds:
                        raise RuntimeError("a homology clause of an earlier round is broken")
                    continue
                known_clauses[signature] = rounds
                if stored:
                    with open(cache, "a") as handle:
                        handle.write(json.dumps([pair["state"], sorted(cycle), sorted(outside)])
                                     + "\n")
                model.AddBoolOr([ne[pair["state"]].Not()] + [x[c].Not() for c in sorted(cycle)]
                                + [x[c] for c in sorted(outside)])
                added += 1
                if live[pair["state"]]:
                    broken += 1
        clauses += added
        inside = int(values.sum())
        print(f"round {rounds}: solution with {inside} of {count} classes inside, "
              f"{sum(live.values())} states nonevasive, tree states {len(needed)}, "
              f"new clauses {added} ({broken} broken now), "
              f"seconds {time.time() - started:.1f}", flush=True)
        if broken == 0 and core:
            # Record the values on the core classes, forbid them and go on.
            projections.append([int(values[c]) for c in core])
            model.AddBoolOr([x[c].Not() if values[c] else x[c] for c in core])
            with open(os.environ.get("PROJECTIONS", os.path.join(folder, "core.jsonl")),
                      "a") as handle:
                handle.write(json.dumps(projections[-1]) + "\n")
            print(f"core solution {len(projections)}", flush=True)
            continue
        if broken == 0:
            print("status", solver.StatusName(status), f"round {rounds}, clauses {clauses}, "
                  f"seconds {time.time() - started:.1f}", flush=True)
            target = os.environ.get("SOLUTION", os.path.join(folder, "solution.json"))
            with open(target, "w") as handle:
                json.dump({"x": [int(v) for v in values], "ne": live, "tree": needed}, handle)
            break
        model.ClearHints()
        for variable, value in zip(x, values):
            model.AddHint(variable, int(value))


def s_local_to_global(selected, local):
    """The orbit set of the group for a set of free orbits that is given by its local mask."""
    return selected[local]


if __name__ == "__main__":
    main()
