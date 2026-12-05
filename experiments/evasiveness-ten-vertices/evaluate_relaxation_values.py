"""Decide without a solver whether given values satisfy the larger system.

The values x of the classes are given. A state *passes* when

  * every equation of the state holds for x;
  * if its yes-edges are a face: for every listed group of prime power order, the fixed
    complex of the state has no reduced homology modulo p (fixed_complex_homology computes
    this, and an answer is required for every complex);
  * if its yes-edges are a face and the state lists next edges: for some next edge, the two
    states after the answers "yes" and "no" pass.

The states with DEPTH answered edges are final: they list no next edges, and nothing more
is asked of them. So the states are decided from the deepest to the root. The values satisfy
the system when x is monotone on the listed subgraph relations, the graph without edges has
the value 1, the complete graph has the value 0, and the root passes. By induction from the
deepest states, a state that does not pass is nonevasive in no solution, so no search is
needed, and relaxation_solver.py and OR-Tools are not used.

The program computes the tree of questions again: with state_key of state_equations.py it
finds, for every state that is not final and every edge without an answer, the two states
after the answers, and it refuses a folder whose states, next edges or face classes differ
or whose final states do not have DEPTH answered edges.
It takes the equations, the homology tests, the classes and the subgraph relations from the
folder as state_equations.py and subgraph_order wrote them.

The program needs NumPy and pynauty and the binary fixed_complex_homology next to this file.

Usage: evaluate_relaxation_values.py DIR VALUES.json DEPTH
"""
import itertools
import json
import os
import subprocess
import sys

import numpy as np
import pynauty

import homology_answers
import state_equations


def canonical(n, edges):
    adjacency = {v: [] for v in range(n)}
    for a, b in edges:
        adjacency[min(a, b)].append(max(a, b))
    return pynauty.certificate(pynauty.Graph(n, adjacency_dict=adjacency))


def values_of(folder, n, given):
    """(the value of every class of the folder, from a file with its own representatives;
    the class of every graph by its canonical form)."""
    pairs = list(itertools.combinations(range(n), 2))

    def edges_of(mask):
        return [pairs[i] for i in range(len(pairs)) if mask >> i & 1]

    with open(os.path.join(folder, "classes.txt")) as handle:
        count = int(handle.readline().split()[1])
        number = {canonical(n, edges_of(int(line))): ident for ident, line in enumerate(handle)}
    if len(number) != count:
        raise SystemExit("two classes of the folder are isomorphic")
    if len(given["classes"]) != count or len(given["x"]) != count:
        raise SystemExit("the file does not list every class once")
    values = [None] * count
    for mask, value in zip(given["classes"], given["x"]):
        if not 0 <= mask < 1 << len(pairs) or value not in (0, 1):
            raise SystemExit("the file has an entry that is no graph or no value")
        ident = number.get(canonical(n, edges_of(mask)))
        if ident is None or values[ident] is not None:
            raise SystemExit("the file does not list every class once")
        values[ident] = value
    return np.array(values, dtype=np.int64), number


def require_tree(data, n, number, deepest):
    """An error unless the states of the folder are the tree of questions up to deepest
    answered edges, with their face classes."""
    states = data["states"]
    pairs = list(itertools.combinations(range(n), 2))
    different = SystemExit("the states of the folder are not the tree of questions")
    if data["root"] != state_equations.state_key(n, [], []) or data["root"] not in states \
            or data["complete"] != number[canonical(n, pairs)] \
            or any(len(state["yes"]) + len(state["no"]) > deepest for state in states.values()):
        raise different
    for key, state in states.items():
        yes, no = state["yes"], state["no"]
        used = set(map(tuple, yes)) | set(map(tuple, no))
        if key != state_equations.state_key(n, yes, no) or len(used) != len(yes) + len(no) \
                or state["face"] != number.get(canonical(n, yes)):
            raise different
        after = set()
        if len(used) < deepest:
            after = {(state_equations.state_key(n, yes + [list(edge)], no),
                      state_equations.state_key(n, yes, no + [list(edge)]))
                     for edge in pairs if edge not in used}
        listed = [(choice["yes"], choice["no"]) for choice in state["choices"]]
        if set(listed) != after or len(listed) != len(after) \
                or any(child not in states for both in listed for child in both):
            raise different


def main():
    folder, path, deepest = sys.argv[1], sys.argv[2], int(sys.argv[3])
    data = json.load(open(os.path.join(folder, "states.json")))
    states, n = data["states"], data["n"]
    x, number = values_of(folder, n, json.load(open(path)))
    require_tree(data, n, number, deepest)
    if x[states[data["root"]]["face"]] != 1 or x[data["complete"]] != 0:
        raise SystemExit("FAILED: the values are trivial")
    covers = 0
    for line in open(os.path.join(folder, "covers.txt")):
        big, small = map(int, line.split())
        covers += 1
        if x[big] > x[small]:
            raise SystemExit("FAILED: the values are not monotone")

    def depth(key):
        return len(states[key]["yes"]) + len(states[key]["no"])

    equations = 0
    passes = {}
    for key, state in states.items():
        passes[key] = True
        for equation in state["equations"]:
            equations += 1
            total = sum(c * int(x[i]) for i, c in equation["coef"])
            if any(total % q for q in equation["mod"]) if equation["mod"] else total != 0:
                passes[key] = False

    lines, wanted = [], {}
    lattices = {}
    for index, pair in enumerate(data["homology"]):
        if not x[states[pair["state"]]["face"]]:
            continue
        if pair["group"] not in lattices:
            lattices[pair["group"]] = np.load(
                os.path.join(folder, "lat", f"{pair['group']}.npy")).astype(np.int64)
        ids = lattices[pair["group"]]
        blocked = pair["yes"] | pair["no"]
        masks = np.arange(1 << pair["m"], dtype=np.int64)
        # In increasing order, the unions of free orbits are numbered by their free bits.
        free = masks[(masks & blocked) == 0]
        flags = x[ids[free | pair["yes"]]].astype(np.uint8)
        vertices = pair["m"] - bin(blocked).count("1")
        lines.append(f"{index} {vertices} {pair['p']} "
                     f"{np.packbits(flags, bitorder='little').tobytes().hex()}")
        wanted[str(index)] = (pair["state"], vertices)
    here = os.path.dirname(os.path.abspath(__file__))
    answer = subprocess.run([os.path.join(here, "fixed_complex_homology")],
                            input="\n".join(lines) + "\n", capture_output=True, text=True,
                            check=True).stdout
    cycles = homology_answers.read(answer, {index: vertices
                                            for index, (_, vertices) in wanted.items()})
    with_homology = 0
    for index, found in cycles.items():
        if found:
            with_homology += 1
            passes[wanted[index][0]] = False

    for key in sorted(states, key=depth, reverse=True):
        state = states[key]
        if passes[key] and state["choices"] and x[state["face"]]:
            passes[key] = any(passes[choice["yes"]] and passes[choice["no"]]
                              for choice in state["choices"])
    print(f"classes {len(x)}, faces {int(x.sum())}, covers {covers}, states {len(states)}, "
          f"answered edges of the final states {deepest}, "
          f"equations {equations}, complexes tested {len(wanted)} of {len(data['homology'])}, "
          f"complexes with homology {with_homology}, states that pass "
          f"{sum(passes.values())}")
    if not passes[data["root"]]:
        raise SystemExit("FAILED: the root does not pass")
    print("OK: the values satisfy the system")


if __name__ == "__main__":
    main()
