"""Check which pattern and which column each stored solution of the larger system shows
(standard library only).

A stored solution relaxation-solution-pattern-K.json lists representatives of 7,900
isomorphism classes of graphs on ten vertices (edge masks: bit i is the i-th pair (a, b),
a < b, in lexicographic order) and a value 0 or 1 for each. This program

  * checks that the 7,900 representatives are graphs and that no two are isomorphic;
  * finds among them the 32 classes of karp10-partial-patterns.json and the 20 transitive
    graphs of transitive_graphs.py, by an isomorphism test;
  * checks that, among these 32 classes, solution K has the value 1 on exactly the classes
    of pattern K;
  * checks that the solutions of the patterns 1 to 4 show column B and those of the patterns
    5 to 8 column B*;
  * checks that the solutions of the patterns 8, 7, 5 and 3 are the duals of the solutions of
    the patterns 1, 2, 4 and 6: a graph has the value 1 in the dual when its complement has
    the value 0;
  * checks the first four columns of pattern-outcomes.tsv against the solutions.

It does not check that the values satisfy the conditions of the larger system. That check
needs the system and evaluate_relaxation_values.py; see README.md.
"""
import itertools
import json
import os
import sys

import graph_tools
import transitive_graphs as transitive

N = 10
PAIRS = list(itertools.combinations(range(N), 2))
HERE = os.path.dirname(os.path.abspath(__file__))
DUALS = {8: 1, 7: 2, 5: 4, 3: 6}


def fail(message):
    print("FAILED:", message)
    sys.exit(1)


def edges_of(mask):
    return [PAIRS[i] for i in range(len(PAIRS)) if mask >> i & 1]


def main():
    patterns = json.load(open(os.path.join(HERE, "karp10-partial-patterns.json")))
    solutions = {}
    for k in range(1, 9):
        data = json.load(open(os.path.join(HERE, f"relaxation-solution-pattern-{k}.json")))
        if data["n"] != N or len(data["classes"]) != len(data["x"]):
            fail(f"solution {k} has a wrong shape")
        if set(data["x"]) != {0, 1}:
            fail(f"solution {k} has values other than 0 and 1")
        solutions[k] = data
    masks = solutions[1]["classes"]
    if any(solutions[k]["classes"] != masks for k in solutions):
        fail("the solutions list different classes")
    if len(masks) != 7900 or any(type(m) is not int or not 0 <= m < 1 << len(PAIRS)
                                 for m in masks):
        fail("the classes are not 7,900 graphs")
    classes = graph_tools.Classes(N)
    for position, mask in enumerate(masks):
        if classes.find(edges_of(mask))[0] != position:
            fail("two representatives are isomorphic")

    def number(edges, what):
        ident, _ = classes.find(edges, create=False)
        if ident is None:
            fail(f"{what} is not among the classes")
        return ident

    empty, complete = number([], "the graph without edges"), number(PAIRS, "the complete graph")
    for k, data in solutions.items():
        if data["x"][empty] != 1 or data["x"][complete] != 0:
            fail(f"solution {k} is trivial")
    of_label = {c["label"]: number([tuple(e) for e in c["edges"]], f"class {c['label']}")
                for c in patterns["classes"]}
    if len(set(of_label.values())) != 32:
        fail("the 32 classes are not different")
    of_name = {name: number(transitive.named_graph(name), f"G_{name}") for name in transitive.NAMES}
    print(f"classes {len(masks)}; the 32 pattern classes and the {len(of_name)} transitive "
          "graphs are among them")
    rows = [line.rstrip("\n").split("\t")
            for line in open(os.path.join(HERE, "pattern-outcomes.tsv"))]
    if rows[0][:4] != ["pattern", "pattern classes with value 1", "column",
                       "faces among the 7900 classes"] \
            or [row[0] for row in rows[1:]] != [str(k) for k in range(1, 9)]:
        fail("pattern-outcomes.tsv does not have its heading and one row for every pattern")
    table = {int(row[0]): row[1:4] for row in rows[1:]}
    for k, data in sorted(solutions.items()):
        x = data["x"]
        inside = sorted(label for label, ident in of_label.items() if x[ident])
        column = "".join(str(x[of_name[name]]) for name in transitive.NAMES)
        wanted = transitive.COLUMNS["B" if k <= 4 else "B*"]
        print(f"solution {k}: faces {sum(x)}, pattern classes inside {len(inside)}, "
              f"column {column}")
        if inside != sorted(patterns["patterns"][str(k)]):
            fail(f"solution {k} does not show pattern {k}")
        if column != wanted:
            fail(f"solution {k} does not show the expected column")
        if table[k] != [str(len(inside)), "B" if k <= 4 else "B*", str(sum(x))]:
            fail(f"pattern-outcomes.tsv has other numbers for solution {k}")
    everything = set(PAIRS)
    complement = [number(sorted(everything - set(edges_of(mask))), "a complement")
                  for mask in masks]
    for dual, k in sorted(DUALS.items()):
        x, y = solutions[k]["x"], solutions[dual]["x"]
        if any(y[i] != 1 - x[complement[i]] for i in range(len(masks))):
            fail(f"solution {dual} is not the dual of solution {k}")
        print(f"solution {dual} is the dual of solution {k}")
    print("OK: the eight stored solutions show the eight patterns")


if __name__ == "__main__":
    main()
