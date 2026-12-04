"""Simple rank-3 matroids on n elements up to isomorphism, and those with the 3-lines property.

A simple rank-3 matroid is a family of lines: subsets of at least 3 elements that meet pairwise in at most one
element, not all elements on one line.  The families are built breadth first by the number of lines, and
isomorphism classes are told apart by the nauty certificate of the point-line incidence graph.  A matroid has
the 3-lines property when every element lies on at least three lines.  The output rows are in the Corey-Luber
format, with the first 4-subset in lex order that has no three elements on a line as frame.
Usage: enumerate_cores.py N OUT_ROWS
"""
import itertools
import sys

import pynauty

from realization_spaces import triples_colex


def certificate(n, lines):
    adj = {i: [] for i in range(n + len(lines))}
    for j, line in enumerate(lines):
        adj[n + j] = sorted(line)
    coloring = [set(range(n)), set(range(n, n + len(lines)))] if lines else [set(range(n))]
    graph = pynauty.Graph(n + len(lines), adjacency_dict=adj, vertex_coloring=coloring)
    return pynauty.certificate(graph) + bytes([len(lines)])


def line_families(n):
    subsets = [frozenset(s) for r in range(3, n + 1) for s in itertools.combinations(range(n), r)]
    level = {certificate(n, []): ()}
    found = dict(level)
    while level:
        nxt = {}
        for lines in level.values():
            for s in subsets:
                if all(len(s & l) <= 1 for l in lines):
                    new = tuple(sorted(lines + (s,), key=sorted))
                    c = certificate(n, list(new))
                    if c not in found and c not in nxt:
                        nxt[c] = new
        found.update(nxt)
        level = nxt
    return [lines for lines in found.values() if not any(len(l) == n for l in lines)]


def row(n, lines):
    nb = {t for t in itertools.combinations(range(n), 3) if any(set(t) <= l for l in lines)}
    frame = next(f for f in itertools.combinations(range(n), 4) if not any(t in nb for t in itertools.combinations(f, 3)))
    return "".join("*" if i in frame else "0" for i in range(n)) + "".join("0" if t in nb else "*" for t in triples_colex(n))


def main():
    n = int(sys.argv[1])
    families = line_families(n)
    cores = [ls for ls in families if all(sum(i in l for l in ls) >= 3 for i in range(n))]
    with open(sys.argv[2], "w") as f:
        for ls in cores:
            f.write(row(n, ls) + "\n")
    print({"elements": n, "simple_rank_3": len(families), "three_lines": len(cores)})


if __name__ == "__main__":
    main()
