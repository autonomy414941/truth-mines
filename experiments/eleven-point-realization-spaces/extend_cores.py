"""Matroids on at most MAX_POINTS elements built from given cores by adding points on lines.

A point is added either as the meet of two lines of the current matroid that share no point (no parameter) or as
a point on one line (one parameter).  A line here is a line of the matroid or a pair of points on no line.  Every
matroid whose core is a given core arises this way, in the reverse of an order in which its other elements are
deleted; its realization space has dimension at least the number of points added on one line, so a matroid whose
realization space has dimension at most 1 needs at most one such point and no free point.  The output keeps one
row (Corey-Luber format, frame of the core) per isomorphism class, with the fewest points on one line.
Usage: extend_cores.py CORE_ROWS MAX_POINTS MAX_LINE_POINTS OUT_ROWS
"""
import itertools
import sys

import pynauty

from realization_spaces import Matroid, triples_colex


def certificate(n, lines):
    adj = {i: [] for i in range(n + len(lines))}
    for j, line in enumerate(lines):
        adj[n + j] = sorted(line)
    coloring = [set(range(n)), set(range(n, n + len(lines)))] if lines else [set(range(n))]
    graph = pynauty.Graph(n + len(lines), adjacency_dict=adj, vertex_coloring=coloring)
    return pynauty.certificate(graph) + bytes([len(lines)])


def row_of(n, frame, lines):
    nb = {t for t in itertools.combinations(range(n), 3) if any(set(t) <= l for l in lines)}
    return "".join("*" if i in frame else "0" for i in range(n)) + "".join("0" if t in nb else "*" for t in triples_colex(n))


def children(n, lines):
    """(lines of the extension, points added on one line) for every one-point extension by a meet or a line point."""
    covered = {frozenset(p) for l in lines for p in itertools.combinations(sorted(l), 2)}
    spans = list(lines) + [frozenset(p) for p in itertools.combinations(range(n), 2) if frozenset(p) not in covered]
    q = n
    for s in spans:
        yield [l | {q} if l == s else l for l in lines] + ([s | {q}] if len(s) == 2 else []), 1
    for s1, s2 in itertools.combinations(spans, 2):
        if not s1 & s2:
            yield [l | {q} if l in (s1, s2) else l for l in lines] + [s | {q} for s in (s1, s2) if len(s) == 2], 0


def main():
    cores = [Matroid.from_row(r) for r in open(sys.argv[1]).read().split()]
    max_points, max_line, out = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
    best = {}
    level = {}
    for m in cores:
        lines = [frozenset(l) for l in m.lines()]
        level[certificate(m.n, [sorted(l) for l in lines])] = (m.n, m.frame, lines, 0)
    found = {}
    while level:
        nxt = {}
        for n, frame, lines, used in level.values():
            if n == max_points:
                continue
            for new, cost in children(n, lines):
                if used + cost > max_line:
                    continue
                c = certificate(n + 1, [sorted(l) for l in new])
                if c not in nxt or nxt[c][3] > used + cost:
                    nxt[c] = (n + 1, frame, new, used + cost)
        for c, v in nxt.items():
            if c not in found or found[c][3] > v[3]:
                found[c] = v
        level = nxt
    with open(out, "w") as f:
        for n, frame, lines, used in sorted(found.values(), key=lambda v: (v[0], v[3])):
            f.write(row_of(n, frame, lines) + "\n")
    counts = {}
    for n, _, _, used in found.values():
        counts[(n, used)] = counts.get((n, used), 0) + 1
    print(sorted(counts.items()))


if __name__ == "__main__":
    main()
