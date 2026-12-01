#!/usr/bin/env python3
"""Cross-check the census with direct enumeration of acyclic edge subsets."""

import argparse
import csv
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod
from pathlib import Path
from subprocess import run


def read_graph6(line):
    n = ord(line[0]) - 63
    bits = "".join(f"{ord(c) - 63:06b}" for c in line[1:])
    edges = [(u, v) for v in range(n) for u in range(v)]
    return n, tuple(edge for edge, bit in zip(edges, bits) if bit == "1")


def forest_masks(n, edges):
    """Visit each forest once, adding edges in increasing order."""
    parent = list(range(n))

    def root(u):
        while parent[u] != u:
            u = parent[u]
        return u

    def visit(start, mask):
        yield mask
        for i in range(start, len(edges)):
            u, v = edges[i]
            u, v = root(u), root(v)
            if u != v:
                parent[u] = v
                yield from visit(i + 1, mask | (1 << i))
                parent[u] = u

    yield from visit(0, 0)


def margin(total, e, f, both):
    return e * f - total * both


def paths_through_edges(n, edges):
    """List pairs in a common cycle by searching simple closed paths."""
    neighbors = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        neighbors[u].append((v, i))
        neighbors[v].append((u, i))

    def visit(start, path, used):
        for v, i in neighbors[path[-1]]:
            if v == start and len(path) >= 3:
                yield tuple(used + [i])
            if v > start and v not in path:
                yield from visit(start, path + [v], used + [i])

    pairs = set()
    for start in range(n):
        for cycle in visit(start, [start], []):
            pairs.update(combinations(sorted(cycle), 2))
    return pairs


METRICS = ("graphs", "pairs", "positive", "negative", "zero_within_block", "nonzero_between_blocks")


def verify_small(census, geng):
    for n in range(1, 6):
        catalogue = run([geng, "-q", str(n)], check=True, capture_output=True, text=True).stdout
        counts = dict(csv.reader(run([census, str(n), "--counts"], input=catalogue,
                                     check=True, capture_output=True, text=True).stdout.splitlines()))
        census_output = run([census, str(n)], input=catalogue, check=True,
                            capture_output=True, text=True).stdout
        actual = list(csv.DictReader(census_output.splitlines()))
        expected = [[0] * len(METRICS) for _ in actual]
        for record in catalogue.splitlines():
            _, edges = read_graph6(record)
            forests = list(forest_masks(n, edges))
            assert len(forests) == int(counts[record]), record

            row = expected[len(edges)]
            row[0] += 1
            common_cycle = paths_through_edges(n, edges)
            for e, f in combinations(range(len(edges)), 2):
                e_count = sum(bool(mask & (1 << e)) for mask in forests)
                f_count = sum(bool(mask & (1 << f)) for mask in forests)
                both = sum(bool(mask & (1 << e)) and bool(mask & (1 << f)) for mask in forests)
                gap = margin(len(forests), e_count, f_count, both)
                row[1] += 1
                row[2] += gap > 0
                row[3] += gap < 0
                row[4] += gap == 0 and (e, f) in common_cycle
                row[5] += gap != 0 and (e, f) not in common_cycle

        assert [[int(row[key]) for key in METRICS] for row in actual] == expected, n
        print(f"order {n}: matched counts and pair classifications on {len(counts)} graphs")


def partitions(n, minimum=1):
    if not n:
        yield ()
    for part in range(minimum, n + 1):
        for rest in partitions(n - part, part):
            yield (part, *rest)


def unlabeled_graph_counts(n):
    """Apply Burnside's lemma to the edge subsets, grouped by edge count."""
    m = comb(n, 2)
    counts = [0] * (m + 1)
    for cycle_lengths in partitions(n):
        image = []
        for length in cycle_lengths:
            start = len(image)
            image.extend(range(start + 1, start + length))
            image.append(start)
        stabilizer = prod(length**k * factorial(k)
                          for length, k in Counter(cycle_lengths).items())
        multiplicity = factorial(n) // stabilizer
        fixed = [1] + [0] * m
        unseen = set(combinations(range(n), 2))
        while unseen:
            first = unseen.pop()
            edge = tuple(sorted(image[v] for v in first))
            length = 1
            while edge != first:
                unseen.remove(edge)
                edge = tuple(sorted(image[v] for v in edge))
                length += 1
            for k in range(m, length - 1, -1):
                fixed[k] += fixed[k - length]
        counts = [a + multiplicity * b for a, b in zip(counts, fixed)]
    assert all(count % factorial(n) == 0 for count in counts)
    return [count // factorial(n) for count in counts]


def verify_witnesses(report, n):
    best = None
    checked = 0
    with report.open() as stream:
        rows = list(csv.DictReader(stream))
        totals = unlabeled_graph_counts(n)
        assert [int(row["edges"]) for row in rows] == list(range(len(totals)))
        assert [int(row["graphs"]) for row in rows] == totals
        print(f"order {n}: all edge-count totals match Burnside's lemma")
        for row in rows:
            assert int(row["pairs"]) == int(row["graphs"]) * comb(int(row["edges"]), 2), row
            record = row["witness_graph6"]
            if not record:
                assert int(row["positive"]) + int(row["negative"]) == 0, row
                continue
            order, edges = read_graph6(record)
            assert order == n, row
            assert len(edges) == int(row["edges"]), row
            e, f = (1 << edges.index(tuple(map(int, row[key].split("-"))))
                    for key in ("edge_e", "edge_f"))
            assert e != f, row
            counts = [0, 0, 0, 0]
            for mask in forest_masks(n, edges):
                counts[bool(mask & e) + 2 * bool(mask & f)] += 1
            total = sum(counts)
            gap = counts[1] * counts[2] - counts[0] * counts[3]
            assert total == int(row["witness_forests"]), row
            assert gap == int(row["min_nonzero_margin"]), row
            value = Fraction(gap, total**2)
            if best is None or value < best[0]:
                best = (value, record, row["edge_e"], row["edge_f"], counts)
            checked += 1
    print(f"{checked} reported witnesses match direct enumeration")
    print(f"least nonzero margin and its witness: {best}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("census")
    parser.add_argument("report", type=Path)
    parser.add_argument("--order", type=int, default=9)
    parser.add_argument("--geng", default="nauty-geng")
    args = parser.parse_args()
    verify_small(args.census, args.geng)
    verify_witnesses(args.report, args.order)


if __name__ == "__main__":
    main()
