#!/usr/bin/env python3
"""Cross-check the census with direct enumeration of acyclic edge subsets."""

import argparse
import csv
import re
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
                assert forests_after_contraction(n, edges, (e, f)) == both, (record, e, f)
                gap = margin(len(forests), e_count, f_count, both)
                row[1] += 1
                row[2] += gap > 0
                row[3] += gap < 0
                row[4] += gap == 0 and (e, f) in common_cycle
                row[5] += gap != 0 and (e, f) not in common_cycle

        assert [[int(row[key]) for key in METRICS] for row in actual] == expected, n
        print(f"order {n}: matched counts, two-edge contractions and pairs on {len(counts)} graphs")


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


def biconnected_graph_counts(n, geng):
    result = run([geng, "-C", "-u", "-v", str(n)], check=True, capture_output=True, text=True)
    counts = [0] * (comb(n, 2) + 1)
    for count, edges in re.findall(r"^>C (\d+) graphs with (\d+) edges$", result.stderr, re.M):
        counts[int(edges)] = int(count)
    generated = re.search(r"^>Z (\d+) graphs generated", result.stderr, re.M)
    assert generated and 0 < sum(counts) == int(generated[1]), result.stderr
    return counts


def forests_after_contraction(n, edges, contracted=()):
    """Count forests with the marked edges, keeping contracted parallel edges distinct."""
    labels = list(range(n))
    for i in contracted:
        u, v = edges[i]
        old, new = labels[u], labels[v]
        labels = [new if label == old else label for label in labels]
    compact = {label: index for index, label in enumerate(sorted(set(labels)))}
    size = len(compact)
    weights = [[0] * size for _ in range(size)]
    for u, v in edges:
        a, b = compact[labels[u]], compact[labels[v]]
        if a != b:
            weights[a][b] += 1
            weights[b][a] += 1

    limit = 1 << size
    crossing = [[0] * limit for _ in range(size)]
    for v, row in enumerate(crossing):
        for subset in range(1, limit):
            bit = subset & -subset
            row[subset] = row[subset ^ bit] + weights[v][bit.bit_length() - 1]
    trees = [0] * limit
    forests = [1] + [0] * (limit - 1)
    for subset in range(1, limit):
        root_bit = subset & -subset
        rest = subset ^ root_bit
        if not rest:
            trees[subset] = 1
        else:
            root = root_bit.bit_length() - 1
            second_bit = rest & -rest
            free = rest ^ second_bit
            extra = free
            while True:
                side = extra | second_bit
                trees[subset] += trees[side] * trees[subset ^ side] * crossing[root][side]
                if not extra:
                    break
                extra = (extra - 1) & free

        outside = rest
        while True:
            forests[subset] += trees[subset ^ outside] * forests[outside]
            if not outside:
                break
            outside = (outside - 1) & rest
    return forests[-1]


def witness_counts(n, edges, e, f):
    if n <= 9:
        counts = [0, 0, 0, 0]
        for mask in forest_masks(n, edges):
            counts[bool(mask & (1 << e)) + 2 * bool(mask & (1 << f))] += 1
        return counts
    total = forests_after_contraction(n, edges)
    with_e = forests_after_contraction(n, edges, (e,))
    with_f = forests_after_contraction(n, edges, (f,))
    with_both = forests_after_contraction(n, edges, (e, f))
    return [total - with_e - with_f + with_both, with_e - with_both, with_f - with_both, with_both]


def verify_witnesses(report, n, geng, biconnected_only):
    best = None
    checked = 0
    with report.open() as stream:
        rows = list(csv.DictReader(stream))
        totals = biconnected_graph_counts(n, geng) if biconnected_only else unlabeled_graph_counts(n)
        assert [int(row["edges"]) for row in rows] == list(range(len(totals)))
        assert [int(row["graphs"]) for row in rows] == totals
        reference = "geng -C" if biconnected_only else "Burnside's lemma"
        print(f"order {n}: all edge-count totals match {reference}")
        for row in rows:
            assert int(row["pairs"]) == int(row["graphs"]) * comb(int(row["edges"]), 2), row
            assert all(int(row[key]) == 0 for key in METRICS[3:]), row
            if biconnected_only:
                assert row["positive"] == row["pairs"], row
            record = row["witness_graph6"]
            if not record:
                assert int(row["positive"]) + int(row["negative"]) == 0, row
                continue
            order, edges = read_graph6(record)
            assert order == n, row
            assert len(edges) == int(row["edges"]), row
            e, f = (edges.index(tuple(map(int, row[key].split("-"))))
                    for key in ("edge_e", "edge_f"))
            assert e != f, row
            counts = witness_counts(n, edges, e, f)
            total = sum(counts)
            gap = counts[1] * counts[2] - counts[0] * counts[3]
            assert total == int(row["witness_forests"]), row
            assert gap == int(row["min_nonzero_margin"]), row
            value = Fraction(gap, total**2)
            if best is None or value < best[0]:
                best = (value, record, row["edge_e"], row["edge_f"], counts)
            checked += 1
    method = "direct enumeration" if n <= 9 else "contraction and tree cuts"
    print(f"{checked} reported witnesses match {method}")
    print(f"least nonzero margin and its witness: {best}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("census")
    parser.add_argument("report", type=Path)
    parser.add_argument("--order", type=int, default=9)
    parser.add_argument("--geng", default="nauty-geng")
    parser.add_argument("--biconnected-only", action="store_true")
    args = parser.parse_args()
    verify_small(args.census, args.geng)
    verify_witnesses(args.report, args.order, args.geng, args.biconnected_only)


if __name__ == "__main__":
    main()
