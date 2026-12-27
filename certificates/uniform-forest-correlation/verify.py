#!/usr/bin/env python3
"""Cross-check the census with direct enumeration of acyclic edge subsets."""

import argparse
import csv
import re
import shutil
import subprocess
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial, prod
from pathlib import Path
from subprocess import run

# OEIS A000088: unlabeled simple graphs on n vertices.
SMALL_GRAPH_COUNTS = {1: 1, 2: 2, 3: 4, 4: 11, 5: 34}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def is_biconnected(n, edges):
    """Return True iff the n-vertex simple graph is 2-vertex-connected (matches census.cpp)."""
    if n < 3:
        return False
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for removed in range(n):
        start = 1 if removed == 0 else 0
        seen = {start}
        stack = [start]
        while stack:
            cur = stack.pop()
            for nxt in adj[cur]:
                if nxt != removed and nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        if len(seen) != n - 1:
            return False
    return True


def read_graph6(line):
    require(bool(line), "empty graph6 record")
    require(not line.startswith(">>graph6<<"), f"unexpected graph6 header: {line!r}")
    n = ord(line[0]) - 63
    require(0 <= n <= 62, f"unsupported or invalid graph6 order byte: {line!r}")
    for c in line[1:]:
        val = ord(c) - 63
        require(0 <= val <= 63, f"invalid graph6 data byte in {line!r}")
    need_bits = n * (n - 1) // 2
    need_chars = (need_bits + 5) // 6
    require(len(line) == 1 + need_chars, f"malformed graph6 length in {line!r}")
    bits = "".join(f"{ord(c) - 63:06b}" for c in line[1:])
    require(all(b == "0" for b in bits[need_bits:]), f"nonzero graph6 padding bits in {line!r}")
    edges = [(u, v) for v in range(n) for u in range(v)]
    result = tuple(edge for edge, bit in zip(edges, bits) if bit == "1")
    require(encode_graph6(n, result) == line, f"non-canonical graph6 record: {line!r}")
    return n, result


def encode_graph6(n, edges):
    edge_set = set(edges)
    bits = [1 if (u, v) in edge_set else 0 for v in range(1, n) for u in range(v)]
    while len(bits) % 6 != 0:
        bits.append(0)
    chars = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        val = 0
        for b in bits[k : k + 6]:
            val = (val << 1) | b
        chars.append(chr(val + 63))
    return "".join(chars)


def small_catalogue_graph6(n):
    """Generate the complete catalogue of unlabeled simple graphs on n <= 5 vertices."""
    pairs = [(u, v) for v in range(1, n) for u in range(v)]
    seen = set()
    records = []
    for mask in range(1 << len(pairs)):
        edges = tuple(pair for i, pair in enumerate(pairs) if (mask >> i) & 1)
        best = None
        for perm in permutations(range(n)):
            mapped = tuple(sorted((min(perm[u], perm[v]), max(perm[u], perm[v])) for u, v in edges))
            if best is None or mapped < best:
                best = mapped
        if best not in seen:
            seen.add(best)
            records.append(encode_graph6(n, best))
    require(
        len(records) == SMALL_GRAPH_COUNTS[n],
        f"small catalogue size mismatch at order {n}: {len(records)} != {SMALL_GRAPH_COUNTS[n]}",
    )
    return "\n".join(sorted(records)) + "\n"


def resolve_geng(preferred):
    for candidate in (preferred, "nauty-geng", "geng"):
        if candidate and shutil.which(candidate):
            return candidate
    raise RuntimeError(f"nauty geng executable not found (tried {preferred!r}, 'nauty-geng', 'geng')")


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


def verify_small(census, geng=None):
    for n in range(1, 6):
        if geng is None:
            catalogue = small_catalogue_graph6(n)
        else:
            catalogue = run([geng, "-q", str(n)], check=True, capture_output=True, text=True).stdout
        counts = dict(
            csv.reader(
                run(
                    [census, str(n), "--counts"],
                    input=catalogue,
                    check=True,
                    capture_output=True,
                    text=True,
                ).stdout.splitlines()
            )
        )
        run(
            [census, str(n), "--check-trees"],
            input=catalogue,
            check=True,
            capture_output=True,
            text=True,
        )
        census_output = run(
            [census, str(n)],
            input=catalogue,
            check=True,
            capture_output=True,
            text=True,
        ).stdout
        actual = list(csv.DictReader(census_output.splitlines()))
        expected = [[0] * len(METRICS) for _ in actual]
        for record in catalogue.splitlines():
            _, edges = read_graph6(record)
            forests = list(forest_masks(n, edges))
            require(len(forests) == int(counts[record]), f"forest count mismatch for {record}")

            row = expected[len(edges)]
            row[0] += 1
            common_cycle = paths_through_edges(n, edges)
            for e, f in combinations(range(len(edges)), 2):
                e_count = sum(bool(mask & (1 << e)) for mask in forests)
                f_count = sum(bool(mask & (1 << f)) for mask in forests)
                both = sum(bool(mask & (1 << e)) and bool(mask & (1 << f)) for mask in forests)
                require(
                    forests_after_contraction(n, edges, (e, f)) == both,
                    f"contraction mismatch for {(record, e, f)}",
                )
                gap = margin(len(forests), e_count, f_count, both)
                row[1] += 1
                row[2] += gap > 0
                row[3] += gap < 0
                row[4] += gap == 0 and (e, f) in common_cycle
                row[5] += gap != 0 and (e, f) not in common_cycle

        require(
            [[int(row[key]) for key in METRICS] for row in actual] == expected,
            f"small census summary mismatch at order {n}",
        )
        print(f"order {n}: matched counts, tree cuts, two-edge contractions and pairs on {len(counts)} graphs")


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
        stabilizer = prod(
            length ** k * factorial(k) for length, k in Counter(cycle_lengths).items()
        )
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
    require(
        all(count % factorial(n) == 0 for count in counts),
        f"Burnside sum not divisible by {n}!",
    )
    return [count // factorial(n) for count in counts]


def biconnected_graph_counts(n, geng):
    result = run([geng, "-C", "-u", "-v", str(n)], check=True, capture_output=True, text=True)
    counts = [0] * (comb(n, 2) + 1)
    for count, edges in re.findall(r"^>C (\d+) graphs with (\d+) edges$", result.stderr, re.M):
        counts[int(edges)] = int(count)
    generated = re.search(r"^>Z (\d+) graphs generated", result.stderr, re.M)
    require(
        generated is not None and 0 < sum(counts) == int(generated[1]),
        f"unexpected geng -C summary: {result.stderr}",
    )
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


def verify_witnesses(census, report, n, geng, biconnected_only, witnesses_only):
    best = None
    checked = 0
    with report.open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream))
    expected_edges = list(range(comb(n, 2) + 1))
    require(
        [int(row["edges"]) for row in rows] == expected_edges,
        f"edge index column mismatch in {report}",
    )
    if not biconnected_only:
        totals = unlabeled_graph_counts(n)
        require(
            [int(row["graphs"]) for row in rows] == totals,
            f"Burnside graph count mismatch in {report}",
        )
        print(f"order {n}: all edge-count totals match Burnside's lemma")
    elif not witnesses_only:
        totals = biconnected_graph_counts(n, geng)
        require(
            [int(row["graphs"]) for row in rows] == totals,
            f"geng -C graph count mismatch in {report}",
        )
        print(f"order {n}: all edge-count totals match geng -C")
    else:
        total_graphs = sum(int(row["graphs"]) for row in rows)
        if n == 10:
            require(
                total_graphs == 9743542,
                f"unexpected biconnected 10-vertex total: {total_graphs}",
            )
        print(f"order {n}: checking {total_graphs} biconnected rows (witnesses-only mode)")

    witness_records = [row["witness_graph6"] for row in rows if row["witness_graph6"]]
    require(len(witness_records) > 0, f"no witness records in {report}")
    census_counts = dict(
        csv.reader(
            run(
                [census, str(n), "--counts"],
                input="\n".join(witness_records) + "\n",
                check=True,
                capture_output=True,
                text=True,
            ).stdout.splitlines()
        )
    )

    for row in rows:
        require(
            int(row["pairs"]) == int(row["graphs"]) * comb(int(row["edges"]), 2),
            f"pair count mismatch: {row}",
        )
        require(
            all(int(row[key]) == 0 for key in METRICS[3:]),
            f"nonzero violation metric in row: {row}",
        )
        if biconnected_only:
            require(row["positive"] == row["pairs"], f"non-positive pair in biconnected row: {row}")
        record = row["witness_graph6"]
        if not record:
            require(
                int(row["positive"]) + int(row["negative"]) == 0,
                f"missing witness for nonzero row: {row}",
            )
            continue
        order, edges = read_graph6(record)
        require(order == n, f"witness order mismatch: {order} != {n}")
        require(len(edges) == int(row["edges"]), f"witness edge count mismatch: {row}")
        if biconnected_only:
            require(is_biconnected(n, edges), f"witness is not biconnected: {record}")
        e, f = (
            edges.index(tuple(map(int, row[key].split("-"))))
            for key in ("edge_e", "edge_f")
        )
        require(e != f, f"identical witness edges in row: {row}")
        counts = witness_counts(n, edges, e, f)
        total = sum(counts)
        gap = counts[1] * counts[2] - counts[0] * counts[3]
        require(
            total == int(row["witness_forests"]),
            f"witness forest count mismatch on {record}: {total} != {row['witness_forests']}",
        )
        require(
            int(census_counts[record]) == total,
            f"census --counts disagreement on {record}: {census_counts[record]} != {total}",
        )
        require(
            gap == int(row["min_nonzero_margin"]),
            f"witness margin mismatch on {record}: {gap} != {row['min_nonzero_margin']}",
        )
        require(gap > 0, f"non-positive witness margin on {record}: {gap}")
        value = Fraction(gap, total ** 2)
        if best is None or value < best[0]:
            best = (value, record, row["edge_e"], row["edge_f"], counts)
        checked += 1

    method = "direct enumeration" if n <= 9 else "contraction and tree cuts"
    print(f"{checked} reported witnesses match {method} and census --counts")
    print(f"least nonzero margin and its witness: {best}")


def verify_replay_witness(act, exp, order, biconnected_only):
    if not exp["witness_graph6"]:
        for key in ("min_nonzero_margin", "witness_forests"):
            require(act[key] == exp[key], f"census mismatch on zero-margin row edge={exp['edges']} {key}: {act[key]} != {exp[key]}")
        for key in ("witness_graph6", "edge_e", "edge_f"):
            require(act[key] == "", f"unexpected witness on zero-margin row edge={exp['edges']}: {act[key]}")
        return
    if (act["witness_graph6"], act["edge_e"], act["edge_f"]) == (
        exp["witness_graph6"],
        exp["edge_e"],
        exp["edge_f"],
    ):
        for key in ("min_nonzero_margin", "witness_forests"):
            require(act[key] == exp[key], f"census mismatch on edge={exp['edges']} {key}: {act[key]} != {exp[key]}")
        return
    record = act["witness_graph6"]
    require(bool(record), f"missing regenerated witness on edge={exp['edges']}")
    w_order, edges = read_graph6(record)
    require(w_order == order, f"regenerated witness order mismatch: {w_order} != {order}")
    require(len(edges) == int(exp["edges"]), f"regenerated witness edge count mismatch: {len(edges)} != {exp['edges']}")
    if biconnected_only:
        require(is_biconnected(order, edges), f"regenerated witness is not biconnected: {record}")
    edge_indices = []
    for key in ("edge_e", "edge_f"):
        parts = act[key].split("-")
        require(len(parts) == 2, f"malformed witness edge {key}={act[key]!r}")
        edge = (int(parts[0]), int(parts[1]))
        require(edge in edges, f"witness edge {edge} not in regenerated graph {record}")
        edge_indices.append(edges.index(edge))
    e, f = edge_indices
    require(e != f, f"identical witness edges on regenerated row edge={exp['edges']}")
    counts = witness_counts(order, edges, e, f)
    total = sum(counts)
    gap = counts[1] * counts[2] - counts[0] * counts[3]
    require(total > 0 and gap > 0, f"non-positive regenerated witness metrics on {record}: gap={gap}, total={total}")
    require(
        total == int(act["witness_forests"]),
        f"regenerated witness forest count mismatch on {record}: {total} != {act['witness_forests']}",
    )
    require(
        gap == int(act["min_nonzero_margin"]),
        f"regenerated witness margin mismatch on {record}: {gap} != {act['min_nonzero_margin']}",
    )
    exp_gap = int(exp["min_nonzero_margin"])
    exp_total = int(exp["witness_forests"])
    require(
        gap * exp_total * exp_total == exp_gap * total * total,
        f"regenerated witness margin ratio mismatch on {record}: {gap}/{total}^2 != {exp_gap}/{exp_total}^2",
    )


def replay_full_census(census, expected_csv, order, geng, biconnected_only, workers):
    cmd = [census, str(order), "--workers", str(workers)]
    if biconnected_only:
        cmd.append("--biconnected-only")
    p1 = subprocess.Popen([geng, "-q", str(order)], stdout=subprocess.PIPE)
    p2 = subprocess.Popen(cmd, stdin=p1.stdout, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if p1.stdout is not None:
        p1.stdout.close()
    stdout_text, stderr_text = p2.communicate()
    rc1 = p1.wait()
    require(rc1 == 0 and p2.returncode == 0, f"census replay failed ({rc1}, {p2.returncode}): {stderr_text}")

    actual_rows = list(csv.DictReader(stdout_text.splitlines()))
    with expected_csv.open(encoding="utf-8") as stream:
        expected_rows = list(csv.DictReader(stream))
    require(len(actual_rows) == len(expected_rows), "row count mismatch against reference CSV")
    for act, exp in zip(actual_rows, expected_rows):
        for key in ("edges", *METRICS):
            require(act[key] == exp[key], f"census mismatch on edge={exp['edges']} {key}: {act[key]} != {exp[key]}")
        verify_replay_witness(act, exp, order, biconnected_only)
    print(f"order {order}: full nauty+census replay matched {expected_csv.name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("census")
    parser.add_argument("report", type=Path)
    parser.add_argument("--order", type=int, default=9)
    parser.add_argument("--geng", default="nauty-geng")
    parser.add_argument("--biconnected-only", action="store_true")
    parser.add_argument("--witnesses-only", action="store_true")
    parser.add_argument("--skip-small", action="store_true")
    parser.add_argument("--replay-full", action="store_true")
    parser.add_argument("--workers", type=int, default=4)
    args = parser.parse_args()

    geng = None if args.witnesses_only else resolve_geng(args.geng)
    if not args.skip_small:
        verify_small(args.census, geng=None if args.witnesses_only else geng)
    if args.replay_full:
        require(geng is not None, "--replay-full requires nauty geng")
        replay_full_census(args.census, args.report, args.order, geng, args.biconnected_only, args.workers)
    verify_witnesses(args.census, args.report, args.order, geng, args.biconnected_only, args.witnesses_only)


if __name__ == "__main__":
    main()
