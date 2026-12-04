#!/usr/bin/env python3
"""Random regular graphs with a planted small edge cut, in graph6 format.

The vertex set is split into consecutive blocks of the given sizes. Starting from a circulant
graph, random double edge swaps move the number of edges between different blocks to the
requested value; further swaps that keep this number then mix the graph. Every printed graph is
regular of the requested degree and has exactly the requested number of edges between blocks.
Connectivity and toughness are not enforced.

Example: planted_cut_graphs.py --degree 5 --parts 7,7 --cut 3 --count 100 --seed 1
"""

from __future__ import annotations

import argparse
import random
import sys


def circulant(n: int, degree: int) -> set[tuple[int, int]]:
    """Edge set of a circulant graph of the given degree on n vertices."""
    if degree >= n or (degree % 2 == 1 and n % 2 == 1):
        raise ValueError("no regular graph with these parameters")
    edges: set[tuple[int, int]] = set()
    for i in range(n):
        for step in range(1, degree // 2 + 1):
            j = (i + step) % n
            edges.add((min(i, j), max(i, j)))
        if degree % 2 == 1:
            j = (i + n // 2) % n
            edges.add((min(i, j), max(i, j)))
    if len(edges) * 2 != n * degree:
        raise ValueError("the circulant construction needs degree // 2 < n / 2")
    return edges


def to_graph6(n: int, edges: set[tuple[int, int]]) -> str:
    """graph6 string of a graph on at most 62 vertices."""
    bits = []
    for j in range(1, n):
        for i in range(j):
            bits.append(1 if (i, j) in edges else 0)
    while len(bits) % 6:
        bits.append(0)
    out = [chr(n + 63)]
    for pos in range(0, len(bits), 6):
        value = 0
        for bit in bits[pos:pos + 6]:
            value = value * 2 + bit
        out.append(chr(value + 63))
    return "".join(out)


def planted(n: int, degree: int, block: list[int], cut: int, rng: random.Random,
            mix: int, limit: int) -> set[tuple[int, int]] | None:
    """One random regular graph with exactly `cut` edges between different blocks."""
    edges = circulant(n, degree)
    perm = list(range(n))
    rng.shuffle(perm)
    edges = {(min(perm[a], perm[b]), max(perm[a], perm[b])) for a, b in edges}
    edge_list = sorted(edges)

    def crossing(a: int, b: int) -> int:
        return 1 if block[a] != block[b] else 0

    cross = sum(crossing(a, b) for a, b in edge_list)
    mixed = 0
    for _ in range(limit):
        if cross == cut and mixed >= mix:
            return edges
        i, j = rng.randrange(len(edge_list)), rng.randrange(len(edge_list))
        a, b = edge_list[i]
        c, d = edge_list[j]
        if rng.random() < 0.5:
            c, d = d, c
        if len({a, b, c, d}) < 4:
            continue
        new1 = (min(a, c), max(a, c))
        new2 = (min(b, d), max(b, d))
        if new1 in edges or new2 in edges:
            continue
        delta = crossing(*new1) + crossing(*new2) - crossing(a, b) - crossing(c, d)
        if cross == cut:
            if delta != 0:
                continue
            mixed += 1
        elif abs(cross + delta - cut) > abs(cross - cut) and rng.random() > 0.02:
            continue
        edges.remove(edge_list[i])
        edges.remove(edge_list[j])
        edges.add(new1)
        edges.add(new2)
        edge_list[i], edge_list[j] = new1, new2
        cross += delta
    return None


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--degree", type=int, required=True)
    parser.add_argument("--parts", required=True, help="block sizes, for example 7,7")
    parser.add_argument("--cut", type=int, required=True, help="number of edges between different blocks")
    parser.add_argument("--count", type=int, default=10)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--mix", type=int, default=400, help="swaps that keep the cut, after reaching it")
    parser.add_argument("--limit", type=int, default=6000000, help="swap attempts per graph")
    args = parser.parse_args()
    sizes = [int(part) for part in args.parts.split(",")]
    n = sum(sizes)
    block: list[int] = []
    for index, size in enumerate(sizes):
        block.extend([index] * size)
    rng = random.Random(args.seed)
    missed = 0
    for _ in range(args.count):
        edges = planted(n, args.degree, block, args.cut, rng, args.mix, args.limit)
        if edges is None:
            missed += 1
            continue
        print(to_graph6(n, edges))
    if missed:
        print(f"{missed} of {args.count} graphs did not reach the requested cut", file=sys.stderr)
    return 1 if missed == args.count else 0


if __name__ == "__main__":
    sys.exit(main())
