#!/usr/bin/env python3
"""Check subdivision certificates for subcubic trees with few branch vertices."""

import argparse
import mmap
import subprocess
import tempfile
from functools import cache
from itertools import product
from pathlib import Path

from certificate import forest_coefficients, polynomial_sum, vertex_indices
from verify_enumeration import extend_by_one_leaf, unrooted_shape


def skeleton_edges(branch_tree, split=False):
    edges = []
    leaf = len(branch_tree)
    for vertex, neighbors in enumerate(branch_tree):
        edges.extend((vertex, child) for child in vertex_indices(neighbors) if vertex < child)
        for _ in range(3 - neighbors.bit_count()):
            edges.append((vertex, leaf))
            leaf += 1
    if split and len(branch_tree) > 1:
        first, last = diameter_ends(branch_tree)
        restricted = [next(edge for edge in edges if edge[0] == vertex
                           and edge[1] >= len(branch_tree)) for vertex in (first, last)]
        return [edge for edge in edges if edge not in restricted] + restricted
    return edges


def diameter_ends(tree):
    leaves = [vertex for vertex, mask in enumerate(tree) if mask.bit_count() == 1]
    longest = -1
    for start in leaves:
        pending = [(start, -1, 0)]
        for vertex, parent, distance in pending:
            if vertex in leaves and distance > longest:
                longest = distance
                ends = start, vertex
            pending.extend((child, vertex, distance + 1)
                           for child in vertex_indices(tree[vertex]) if child != parent)
    return ends


def corner_polynomial(edges, mask):
    adjacency = [0] * (len(edges) + 1)

    def join(a, b):
        adjacency[a] |= 1 << b
        adjacency[b] |= 1 << a

    for index, (a, b) in enumerate(edges):
        if mask & (1 << index):
            new_vertex = len(adjacency)
            adjacency.append(0)
            join(a, new_vertex)
            a = new_vertex
        join(a, b)
    return forest_coefficients(adjacency)((1 << len(adjacency)) - 1)


def multiply_polynomials(left, right):
    coefficients = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            coefficients[i + j] += a * b
    return tuple(coefficients)


def attach_root(children):
    # The states count all diagonals and those with root coordinate zero
    # throughout the kernel. This is the recurrence in enumerate.cpp.
    all_children, zero_children = (1,), (1,)
    for total, zero_at_root in children:
        all_children = multiply_polynomials(all_children, total)
        zero_children = multiply_polynomials(zero_children, zero_at_root)
    nonzero_children = polynomial_sum(all_children, zero_children, -1)[1:]
    zero_at_root = polynomial_sum(zero_children, nonzero_children, 2)
    return polynomial_sum(zero_at_root, (0, *zero_children)), zero_at_root


def rooted_corner_polynomials(edges):
    neighbors = [[] for _ in range(len(edges) + 1)]
    for index, (a, b) in enumerate(edges):
        bit = 1 << index
        neighbors[a].append((b, bit))
        neighbors[b].append((a, bit))

    def height(vertex, parent):
        return max((1 + height(child, vertex) for child, _ in neighbors[vertex]
                    if child != parent), default=0)

    def table(vertex, parent):
        child_tables = []
        for child, bit in neighbors[vertex]:
            if child != parent:
                options = []
                for mask, state in table(child, vertex):
                    options.append((mask, state))
                    options.append((mask | bit, attach_root((state,))))
                child_tables.append(options)
        for children in product(*child_tables):
            yield sum(mask for mask, _ in children), attach_root(state for _, state in children)

    root = min(range(len(neighbors)), key=lambda vertex: height(vertex, -1))
    coefficients = [None] * (1 << len(edges))
    for mask, (row, _) in table(root, -1):
        while len(row) > 1 and row[-1] == 0:
            row = row[:-1]
        coefficients[mask] = row
    return coefficients


def submasks(mask):
    subset = mask
    while True:
        yield subset
        if not subset:
            return
        subset = (subset - 1) & mask


# The rows select p^2 at r=0, q^2 at r=1, and the three coefficients
# after substituting (p, q) = (2s+2t, s+3t) for r >= 2.
SUBDIVISION_WEIGHTS = ((1, 0, 0), (0, 0, 1), (4, 2, 1), (8, 8, 6), (4, 6, 9))


def monomial_margins(coefficients, common, different):
    indices = range(1, len(coefficients[0]) - 1)
    if not different:
        a = coefficients[common]
        return tuple(a[k] * a[k] - a[k - 1] * a[k + 1] for k in indices)

    # Place the lowest differing edge in B and sum both pair orders.
    totals = [0] * len(indices)
    for side in submasks(different & (different - 1)):
        a = coefficients[common | side]
        b = coefficients[common | (different ^ side)]
        for k in indices:
            totals[k - 1] += 2 * a[k] * b[k] - a[k - 1] * b[k + 1] - b[k - 1] * a[k + 1]
    return tuple(totals)


def split_margins(margins, bit):
    @cache
    def split(common, different):
        p_squared = margins(common, different)
        mixed = margins(common, different | bit)
        q_squared = margins(common | bit, different)
        return tuple(
            tuple(a * p + b * m + c * q for p, m, q in zip(p_squared, mixed, q_squared))
            for a, b, c in SUBDIVISION_WEIGHTS
        )

    return split


def certify(margins, free_edges, negative):
    if not negative:
        return True
    if not free_edges:
        return False

    # A new negative coefficient must come from a line with a negative entry.
    best = None
    for edge in range(free_edges.bit_length()):
        bit = 1 << edge
        if not free_edges & bit:
            continue
        lines = {(common & ~bit, different & ~bit) for common, different in negative}
        split = split_margins(margins, bit)
        remaining = [set() for _ in SUBDIVISION_WEIGHTS]
        for line in lines:
            for pending, values in zip(remaining, split(*line)):
                if min(values) < 0:
                    pending.add(line)
        count = sum(map(len, remaining))
        if count == 0:
            return True
        if best is None or count < best[0]:
            best = count, bit, split, remaining

    _, bit, split, remaining = best
    for part, pending in enumerate(remaining):
        def restricted(common, different, part=part):
            return split(common, different)[part]

        if not certify(restricted, free_edges ^ bit, pending):
            return False
    return True


def check_direct_margins(coefficients):
    full_mask = len(coefficients) - 1

    def margins(common, different):
        return monomial_margins(coefficients, common, different)

    negative = set()
    for common in range(len(coefficients)):
        for different in submasks(full_mask ^ common):
            if min(margins(common, different)) < 0:
                negative.add((common, different))
    return certify(cache(margins), full_mask, negative)


def check_packed_margins(executable, edges, coefficients):
    width = len(coefficients[0])
    places = [3 ** index for index in range(edges)]
    exponents = [sum(places[index] for index in vertex_indices(mask))
                 for mask in range(len(coefficients))]
    stride = 3 ** edges
    rows = [f"{edges} {width}", *(" ".join(map(str, row)) for row in coefficients)]
    with tempfile.TemporaryDirectory(prefix="petrial-margins-") as directory:
        table_path = Path(directory) / "margins.bin"
        scan = subprocess.run(
            [executable, table_path], input="\n".join(rows), stdout=subprocess.PIPE,
            text=True, check=True,
        )
        negative = {(int(common), int(different))
                    for common, different in (line.split() for line in scan.stdout.splitlines())}
        if table_path.stat().st_size != 8 * stride * (width - 2):
            raise ValueError("packed margin table has the wrong size")
        with table_path.open("rb") as stream, mmap.mmap(
            stream.fileno(), 0, access=mmap.ACCESS_READ
        ) as table, memoryview(table).cast("q") as values:
            def margins(common, different):
                offset = 2 * exponents[common] + exponents[different]
                return tuple(values[offset + k * stride] for k in range(width - 2))

            return certify(margins, len(coefficients) - 1, negative)


def check_tensor_margins(executable, edges, coefficients, *, compare_dense=False):
    command = [executable]
    if compare_dense:
        command.append("--compare-dense")
    elif edges > 17:
        command.append("--split")
    with tempfile.TemporaryFile(mode="w+t") as stream:
        print(edges, len(coefficients[0]), file=stream)
        for row in coefficients:
            print(*row, file=stream)
        stream.seek(0)
        result = subprocess.run(command, stdin=stream, check=False)
        if result.returncode == 2:
            return False
        result.check_returncode()
    return True


def pad_coefficients(coefficients):
    width = max(map(len, coefficients))
    return [row + (0,) * (width - len(row)) for row in coefficients]


def check_skeleton(edges, packed_margins=None, tensor_margins=None):
    if packed_margins is None and tensor_margins is None:
        coefficients = [corner_polynomial(edges, mask) for mask in range(1 << len(edges))]
    else:
        coefficients = rooted_corner_polynomials(edges)
    coefficients = pad_coefficients(coefficients)
    if tensor_margins is not None:
        return check_tensor_margins(tensor_margins, len(edges), coefficients)
    if packed_margins is not None:
        return check_packed_margins(packed_margins, len(edges), coefficients)
    return check_direct_margins(coefficients)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-branches", type=int, choices=range(1, 10), default=6)
    parser.add_argument("--skeleton", help="check the one branch tree with this nested-tuple encoding")
    backend = parser.add_mutually_exclusive_group()
    backend.add_argument("--packed-margins", type=Path, help="path to the optional GMP checker")
    backend.add_argument("--tensor-margins", type=Path, help="path to the optional tensor checker")
    args = parser.parse_args()
    packed_margins = args.packed_margins.resolve() if args.packed_margins else None
    tensor_margins = args.tensor_margins.resolve() if args.tensor_margins else None
    if packed_margins is not None and args.max_branches > 7:
        parser.error("--packed-margins supports at most seven degree-three vertices")
    if args.max_branches == 9 and tensor_margins is None:
        parser.error("nine degree-three vertices require --tensor-margins")
    trees = [(0,)]
    for count in range(1, args.max_branches + 1):
        for tree in trees:
            shape = str(unrooted_shape(tree))
            if args.skeleton is not None and args.skeleton != shape:
                continue
            edges = skeleton_edges(tree, split=count == 9)
            if not check_skeleton(edges, packed_margins, tensor_margins):
                parser.exit(1, f"Subdivision certificate failed for {shape}\n")
            if tensor_margins is not None:
                print(f"Certified skeleton {shape}", flush=True)
            if args.skeleton is not None:
                return
        if args.skeleton is None:
            print(f"{count} degree-three vertices: certified {len(trees)} trees", flush=True)
        if count < args.max_branches:
            trees = extend_by_one_leaf(trees)
    if args.skeleton is not None:
        parser.error("no skeleton matches the given encoding within the branch limit")


if __name__ == "__main__":
    main()
