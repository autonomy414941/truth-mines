"""Check the centroid enumerator against leaf attachment and diagonal ranks."""

from pathlib import Path
from subprocess import check_output
import sys

from certificate import check_subcubic_tree, forest_coefficients, vertex_indices


def decode_tree(shape):
    adjacency = []
    ancestors = []
    for token in shape:
        if token == "(":
            vertex = len(adjacency)
            adjacency.append(0)
            if ancestors:
                parent = ancestors[-1]
                adjacency[vertex] |= 1 << parent
                adjacency[parent] |= 1 << vertex
            ancestors.append(vertex)
        elif token == ")":
            ancestors.pop()
        else:
            raise ValueError(f"invalid tree token {token!r}")
    if ancestors:
        raise ValueError("unmatched opening parenthesis")
    return tuple(adjacency)


def unrooted_shape(adjacency):
    def rooted_shape(vertex, parent):
        children = adjacency[vertex] & ~(1 << parent) if parent is not None else adjacency[vertex]
        return tuple(sorted(rooted_shape(child, vertex) for child in vertex_indices(children)))

    return min(rooted_shape(vertex, None) for vertex in range(len(adjacency)))


def extend_by_one_leaf(trees):
    extended = {}
    for tree in trees:
        leaf = len(tree)
        for parent, neighbors in enumerate(tree):
            if neighbors.bit_count() < 3:
                adjacency = [*tree, 1 << parent]
                adjacency[parent] |= 1 << leaf
                extended[unrooted_shape(adjacency)] = adjacency
    return extended.values()


def diagonal_coranks(adjacency):
    order = len(adjacency)
    counts = [0] * (order + 1)
    for diagonal in range(1 << order):
        pivots = {}
        for vertex, neighbors in enumerate(adjacency):
            row = neighbors | (diagonal & (1 << vertex))
            while row:
                leading = row.bit_length()
                if leading not in pivots:
                    pivots[leading] = row
                    break
                row ^= pivots[leading]
        counts[order - len(pivots)] += 1
    while counts[-1] == 0:
        counts.pop()
    return tuple(counts)


def verify(enumerator):
    trees = [(0,)]
    for order in range(1, 13):
        missing = {unrooted_shape(tree) for tree in trees}
        output = check_output([enumerator, "--list", str(order)], text=True)
        for record in output.splitlines():
            shape, *coefficients = record.split("\t")
            adjacency = decode_tree(shape)
            if len(adjacency) != order:
                raise ValueError(f"wrong order for {shape}")
            vertices = (1 << order) - 1
            check_subcubic_tree(adjacency, vertices)
            canonical = unrooted_shape(adjacency)
            if canonical not in missing:
                raise ValueError(f"duplicate or unexpected tree {shape}")
            missing.remove(canonical)
            actual = tuple(map(int, coefficients))
            expected = forest_coefficients(adjacency)(vertices)
            if actual != expected or (order <= 8 and actual != diagonal_coranks(adjacency)):
                raise ValueError(f"incorrect corank coefficients for {shape}")
        if missing:
            raise ValueError(f"{len(missing)} missing trees of order {order}")
        print(f"order={order} verified={len(trees)}")
        if order < 12:
            trees = extend_by_one_leaf(trees)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: verify_enumeration.py PATH_TO_ENUMERATOR")
    verify(Path(sys.argv[1]).resolve())
