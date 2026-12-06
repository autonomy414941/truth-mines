"""Build the reduction as explicit adjacency matrices and check its polynomial identity."""
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from math import prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@dataclass(frozen=True)
class Bipartite:
    rows: tuple
    width: int

    def complement(self):
        mask = (1 << self.width) - 1
        return Bipartite(tuple(mask ^ row for row in self.rows), self.width)

    def axes(self, x, y):
        return (1 + x) ** len(self.rows) + (1 + y) ** self.width - 1

    def components(self):
        """Split the ordinary undirected graph, including isolated vertices."""
        pending = set(range(len(self.rows)))
        free = (1 << self.width) - 1
        blocks = []
        while pending:
            left = {pending.pop()}
            front = left.copy()
            right = 0
            while front:
                old = right
                for i in front:
                    right |= self.rows[i]
                new = right ^ old
                front = {i for i in pending if self.rows[i] & new}
                left.update(front)
                pending.difference_update(front)
            free &= ~right
            cols = [i for i in range(self.width) if (right >> i) & 1]
            rows = tuple(sum(((self.rows[i] >> j) & 1) << k
                             for k, j in enumerate(cols)) for i in sorted(left))
            blocks.append(Bipartite(rows, len(cols)))
        return blocks + [Bipartite((), 1)] * free.bit_count()


def union(a, b):
    return Bipartite(a.rows + tuple(row << a.width for row in b.rows), a.width + b.width)


def join(a, b):
    return union(a.complement(), b.complement()).complement()


def add_pairs(pair, other):
    return tuple(join(a, b) for a, b in zip(pair, other))


def multiply_pairs(pair, other):
    a, b = pair
    c, d = other
    return (join(union(a, c), union(b, d)), join(union(a, d), union(b, c)))


def balanced(items, operation):
    if len(items) == 1:
        return items[0]
    mid = len(items) // 2
    return operation(balanced(items[:mid], operation), balanced(items[mid:], operation))


def incidence(n, edges, clones):
    rows = [0] * n
    for i, edge in enumerate(edges):
        mask = ((1 << clones) - 1) << (i * clones)
        for v in edge:
            rows[v] |= mask
    return Bipartite(tuple(rows), clones * len(edges))


def reduced_graphs(n, g, h, *, alternating=True):
    """Return the actual uncolored targets, with shores retained for counting."""
    m = len(g)
    terms = []
    for j in range(m + 1):
        keep = [a for a in range(m + 1) if a != j]
        factors = [(incidence(n, g, j), incidence(n, h, j))]
        for a, b in combinations(keep, 2):
            factors.append((Bipartite((0,), b), Bipartite(((1 << (b - a)) - 1,), b)))
        pair = balanced(factors, multiply_pairs)
        pair = tuple(union(item, Bipartite((), sum(keep))) for item in pair)
        terms.append(pair[::-1] if alternating and j % 2 else pair)
    return tuple(item.complement() for item in balanced(terms, add_pairs))


@lru_cache(maxsize=1024)
def independent_value(graph, x, y):
    """Recover the value from edges alone, without the construction tree."""
    if not graph.rows or not graph.width:
        return graph.axes(x, y)
    parts = graph.components()
    if len(parts) > 1:
        return prod(independent_value(part, x, y) for part in parts)
    coparts = graph.complement().components()
    if len(coparts) > 1:
        value = graph.axes(x, y)
        for block in coparts:
            part = block.complement()
            value += independent_value(part, x, y) - part.axes(x, y)
        return value
    total = 0
    for mask in range(1 << len(graph.rows)):
        blocked = 0
        for i, row in enumerate(graph.rows):
            if mask & (1 << i):
                blocked |= row
        total += x ** mask.bit_count() * (1 + y) ** (graph.width - blocked.bit_count())
    return total


def cover_value(n, edges, x):
    masks = [(1 << i) | (1 << j) for i, j in edges]
    return sum(x ** mask.bit_count() for mask in range(1 << n)
               if all(mask & edge for edge in masks))


def combine_graphs(a, b, add_cross_edges):
    shift = len(a)
    left_mask = (1 << shift) - 1 if add_cross_edges else 0
    right_mask = ((1 << len(b)) - 1) << shift if add_cross_edges else 0
    return tuple(row | right_mask for row in a) + tuple((row << shift) | left_mask for row in b)


def clique_filter(k):
    if k == 1:
        return (0, 0), (0,)
    a, b = clique_filter(k // 2)
    c, d = clique_filter(k - k // 2)

    def entry(first, second):
        return combine_graphs(combine_graphs(a, first, True), combine_graphs(b, second, True), False)

    return entry(c, d), entry(d, c)


def clique_counts(rows):
    @lru_cache(maxsize=None)
    def count(mask):
        if not mask:
            return (1,)
        bit = mask & -mask
        remaining = mask ^ bit
        counts = list(count(remaining)) + [0]
        for i, value in enumerate(count(remaining & rows[bit.bit_length() - 1])):
            counts[i + 1] += value
        while not counts[-1]:
            counts.pop()
        return tuple(counts)

    return count((1 << len(rows)) - 1)


def check_filters():
    for k in range(1, 8):
        a, b = (clique_counts(graph) for graph in clique_filter(k))
        degree = max(len(a), len(b))
        difference = tuple((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
                           for i in range(degree))
        require(difference == (0,) * k + (1,), "ordinary-graph clique filter")
    # Union in place of join loses the quadratic coefficient.
    require(clique_counts(combine_graphs((0,), (0,), False)) == (1, 2)
            and clique_counts(combine_graphs((0,), (0,), True)) == (1, 2, 1),
            "clique filter join control")


def main():
    check_filters()
    n = 4
    wedge = [(0, 1), (1, 2)]
    matching = [(0, 1), (2, 3)]
    path = wedge + [(2, 3)]
    triangle = wedge + [(0, 2)]
    star = [(0, 1), (0, 2), (0, 3)]
    cases = [(wedge, matching, False), (path, triangle, True), (star, path, False)]
    checks = 0
    for g, h, expected_equal in cases:
        first, second = reduced_graphs(n, g, h)
        m = len(g)
        require((len(first.rows), first.width) == (len(second.rows), second.width),
                "unequal output shores")
        detected = False
        for x, y in product((-2, 0, 1, 2, 4), (-2, -1, 0, 1, 3)):
            z = y + 1
            vandermonde = prod(z**b - z**a for a, b in combinations(range(m + 1), 2))
            signal = x ** (m * (m - 1) // 2) * (cover_value(n, g, x) - cover_value(n, h, x))
            measured = (independent_value(first.complement(), x, y)
                        - independent_value(second.complement(), x, y))
            require(measured == signal * vandermonde, "incidence projector identity")
            detected |= bool(measured)
            checks += 1
        require(detected != expected_equal, "known input comparison")

    plus, minus = reduced_graphs(n, wedge, matching, alternating=False)
    wrong = independent_value(plus.complement(), 1, 1) - independent_value(minus.complement(), 1, 1)
    plus, minus = reduced_graphs(n, wedge, matching)
    right = independent_value(plus.complement(), 1, 1) - independent_value(minus.complement(), 1, 1)
    require(right and wrong != right, "cofactor-sign control did not discriminate")
    # Sum over the ordered images of the first three vertices in one shore.
    # Its transpose counts the other orientation of K_{3,3}.
    counts = tuple(2 * sum((i & j & k).bit_count() ** 3
                           for i, j, k in product(target.rows, repeat=3))
                   for target in (plus, minus))
    require(counts == (159224, 159080), "uncolored K_{3,3} counts on the output graphs")
    # A mixed-shore set cannot be spread across a bipartite join.
    singleton = Bipartite((0,), 1)
    require(independent_value(join(singleton, singleton), 1, 1) == 9
            and independent_value(union(singleton, singleton), 1, 1) == 16, "join vs union")
    print(f"PASS: seven exact clique filters, {checks} graph-level projector evaluations, three decisions, uncolored K(3,3) counts {counts}, sign and join controls")


if __name__ == "__main__":
    main()
