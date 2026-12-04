"""Check the theorem of README.md on small graphs.

    python3 verify_small_graphs.py --labelled 5        every labelled graph on at most 5 vertices
    geng 8 | python3 verify_small_graphs.py            graph6 lines on standard input

For a disjoint union of complete graphs the script lists every maximal independent
set of the Cartesian square and checks that all have one size.  Above five vertices
it does this block by block: the square is the disjoint union of the products of two
components, and a disjoint union is well-covered exactly when every part is.  For
every other graph it builds the two sets of `square_certificate.certificate` and
checks from the definition that both are maximal independent sets of the square and
that their sizes differ.  With --lemmas it also checks Lemmas 3, 4 and 5 in every
place of every graph where their hypotheses hold, whether or not the proof needs
them there.  It prints how often each step of the proof was used and exits with
status 1 if any graph fails.
"""
import argparse
import collections
import functools
import sys

from square_certificate import (
    ProofGap,
    bits,
    certificate,
    is_cluster_graph,
    is_maximal_independent,
    lemma_configurations,
    maximal_independent_sets,
)


def from_graph6(line):
    data = [c - 63 for c in line.strip().encode()]
    order = data[0]
    if order > 62:
        raise ValueError("graph6 line with more than 62 vertices")
    stream = [byte >> shift & 1 for byte in data[1:] for shift in range(5, -1, -1)]
    adj = [0] * order
    position = 0
    for j in range(1, order):
        for i in range(j):
            if stream[position]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            position += 1
    return adj


def labelled_graphs(order):
    pairs = [(i, j) for j in range(order) for i in range(j)]
    for code in range(1 << len(pairs)):
        adj = [0] * order
        for index, (i, j) in enumerate(pairs):
            if code >> index & 1:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
        yield adj


def square(adj):
    """The Cartesian square as a list of neighbour bitmasks; (u, v) has label u * n + v."""
    order = len(adj)
    out = []
    for u in range(order):
        for v in range(order):
            mask = 0
            for w in bits(adj[v]):
                mask |= 1 << (u * order + w)
            for w in bits(adj[u]):
                mask |= 1 << (w * order + v)
            out.append(mask)
    return out


def square_is_well_covered(adj):
    """Decide well-coveredness of the square by listing all its maximal independent sets."""
    big = square(adj)
    sizes = {bin(s).count("1") for s in maximal_independent_sets(big, (1 << len(big)) - 1)}
    return len(sizes) <= 1


@functools.lru_cache(maxsize=None)
def complete_product_is_well_covered(a, b):
    """Decide by listing all maximal independent sets whether the Cartesian product of
    the complete graphs on a and on b vertices is well-covered."""
    adj = []
    for i in range(a):
        for j in range(b):
            mask = 0
            for k in range(b):
                if k != j:
                    mask |= 1 << (i * b + k)
            for k in range(a):
                if k != i:
                    mask |= 1 << (k * b + j)
            adj.append(mask)
    sizes = {bin(s).count("1") for s in maximal_independent_sets(adj, (1 << (a * b)) - 1)}
    return len(sizes) <= 1


def component_orders(adj):
    """The numbers of vertices of the connected components."""
    left = (1 << len(adj)) - 1
    orders = []
    while left:
        component = left & -left
        frontier = component
        while frontier:
            reached = 0
            for v in bits(frontier):
                reached |= adj[v]
            frontier = reached & ~component
            component |= frontier
        orders.append(bin(component).count("1"))
        left &= ~component
    return orders


def check(adj):
    """The proof step used for this graph; raises AssertionError when the check fails."""
    region = (1 << len(adj)) - 1
    if is_cluster_graph(adj, region):
        if len(adj) <= 5:
            assert square_is_well_covered(adj), "square of a cluster graph is not well-covered"
        else:
            orders = sorted(set(component_orders(adj)))
            assert all(
                complete_product_is_well_covered(a, b) for a in orders for b in orders if a <= b
            ), "a product of two complete components is not well-covered"
        return "cluster graph, square well-covered"
    first, second, step = certificate(adj)
    assert len(first) != len(second), "certificate sets have equal sizes"
    assert is_maximal_independent(adj, region, first), "first set is not maximal independent"
    assert is_maximal_independent(adj, region, second), "second set is not maximal independent"
    return step


def check_lemmas(adj):
    """Names of the lemmas checked, one entry for each place where a lemma applies."""
    region = (1 << len(adj)) - 1
    names = []
    for lemma, arguments in lemma_configurations(adj, region):
        smaller, larger = lemma(adj, region, *arguments)
        assert len(smaller) < len(larger), "%s: sizes are not increasing" % lemma.__name__
        assert is_maximal_independent(adj, region, smaller), "%s: first set" % lemma.__name__
        assert is_maximal_independent(adj, region, larger), "%s: second set" % lemma.__name__
        names.append("lemma: " + lemma.__name__)
    return names


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--labelled", type=int, metavar="N", help="check all labelled graphs with at most N vertices")
    parser.add_argument("--lemmas", action="store_true", help="also check Lemmas 3, 4 and 5 wherever they apply")
    args = parser.parse_args(argv)
    if args.labelled is not None:
        graphs = (adj for order in range(args.labelled + 1) for adj in labelled_graphs(order))
    else:
        graphs = (from_graph6(line) for line in sys.stdin if line.strip())
    steps = collections.Counter()
    orders = collections.Counter()
    failures = 0
    for adj in graphs:
        orders[len(adj)] += 1
        try:
            steps[check(adj)] += 1
            if args.lemmas:
                steps.update(check_lemmas(adj))
        except (AssertionError, ProofGap) as problem:
            failures += 1
            print("FAILED", len(adj), adj, problem)
    print("graphs by number of vertices:", dict(sorted(orders.items())))
    for step, count in sorted(steps.items()):
        print("%-40s %d" % (step, count))
    print("failures:", failures)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
