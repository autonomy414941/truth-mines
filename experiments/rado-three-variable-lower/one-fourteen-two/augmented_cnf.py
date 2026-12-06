"""Write the four-colour CNF for the augmented equation x + 14y = 2z."""

from argparse import ArgumentParser
from itertools import combinations, product
from pathlib import Path


def support():
    return sorted(
        value
        for i, j, k, l in product(range(5), repeat=4)
        if (value := 2**i * 3**j * 5**k * 7**l) <= 2000
    )


def augmented_edges(vertices):
    domain = set(vertices)
    edges = set()
    for x, y in product([0, *vertices], repeat=2):
        z, remainder = divmod(x + 14 * y, 2)
        if remainder == 0 and z in domain:
            edges.add(tuple(sorted({x, y, z} - {0})))
    return edges


def write_cnf():
    vertices = support()
    edges = augmented_edges(vertices)
    pairs = {edge for edge in edges if len(edge) == 2}
    triples = sorted(
        edge for edge in edges
        if len(edge) == 3 and pairs.isdisjoint(combinations(edge, 2))
    )
    index = {v: i for i, v in enumerate(vertices)}

    def variable(v, colour):
        return 4 * index[v] + colour + 1

    clauses = [[variable(v, colour) for colour in range(4)] for v in vertices]
    for edge in [*sorted(pairs), *triples]:
        for colour in range(4):
            clauses.append([-variable(v, colour) for v in edge])

    triangle = (1, 2, 14)
    if not set(combinations(triangle, 2)) <= pairs:
        raise RuntimeError("The symmetry-breaking triangle is missing a binary edge")
    clauses.extend([variable(v, colour)] for colour, v in enumerate(triangle))
    print("c clique", *triangle)
    print("p cnf", 4 * len(vertices), len(clauses))
    for clause in clauses:
        print(*clause, 0)


def check_five_colours(path):
    vertices = support()
    digits = path.read_text().strip()
    if len(digits) != len(vertices) or any(d not in "01234" for d in digits):
        raise ValueError("Expected one base-five digit per vertex")
    colours = dict(zip(vertices, digits))
    edges = augmented_edges(vertices)
    for edge in edges:
        if len({colours[v] for v in edge}) == 1:
            raise ValueError(f"Monochromatic edge {edge}")
    print(f"Verified five colours on {len(vertices)} vertices and {len(edges)} edges")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check-five-colours", type=Path, metavar="MODEL")
    args = parser.parse_args()
    if args.check_five_colours is None:
        write_cnf()
    else:
        check_five_colours(args.check_five_colours)
