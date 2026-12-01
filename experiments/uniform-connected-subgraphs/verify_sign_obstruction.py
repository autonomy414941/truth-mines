from collections import Counter


BACKGROUND = (
    (0, 5), (1, 3), (6, 7), (1, 5), (2, 4),
    (2, 5), (2, 6), (0, 6), (3, 7), (4, 7),
)
MARKS = ((0, 3), (1, 4))
CERTIFICATE = (
    ("abefgh", 3),
    ("abcdefgi", -1),
    ("abcefgj", 1),
    ("bceghj", 3),
    ("abcfghj", 1),
    ("abcefghj", -1),
    ("abdefij", -1),
    ("abcdfgij", -1),
    ("abcdhij", -1),
    ("abcdeghij", -1),
    ("bcdfghij", -1),
    ("abdefghij", -1),
    ("abcdefghij", 1),
)


def subsets(mask):
    subset = mask
    while subset:
        yield subset
        subset = (subset - 1) & mask
    yield 0


def is_forest(mask, marks):
    edges = [edge for i, edge in enumerate(BACKGROUND) if mask & (1 << i)]
    edges.extend(edge for i, edge in enumerate(MARKS) if marks & (1 << i))
    component = list(range(8))
    for u, v in edges:
        first, second = component[u], component[v]
        if first == second:
            return False
        component = [first if label == second else label for label in component]
    return True


def squarefree_coefficient_equation(monomial, sectors, cycle_edges):
    target = sum(
        sectors[1][left] * sectors[2][monomial ^ left]
        - sectors[0][left] * sectors[3][monomial ^ left]
        for left in subsets(monomial)
    )
    products = Counter()
    for prefix in subsets(monomial):
        rest = monomial ^ prefix
        for left in subsets(rest):
            a = cycle_edges.get(prefix | left, 0)
            b = cycle_edges.get(prefix | (rest ^ left), 0)
            if not a or not b or (prefix & a & b) != prefix:
                continue
            if a == b:
                target -= 1
            else:
                products[prefix, min(a, b), max(a, b)] += 1
    return target, products


def main():
    masks = range(1 << len(BACKGROUND))
    sectors = [[is_forest(mask, marks) for mask in masks] for marks in range(4)]
    cycle_edges = {}
    for forest in masks:
        if sectors[1][forest] and sectors[2][forest] and not sectors[3][forest]:
            cycle_edges[forest] = sum(
                1 << i for i in range(len(BACKGROUND))
                if forest & (1 << i) and sectors[3][forest ^ (1 << i)]
            )
    total_target = 0
    total_products = Counter()
    for letters, multiplier in CERTIFICATE:
        mask = sum(1 << (ord(edge) - ord("a")) for edge in letters)
        target, products = squarefree_coefficient_equation(mask, sectors, cycle_edges)
        total_target += multiplier * target
        for key, count in products.items():
            total_products[key] += multiplier * count
        print(f"{letters:10} {multiplier:3} {target:3}")

    if any(total_products.values()) or total_target != 4:
        raise SystemExit("The coefficient combination did not certify the obstruction")
    print(f"{len(CERTIFICATE)} coefficient equations imply 0 = {total_target}")


if __name__ == "__main__":
    main()
