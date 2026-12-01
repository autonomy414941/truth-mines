from itertools import combinations, permutations, product


EDGES = tuple((u, u ^ bit) for u in range(8) for bit in (1, 2, 4) if u < u ^ bit)
REPRESENTATIVES = (
    ("incident", (0, 2), 24, ()),
    ("parallel in one face", (2, 3), 12, ()),
    ("opposite parallel", (6, 7), 6, ((2, 3), (4, 5))),
    ("skew", (2, 6), 24, ((0, 2),)),
)


def orbit(marks):
    pairs = set()
    for axes in permutations(range(3)):
        vertices = [sum(((u >> i) & 1) << axes[i] for i in range(3)) for u in range(8)]
        for shift in range(8):
            moved = [tuple(sorted((vertices[u] ^ shift, vertices[v] ^ shift))) for u, v in marks]
            pairs.add(tuple(sorted(moved)))
    return pairs


def is_forest(edges, mask):
    parent = list(range(8))

    def root(vertex):
        while vertex != parent[vertex]:
            vertex = parent[vertex]
        return vertex

    for index, (u, v) in enumerate(edges):
        if mask & (1 << index):
            first, second = root(u), root(v)
            if first == second:
                return False
            parent[first] = second
    return True


def rayleigh_coefficients(marks, background):
    monomials = [
        sum(3**index for index in range(len(background)) if subset & (1 << index))
        for subset in range(1 << len(background))
    ]
    sectors = [[], [], [], []]
    for subset in range(1 << len(EDGES)):
        if is_forest(marks + background, subset):
            sectors[subset & 3].append(monomials[subset >> 2])

    coefficients = [0] * (3 ** len(background))
    for left in sectors[1]:
        for right in sectors[2]:
            coefficients[left + right] += 1
    for left in sectors[0]:
        for right in sectors[3]:
            coefficients[left + right] -= 1
    return coefficients


def box_coefficients(coefficients, intervals):
    """Substitute x = (lo*u + hi*v)/(u+v), clearing each denominator squared."""
    coefficients = coefficients.copy()
    for index, (lo, hi) in enumerate(intervals):
        stride = 3**index
        for start in range(0, len(coefficients), 3 * stride):
            for constant in range(start, start + stride):
                linear, quadratic = constant + stride, constant + 2 * stride
                a, b, c = coefficients[constant], coefficients[linear], coefficients[quadratic]
                coefficients[constant] = a + lo * b + lo**2 * c
                coefficients[linear] = 2 * a + (lo + hi) * b + 2 * lo * hi * c
                coefficients[quadratic] = a + hi * b + hi**2 * c
    return coefficients


def equal_activity_coefficients(coefficients):
    powers = [3**index for index in range(len(EDGES) - 2)]
    by_degree = [0] * (2 * len(powers) + 1)
    for index, coefficient in enumerate(coefficients):
        if coefficient:
            degree = sum(index // power % 3 for power in powers)
            by_degree[degree] += coefficient
    return by_degree


def main():
    covered = set()
    for name, second, expected_size, split_edges in REPRESENTATIVES:
        marks = ((0, 1), second)
        pair_orbit = orbit(marks)
        if len(pair_orbit) != expected_size or covered & pair_orbit:
            raise SystemExit(f"Incorrect orbit for {name}")
        covered.update(pair_orbit)

        background = tuple(edge for edge in EDGES if edge not in marks)
        raw = rayleigh_coefficients(marks, background)
        if not split_edges and (min(raw) < 0 or max(raw) <= 0):
            raise SystemExit(f"Unbounded certificate failed for {name}")
        choices = [((0, 1), (1, 3)) if edge in split_edges else ((0, 3),) for edge in background]
        for intervals in product(*choices):
            bounded = box_coefficients(raw, intervals)
            if min(bounded) < 0 or bounded[-1] <= 0:
                raise SystemExit(f"Bounded certificate failed for {name} on {intervals}")
        equal_activity = equal_activity_coefficients(raw)
        if min(equal_activity) < 0 or max(equal_activity) <= 0:
            raise SystemExit(f"Equal-activity certificate failed for {name}")
        print(f"{name}: {len(pair_orbit)} pairs, {2**len(split_edges)} boxes, "
              f"Delta(3,...,3) = {bounded[-1]:,}")

    if covered != set(combinations(EDGES, 2)):
        raise SystemExit("The orbits do not cover every edge pair")
    print(f"Certified all {len(covered)} edge pairs")


if __name__ == "__main__":
    main()
