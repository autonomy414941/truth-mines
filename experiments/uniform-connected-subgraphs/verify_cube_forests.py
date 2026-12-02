from itertools import combinations, permutations, product
from math import comb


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


def forest_components(edges, mask):
    parent = list(range(8))

    def root(vertex):
        while vertex != parent[vertex]:
            vertex = parent[vertex]
        return vertex

    for index, (u, v) in enumerate(edges):
        if mask & (1 << index):
            first, second = root(u), root(v)
            if first == second:
                return None
            parent[first] = second
    return tuple(root(vertex) for vertex in range(8))


def rayleigh_coefficients(marks, background):
    monomials = [
        sum(3**index for index in range(len(background)) if subset & (1 << index))
        for subset in range(1 << len(background))
    ]
    sectors = [[], [], [], []]
    for subset in range(1 << len(EDGES)):
        if forest_components(marks + background, subset) is not None:
            sectors[subset & 3].append(monomials[subset >> 2])

    coefficients = [0] * (3 ** len(background))
    for left in sectors[1]:
        for right in sectors[2]:
            coefficients[left + right] += 1
    for left in sectors[0]:
        for right in sectors[3]:
            coefficients[left + right] -= 1
    return coefficients


def certify_opposite_parallel(raw, marks, background):
    def edge_mask(edges):
        return sum(1 << background.index(edge) for edge in edges)

    flipped_cycle = edge_mask(((0, 2), (1, 5), (2, 3), (3, 7), (4, 5), (4, 6)))
    face_edges = ((2, 3), (4, 5))
    flipped_subsets = {edge_mask(edges) for size in (1, 2) for edges in combinations(face_edges, size)}

    width = len(background)
    codes = [sum(3**i for i in range(width) if mask & (1 << i)) for mask in range(1 << width)]
    terms = [[] for _ in codes]
    cycles = set()
    marked_graph = background + marks
    both_marks = 3 << width
    for forest in range(1 << width):
        parts = forest_components(background, forest)
        if parts is None:
            continue
        (a, b), (c, d) = (tuple(parts[v] for v in edge) for edge in marks)
        if a == b:
            continue
        if (a, b) == (c, d):
            orientation = 1
        elif (a, b) == (d, c):
            orientation = -1
        else:
            continue

        # Deleting an edge from the unique cycle restores acyclicity.
        cycle = sum(
            1 << i for i in range(width)
            if forest & (1 << i)
            and forest_components(marked_graph, (forest ^ (1 << i)) | both_marks) is not None
        )
        cycles.add(cycle)
        subset = cycle
        while True:
            flip = cycle == flipped_cycle and subset in flipped_subsets
            terms[subset].append((codes[forest ^ subset], -orientation if flip else orientation))
            if subset == 0:
                break
            subset = (subset - 1) & cycle

    residual = raw.copy()
    for code, square in zip(codes, terms):
        for (left, left_sign), (right, right_sign) in product(square, repeat=2):
            residual[code + left + right] -= left_sign * right_sign
    if any(residual):
        raise SystemExit("The opposite-parallel cycle squares do not expand to Delta")
    if len(cycles) != 6 or any(
        not any(monomial == 0 for monomial, _ in terms[cycle])
        or len({sign for _, sign in terms[cycle]}) != 1
        for cycle in cycles
    ):
        raise SystemExit("The full-cycle squares do not certify strict positivity")
    return len(cycles)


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


def two_component_square(marks, background):
    (a, b), (c, d) = marks
    signed_forests = []
    for chosen in combinations(range(len(background)), 6):
        mask = sum(1 << index for index in chosen)
        components = forest_components(background, mask)
        if components is None or components[a] == components[b] or components[c] == components[d]:
            continue
        sign = 1 if components[a] == components[c] else -1
        signed_forests.append((sum(3**index for index in chosen), sign))

    coefficients = [0] * (3 ** len(background))
    for (left, sign_left), (right, sign_right) in product(signed_forests, repeat=2):
        coefficients[left + right] += sign_left * sign_right
    return coefficients


def bisect_triple(a, b, c):
    """Return both midpoint subdivisions, scaled by four."""
    midpoint = a + b + c
    return (4 * a, 4 * a + 2 * b, midpoint), (midpoint, 2 * b + 4 * c, 4 * c)


def cover_by_nonnegative_boxes(coefficients, width, splits_left=10):
    negative = [index for index, value in enumerate(coefficients) if value < 0]
    if not negative:
        return 1
    if splits_left == 0:
        raise SystemExit("A ratio box still has a negative coefficient")

    def split_score(stride):
        starts = {index - (index // stride % 3) * stride for index in negative}
        counts = [0, 0]
        for index in starts:
            lower, upper = bisect_triple(*(coefficients[index + digit * stride] for digit in range(3)))
            counts[0] += sum(value < 0 for value in lower)
            counts[1] += sum(value < 0 for value in upper)
        return sum(counts), max(counts)

    stride = min((3**index for index in range(width)), key=split_score)
    lower = coefficients.copy()
    upper = coefficients.copy()
    for start in range(0, len(coefficients), 3 * stride):
        for index in range(start, start + stride):
            linear, quadratic = index + stride, index + 2 * stride
            low, high = bisect_triple(coefficients[index], coefficients[linear], coefficients[quadratic])
            lower[index], lower[linear], lower[quadratic] = low
            upper[index], upper[linear], upper[quadratic] = high
    return (cover_by_nonnegative_boxes(lower, width, splits_left - 1)
            + cover_by_nonnegative_boxes(upper, width, splits_left - 1))


def certify_homogeneous_parts(raw, marks, background):
    width = len(background)
    powers = tuple(3**index for index in range(width))
    by_degree = [[0] * len(raw) for _ in range(13)]
    for index, coefficient in enumerate(raw):
        if coefficient:
            degree = sum(index // power % 3 for power in powers)
            if degree >= len(by_degree):
                raise SystemExit("Unexpected degree in the cube Rayleigh difference")
            by_degree[degree][index] = coefficient
    if not any(by_degree[4]) or min(by_degree[4]) < 0:
        raise SystemExit("The degree-four term does not certify strict positivity")
    if by_degree[-1] != two_component_square(marks, background):
        raise SystemExit("The highest-degree term does not match the two-component square")
    return by_degree


def certify_activity_ratio(by_degree, width):
    covers = {}
    for degree, coefficients in enumerate(by_degree[:-1]):
        if min(coefficients) < 0:
            bounded = box_coefficients(coefficients, [(1, 10)] * width)
            covers[degree] = cover_by_nonnegative_boxes(bounded, width)
    return covers


def certify_two_activities(by_degree, width):
    # Swapping the two activity labels lets the last edge use the second label.
    partition_count = 1 << (width - 1)
    shifted_counts = {}
    for degree, coefficients in enumerate(by_degree[:-1]):
        if min(coefficients) >= 0:
            continue
        polynomials = [[0] * (degree + 1) for _ in range(partition_count)]
        for index, coefficient in enumerate(coefficients):
            if not coefficient:
                continue
            powers = [0]
            for edge in range(width - 1):
                exponent = index // 3**edge % 3
                powers += [power + exponent for power in powers]
            for polynomial, power in zip(polynomials, powers):
                polynomial[power] += coefficient
        for mask, polynomial in enumerate(polynomials):
            if min(polynomial) >= 0:
                continue
            for ordered in (polynomial, polynomial[::-1]):
                for j in range(degree + 1):
                    shifted = sum(ordered[k] * comb(k, j) for k in range(j, degree + 1))
                    if shifted < 0:
                        raise SystemExit(f"Negative shifted coefficient for mask {mask}, degree {degree}")
            shifted_counts[degree] = shifted_counts.get(degree, 0) + 1
    return partition_count, shifted_counts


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
        print(f"{name}: {len(pair_orbit)} pairs, {2**len(split_edges)} boxes, "
              f"Delta(3,...,3) = {bounded[-1]:,}")
        if second == (6, 7):
            cycles = certify_opposite_parallel(raw, marks, background)
            print(f"  arbitrary positive activities via cycle squares, {cycles} cycles through the pair")
        if split_edges:
            by_degree = certify_homogeneous_parts(raw, marks, background)
            covers = certify_activity_ratio(by_degree, len(background))
            print(f"  activity ratio at most 10, boxes by degree: {covers}")
            if second == (2, 6):
                partitions, shifted = certify_two_activities(by_degree, len(background))
                print(f"  two positive activities, {partitions} partitions, shifted by degree: {shifted}")

    if covered != set(combinations(EDGES, 2)):
        raise SystemExit("The orbits do not cover every edge pair")
    print(f"Certified all {len(covered)} edge pairs")


if __name__ == "__main__":
    main()
