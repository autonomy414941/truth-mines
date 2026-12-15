"""Rule out cycle squares with unit vector coefficients for skew cube edges."""

from collections import Counter, defaultdict
from itertools import combinations

from verify_cube_forests import EDGES, forest_components, rayleigh_coefficients


# Monomial indices, in base three, in the order used to force vector equalities.
FORCING_COEFFICIENTS = (
    2400, 2616, 3280, 4578, 4587, 4803, 4821, 5532, 5869, 5896,
    6112, 6139, 6211, 9177, 9757, 9814, 9832, 9868, 11139, 11355,
    11841, 12448, 20917, 22074, 22234, 22394, 22654, 22879, 22936, 23104,
    23366, 26284, 26356, 26518, 27010, 27082, 27094, 27253, 27310, 28468,
    28540, 28552, 28617, 28711, 28730, 28786, 29197, 29227, 29299, 29308,
    29413, 29431, 29692, 29695, 29767, 39646, 46066, 46694, 29440,
)


def coefficient_equations(marks, background):
    width = len(background)
    masks = range(1 << width)
    codes = [sum(3**i for i in range(width) if mask & (1 << i)) for mask in masks]
    edges = background + marks
    sectors = [
        [forest_components(edges, forest | (mark_mask << width)) is not None for forest in masks]
        for mark_mask in range(4)
    ]
    by_prefix = defaultdict(list)
    for forest in masks:
        if not (sectors[1][forest] and sectors[2][forest]) or sectors[3][forest]:
            continue
        cycle = sum(
            1 << i for i in range(width)
            if forest & (1 << i) and sectors[3][forest ^ (1 << i)]
        )
        prefix = cycle
        while True:
            by_prefix[prefix].append(forest)
            if not prefix:
                break
            prefix = (prefix - 1) & cycle

    targets = rayleigh_coefficients(marks, background)
    products = defaultdict(list)
    next_vector = 0
    for prefix, forests in sorted(by_prefix.items()):
        terms = []
        for forest in forests:
            power = codes[forest ^ prefix]
            targets[codes[prefix] + 2 * power] -= 1
            terms.append((next_vector, power))
            next_vector += 1
        for (first, left), (second, right) in combinations(terms, 2):
            products[codes[prefix] + left + right].append((first, second))
    if any(target % 2 for target in targets):
        raise SystemExit("Could not divide the coefficient equations by two")
    return [target // 2 for target in targets], products, next_vector


def verify_obstruction(targets, products, vector_count, forcing_coefficients, final_coefficient):
    parent = list(range(vector_count))
    sign = [1] * vector_count

    def representative(vector):
        multiplier = 1
        while vector != parent[vector]:
            multiplier *= sign[vector]
            vector = parent[vector]
        return vector, multiplier

    def reduced_equation(index):
        residual = targets[index]
        unknown = Counter()
        for left, right in products[index]:
            first, a = representative(left)
            second, b = representative(right)
            if first == second:
                residual -= a * b
            else:
                unknown[tuple(sorted((first, second)))] += a * b
        return residual, unknown

    for index in forcing_coefficients:
        residual, unknown = reduced_equation(index)
        bound = sum(abs(weight) for weight in unknown.values())
        if bound == 0 or abs(residual) != bound:
            raise SystemExit(f"Coefficient {index} does not force every contributing inner product")
        for (left, right), weight in unknown.items():
            if not weight:
                continue
            required = 1 if residual * weight > 0 else -1
            first, a = representative(left)
            second, b = representative(right)
            if first != second:
                parent[first] = second
                sign[first] = a * b * required
            elif a * b != required:
                raise SystemExit(f"Unexpected earlier contradiction at coefficient {index}")

    residual, unknown = reduced_equation(final_coefficient)
    bound = sum(abs(weight) for weight in unknown.values())
    if abs(residual) <= bound:
        raise SystemExit(f"Coefficient {final_coefficient} does not contradict the inner product bound")
    return residual, bound


def main():
    marks = ((0, 1), (2, 6))
    background = tuple(edge for edge in EDGES if edge not in marks)
    targets, products, count = coefficient_equations(marks, background)
    final_coefficient = (3**len(background) - 1) // 2
    residual, bound = verify_obstruction(targets, products, count, FORCING_COEFFICIENTS,
                                         final_coefficient)
    print(f"{len(FORCING_COEFFICIENTS) + 1} coefficient equations rule out unit vectors")
    print(f"The all-squarefree coefficient requires {residual}, with absolute bound {bound}")


if __name__ == "__main__":
    main()
