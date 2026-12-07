"""Exact finite checks for Picard intersections and exceptional divisors."""

from fractions import Fraction
from itertools import combinations, permutations, product


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def linear_map(columns):
    images = [0]
    for column in columns:
        images += [v ^ column for v in images]
    return images


def projections(images):
    picard = {0, 4, 8, 12}
    direct = {images[v] & 3 for v in picard}
    reverse = {v & 3 for v, w in enumerate(images) if w in picard}
    intersection = {images[v] for v in picard} & picard
    return len(direct), len(reverse), len(intersection)


def check_picard_intersections():
    counts = {1: 0, 2: 0, 4: 0}
    for columns in permutations(range(1, 16), 4):
        images = linear_map(columns)
        if len(set(images)) != 16:
            continue
        forward, reverse, common = projections(images)
        require(forward == reverse and forward * common == 4, columns)
        counts[forward] += 1
    require(sum(counts.values()) == 20160 and min(counts.values()) > 0, counts)
    forward, reverse, _ = projections(linear_map([0, 0, 4, 8]))
    require(forward != reverse, "singular projection control")
    return counts


def degrees(matrix, coefficients):
    return [sum(a * b for a, b in zip(row, coefficients)) for row in matrix]


def positive_weights(matrix):
    # Solve the intersection system Q e = -1 by rational elimination.
    size = len(matrix)
    rows = [[Fraction(x) for x in row + [-1]] for row in matrix]
    for j in range(size):
        pivot = next(i for i in range(j, size) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i in range(size):
            if i != j:
                multiple = rows[i][j]
                rows[i] = [x - multiple * y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def blowup(matrix, discrepancies, incident):
    # Basis of strict exceptional transforms plus the new exceptional line.
    hit = [int(i in incident) for i in range(len(matrix))]
    strict = [[a - hit[i] * hit[j] for j, a in enumerate(row)] + [hit[i]]
              for i, row in enumerate(matrix)]
    return strict + [hit + [-1]], discrepancies + [1 + sum(discrepancies[i] for i in incident)]


def check_exceptional_divisors(matrix, discrepancies, limit, counts):
    n = len(matrix)
    weights = positive_weights(matrix)
    require(all(w > 0 for w in weights) and degrees(matrix, weights) == [-1] * n, matrix)
    require(degrees(matrix, discrepancies)[-1] == -1, "canonical blowup sign")
    counts[0] += 1
    for coefficients in product(range(3), repeat=n):
        if not any(coefficients):
            continue
        ratios = [r / e for r, e in zip(coefficients, weights)]
        j = ratios.index(max(ratios))
        # Cross-multiplication checks the sign at the maximizing component.
        require(degrees(matrix, coefficients)[j] <= -ratios[j] < 0, (matrix, coefficients))
        counts[1] += 1
    if n < limit:
        strata = [(i,) for i in range(n)]
        strata += [(i, j) for i, j in combinations(range(n), 2) if matrix[i][j] == 1]
        for incident in strata:
            check_exceptional_divisors(*blowup(matrix, discrepancies, incident), limit, counts)


def main():
    split_counts = check_picard_intersections()
    counts = [0, 0]
    check_exceptional_divisors([[-1]], [1], 5, counts)
    flat = [[-1, 1], [1, -1]]
    require(degrees(flat, [1, 1]) == [0, 0], "semidefinite control")
    require(degrees([[-1]], [-1]) == [1], "effectivity control")
    print("Picard projection cardinalities:", split_counts)
    print("Blowup histories:", counts[0], "effective coefficient vectors:", counts[1])
    print("All exact checks and three negative controls passed.")


if __name__ == "__main__":
    main()
