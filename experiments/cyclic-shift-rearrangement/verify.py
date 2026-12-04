"""Verify the two incompatible supporting directions by integer continuants."""

from fractions import Fraction
from itertools import combinations
from math import prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def path_minors(diagonal, edges):
    """Leading minors of a constant-diagonal tridiagonal path, starting at size 0."""
    minors = [1, diagonal]
    for edge in edges:
        minors.append(diagonal * minors[-1] - edge**2 * minors[-2])
    return minors


def sylvester(weights, sign, cutoff):
    """Positive definiteness of denominator(cutoff) times (cutoff I - H)."""
    diagonal, scale = cutoff.numerator, cutoff.denominator
    edges = [scale * weight for weight in weights]
    minors = path_minors(diagonal, edges[:-1])
    interior = path_minors(diagonal, edges[1:-2])[-1]
    # Terms involving the closing edge use its transposition or a directed cycle.
    minors[-1] -= edges[-1] ** 2 * interior + 2 * sign * prod(edges)
    return all(value > 0 for value in minors)


def check_order(n, middle, largest, expected_count, directions):
    pairs = list(combinations(range(1, n), 2))
    def representative(pair):
        i, j = pair
        return min(pair, (n-j, n-i))

    orbits = {representative(pair) for pair in pairs}
    require(len(orbits) == expected_count, 'unexpected orbit count')
    gap = Fraction(1, 100000)
    winners = []
    for sign, cutoff, winner in directions:
        observed = set()
        for pair in pairs:
            weights = [1] * n
            weights[0] = largest
            for index in pair:
                weights[index] = middle
            below = sylvester(weights, sign, cutoff-gap)
            require(below == sylvester(weights, sign, cutoff+gap),
                    f'separation fails at order {n}, pair {pair}, sign {sign}')
            if below:
                observed.add(representative(pair))
        require(observed == {winner}, f'unexpected minimizer at order {n}, sign {sign}')
        winners.extend(observed)
    require(len(set(winners)) == 2, 'a common winning orbit remains')
    weights = sorted([largest, middle, middle] + [1] * (n-3))
    distinct = [weight + Fraction(j, 2000000) for j, weight in enumerate(weights)]
    require(len(set(distinct)) == n and min(distinct) > 0, 'distinct positive control')
    require(max(abs(a-b) for a, b in zip(distinct, weights)) < gap/2, 'perturbation budget')
    print(f'order {n}: {len(pairs)} placements, {len(orbits)} orbits, two strict separations')


def zero_angle_quadratic(weights):
    """Solve the cycle Laplacian for the simple top-eigenvalue perturbation."""
    n = len(weights)
    mean = Fraction(2 * sum(weights), n)
    gradient = []
    last = 0
    for j, weight in enumerate(weights):
        last -= weight + weights[j-1] - mean
        gradient.append(last)
    require(last == 0, 'cycle forcing does not have zero sum')
    average = sum(gradient) / n
    return sum((value-average)**2 for value in gradient) / n


def distance_term(weights):
    n = len(weights)
    return Fraction(-4, n**2) * sum(
        weights[i]*weights[j]*(j-i)*(n-j+i) for i, j in combinations(range(n), 2)
    )


def check_normalization():
    for n in range(6, 12):
        weights = list(range(n))
        for j in range(1, n):
            other = list(weights)
            other[0], other[j] = other[j], other[0]
            change = zero_angle_quadratic(other) - zero_angle_quadratic(weights)
            require(change == distance_term(other) - distance_term(weights),
                    f'doubled-support coefficient at {n}, swap {j}')
    print('PASS: cycle Laplacian and distance-kernel second variations agree in orders 6 through 11')


def main():
    check_normalization()
    f = Fraction
    for n in (6, 8):
        flat = [1] * n
        require(not sylvester(flat, 1, f(2)), 'equality is not positive definite')
        require(sylvester(flat, 1, f(200001, 100000)), 'positive-flux upper control')
        require(sylvester(flat, -1, f(2)), 'closing-edge sign control')
    check_order(6, 2, 3, 6, [(1, f(141, 40), (2, 4)), (-1, f(17, 5), (2, 3))])
    check_order(8, 3, 5, 12, [(1, f(13013, 2500), (3, 5)), (-1, f(2081, 400), (3, 4))])
    print('PASS: exact integer Sylvester certificates and signed-cycle controls')


if __name__ == '__main__':
    main()
