"""Compare determinant budgets and empirical power schedules in exact arithmetic."""

from fractions import Fraction as F
from itertools import permutations, product
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def determinant(matrix):
    # Independent alternating-sum evaluation for three-dimensional blocks.
    terms = []
    for order in permutations(range(len(matrix))):
        inversions = sum(a > b for i, a in enumerate(order) for b in order[i + 1:])
        terms.append((-1) ** inversions * prod(matrix[i][j] for i, j in enumerate(order)))
    return sum(terms)


def rotate_spectrum(spectrum, axes, cosine, sine):
    basis = [[int(i == j) for j in range(3)] for i in range(3)]
    p, q = axes
    basis[p][p] = basis[q][q] = cosine
    basis[p][q], basis[q][p] = -sine, sine
    return [[sum(basis[i][r] * x * basis[j][r] for r, x in enumerate(spectrum))
             for j in range(3)] for i in range(3)]


def add_signal_and_noise(own, interference, gain):
    return [[int(i == j) + own[i][j] + gain * interference[i][j]
             for j in range(3)] for i in range(3)]


def budgets(powers, receiver, gain):
    own, other = receiver * 2, (1 - receiver) * 2
    denominator = prod(1 + gain * y for y in powers[other])
    return tuple(prod(1 + x + gain * y for x, y in zip(powers[own + a], powers[other + b]))
                 / denominator for a, b in product(range(2), repeat=2))


def block_check():
    # T has smallest eigenvalue at least the largest eigenvalue of its K.
    phases = [
        [(0, 1, 4), (6, 8, 10), (2, 0, 1), (3, 5, 7)],
        [(2, 3, 2), (5, 9, 4), (4, 0, 3), (8, 6, 4)],
    ]
    rotations = [((0, 1), F(3, 5), F(4, 5)), ((1, 2), F(5, 13), F(12, 13)),
                 ((0, 2), F(8, 17), F(15, 17)), ((0, 1), F(7, 25), F(24, 25))]
    matrices = [[rotate_spectrum(spec, *rotations[(i + h) % 4])
                 for i, spec in enumerate(phase)] for h, phase in enumerate(phases)]
    sorted_powers = [sorted((x for phase in phases for x in phase[i]), reverse=i >= 2)
                     for i in range(4)]
    zero = [[0] * 3 for _ in range(3)]
    for receiver, gain in product(range(2), (F(0), F(4, 9), F(9, 4))):
        own, other = 2 * receiver, 2 * (1 - receiver)
        diagonal = budgets(sorted_powers, receiver, gain)
        denominator = prod(determinant(add_signal_and_noise(zero, phase[other], gain))
                           for phase in matrices)
        require(denominator == prod(1 + gain * y for y in sorted_powers[other]),
                "the sorted denominator must preserve the block spectrum")
        for index, (a, b) in enumerate(product(range(2), repeat=2)):
            raw = prod(determinant(add_signal_and_noise(phase[own + a], phase[other + b], gain))
                       for phase in matrices) / denominator
            require(diagonal[index] >= raw, "a sorted budget lost to a block")
            require((diagonal[index] == raw) == (gain == 0),
                    "strict test against differently oriented signal covariances")


def conditional_spectrum_check():
    # Four atoms encode the two phases and two cloud labels in each.
    conditional = (0, 2, 0, 0)
    total = (1, 1, 2, 2)
    require(any(c > t for c, t in zip(conditional, total)), "phase-local spectral failure")
    require(all(c <= t for c, t in zip(sorted(conditional), sorted(total))), "pooled domination")
    gain = F(4, 9)
    # Strict Gaussian entropy Jensen gap at the first phase, despite pooled domination.
    require((1 + gain) ** 2 > (1 + 2 * gain), "averaging cloud covariances costs positive deficit")

    # A virtual schedule with private overshoots on both sides. Exponentiate twice
    # the sum across slots, so the bound exp(2 n ell) is a rational product.
    virtual = ((0, 3, 8), (1, 2, 4), (7, 2, 1), (5, 4, 0))
    actual = [list(law) for law in virtual]
    for i in range(2):
        actual[2*i] = [min(v, t) for v, t in zip(virtual[2*i], virtual[2*i+1])]
    for i in range(2):
        loss = prod(F(1 + v, 1 + s) for v, s in zip(virtual[2*i], actual[2*i]))
        require(loss > 1, "positive eigenvalue overshoot")
        for g in (F(0), gain, F(3)):
            split = budgets(actual, i, g)
            original = budgets(virtual, i, g)
            for index, (own, _) in enumerate(product(range(2), repeat=2)):
                factor = loss if own == 0 else 1
                require(original[index] <= split[index] * factor,
                        "repairing illegal private powers exceeded the correct receiver cost")
                if g == 0 and own == 0:
                    require(original[index] == split[index] * loss > split[index],
                            "omitting the own-power clipping cost must fail")


def coupling_check():
    marginals = ((0, 1, 3), (1, 3, 5), (0, 2, 4), (2, 4, 6))
    extremizer = [sorted(law, reverse=i >= 2) for i, law in enumerate(marginals)]
    gains = (F(1, 4), F(4, 9))
    optima = [budgets(extremizer, i, g) for i, g in enumerate(gains)]
    tested = 0
    # Relabel states so the first marginal is increasing. Exhaust every other order.
    for rest in product(*(permutations(law) for law in marginals[1:])):
        powers = (marginals[0],) + rest
        if any(k > t for i in (0, 2) for k, t in zip(powers[i], powers[i + 1])):
            continue
        tested += 1
        for i, gain in enumerate(gains):
            require(all(value <= bound for value, bound in zip(budgets(powers, i, gain), optima[i])),
                    "a feasible coupling exceeded the common extremizer")
    require(tested > 1, "exhaustion did not include competing feasible schedules")
    for i, gain in enumerate(gains):
        require(all(v < w for v, w in zip(budgets(marginals, i, gain), optima[i])),
                "same-order negative control must lose all four budgets")
    return tested


if __name__ == "__main__":
    block_check()
    conditional_spectrum_check()
    count = coupling_check()
    print(f"PASS: exact block determinants, all eight budgets, {count} feasible labeled couplings and negative controls")
