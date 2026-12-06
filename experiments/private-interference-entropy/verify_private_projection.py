"""Exact compression bounds, cloud covariance decomposition, and scalar instability."""

from fractions import Fraction as F
from itertools import combinations
from math import prod


def require(condition, message):
    if not condition:
        raise ValueError(message)


def determinant(matrix):
    # All matrices tested are positive definite principal submatrices.
    rows = [list(map(F, row)) for row in matrix]
    value = F(1)
    for i, row in enumerate(rows):
        pivot = row[i]
        require(pivot > 0, "nonpositive elimination pivot")
        value *= pivot
        for other in rows[i + 1:]:
            multiple = other[i] / pivot
            for j in range(i, len(row)):
                other[j] -= multiple * row[j]
    return value


def compress(matrix, axes):
    return [[matrix[i][j] for j in axes] for i in axes]


def projection_check():
    # The residual covariance is a Gram matrix, so every noise compression is invertible.
    loadings = ((1, 2, 0), (3, -1, 1), (2, 0, 3), (0, 1, 1))
    axes = tuple(range(len(loadings)))
    gain = F(4, 9)
    signal = [[gain * sum(a * b for a, b in zip(x, y)) for y in loadings] for x in loadings]
    noisy = [[int(i == j) + signal[i][j] for j in axes] for i in axes]
    for k in range(len(axes) + 1):
        for omitted in combinations(axes, k):
            retained = tuple(i for i in axes if i not in omitted)
            quotient = determinant(noisy) / determinant(compress(noisy, retained))
            marginal = determinant(compress(noisy, omitted))
            trace = sum(signal[i][i] for i in omitted)
            trace_bound = (1 + trace / k) ** k if k else 1
            require(1 <= quotient <= marginal <= trace_bound, "compression chain failed")
            if omitted and retained:
                require(quotient < marginal, "discarding cross covariance treated correlated blocks as independent")

    # Flash inputs can have exactly this covariance. Only their finite entropy limit
    # is analytic. The determinant part of the sharpness example is exact.
    n, power = 7, F(5, 3)
    for k in range(1, n + 1):
        variance = n * gain * power / k
        diagonal = [[int(i == j) * (1 + variance * (i < k)) for j in range(n)] for i in range(n)]
        quotient = determinant(diagonal) / determinant(compress(diagonal, range(k, n)))
        require(quotient == (1 + variance) ** k, "flat discarded spectrum lost equality")
        if k < n:
            require(quotient > (1 + gain * power) ** k,
                    "unconcentrated per-use power negative control must fail")


def envelope_check():
    # exp(2b/m) is chosen rational; exponentiating twice the bound removes logs.
    # The grid includes both the isotropic and the cap-limited candidate optima.
    for m, k, power in ((2, 3, F(5)), (3, 1, F(8)), (1, 3, F(4))):
        isotropic = m * power / (m + k)
        for ceiling in (F(1), F(3, 2), 1 + isotropic / m, F(5)):
            cap_power = m * (ceiling - 1)
            optimum = min(isotropic, cap_power)

            def objective(s):
                return min(ceiling ** m, (1 + s / m) ** m) * (1 + (power - s) / k) ** k

            candidates = [power * r / 80 for r in range(81)] + [isotropic, optimum]
            value = (1 + optimum / m) ** m * (1 + (power - optimum) / k) ** k
            require(max(map(objective, candidates)) == value, "capped power-split envelope")
            if cap_power < isotropic:
                require(objective(isotropic) < value, "ignoring the observed projection cap must lose")
            if cap_power > isotropic:
                require(objective(0) < value, "discarding all observed power must lose")


    # Three equally weighted phases include the zero and full projection.
    # Average retained rank is 7/3. Cubing products clears the mean.
    n = 4
    ranks = [0, 3, 4]
    kept_per_axis, omitted_per_axis = F(1, 2), F(3)
    kept = sum(ranks)
    omitted = len(ranks) * n - kept
    mean_power = (kept * kept_per_axis + omitted * omitted_per_axis) / len(ranks)
    mean_rank = F(kept, len(ranks))
    cap_split = mean_rank * kept_per_axis
    require(cap_split < mean_rank * mean_power / n, "test must exercise the cap-limited branch")
    determinant_product = prod((1 + kept_per_axis) ** r * (1 + omitted_per_axis) ** (n-r)
                               for r in ranks)
    reconstructed = ((1 + cap_split / mean_rank) ** kept
                     * (1 + (mean_power - cap_split) / (n - mean_rank)) ** omitted)
    require(determinant_product == reconstructed, "averaged arbitrary-rank sharpness construction")
    wrong_flat = (1 + mean_power / n) ** (n * len(ranks))
    require(wrong_flat > reconstructed, "isotropic allocation violates the averaged projection cap")


def covariance_check():
    # A common reference covariance matches the averaged Gaussian cross entropy.
    probabilities = (F(1, 4), F(3, 4))
    means = (F(-2), F(3))
    variances = (F(1), F(5))
    center = sum(p * m for p, m in zip(probabilities, means))
    private = sum(p * v for p, v in zip(probabilities, variances))
    total = sum(p * (v + (m - center) ** 2) for p, m, v in zip(probabilities, means, variances))
    gain = F(4, 9)
    normalized = sum(p * (1 + gain * v) / (1 + gain * private)
                     for p, v in zip(probabilities, variances))
    require(normalized == 1 and total > private, "average conditional quadratic form")
    require((1 + gain * private) / (1 + gain * total) < 1,
            "using total power in the centered denominator must break covariance matching")


def scalar_audit():
    # Abbe-Zheng Theorem 4 at unit power, with amplitude a.
    def cubic_gain(a):
        return (a * a / (1 + a * a)) ** 3 - (1 - a ** 3) ** 2 / (2 + a * a) ** 3

    require(cubic_gain(F(4, 5)) > 0 > cubic_gain(F(1, 4)), "third-order perturbation sign")
    g = F(16, 25)
    for p in (F(0), F(2, 5), F(1)):
        for q in (F(0), F(4, 7), F(1)):
            numerator = (1 + g*p)*(1 + g*p + q) - g*q*(1 + p + g*q)
            require(numerator == (1 + g*p)**2 + (1-g)*q - g*g*q*q,
                    "derivative numerator expansion")
            require(numerator >= 1 - g*g > 0, "full scalar Gaussian powers maximize this objective")
    weight = F(2, 3)
    for column in ((weight, -1), (-weight, 1)):
        require(column[0] + weight * column[1] == 0 and all(column),
                "weighted stationarity need not give componentwise stationarity")


if __name__ == "__main__":
    projection_check()
    envelope_check()
    covariance_check()
    scalar_audit()
    print("PASS: exact projected determinants, equality spectra, cloud centering, scalar perturbation and negative controls")
