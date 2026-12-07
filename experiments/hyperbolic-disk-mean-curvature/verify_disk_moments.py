"""Exact disk moments and extremal polynomial for the mean curvature bound."""
from fractions import Fraction as Q
from math import comb, factorial, prod


def require(condition, case):
    if not condition:
        raise ValueError(case)


def rodrigues(order, weight):
    """Differentiate x^(order+weight) (x-1)^order, then cancel x^weight."""
    coefficients = []
    for power in range(order + 1):
        factor = prod(weight + power + j for j in range(1, order + 1))
        signed = (-1) ** (order - power) * comb(order, power)
        coefficients.append(Q(signed, factorial(order)) * factor)
    return coefficients


def integrate_monomial(polynomial, exponent):
    return sum(coefficient / (exponent + j + 1)
               for j, coefficient in enumerate(polynomial))


def moment(order, weight, degree):
    numerator = prod(degree - h for h in range(order))
    denominator = prod(degree + weight + h + 1 for h in range(order + 1))
    return Q(numerator, denominator)


def check_moments():
    count = 0
    for order in range(9):
        for frequency in range(12):
            weight = Q(frequency, 2)
            polynomial = rodrigues(order, weight)
            for degree in range(35):
                observed = integrate_monomial(polynomial, degree + weight)
                require(observed == moment(order, weight, degree),
                        ("Rodrigues integral", order, frequency, degree))
                if degree >= order:
                    require(observed > 0, "tail coefficient")
                    if weight == 0:
                        next_weight = (degree + 2) * moment(order, weight, degree + 1)
                        require(next_weight >= (degree + 1) * observed,
                                "weighted tail monotonicity")
                count += 1
    require(integrate_monomial(rodrigues(3, Q(0)), Q(1, 2)) != 0,
            "an unweighted mask leaks a lower angular moment")
    return count


def gram(left, right):
    """Hermitian product linear in the first slot, in integer real/imaginary pairs."""
    return (sum(x * u + y * v for (x, y), (u, v) in zip(left, right)),
            sum(y * u - x * v for (x, y), (u, v) in zip(left, right)))


def check_angular_projection():
    vectors = [[(j * (c + 1) + 1, (c + 2 - j) ** 2 - j)
                for c in range(4)] for j in range(9)]
    count = 0
    for i in range(4):
        for ell in range(6):
            weight = Q(ell, 2)
            mask = rodrigues(i, weight)
            observed = [Q(0), Q(0)]
            predicted = [Q(0), Q(0)]
            for left, v in enumerate(vectors):
                for right, u in enumerate(vectors):
                    if left - right != ell:
                        continue
                    integral = integrate_monomial(mask, Q(left + right, 2))
                    for part, entry in enumerate(gram(v, u)):
                        observed[part] += entry * integral
            for n in range(i, len(vectors) - ell):
                for part, entry in enumerate(gram(vectors[n + ell], vectors[n])):
                    predicted[part] += entry * moment(i, weight, n)
            require(observed == predicted, ("angular projection", i, ell))
            if i == 1 and ell == 3:
                require(observed[1] != 0, "reversing the Fourier mode changes the integral")
            count += 1
    return count


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


def shifted_chebyshev(degree):
    previous, current = [], [1]
    for _ in range(degree):
        following = multiply([-2, 4], current)
        for j, coefficient in enumerate(previous):
            following[j] -= coefficient
        previous, current = current, following
    return [Q(coefficient, 4 ** degree) for coefficient in current]


def paired_powers(center, exponent):
    """Sum of powers of the two roots (center +/- sqrt(5))/8."""
    return Q(2 * sum(comb(exponent, 2 * j) * center ** (exponent - 2 * j) * 5 ** j
                     for j in range(exponent // 2 + 1)), 8 ** exponent)


def quartic_sign_moment(degree):
    k = degree + 1
    # Integrate the alternating signs between the four ordered roots.
    return (1 + 2 * (paired_powers(3, k) - paired_powers(5, k))) / k


def check_extremum():
    quartic = shifted_chebyshev(4)
    factors = multiply([4, -48, 64], [20, -80, 64])
    require(quartic == [Q(x, 4096) for x in factors], "quartic sign intervals")
    for degree in range(4):
        require(quartic_sign_moment(degree) == 0, ("quartic sign dual", degree))
    extremum = sum(c * quartic_sign_moment(j) for j, c in enumerate(quartic))
    require(extremum == Q(1, 256), "quartic minimum")
    require(Q(1, 5) > extremum, "raw Taylor truncation misses the sharp coefficient")

    # Rank-four upper competitor at exact rational scale for b(t)=2/(1-t)^2.
    s = Q(1, 8)
    target = [2 * (j + 1) * s ** (2 * j) for j in range(5)]
    leading = target[-1]
    diagonal = [a - leading * c for a, c in zip(target, quartic)]
    require(diagonal[-1] == 0 and all(c > 0 for c in diagonal[:-1]),
            "four positive squared monomials")
    difference = [a - c for a, c in zip(target, diagonal)]
    error = sum(c * quartic_sign_moment(j) for j, c in enumerate(difference))
    require(error / s ** 8 == Q(5, 128), "sharp rank-four normalized error")
    require(all(c > 0 for c in target) and target != diagonal,
            "rank five matches the full quartic target with zero error")
    # (6) converts D_N into pi/sqrt(2) times the coefficient below.
    curvature_factor = error / s ** 8 / 2 / 2 ** 9
    require(curvature_factor == Q(5, 131072), "intrinsic radius conversion")
    require(curvature_factor != error / s ** 8 / 2, "Euclidean-radius negative control")


if __name__ == "__main__":
    moments = check_moments()
    modes = check_angular_projection()
    check_extremum()
    print(f"PASS: {moments} rational disk moments, {modes} complex mode projections, "
          "quartic sign dual, rank and radius controls")
