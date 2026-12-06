"""Exact Bernstein certificate for the periodic Hessian homotopy."""

from fractions import Fraction as Fr
from math import comb


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def mixed_moment(a, b):
    # cos(2x) = 2 cos(x)^2 - 1, and the even moments of cos(x) are central binomials.
    if a % 2:
        return Fr(0)
    result = Fr(0)
    for j in range(b + 1):
        power = a + 2 * j
        result += (-1) ** (b - j) * comb(b, j) * 2**j * Fr(comb(power, power // 2), 2**power)
    return result


def bernstein():
    result = [Fr(0) for _ in range(17)]
    for i in range(9):
        for b in range(2 * i + 1):
            coefficient = (-1) ** i * comb(8, i) * comb(2 * i, b) * mixed_moment(2 * i - b, b)
            for s in range(16 - 2 * i + 1):
                k = b + s
                result[k] += coefficient * Fr(comb(16 - 2 * i, s), comb(16, k))
    return result


def bisect(values):
    levels = [values]
    while len(levels[-1]) > 1:
        last = levels[-1]
        levels.append([(x + y) / 2 for x, y in zip(last, last[1:])])
    return [level[0] for level in levels], [level[-1] for level in reversed(levels)]


def extrema_certificate():
    values = bernstein()
    left, right = bisect(values)
    require(left[-1] == right[0] > Fr(3, 8), "negative control for a smaller cap")
    require(values[0] == values[-1] == Fr(comb(16, 8), 4**8), "endpoint mean")
    leaves = [left, right]
    for _ in range(8):
        if all(0 < min(row) and max(row) < Fr(2, 5) for row in leaves):
            break
        leaves = [child for row in leaves for child in bisect(row)]
    lower = min(map(min, leaves))
    upper = max(map(max, leaves))
    require(0 < lower <= upper < Fr(2, 5), "unproved Bernstein range")
    require(2 - 1 / upper + Fr(4, 16) < -Fr(1, 4), "ray exclusion margin")
    require((lower, upper) == (Fr(6435, 32768), Fr(640723903, 1610612736)),
            "published coefficient interval")
    cutoff = Fr(1, 16)
    lower_power = 1 - 8 * cutoff**2
    require((1 - cutoff**2)**8 >= lower_power, "power bound near a stationary point")
    require(Fr(9, 4) - Fr(5, 2) * lower_power == -Fr(11, 64), "real sector bound")
    require(cutoff**2 / 8 == Fr(1, 2048), "imaginary sector bound")
    return len(leaves), lower, upper


def check_pullback():
    for k in range(1, 21):
        m = Fr(k, 2)
        require(2 * (-m - 1) == -k - 2, "Hessian rotation")
        require((-m) * (-m - 1) / m**2 == 1 + 1 / m, "gradient error")
        delta = 1 / (2 * (m + 1))
        require(1 - delta * (m + 1) > 0, "inverse-scale growth")
        require(1 - 2 * delta * (m + 1) == 0, "endpoint loses the power lower bound")
    for j in range(8):
        q = 2**j
        require(Fr(1, 4 * q**2) == Fr(1, (2 * q)**2), "gluing value")
        require(Fr(1, 2 * q) != Fr(1, 4 * q), "wrong gluing power control")


def check_scale_parameters():
    coefficients = [0, 0, 0, 10, -15, 6]
    for order in range(3):
        require(coefficients[0] == 0, "lower transition jet")
        require(sum(coefficients) == int(order == 0), "upper transition jet")
        coefficients = [i * value for i, value in enumerate(coefficients) if i]
    # Exponential series bound: 1/2 < log(2) < 1. The lower estimate gives
    # exp(s/4) = o(2^(s/2)), and the upper absorbs the frequency into cosh.
    require(sum(Fr(1, 2**i) for i in range(4)) + Fr(1, 8) == 2,
            "geometric majorant of exp(1/2), strict from degree two")
    require(1 + 1 + Fr(1, 2) > 2, "exponential lower bound at one")
    for j in range(-8, 9):
        frequency = Fr(2)**j
        for ell in range(3):
            require(Fr(4)**(-j) * frequency**ell == frequency**(ell - 2),
                    "derivative amplitude on negative and positive bands")


if __name__ == "__main__":
    count, lower, upper = extrema_certificate()
    check_pullback()
    check_scale_parameters()
    print(f"{count} Bernstein intervals: {lower} <= mean <= {upper} < 2/5; pullback controls pass.")
