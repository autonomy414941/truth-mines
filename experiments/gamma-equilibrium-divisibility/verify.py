"""Exact certificates for convolution powers of equilibrium lifetimes."""

from fractions import Fraction
from math import comb, prod


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def mixture_log_coefficients(shape, count):
    """Return k [z^k] log L(2-z), starting at k=1, from the Erlang mixture."""
    weights = [
        sum(Fraction(comb(j + k - 1, k), 3 ** (j + k)) for j in range(1, shape + 1))
        for k in range(count + 1)
    ]
    coefficients = []
    for k in range(1, count + 1):
        previous = sum(c * weights[k - j] for j, c in enumerate(coefficients, 1))
        coefficients.append((k * weights[k] - previous) / weights[0])
    return coefficients


def log_derivative_coefficients(shape, count):
    """Expand 1/s - n / ((s+1)((s+1)^n-1)) at s=2-z by series division."""
    # d(z) = (3-z)^(n+1) - (3-z).
    denominator = [
        (-1) ** j * comb(shape + 1, j) * 3 ** (shape + 1 - j)
        for j in range(shape + 2)
    ]
    denominator[0] -= 3
    denominator[1] += 1
    inverse = []
    for k in range(count):
        previous = sum(denominator[j] * inverse[k - j]
                       for j in range(1, min(k + 1, len(denominator))))
        inverse.append((Fraction(int(k == 0)) - previous) / denominator[0])
    return [Fraction(1, 2 ** (k + 1)) - shape * term for k, term in enumerate(inverse)]


def check_five_distinct_rates():
    rates = (5, 6, 7, 8, 9)
    coefficients = (1, 15, 110, 600, 3024)

    def evaluate(x):
        value = 0
        for coefficient in coefficients:
            value = x * value + coefficient
        return value

    # Both sides are polynomials of degree at most five in z = s + 5.
    for z in range(6):
        s = z - min(rates)
        require(s * evaluate(z) == prod(s + rate for rate in rates) - prod(rates),
                "translated numerator of the five-rate transform")

    def evaluate_on_curve(x):
        v = Fraction(4*x**3 + 45*x**2 + 220*x + 600, 4*x + 15)
        real, imaginary_factor = 0, 0
        # Each pair denotes real + i*sqrt(v)*imaginary_factor.
        for coefficient in coefficients:
            real, imaginary_factor = (x*real - v*imaginary_factor + coefficient,
                                      real + x*imaginary_factor)
        require(v > 0 and imaginary_factor == 0, "imaginary part on the witness curve")
        return real

    require(evaluate_on_curve(0) == 224, "positive endpoint of zero bracket")
    require(evaluate_on_curve(1) == Fraction(-549360, 361), "negative endpoint of zero bracket")
    print("Rates 5,6,7,8,9: opposite real-part signs 224 and -549360/361 on the curve.")


def main():
    for shape in range(1, 9):
        moment = mixture_log_coefficients(shape, 24)
        analytic = log_derivative_coefficients(shape, 24)
        require(moment == analytic, f"log derivative at shape {shape}")
        if shape <= 4:
            require(min(moment) > 0, f"positive control at shape {shape}")

    witness = mixture_log_coefficients(5, 19)
    require(min(witness[:-1]) > 0, "signs before order 19")
    expected = Fraction(-242567678069113771088344992815119634821,
                        4347362708429429773556550593785503964827242811027)
    require(witness[-1] == expected, "shape five signed certificate")
    print(f"Shape 5, tilted cumulant of order 19 divided by 18!: {expected}")

    for s in (Fraction(1, 7), Fraction(1), Fraction(5, 2)):
        w = s + 1
        endpoint = 4 / w - 1 / (s + 2) - 2 * w / (w * w + 1)
        require(endpoint == 1 / s - 4 / (w * (w ** 4 - 1)), "endpoint Levy kernel")

    count = 0
    for denominator in range(1, 9):
        for numerator in range(1, denominator + 1):
            q = Fraction(numerator, denominator)
            for u in (Fraction(4, 3), Fraction(5, 4)):
                s = u ** denominator - 1
                g = u ** numerator - 1
                transform = (1 - u ** (-4 * numerator)) / (4 * q * s)
                endpoint_mixture = sum((1 + g) ** (-j) for j in range(1, 5)) / 4
                require(transform == endpoint_mixture * g / (q * s), "shape interpolation")
                count += 1
    print(f"Passed 192 coefficient comparisons, 3 endpoint identities, {count} shape factorizations.")

    # For these symmetric four-rate examples, the residual numerator factors
    # into s (s+h) (s^2+h*s+d). Five samples determine each quartic.
    for rates, h, d, real_pair in [((1, 2, 3, 4), 5, 10, False),
                                   ((1, 2, 20, 21), 22, 61, True)]:
        require(h > max(rates), "fourth rate covers outer real root")
        require((h * h - 4 * d > 0) == real_pair, "quadratic root type")
        for s in range(1, 6):
            numerator = prod(s + rate for rate in rates) - prod(rates)
            require(numerator == s * (s + h) * (s * s + h * s + d), "four unequal rates")
    print("Passed both four-rate root patterns and their exact polynomial identities.")
    check_five_distinct_rates()


if __name__ == "__main__":
    main()
