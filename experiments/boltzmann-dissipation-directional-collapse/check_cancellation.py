"""Exact radial tests for the single-particle change of variables in (4)."""

from fractions import Fraction
from itertools import product


def incoming_gain(radius, profile_radius, cosine, exponent):
    """Integrate r^2 psi(r) [1-(cr/T)^2]_+ by exact monomial moments."""
    endpoint = min(radius, profile_radius / cosine)

    def moment(power):
        return endpoint ** (power + 1) / (power + 1)

    degree = 2 + exponent
    scale = (cosine / profile_radius) ** 2
    return (
        moment(degree)
        - moment(degree + 1) / radius
        - scale * moment(degree + 2)
        + scale * moment(degree + 3) / radius
    )


def outgoing_gain(radius, profile_radius, cosine, exponent, jacobian, dilation):
    """Integrate the transformed compact profiles by degree-seven quadrature."""
    endpoint = min(radius / dilation, profile_radius)
    weights = (41, 216, 27, 272, 27, 216, 41)
    total = Fraction(0)
    for i, weight in enumerate(weights):
        speed = endpoint * i / 6
        argument = speed * dilation
        kinetic_factor = argument**exponent * (1 - argument / radius)
        profile = 1 - (speed / profile_radius) ** 2
        total += weight * speed**2 * kinetic_factor * profile
    return endpoint * jacobian * total / 840


def check():
    correct = 0
    missing_volume_factor = 0
    reversed_dilation = 0
    for radius, profile_radius, cosine, exponent in product(
        (Fraction(1), Fraction(7, 3)),
        (Fraction(2, 3), Fraction(3)),
        (Fraction(3, 4), Fraction(12, 13), Fraction(40, 41)),
        (0, 1),
    ):
        args = (radius, profile_radius, cosine, exponent)
        loss = incoming_gain(radius, profile_radius, Fraction(1), exponent)
        difference = incoming_gain(*args) - loss
        transformed = outgoing_gain(*args, cosine**-3, 1 / cosine) - loss
        if transformed != difference:
            raise RuntimeError(f"Gain-minus-loss mismatch at {args}")
        correct += 1
        no_volume = outgoing_gain(*args, Fraction(1), 1 / cosine) - loss
        wrong_radius = outgoing_gain(*args, cosine**-3, cosine) - loss
        missing_volume_factor += no_volume != difference
        reversed_dilation += wrong_radius != difference

    if missing_volume_factor != correct or reversed_dilation != correct:
        raise RuntimeError("A radial negative control escaped detection")
    print(f"PASS {correct} exact gain-minus-loss identities; both mutants rejected on every case")


if __name__ == "__main__":
    check()
