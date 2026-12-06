"""Exact checks for the reciprocal transform and its boundary inversion."""

from fractions import Fraction as Q
from math import comb, factorial


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rising(value, count):
    result = Q(1)
    for offset in range(count):
        result *= value + offset
    return result


def partition_moments(atoms, discount, strength, order):
    """Grow exchangeable blocks with the two-parameter seating probabilities."""
    states = {(): Q(1)}
    moments = [Q(1)]
    atom_moments = [sum(p * s**n for s, p in atoms) for n in range(order + 1)]
    for n in range(order):
        following = {}
        for sizes, weight in states.items():
            if not sizes:
                following[(1,)] = Q(1)
                continue
            for i, size in enumerate(sizes):
                updated = list(sizes)
                updated[i] += 1
                key = tuple(sorted(updated))
                term = weight * (size - discount) / (n + strength)
                following[key] = following.get(key, 0) + term
            key = (1,) + sizes
            term = weight * (strength + len(sizes) * discount) / (n + strength)
            following[key] = following.get(key, 0) + term
        states = following
        require(sum(states.values()) == 1, "partition weights must be probabilities")
        moment = Q(0)
        for sizes, weight in states.items():
            for size in sizes:
                weight *= atom_moments[size]
            moment += weight
        moments.append(moment)
    return moments


def product_coefficients(atoms, discount, moments):
    order = len(moments) - 1
    jump = []
    occupation = []
    for n, moment in enumerate(moments):
        jump_moment = sum(p * s**n for s, p in atoms)
        jump.append(rising(-discount, n) * jump_moment / factorial(n))
        occupation.append(rising(discount, n) * moment / factorial(n))
    return [sum(jump[j] * occupation[n - j] for j in range(n + 1))
            for n in range(order + 1)]


def check_ordinary_clock(atoms, discount, moments):
    # Logarithmic derivative of v^d D(1/v), with D(z) = E(1-zS)^d.
    jump = [rising(-discount, n) * sum(p * s**n for s, p in atoms) / factorial(n)
            for n in range(len(moments))]
    for n in range(len(moments)):
        coefficient = sum(jump[j] * moments[n - j] for j in range(n + 1))
        require(coefficient == (1 - n / discount) * jump[n],
                "ordinary-clock Cauchy transform failed")


def check_coefficients():
    order = 10
    unit = [Q(1)] + [Q(0)] * order
    for discount in (Q(1, 2), Q(2, 3), Q(3, 4)):
        for atoms in (((-1, Q(1, 2)), (1, Q(1, 2))),
                      ((-2, Q(1, 6)), (0, Q(1, 3)), (3, Q(1, 2)))):
            moments = partition_moments(atoms, discount, discount, order)
            require(product_coefficients(atoms, discount, moments) == unit,
                    "partition moments fail the reciprocal transform")
            ordinary = partition_moments(atoms, discount, Q(0), order)
            check_ordinary_clock(atoms, discount, ordinary)
            require(product_coefficients(atoms, discount, ordinary) != unit,
                    "negative control failed to detect the wrong partition law")
            if discount == Q(3, 4) and atoms[0][0] == -1:
                require(moments[2] == Q(1, 7), "incorrect SLE variance multiplier")
    return order


def check_half_index():
    # Rademacher jumps produce uniform occupation slopes on [-1,1].
    # A and B below are the elementary half-order integrals of that density.
    points = 0
    for j in range(1, 20):
        t = Q(j, 40)
        # Rotate the rational point (1,1) on the circle of squared radius 2.
        u = (1 - 2*t - t*t) / (1 + t*t)
        v = (1 + 2*t - t*t) / (1 + t*t)
        if u <= 0:
            continue
        x = u*u - 1
        require(1 - x == v*v, "circle parametrization")
        a, b = u, v
        stop_power = v / 2
        require(b / (a*a + b*b) == stop_power, "interior Abel boundary value")
        require(b / (a + b)**2 != stop_power, "wrong boundary phase went undetected")
        points += 1
    for j in range(2, 17):
        t = Q(j)
        large, small = (t + 2/t) / 2, (t - 2/t) / 2
        x = -1 - small*small
        require(1 - x == large*large, "hyperbola parametrization")
        b = large - small
        require(1 / b == (large + small) / 2, "exterior Abel boundary value")
        # Reflection into x>1 gives B=0 and the right stop-power is zero.
        require(-x > 1 and b > 0, "right exterior support")
        points += 1
    atoms = ((-1, Q(1, 2)), (1, Q(1, 2)))
    uniform = [Q(0) if n % 2 else Q(1, n+1) for n in range(13)]
    require(product_coefficients(atoms, Q(1, 2), uniform) == [1] + [0]*12,
            "uniform density does not recover two symmetric atoms")
    arcsine = [Q(0) if n % 2 else Q(comb(n, n//2), 2**n) for n in range(13)]
    check_ordinary_clock(atoms, Q(1, 2), arcsine)
    return points


if __name__ == "__main__":
    degree = check_coefficients()
    count = check_half_index()
    print(f"Reciprocal and log-derivative coefficients through degree {degree} for six models; "
          f"{count} exact boundary samples; negative controls passed.")
