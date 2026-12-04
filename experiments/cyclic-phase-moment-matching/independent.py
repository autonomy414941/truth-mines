"""Recompute the compact-strip witness from transient generators and geometric lap counts."""

from fractions import Fraction
from math import factorial
from rational_example import chain, moments


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def normalize(raw):
    mean, second, third = raw
    return second / mean**2, third / mean**3


def lap_moments(order, feedback):
    # Given N completed laps, the time is Gamma(order*N, 1).
    q = 1 - feedback
    first = 1 / q
    second = (1 + feedback) / q**2
    third = (1 + 4*feedback + feedback**2) / q**3
    return (
        order*first,
        order**2*second + order*first,
        order**3*third + 3*order**2*second + 2*order*first,
    )


def compare(order, root):
    feedback = root**2
    loop = chain([1]*order, [1]*(order-1), back=feedback)
    raw = moments(loop)
    check(raw == lap_moments(order, feedback), "geometric laps versus generator")
    x, y = normalize(raw)
    check(Fraction(order+1, order) <= x <= Fraction(order, order-1), "compact strip")

    means = [(1 + (order-1)*root)/order] + [(1-root)/order]*(order-1)
    pure = moments(chain(means, [1]*(order-1)))
    x_pure, y_pure = normalize(pure)
    check(x_pure == x, "matching the first two normalized moments")
    gap = Fraction((order-1)*(order-2), order**2)*feedback*(1-root)**2
    check(y-y_pure == gap, "feedback excess over attained acyclic cap")
    check((gap > 0) == (order >= 3 and root > 0), "strict separation and equalities")

    # Thin the pure optimum at a smaller second moment, matching the fixed x.
    smaller = root/2
    shorter_root_means = [(1 + (order-1)*smaller)/order] + [(1-smaller)/order]*(order-1)
    positive = moments(chain(shorter_root_means, [1]*(order-1)))
    survival = normalize(positive)[0] / x
    atom_x, atom_y = normalize([survival*a for a in positive])
    check(atom_x == x and atom_y <= y_pure, "atom-bearing exact control")
    check((atom_y < y_pure) == (root > 0), "strict atom cost")


def main():
    certified = 0
    for order in range(2, 13):
        for numerator in range(9):
            root = Fraction(numerator, 8*(order-1))
            if root == 1:
                continue  # The geometric law would be improper.
            compare(order, root)
            certified += 1
    check(lap_moments(1, Fraction(0)) == tuple(factorial(k) for k in (1, 2, 3)),
          "ordinary exponential")
    print(f"{certified} exact generator, gap and atom comparisons passed.")


if __name__ == "__main__":
    main()
