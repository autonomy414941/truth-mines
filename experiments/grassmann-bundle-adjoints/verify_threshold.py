"""Finite exact checks of the slope bound and both sharpness examples."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import ceil, gcd


def threshold(rank, quotient_rank, length):
    return rank + length - 1 + int(gcd(rank, quotient_rank) == 1)


def least_slope_test(rank, quotient_rank, degree, theta, h, count):
    """Minimize T over all mixed summands at the least possible x for h."""
    x = Fraction(ceil(theta * h), h)
    # A shift of the fibre weight by the denominator adds d*(x-theta).
    weights = range(1, theta.denominator + 1)
    cost = min(a * x + 1 - ceil(a * theta) for a in weights)
    # The least integer b with b > -a*theta is 1-ceil(a*theta).
    return quotient_rank * degree - rank * x + count * cost


def slope_profiles(rank):
    """All one- and two-block examples below, plus a three-block profile."""
    for degree in range(-rank, rank + 1):
        yield [Fraction(degree, rank)] * rank
    for left in range(1, rank):
        for first, second in combinations_with_replacement(range(-2, 3), 2):
            slopes = [Fraction(first, left)] * left
            slopes.extend([Fraction(second, rank - left)] * (rank - left))
            yield sorted(slopes)
    if rank >= 3:
        yield [Fraction(-1), *([Fraction(1, rank - 2)] * (rank - 2)), Fraction(2)]


def check_upper_bound():
    cases = 0
    for rank in range(2, 9):
        for slopes in slope_profiles(rank):
            for s in range(1, rank):
                theta = sum(slopes[:s])
                if theta.denominator > rank or (theta.denominator == rank and gcd(s, rank) > 1):
                    raise ValueError(f"Plücker denominator at {(slopes, s)}")
                for h in range(1, 8):
                    for length in (1, 2, 4):
                        count = threshold(rank, s, length)
                        actual = least_slope_test(rank, s, sum(slopes), theta, h, count)
                        if actual <= Fraction(length, h):
                            raise ValueError(f"Upper bound at {(slopes, s, h, length, actual)}")
                        if length >= 2:
                            border = rank + length - 1
                            borderline = least_slope_test(rank, s, sum(slopes), theta, h, border)
                            # At the borderline the only possible equality comes
                            # from a line quotient of a semistable Plücker bundle.
                            permitted = (
                                h == 1
                                and slopes[0] == slopes[-1]
                                and (s * sum(slopes)) % rank == 1
                            )
                            if (borderline <= Fraction(length, h)) != permitted:
                                raise ValueError(f"Borderline equality at {(slopes, s, h, length)}")
                        cases += 1
    return cases


def check_endpoints():
    cases = 0
    for rank in range(2, 31):
        for s in range(1, rank):
            for length in range(1, 7):
                count = threshold(rank, s, length)
                for k in (count - 1, count):
                    if gcd(s, rank) == 1:
                        degree = pow(s, -1, rank)
                        v, remainder = divmod(s * degree, rank)
                        if remainder != 1:
                            raise ValueError("Incorrect elliptic degree congruence")
                        # Degree of the adjoint on the elliptic section.
                        horizontal = (k - rank) * (v + 1) + s * degree - k * v
                        separates = horizontal > length
                    else:
                        # Dimension of sections of the adjoint on a Plücker line.
                        separates = max(0, k - rank + 1) >= length
                    if separates != (k == count):
                        raise ValueError(f"Sharpness control at {(rank, s, length, k)}")
                cases += 1
    return cases


if __name__ == "__main__":
    print(f"{check_upper_bound()} slope configurations passed")
    print(f"{check_endpoints()} sharpness examples accepted the threshold and rejected one fewer")
