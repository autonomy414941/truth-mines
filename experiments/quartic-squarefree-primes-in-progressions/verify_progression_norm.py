"""Enumerate maximizing class systems and test the exact incidence norm."""

from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import gcd, lcm


def require(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(maxsize=None)
def unit_classes(q):
    return tuple(a for a in range(q) if gcd(a, q) == 1)


def incidences(n_inputs, choices):
    return [sum(n % q == a for q, a in enumerate(choices, 1))
            for n in range(1, n_inputs + 1)]


def main():
    assignments = 0
    for q_max in range(1, 9):
        moduli = range(1, q_max + 1)
        reciprocal_sum = sum(Fraction(1, lcm(q, r)) for q, r in product(moduli, repeat=2))
        divisor_sum = sum(Fraction(len(unit_classes(d)), d*d)
                          * sum(Fraction(1, j) for j in range(1, q_max // d + 1))**2
                          for d in moduli)
        require(reciprocal_sum == divisor_sum, "divisor expansion")
        for n_inputs in (1, 2, 7, 13, 25):
            ceiling_sum = sum(1 + (n_inputs - 1) // lcm(q, r)
                              for q, r in product(moduli, repeat=2))
            best = 0
            for classes in product(*(unit_classes(q) for q in moduli)):
                counts = incidences(n_inputs, classes)
                best = max(best, sum(c*c for c in counts))
                assignments += 1
            aligned = incidences(n_inputs, tuple(1 % q for q in moduli))
            mass = sum(max(sum(aligned[n-1] for n in range(1, n_inputs + 1) if n % q == a)
                           for a in unit_classes(q)) for q in moduli)
            require(best == sum(c*c for c in aligned) == mass == ceiling_sum,
                    "full class search, extremal input and ceiling sum disagree")

    # For N=1,Q=3, align at 1 to hit all three reduced classes at once.
    floor_sum = sum(1 // lcm(q, r) for q, r in product(range(1, 4), repeat=2))
    diagonal_sum = sum(1 for q in range(1, 4))
    require(floor_sum == 1 and diagonal_sum == 3 and incidences(1, (0, 1, 1)) == [3],
            "floor and diagonal alternatives must both underestimate the value 9")
    print(f"PASS: {assignments} class systems, exact maximizing weights, "
          "gcd expansion, floor and diagonal counterexamples")


if __name__ == "__main__":
    main()
