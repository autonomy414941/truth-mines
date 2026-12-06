"""Check the determinant argument of Lemma 3.1 of arXiv:2612.02284v1 on explicit data.

For each instance the hypotheses of the lemma are tested, the integer rows
A_{r,nu} and C_beta are built on S, a square minor that uses all rows is
computed exactly, and three facts of the proof are confirmed: the rows are
independent, Q^(sum over beta of (D - |beta|)) divides the minor, and the
minor obeys the explicit Hadamard bound of proof.md. The minor, the
divisibility and the Hadamard comparison are exact integer computations;
logarithms are only printed. One instance has all correction factors equal to
1, the boundary case t = 0. Each control breaks exactly one named hypothesis
and must lose the divisibility. The final inequality of Lemma H is not tested
here: on data this small its additive constant alone exceeds the left side.
"""
import math
import sys
import time
from fractions import Fraction

from lattice_points import (
    exact_determinant,
    height_rows,
    independent_columns,
    prime_factors,
    valuation,
)


INSTANCES = [
    ("Q=3, z=-8", 2, 2, (0, 1), 3, Fraction(-8), (Fraction(1), Fraction(2)), 1, (1, 2)),
    ("Q=3, z=-8, all correction factors 1 (t=0)", 2, 2, (0, 1), 3, Fraction(-8), (Fraction(1), Fraction(4)), 1, (1, 1)),
    ("32+49=81, Q=9", 2, 2, (0, 1), 9, Fraction(-32, 49), (Fraction(1), Fraction(2, 7)), 8, (8, 1)),
    ("32+49=81, Q=9, v=(0,-1)", 2, 2, (0, -1), 9, Fraction(-32, 49), (Fraction(1), Fraction(7, 2)), 1, (1, 8)),
    ("Q=6, q=3, z=-215", 2, 3, (0, 1), 6, Fraction(-215), (Fraction(1), Fraction(5, 7)), 1, (1, 5)),
    ("1+2*3^7=5^4*7, Q=5, q=3", 2, 3, (2, -1), 5, Fraction(-1, 4374), (Fraction(3), Fraction(1, 2)), 2, (4, 4)),
]
CONTROLS = [
    ("wrong correction factor", 2, 2, (0, 1), 9, Fraction(-32, 49), (Fraction(1), Fraction(2, 7)), 8, (8, 2), "rho_i w_i = rho_* mod Q"),
    ("z is not 1 modulo Q", 2, 2, (0, 1), 3, Fraction(2), (Fraction(1), Fraction(2)), 1, (1, 2), "z = 1 mod Q^q"),
    ("z is 1 modulo Q but not modulo Q^q", 2, 2, (0, 1), 3, Fraction(4), (Fraction(1), Fraction(2)), 1, (1, 2), "z = 1 mod Q^q"),
]


def is_prime(number):
    return number >= 2 and all(number % d for d in range(2, math.isqrt(number) + 1))


def is_unit(value, modulus):
    return math.gcd(value.numerator, modulus) == 1 and math.gcd(value.denominator, modulus) == 1


def hypothesis_violations(m, q, v, modulus, z, w, rho_star, rho):
    """The hypotheses of Lemma 3.1 that the data break, as short strings."""
    broken = []
    if m < 2 or not is_prime(q):
        broken.append("m >= 2 and q prime")
    if any((value - index) % m for index, value in enumerate(v)):
        broken.append("v_i = i mod m")
    if any(2 * abs(value) > m * q for value in v):
        broken.append("|v_i| <= m q / 2")
    if modulus < 2 or z == 1 or not is_unit(z, modulus) or not all(is_unit(x, modulus) for x in w):
        broken.append("Q >= 2 and z, w_i are Q-units, z != 1")
    if (z - 1).numerator % modulus ** q:
        broken.append("z = 1 mod Q^q")
    factors = (rho_star,) + tuple(rho)
    if any(f < 1 or math.gcd(f, modulus) != 1 for f in factors):
        broken.append("correction factors are positive Q-units")
    if any((factor * value - rho_star).numerator % modulus for factor, value in zip(rho, w)):
        broken.append("rho_i w_i = rho_* mod Q")
    return broken


def examine(m, q, v, modulus, z, w, rho_star, rho):
    data = height_rows(m, q, v, z, w, rho_star, rho)
    degree, bound = data["degree"], data["bound"]
    rows = data["polynomial_rows"] + data["character_rows"]
    count_a, count_c = len(data["polynomial_rows"]), len(data["character_rows"])
    columns = independent_columns(rows)
    result = {
        "rows": len(rows),
        "count_a": count_a,
        "count_c": count_c,
        "columns": len(data["points"]),
        "independent": len(columns) == len(rows),
        "entries_small": max(max(row) for row in data["polynomial_rows"]) <= 2 ** (2 * bound + 4),
        "row_count_bound": count_a <= (m + 1) * 2 ** m * count_c,
    }
    if not result["independent"]:
        return result
    minor = exact_determinant([[row[c] for c in columns] for row in rows])
    needed = sum(degree - sum(beta) for beta in data["betas"])
    found = min(valuation(minor, p) // valuation(modulus, p) for p in prime_factors(modulus))
    largest_coordinate = max(abs(c) for c in data["coordinates"])
    largest_factor = max((rho_star,) + tuple(rho))
    factor_exponent = sum(bound - sum(beta) for beta in data["betas"])
    size = len(rows)
    # The square of the Hadamard bound of proof.md, as an integer.
    hadamard_squared = (
        largest_coordinate ** (2 * count_c)
        * largest_factor ** (2 * factor_exponent)
        * size ** size
        * 2 ** (2 * count_a * (2 * bound + 4))
        * 2 ** (2 * count_c * bound)
    )
    result.update(
        needed=needed,
        found=found,
        divisible=found >= needed,
        log_minor=math.log(abs(minor)),
        hadamard=math.log(hadamard_squared) / 2,
        hadamard_holds=minor * minor <= hadamard_squared,
    )
    return result


def main():
    failures = 0
    for name, *data in INSTANCES:
        started = time.time()
        broken = hypothesis_violations(*data)
        result = examine(*data)
        ok = (
            not broken
            and result["independent"]
            and result["entries_small"]
            and result["row_count_bound"]
            and result.get("divisible", False)
            and result.get("hadamard_holds", False)
        )
        failures += not ok
        print(
            f"{name}: rows {result['count_a']}+{result['count_c']}, columns {result['columns']}, "
            f"independent={result['independent']}, Q-exponent needed {result.get('needed')} found {result.get('found')}, "
            f"log|minor|={result.get('log_minor', float('nan')):.1f} <= {result.get('hadamard', float('nan')):.1f}, "
            f"broken hypotheses={broken} {'PASS' if ok else 'FAIL'} ({time.time() - started:.1f}s)"
        )
    for name, *data, expected in CONTROLS:
        broken = hypothesis_violations(*data)
        result = examine(*data)
        ok = broken == [expected] and result["independent"] and not result["divisible"]
        failures += not ok
        print(
            f"control ({name}): broken hypotheses={broken}, Q-exponent needed {result.get('needed')} "
            f"found {result.get('found')}: divisibility lost={not result.get('divisible', True)} {'PASS' if ok else 'FAIL'}"
        )
    print("RESULT:", "PASS" if failures == 0 else f"FAIL ({failures})")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
