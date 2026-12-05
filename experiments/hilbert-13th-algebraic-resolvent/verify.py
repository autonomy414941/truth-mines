"""Check the integer inequalities in the resolvent degree proof."""

from argparse import ArgumentParser
from math import isqrt, prod


def published_bound(n: int) -> int:
    if n == 1:
        return 0
    if n < 5:
        return 1
    return n - 2 - isqrt(n - 2)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def check_degree(d: int, n: int) -> bool:
    """Return whether degree n needs the trace argument."""
    require(d >= 3, "The trace parameter must be at least 3.")
    require(n > d * (d + 1) // 2, f"Degree {n} is outside the strict Fano range.")
    level = n - 1 - d
    if published_bound(n) <= level:
        return False

    require(
        max(published_bound(s) for s in range(1, n)) <= level,
        f"Splitting in degrees below {n} needs a stronger bound.",
    )
    # With gap d, trace j contributes at most j coefficient equations.
    coefficient_equations = sum(1 + (j * (n - 1)) // n for j in range(1, d + 1))
    require(coefficient_equations < n, "Too many coefficient equations.")

    quadratic_space = (n - 1) // 2
    for gap in range(1, d):
        if gap <= 4:
            degrees = range(3, gap + 1)
            require(quadratic_space > len(degrees), "Too few variables after the quadratic.")
            require(prod(degrees) < n, "The remaining forms need a higher splitting degree.")
        elif gap == 5:
            cubic_space = 3
            for r in range(cubic_space):
                remaining_variables = quadratic_space - r - r * (r + 1) // 2
                require(remaining_variables > r + 1, "Too few variables for a cubic plane.")
                require(3 * 2**r < n, "Building a cubic plane needs a higher splitting degree.")
            degrees = range(4, gap + 1)
            require(cubic_space > len(degrees), "Too few variables after the cubic.")
            require(prod(degrees) < n, "The remaining forms need a higher splitting degree.")
        else:
            raise ValueError(f"The proof has no point construction for gap {gap}.")
    return True


def main() -> int:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--d", type=int, help="check a particular trace parameter")
    parser.add_argument("--n", type=int, help="check a particular polynomial degree")
    args = parser.parse_args()
    if (args.d is None) != (args.n is None):
        parser.error("supply --d and --n together")
    try:
        if args.d is not None:
            uses_traces = check_degree(args.d, args.n)
            method = "trace argument" if uses_traces else "published bound"
            print(f"d={args.d}, n={args.n}: {method}")
            return 0
        for d in range(3, 7):
            first_fano = d * (d + 1) // 2 + 1
            first_published = (d - 1) ** 2 + 2
            checks = [
                n for n in range(first_fano, max(first_fano, first_published) + 1)
                if check_degree(d, n)
            ]
            print(f"d={d}: trace argument at {checks}; published bound from n={first_published}")
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
