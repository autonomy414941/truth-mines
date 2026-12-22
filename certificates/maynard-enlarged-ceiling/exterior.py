"""Two outward-rounded proofs for the small and large dilation ranges."""
from fractions import Fraction
from math import factorial, isqrt
import sys

SIGMA = Fraction(9999, 10000)
SCALE = 10**12


def check_small(n: int, passes: int, geometric: bool, factor: Fraction) -> None:
    # A fixed j covers every v in [j/n, (j+1)/n].
    for j in range(n):
        nodes = [372*n + 250*j + 23484*i for i in range(n+1)]
        u = [SCALE]*n
        for _ in range(passes):
            prefix = [0]
            for a, b, value in zip(nodes, nodes[1:], u):
                if geometric:
                    # Integral of the squared reciprocal is exactly 1/(ab)
                    # on a unit panel with linear denominator from a to b.
                    term = 1 + isqrt((6000*value)**2 // (a*b))
                else:
                    term = (3000*(a+b)*value + a*b-1) // (a*b)
                prefix.append(prefix[-1]+term)
            # Cover x+y <= 1+v from above by including every intersecting
            # panel up to the right endpoint (isolated endpoints have zero mass).
            old, u = u, [prefix[min(n, n+j+1-i)] for i in range(n)]
        for x, y in zip(u, old):
            if y <= 0 or x*factor.denominator >= y*factor.numerator:
                raise ArithmeticError(f"row inequality failed on dilation cell {j} of {n}")


def check_large(factor: Fraction) -> None:
    exponent = factor * Fraction(6629, 1600)
    lower = sum(exponent**i / factorial(i) for i in range(17))
    if lower <= Fraction(6736, 107):
        raise ArithmeticError("exponential lower bound failed")
    n = 4096
    acc = 0
    for i in range(n):
        a = 107*n + 6629*i
        b = a + 6629
        acc += (800*SCALE*(a+b) + a*b-1) // (a*b)
    if Fraction(acc, SCALE) >= factor:
        raise ArithmeticError("full-square integral failed")


def main() -> int:
    if len(sys.argv) != 2:
        raise ValueError("one contraction factor required")
    factor = Fraction(sys.argv[1])
    if not 0 < factor <= SIGMA:
        raise ValueError("factor does not imply the advertised bound")
    try:
        check_small(400, 6, False, factor)
        check_small(352, 7, True, factor)
        check_large(factor)
    except ArithmeticError as exc:
        print(exc, file=sys.stderr)
        return 1
    print("both exterior ranges verified")
    return 0


if __name__ == "__main__":
    sys.exit(main())
