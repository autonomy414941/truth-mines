"""Compare certified support-function intervals with independent exact Sturm counts."""

from fractions import Fraction
from functools import cache
from math import factorial, gcd


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


SCALE = 10**9


def scaled_cosine_bounds(j, size):
    low_arg = Fraction(333*j, 106*2*size)
    high_arg = Fraction(355*j, 113*2*size)

    def partial(x, last):
        return sum((-1)**i * x**(2*i) / factorial(2*i) for i in range(last+1))

    low = SCALE*partial(high_arg, 7)
    high = SCALE*partial(low_arg, 8)
    return max(0, low.numerator//low.denominator), min(SCALE, -(-high.numerator//high.denominator))


@cache
def oval_grid(size):
    # Coordinates are (pi*p/size, -pi*q/size). Reflection to these
    # signs increases both the product and the support functional.
    lo, hi = zip(*(scaled_cosine_bounds(i, size) for i in range(size+1)))
    interior, outer = [], []
    for p in range(size+1):
        for q in reversed(range(size+1)):
            if 8*lo[p]*lo[q]*lo[abs(p-q)] >= SCALE**3:
                interior.append((p, q))
                break
        if p < size:
            for q in reversed(range(size)):
                gap = max(0, abs(p-q)-1)
                if 8*hi[p]*hi[q]*hi[gap] >= SCALE**3:
                    outer.append((p+1, q+1))
                    break
    return interior, outer


def geometric_count(a, b, parity):
    for size in (32, 96, 256, 512):
        counts = []
        for boundary in oval_grid(size):
            support = max(b*p+a*q for p, q in boundary)
            cutoff = support // size
            counts.append(2*sum(j % 2 == parity for j in range(-cutoff, cutoff+1)))
        if counts[0] == counts[1]:
            return counts[0]
    raise ArithmeticError("unresolved support interval")


def trimmed(poly):
    while poly and poly[-1] == 0:
        poly.pop()
    return poly


def remainder(poly, divisor):
    work = [Fraction(x) for x in poly]
    while len(work) >= len(divisor):
        offset = len(work)-len(divisor)
        scale = work[-1]/divisor[-1]
        for i, c in enumerate(divisor):
            work[i+offset] -= scale*c
        trimmed(work)
    return work


def variations(chain, x):
    signs = []
    for row in chain:
        value = sum(c*x**i for i, c in enumerate(row))
        if value:
            signs.append(value > 0)
    return sum(a != b for a, b in zip(signs, signs[1:]))


def sturm_with_multiplicity(poly):
    count = 0
    while len(poly) > 1:
        chain = [poly, [i*poly[i] for i in range(1, len(poly))]]
        while True:
            rem = remainder(chain[-2], chain[-1])
            if not rem:
                break
            chain.append([-x for x in rem])
        count += variations(chain, -2) - variations(chain, 2)
        poly = chain[-1]
    return count


def trace_polynomial(a, b, s, t):
    # z^j+z^(-j) in the variable z+1/z.
    traces = [[2], [0, 1]]
    for _ in range(2, a+b+1):
        row = [0]+traces[-1]
        for i, value in enumerate(traces[-2]):
            row[i] -= value
        traces.append(row)
    poly = [1]+[0]*(a+b)
    for power, sign in ((a, s), (b, t), (a+b, s*t)):
        for i, value in enumerate(traces[power]):
            poly[i] += sign*value
    return poly


def main():
    cases = ((1, 1), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (1, 8),
             (3, 8), (5, 6), (5, 8), (2, 13), (7, 10), (1, 19))
    differing_phase = False
    for a, b in cases:
        require(gcd(a, b) == 1, "nonprimitive verification row")
        predicted = [geometric_count(a, b, parity) for parity in (0, 1)]
        for s in (-1, 1):
            for t in (-1, 1):
                phase = (b*(s < 0) - a*(t < 0)) % 2
                count = 2*sturm_with_multiplicity(trace_polynomial(a, b, s, t))
                require(count == predicted[phase], f"count mismatch at {(a,b,s,t)}")
                differing_phase |= count != predicted[1-phase]
    require(differing_phase, "wrong translated fiber passed all Sturm counts")
    require(sturm_with_multiplicity([0, 0, 1]) == 2, "tangency multiplicity")
    print(f"PASS: {4*len(cases)} signed Sturm counts vs rational oval enclosures,"
          " tangency check and shifted-phase negative control")


if __name__ == "__main__":
    main()
