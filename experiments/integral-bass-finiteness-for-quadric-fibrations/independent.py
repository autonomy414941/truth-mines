"""Cokernels over Z_(2) and the equivariant Cech Euler map of a projective line."""

from itertools import product


def check(statement, message):
    if not statement:
        raise ArithmeticError(message)


def log_two(size):
    exponent = size.bit_length() - 1
    check(size == 2**exponent, "expected a power of two")
    return exponent


def regular_length_checks():
    precision = 4
    modulus = 2**precision
    tests = [(1, 1, 0, 1), (4, 1, 2, 6), (2, 1, 0, 2), (2, 0, 0, 2),
             (1, 3, 2, 2), (3, 1, 1, 3), (2, 4, 6, 8)]
    first_columns = {(a, 0, c, 0) for a in range(modulus) for c in range(modulus)}
    different_lengths = False
    for a, b, c, d in tests:
        determinant = a*d - b*c
        valuation = log_two(determinant & -determinant)
        check(valuation < precision, "truncation must retain both elementary divisors")
        image = {((a*e+b*g) % modulus, (a*f+b*h) % modulus,
                  (c*e+d*g) % modulus, (c*f+d*h) % modulus)
                 for e, f, g, h in product(range(modulus), repeat=4)}
        underlying = 4*precision - log_two(len(image))
        # Right multiplication by E11 keeps the first column (Morita equivalence).
        simple = log_two(len(first_columns)) - log_two(len(first_columns & image))
        check((underlying, simple) == (2*valuation, valuation), "cokernel lengths")
        different_lengths |= underlying != simple
    check(different_lengths, "negative control equating the two lengths")
    return len(tests)


# Laurent monomials in h (fiber line), x,y (coordinate weights), L (base twist).
def term(coefficient=1, h=0, x=0, y=0, line=0):
    return {(h, x, y, line): coefficient}


def add(*terms):
    result = {}
    for polynomial in terms:
        for exponent, coefficient in polynomial.items():
            result[exponent] = result.get(exponent, 0) + coefficient
    return {key: value for key, value in result.items() if value}


def multiply(left, right):
    return add(*({tuple(i+j for i, j in zip(a, b)): c*d}
                 for a, c in left.items() for b, d in right.items()))


def euler(degree):
    # The surviving monomials in H^0 have both powers >= 0, those in H^1 both < 0.
    return add(*(term(1 if a >= 0 else -1, x=a, y=degree-a)
                 for a in range(-abs(degree)-1, abs(degree)+2)
                 if (a >= 0) == (degree-a >= 0)))


def push(polynomial):
    return add(*(multiply(term(c, 0, x, y, line), euler(h))
                 for (h, x, y, line), c in polynomial.items()))


def geometry_checks():
    relation = add(term(h=2), term(-1, h=1, x=1), term(-1, h=1, y=1), term(x=1, y=1))
    for degree in range(-4, 4):
        check(push(multiply(term(h=degree), relation)) == {}, "projective bundle relation")

    sample = add(term(3), term(-2, x=1, line=-1), term(y=2, line=1), term(5, x=-1, y=1))

    def composite(sign, conormal, outer):
        difference = add(term(), multiply(term(-1), conormal))
        integrand = multiply(term(h=-1), multiply(difference, sample))
        return multiply(term(sign, line=outer), push(integrand))

    conormal = term(h=1, line=-1)
    check(composite(-1, conormal, 1) == sample, "integral pencil retraction")
    check(composite(1, conormal, 1) != sample, "sign control")
    check(composite(-1, term(h=-1, line=1), 1) != sample, "normal versus conormal")
    check(composite(-1, term(h=1, line=1), 1) != sample, "base duality control")
    check(composite(-1, conormal, 0) != sample, "missing outer line")


if __name__ == "__main__":
    count = regular_length_checks()
    geometry_checks()
    print(f"PASS: {count} matrix cokernels, eight projective relations, integral retraction, "
          "five negative controls.")
