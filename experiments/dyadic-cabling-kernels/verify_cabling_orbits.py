"""Verify sample cabling factorizations over exact cyclotomic integer rings."""

from itertools import product


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Keys give the exponents of T and Y, with Y a primitive (2f)-th root.
def collect(terms, f):
    result = {}
    for t, y, value in terms:
        turns, y = divmod(y, f)
        key = (t, y)
        result[key] = result.get(key, 0) + (-value if turns % 2 else value)
    return {key: value for key, value in result.items() if value}


def multiply(a, b, f):
    return collect(((t + u, y + z, v * w)
                    for ((t, y), v), ((u, z), w) in product(a.items(), b.items())), f)


def transform(poly, f, conjugation=1, rotation=0):
    return collect(((t, conjugation * y + rotation * t, v)
                    for (t, y), v in poly.items()), f)


def rational_norm(poly, f):
    result = {(0, 0): 1}
    for conjugation in range(1, 2 * f, 2):
        result = multiply(result, transform(poly, f, conjugation), f)
    require(all(y == 0 for _, y in result), "coefficient norm must be rational")
    return result


def square_image(poly, f):
    # For H(T)=E(T^2)+T O(T^2), multiply H(T) by H(-T).
    even = {(t // 2, y): v for (t, y), v in poly.items() if t % 2 == 0}
    odd = {(t // 2, y): v for (t, y), v in poly.items() if t % 2}
    terms = [(t, y, v) for (t, y), v in multiply(even, even, f).items()]
    terms.extend((t + 1, y, -v) for (t, y), v in multiply(odd, odd, f).items())
    return collect(terms, f)


def power_image(poly, power, f):
    require(power > 0 and power & (power - 1) == 0, "power must be dyadic")
    for _ in range(power.bit_length() - 1):
        poly = square_image(poly, f)
    return poly


def seed(n, p, j, center=1):
    f = max(4, n) // 2
    # A = scale*(Y-2). P specializes Y to 1/2, and bar(P) specializes Y to 2.
    scale = pow(pow(2, -1, p) - 2, -1, p)
    bracket = [(n, 1, scale), (n, 0, -2 * scale), (0, -1, -scale),
               (0, 0, 2 * scale), (n - 1, 0, p * j), (1, 0, p * j)]
    terms = [(t + n, y, v) for t, y, v in bracket]
    terms.extend((t, y, -v) for t, y, v in bracket)
    return collect([*terms, (n, 0, center)], f)


def reverse(poly):
    degree = max(t for t, _ in poly)
    return {(degree - t, y): v for (t, y), v in poly.items()}


def normalized_at_one(delta):
    require(sum(delta.values()) == 1, "resultant must take the value one at one")


def separate(factors):
    keys = {frozenset(factor.items()) for factor in factors}
    require(len(keys) == len(factors), "different orbit factors must be distinct")


def check_partner(factor, partner):
    require(reverse(factor) == partner, "incorrect reciprocal orbit partner")


def rejects(operation, expected_message):
    try:
        operation()
    except ValueError as error:
        require(str(error) == expected_message, "negative control failed for another reason")
        return
    raise ValueError("negative control accepted a false identity")


def orbit_factors(h, n, m, f):
    root_image = power_image(h, n // m, f)
    return [rational_norm(transform(root_image, f, rotation=-i * (2 * f // m)), f)
            for i in range(m)]


def integer_determinant(matrix):
    # Bareiss elimination. Each division is exact, including after row swaps.
    size = len(matrix)
    sign, previous = 1, 1
    for column in range(size - 1):
        pivot_row = next((i for i in range(column, size) if matrix[i][column]), None)
        if pivot_row is None:
            return 0
        if pivot_row != column:
            matrix[column], matrix[pivot_row] = matrix[pivot_row], matrix[column]
            sign = -sign
        pivot = matrix[column][column]
        for i in range(column + 1, size):
            for k in range(column + 1, size):
                numerator = pivot * matrix[i][k] - matrix[i][column] * matrix[column][k]
                entry, remainder = divmod(numerator, previous)
                require(remainder == 0, "fraction-free elimination must divide exactly")
                matrix[i][k] = entry
        previous = pivot
    return sign * matrix[-1][-1]


def resultant_evaluations(rational_seed, delta, n):
    # Multiplication by the seed on Z[T]/(T^n-s) has determinant Res(T^n-s, seed).
    # At degree+1 integer points this determines the entire polynomial delta.
    degree = max(t for t, _ in rational_seed)
    for s in range(degree + 1):
        matrix = [[0] * n for _ in range(n)]
        for column in range(n):
            for (t, _), coefficient in rational_seed.items():
                quotient, row = divmod(column + t, n)
                matrix[row][column] += coefficient * s ** quotient
        value = sum(v * s ** t for (t, _), v in delta.items())
        require(integer_determinant(matrix) == value, "resultant determinant mismatch")


def verify_family(n, p, j):
    f = max(4, n) // 2
    h = seed(n, p, j)
    mod_p = {}
    root = pow(2, -1, p)
    require(pow(root, f, p) == p - 1, "specialization must be cyclotomic")
    for (t, y), v in h.items():
        mod_p[t] = (mod_p.get(t, 0) + v * pow(root, y, p)) % p
    require({t: v for t, v in mod_p.items() if v} == {2 * n: 1}, "Eisenstein reduction")
    require((2 ** f + 1) % p ** 2 != 0, "constant term must have valuation one")
    signed_reverse = {(t, y): v * (-1) ** t for (t, y), v in reverse(h).items()}
    require(signed_reverse == transform(h, f, conjugation=-1), "semilinear inversion")

    # Form the rational orbit first. The second route takes the power over F,
    # rotates each lift, and only then forms its rational orbit.
    rational_seed = rational_norm(h, f)
    delta = power_image(rational_seed, n, f)
    resultant_evaluations(rational_seed, delta, n)
    normalized_at_one(delta)
    require(max(t for t, _ in delta) == 2 * n * f, "resultant degree")
    check_partner(delta, delta)
    for exponent in range(n.bit_length()):
        m = 2 ** exponent
        factors = orbit_factors(h, n, m, f)
        separate(factors)
        combined = {(0, 0): 1}
        for i, factor in enumerate(factors):
            partner = i if m < n else (i + m // 2) % m
            check_partner(factor, factors[partner])
            combined = multiply(combined, factor, f)
        require(combined == {(t * m, y): v for (t, y), v in delta.items()},
                "orbit factors must multiply to the cable polynomial")
    return delta


def main():
    for n, prime in [(2, 5), (4, 5), (8, 17)]:
        samples = [verify_family(n, prime, j) for j in (1, 2)]
        separate(samples)
        print(f"N={n}: two distinct polynomials checked through every dyadic divisor")

    n, f = 4, 2
    example = seed(n, 5, 1)
    coefficient_pairs = {
        1: [(-16250, -16250)],
        2: [(-150, -150), (150, 150)],
        4: [(20, -20), (-10, 10), (-20, 20), (10, -10)],
    }
    for m, expected in coefficient_pairs.items():
        factors = orbit_factors(example, n, m, f)
        require([(q[(1, 0)], q[(15, 0)]) for q in factors] == expected,
                "threshold-four coefficient table")
    bad_center = power_image(rational_norm(seed(n, 5, 1, center=2), f), n, f)
    rejects(lambda: normalized_at_one(bad_center), "resultant must take the value one at one")
    repeated = orbit_factors(seed(n, 5, 0), n, n, f)
    rejects(lambda: separate(repeated), "different orbit factors must be distinct")
    top = orbit_factors(seed(n, 5, 1), n, n, f)
    rejects(lambda: check_partner(top[0], top[0]), "incorrect reciprocal orbit partner")
    # The odd-degree descent cannot be used for degree two.
    phi = {(2, 0): 1, (1, 0): 1, (0, 0): -1}
    paired = multiply(phi, reverse(phi), f)
    require(paired == {(4, 0): -1, (2, 0): 3, (0, 0): -1},
            "a reciprocal quadratic of discriminant five splits after squaring")
    print("PASS: 3 rejected mutations and an even-degree descent counterexample")


if __name__ == "__main__":
    main()
