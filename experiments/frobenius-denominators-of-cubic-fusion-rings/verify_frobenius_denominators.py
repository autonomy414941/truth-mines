"""Exact regular-representation checks for cubic fusion quotients and their lifts."""

from fractions import Fraction
from math import gcd, isqrt, lcm


def require(condition, description):
    if not condition:
        raise ValueError(description)


def identity(size):
    return [[int(i == j) for j in range(size)] for i in range(size)]


def multiply(left, right):
    columns = list(zip(*right))
    return [[sum(a * b for a, b in zip(row, col)) for col in columns] for row in left]


def inverse(matrix):
    size = len(matrix)
    rows = [list(map(Fraction, row + unit)) for row, unit in zip(matrix, identity(size))]
    for j in range(size):
        pivot = next(i for i in range(j, size) if rows[i][j])
        rows[j], rows[pivot] = rows[pivot], rows[j]
        scale = rows[j][j]
        rows[j] = [v / scale for v in rows[j]]
        for i in range(size):
            if i != j and rows[i][j]:
                scale = rows[i][j]
                rows[i] = [a - scale * b for a, b in zip(rows[i], rows[j])]
    return [row[size:] for row in rows]


def characteristic(matrix):
    """Newton identities, coefficients in descending degree."""
    size = len(matrix)
    power = matrix
    traces = []
    coeff = [Fraction(1)]
    for i in range(1, size + 1):
        traces.append(sum(power[j][j] for j in range(size)))
        coeff.append(-sum(a * b for a, b in zip(coeff, reversed(traces))) / i)
        if i < size:
            power = multiply(power, matrix)
    return coeff


def divisors(number):
    small = [i for i in range(1, isqrt(number) + 1) if number % i == 0]
    return sorted(set(small) | {number // i for i in small})


def quotient_data(k, ell, m, n):
    require(k*k + ell*ell == 1 + ell*m + k*n, "associativity equation")
    x = [[0, 1, 0], [1, m, k], [0, k, ell]]
    y = [[0, 0, 1], [0, k, ell], [1, ell, n]]
    xx = multiply(x, x)
    yy = multiply(y, y)
    delta = [[int(i == j) + xx[i][j] + yy[i][j] for j in range(3)] for i in range(3)]
    return x, y, delta


def clears(coefficients, q):
    return all((a * q**i).denominator == 1 for i, a in enumerate(coefficients))


def order_denominator(matrix):
    return lcm(*(value.denominator for row in matrix for value in row))


def verify_cubic_rule(rule):
    k, ell, m, n = rule
    x, y, delta = quotient_data(*rule)
    denoms = []
    for generator, absolute_norm, other in ((x, ell, k), (y, k, ell)):
        poly = characteristic(generator)
        require(poly[-1] == absolute_norm, "generator norm")
        quotient = multiply(delta, inverse(generator))
        coeff = characteristic(quotient)
        actual = next(d for d in divisors(absolute_norm) if clears(coeff, d))
        order = order_denominator(quotient)
        h = other**2 + 1
        require(actual == absolute_norm // gcd(absolute_norm, h*h), f"normalization {rule}")
        require(order == absolute_norm // gcd(absolute_norm, h), f"based order {rule}")
        denoms.append((actual, order))
    return denoms


def rational_root(coeff, n):
    return any(sum(a * root**(3-i) for i, a in enumerate(coeff)) == 0
               for d in divisors(n) for root in (d, -d))


def small_cubics():
    count = 0
    for k in range(1, 19):
        for ell in range(1, k + 1):
            if gcd(k, ell) != 1:
                continue
            budget = k*k + ell*ell - 1
            for n in range(budget // k + 1):
                m, rem = divmod(budget - k*n, ell)
                if rem:
                    continue
                x, _, _ = quotient_data(k, ell, m, n)
                if rational_root(characteristic(x), ell):
                    continue
                verify_cubic_rule((k, ell, m, n))
                count += 1
    return count


# Ostrik, section 5.3, with the reconstructed 23563 entry explained in the text.
OSTRIK_CUBICS = (
    (29, 13, 62, 7), (83, 77, 91, 70), (305, 179, 530, 99),
    (409, 331, 137, 566), (1133, 169, 7624, 21), (1373, 31, 60753, 2),
    (1493, 863, 2529, 530), (2339, 323, 16906, 49), (7579, 4063, 14136, 2179),
    (8401, 5099, 13874, 3075), (8621, 473, 157182, 23), (20341, 3887, 106288, 773),
    (34487, 23563, 50489, 16090), (43037, 25271, 74851, 13924),
    (47603, 29251, 77448, 17987), (54559, 41609, 71568, 31711),
    (86593, 16571, 453173, 3042), (95705, 14221, 641435, 2506),
)


def check_published_table():
    k, ell, m, n = 34487, 23653, 50489, 16090
    require(k*k + ell*ell - 1 - ell*m - k*n == -294570, "printed row fails associativity")
    for candidate, disc in ((23563, 501650642529), (26926, 129263813028677628)):
        _, _, delta = quotient_data(k, candidate, m, n)
        require(characteristic(delta)[-1] == -disc, "reconstructed row discriminant")
        require((isqrt(disc)**2 == disc) == (candidate == 23563), "cyclotomic reconstruction")
    for rule in OSTRIK_CUBICS:
        k, ell, m, n = rule
        x, _, delta = quotient_data(*rule)
        require(not rational_root(characteristic(x), ell), "cubic field in published table")
        _, minus_b, c, minus_norm = characteristic(delta)
        require(c == -minus_norm and isqrt(c.numerator)**2 == c and (-minus_b)**3 % c == 0,
                "cyclotomic and d-number tests")
        (dx, _), (dy, _) = verify_cubic_rule(rule)
        require((dx, dy) == (683 if k == 43037 else ell, k), "published row denominators")
        require(dx > 1 and dy > 1, "d-number plus cyclotomicity alone does not suffice")


def check_descent():
    rows = [
        ((5, 2, 14, 0), 290, 1300), ((2, 1, 0, 2), 26, 148),
        ((2, 1, 2, 1), 27, 108), ((2, 1, 4, 0), 38, 148), ((1, 1, 1, 0), 14, 49),
    ]
    for rule, b, c in rows:
        _, _, delta = quotient_data(*rule)
        require(characteristic(delta) == [1, -b, c, -c], "descent trace and norm")
        require((b**3 % c == 0) == (rule[:2] == (1, 1)), "remaining d-number test")


def check_exchange():
    sequence = [1, 1]
    for _ in range(7):
        nxt, rem = divmod(sequence[-1]**4 + 1, sequence[-2])
        require(rem == 0, "quartic exchange exact division")
        sequence.append(nxt)
    checked = 0
    for i in range(3, len(sequence) - 1):
        a, b = sequence[i:i+2]
        if a*b % 2 == 0:
            continue
        k, ell = b*b, a*a
        budget = k*k + ell*ell - 1
        m = budget * pow(ell, -1, k) % k
        n = (budget - ell*m) // k
        x, y, delta = quotient_data(k, ell, m, n)
        for z in (x, y):
            require(clears(characteristic(multiply(delta, inverse(z))), 1), "integral exchange quotient")
        order = order_denominator(multiply(delta, inverse(y)))
        require(order == b // gcd(b, sequence[i-1]) and order > 1,
                "negative control: integral normal quotient need not lie in based order")
        checked += 1
    require(checked == 2, "two nontrivial odd-pair exchange examples")


def check_index(obstruction):
    x, _, delta = quotient_data(1, obstruction, 0, obstruction**2)
    size = 6
    w = [[x[i % 3][j % 3] if i//3 != j//3 else 0 for j in range(size)] for i in range(size)]
    char = characteristic(w)
    derivative = [a * (size-i) for i, a in enumerate(char[:-1])]
    # Evaluate at the FP component algebraically, using the regular cubic representation.
    value = [[0]*3 for _ in range(3)]
    for coeff in derivative:
        value = multiply(value, x)
        for i in range(3):
            value[i][i] += coeff
    require(clears(characteristic(multiply(value, inverse(x))), 1), "derivative prediction")
    actual = multiply([[2*v for v in row] for row in delta], inverse(x))
    true_coeff = characteristic(actual)
    require(next(d for d in divisors(obstruction) if clears(true_coeff, d)) == obstruction,
            "least FP denominator of tensor lift")
    if obstruction > 1:
        require(not clears(true_coeff, 1), "negative control: ignoring an index prime")
    powers = [[int(i == 0)] for i in range(size)]
    columns = []
    for _ in range(size):
        columns.append([row[0] for row in powers])
        powers = multiply(w, powers)
    change_of_basis = [list(row) for row in zip(*columns)]
    require(order_denominator(inverse(change_of_basis)) == obstruction,
            "exponent of the additive lattice quotient")


def main():
    count = small_cubics()
    check_published_table()
    check_descent()
    check_exchange()
    examples = (1, 3, 5, 9, 15, 25, 27, 45, 105, 625, 2187)
    for obstruction in examples:
        check_index(obstruction)
    print(f"PASS: {count} small cubic field rings, {len(OSTRIK_CUBICS)} source-table cubic rings (one reconstructed), "
          f"5 descent rows, 2 quartic-exchange pairs, {len(examples)} rank-six lifts; "
          "normalization, codegree and index-prime negative controls passed.")


if __name__ == "__main__":
    main()
