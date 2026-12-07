"""Exact arithmetic for the sextic, its blow-down, and the torsion obstruction."""

from fractions import Fraction
from functools import cache
from math import gcd


def require(condition, message):
    if not condition:
        raise ValueError(message)


def product(a, b, length=None):
    size = len(a) + len(b) - 1
    if length is not None:
        size = min(size, length)
    c = [0] * size
    for i, left in enumerate(a[:size]):
        for j, right in enumerate(b[:size - i]):
            c[i + j] += left * right
    return c


def series_quotient(a, b, length):
    result = []
    for k in range(length):
        previous = sum(b[j] * result[k-j] for j in range(1, min(k+1, len(b))))
        value = a[k] if k < len(a) else 0
        result.append(Fraction(value - previous, b[0]))
    return result


def evaluate(a, point):
    result = 0
    for coefficient in reversed(a):
        result = result * point + coefficient
    return result


def order(a):
    return next(i for i, coefficient in enumerate(a) if coefficient)


def check_sextic():
    # Tevelev's homogeneous normalization, in the affine coordinate u.
    X = product([0, 0, 0, 0, -16], product([-1, 1], [1, 3]))
    Y = product([0, 0, 4], product([1, -2, 1], [1, 8, 17]))
    Z = [-1, -10, -23, 44, 117, -202, 139]
    for root in (0, 1, Fraction(-1, 3)):
        require(evaluate(X, root) == 0 and (evaluate(Y, root) or evaluate(Z, root)),
                "Affine base point of normalization")
    require(Z[-1] != 0 and len(Z) == 7, "Degree or value at infinity")
    x = series_quotient(Y, Z, 18)
    y = series_quotient(X, Z, 18)
    require(order(x) == 2 and x[2] == -4, "Multiplicity at zero")
    corrected = y.copy()
    power = [1]
    for coeff in (0, 1, 0, 0, 2, 1, Fraction(5, 2), Fraction(69, 4)):
        power = product(power, x, 18)
        corrected = [v + coeff * w for v, w in zip(corrected, power)]
    require(order(corrected) == 17 and corrected[17] == -2**18, "Characteristic exponent")
    wrong_jet = [v + w for v, w in zip(corrected, power)]
    require(order(wrong_jet) == 16, "Control: changed degree-eight correction")
    derivative = lambda f: [i * c for i, c in enumerate(f) if i]
    require(all(evaluate(f, 1) == 0 for f in (X, Y, derivative(Y)))
            and evaluate(derivative(X), 1) != 0 and evaluate(Z, 1) != 0,
            "The other branch has transverse tangent")
    # The (2,17) branch contributes delta=8 and the transverse branch adds 2.
    require((17-1)//2 + 2 == (6-1)*(6-2)//2, "Genus budget")


def intersection(a, b):
    return a[0] * b[0] - sum(x*y for x, y in zip(a[1:], b[1:]))


def contract(gram):
    if gram[0][0] != -1:
        raise ValueError("The contracted class must have square -1")
    return [[gram[i][j] + gram[i][0]*gram[0][j] for j in range(1, len(gram))]
            for i in range(1, len(gram))]


def check_contractions():
    basis = [[int(i == j) for i in range(9)] for j in range(9)]
    line, last = basis[0], basis[-1]
    chain = [[x-y for x, y in zip(a, b)] for a, b in zip(basis[1:], basis[2:])]
    sextic = [6, -3] + [-2]*7
    new_line = [17] + [-6]*8
    canonical = [-3] + [1]*8
    components = [sextic] + chain
    for i, a in enumerate(components):
        require(intersection(a, new_line) == 0, "Exceptional class must be null")
        for j, b in enumerate(components):
            expected = (-1 if i == 0 else -2) if i == j else int(abs(i-j) == 1)
            require(intersection(a, b) == expected, "Exceptional chain intersections")
    require([intersection(last, a) for a in components] == [2]+[0]*6+[1],
            "Two contacts at the last blow-up and one transverse direction")
    require((intersection(new_line, new_line), intersection(canonical, new_line)) == (1, -3),
            "Line and canonical intersection")
    # The pushforward intersection matrix can be computed without knowing new_line.
    remaining = components + [last, line, new_line]
    gram = [[intersection(a, b) for b in remaining] for a in remaining]
    try:
        contract([row[1:] for row in gram[1:]])
    except ValueError:
        pass
    else:
        raise ValueError("Control: contracting a (-2)-curve first was accepted")
    for _ in components:
        gram = contract(gram)
    degrees = [6, 17, 1]
    require(gram == [[i*j for j in degrees] for i in degrees], "Plane intersection form")
    # Check the reverse contraction in the original exceptional basis.
    reverse = [last] + list(reversed(chain)) + [sextic, new_line, line]
    gram = [[intersection(a, b) for b in reverse] for a in reverse]
    for _ in components:
        gram = contract(gram)
    require(gram == [[i*j for j in degrees] for i in degrees], "Reverse blow-down")


def monic_division(f, g):
    require(g[-1] == 1, "Divisor must be monic")
    r = list(f)
    q = [0] * max(0, len(r) - len(g) + 1)
    for i in reversed(range(len(q))):
        q[i] = r[i+len(g)-1]
        for j, c in enumerate(g):
            r[i+j] -= q[i]*c
    return q, r[:len(g)-1]


@cache
def cyclotomic(n):
    f = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            f, remainder = monic_division(f, cyclotomic(d))
            require(not any(remainder), "Cyclotomic recursion must be exact")
    return f


def cyclotomic_orders(f):
    # phi(n)^2/n is a product of p^(a-2)(p-1)^2. Only 2^1 contributes below 1.
    degree = len(f)-1
    return [n for n in range(1, 2*degree**2+1)
            if sum(gcd(i, n) == 1 for i in range(1, n+1)) <= degree
            and not any(monic_division(f, cyclotomic(n))[1])]


def sylvester_resultant(f, g):
    # Rows are descending coefficient vectors for shifted copies of f, then g.
    m, n = len(f)-1, len(g)-1
    matrix = [[0]*shift + coeffs[::-1] + [0]*(rows-1-shift)
              for coeffs, rows in ((f, n), (g, m)) for shift in range(rows)]
    previous, sign = 1, 1
    for i in range(m+n-1):
        if matrix[i][i] == 0:
            pivot_row = next((j for j in range(i+1, m+n) if matrix[j][i]), None)
            if pivot_row is None:
                return 0
            matrix[i], matrix[pivot_row] = matrix[pivot_row], matrix[i]
            sign = -sign
        pivot = matrix[i][i]
        for j in range(i+1, m+n):
            multiplier = matrix[j][i]
            for k in range(i+1, m+n):
                numerator = pivot*matrix[j][k] - multiplier*matrix[i][k]
                value, remainder = divmod(numerator, previous)
                require(remainder == 0, "Bareiss division must be exact")
                matrix[j][k] = value
        previous = pivot
    return sign*matrix[-1][-1]


def check_resultant(q):
    # Tevelev's P_1, P_2 from the two tangent branches of the D_18 sextic.
    # Entries are (w-degree, z-degree, coefficient).
    first = [(9,0,3), (6,1,-7), (5,1,-6), (4,2,6), (3,2,7), (0,3,-3)]
    second = [(21,0,39), (18,1,-175), (17,1,24), (16,2,180), (15,2,277),
              (14,2,24), (13,3,-288), (13,2,-210), (12,3,-169), (11,4,210),
              (10,3,-210), (9,4,-81), (8,5,210), (8,4,48), (7,5,216),
              (6,5,213), (4,6,-204), (3,6,-155), (0,7,51)]

    def specialize(terms, z):
        values = [0]*(terms[0][0]+1)
        for i, j, c in terms:
            values[i] += c*z**j
        return values

    # The determinant is homogeneous of degrees 21 and 9 in the two inputs.
    # Thus 127 different integer evaluations prove equality in Z[z].
    for z in range(-63, 64):
        # The published sign corresponds to putting P_2 first in this convention.
        actual = sylvester_resultant(specialize(second, z), specialize(first, z))
        expected = (58773123072*z**56*(z-27)*(z-1)**3*(z+1)*(27*z-1)
                    * evaluate(q, z))
        require(actual == expected, "Resultant identity at " + str(z))


def check_obstruction():
    half = [531441, 565798770, 7117548516, 32095456422]
    q = half + [46490630278] + list(reversed(half))
    check_resultant(q)
    require(cyclotomic_orders(q) == [], "Root of unity in the degree-eight factor")
    require(cyclotomic_orders(product(q, [1]*5)) == [5],
            "Control: injected primitive fifth roots")
    # For a divisor 36q, descending the first branch jets forces c1/c0=60.
    a = Fraction(-36, 60)
    normalized = [1, -36/a, 630/a**2, -7140/a**3]
    require(normalized[1] == 60 and normalized[3]-56*normalized[2]+65092 == Fraction(1328, 9),
            "Incompatible first and third branch coefficients")


def check_family():
    # Both sides of the doubled adjunction identity are polynomials of degree <=2.
    for b in (0, 1, 2, 6, 7, 100):
        d, m = 17*b, 6*b
        exponent = 8*m+1
        require((d-1)*(d-2)-(m-1)*(exponent-1) == (b-1)*(b-2),
                "Adjunction identity for the family")
        require(gcd(m, exponent) == 1, "Primitive cusp parametrization")
    m = 36
    require(8*m+1 == 289 and 17*6 == 102 and 5*4//2 == 10, "Degree 102 instance")
    require(gcd(m, 8*m+2) > 1, "Control: nonprimitive cusp parametrization")


if __name__ == "__main__":
    check_sextic()
    check_contractions()
    check_obstruction()
    check_family()
    print("PASS: sextic jets, two blow-downs, torsion checks, family identities; four negative controls.")
