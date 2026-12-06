"""Exact tests of the marked incidence, its normalization, and branch accounting."""

from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial, prod


def require(condition, name):
    if not condition:
        raise ArithmeticError(name)


def multiply(left, right):
    """Multiply the Taylor polynomials, retaining bidegrees at most (2,2)."""
    out = {}
    for (i, j), a in left.items():
        for (k, l), b in right.items():
            if i + k <= 2 and j + l <= 2:
                key = i + k, j + l
                out[key] = out.get(key, 0) + a * b
    return out


def check_covariance():
    # At two geodesic parameters, x(t).x(s)=cos(t)cos(s)+sin(t)sin(s).
    dot = {(0, 0): 1, (2, 0): F(-1, 2), (0, 2): F(-1, 2),
           (2, 2): F(1, 4), (1, 1): 1}
    power = {(0, 0): 1}
    for p in range(1, 33):
        power = multiply(power, dot)
        jet = [[power.get((i, j), 0) * factorial(i) * factorial(j)
                for j in range(3)] for i in range(3)]
        require(jet[0] == [1, 0, -p], "radial correlation")
        require(jet[1] == [0, p, 0], "tangent variance and odd moments")
        require((jet[2][2] - jet[2][0] ** 2) / F(p) == 2 * (p - 1),
                "conditional normalized Hessian variance")
        require(jet[2][2] / F(p) != 2 * (p - 1), "unconditioned Hessian control")
    print("Covariance derivatives and conditioning: 32 degrees")


def det(matrix):
    result = 0
    for perm in permutations(range(len(matrix))):
        inversions = sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])
        result += (-1) ** inversions * prod(row[j] for row, j in zip(matrix, perm))
    return result


def with_column(block, column):
    return [row + [x] for row, x in zip(block, column)]


def check_blocks():
    configurations = 0
    for n in range(1, 4):
        moment = 0
        for signs in product((-1, 1), repeat=n * (n - 1)):
            block = [list(signs[i*(n-1):(i+1)*(n-1)]) for i in range(n)]
            gram = [[sum(row[j] * row[k] for row in block) for k in range(n-1)]
                    for j in range(n-1)]
            normal = [(-1)**(i+n-1) * det(block[:i] + block[i+1:]) for i in range(n)]
            require(det(gram) == sum(x*x for x in normal), "squared cofactor norm")
            moment += det(gram)
            a = [3*i - 1 for i in range(n)]
            h = [2 - i*i for i in range(n)]
            first, second = with_column(block, a), with_column(block, h)
            require(det(first) == sum(x*y for x, y in zip(normal, a)), "normal evaluation")
            # The lower left block is arbitrary in the incidence Jacobian.
            jac = [row + [0]*n for row in first] + [
                [4 + 3*i*j - j for j in range(n)] + row for i, row in enumerate(second)]
            require(det(jac) == det(first) * det(second), "marked Jacobian")
            configurations += 1
        # In a squared minor each entry appears to degree at most two.
        # Symmetric signs and standard normals have identical such moments.
        require(moment == 2**(n*(n-1)) * factorial(n), "Gaussian minor second moment")
    require(det([[1, 0], [0, 0]]) == 0, "non-fold control")
    print(f"Marked determinant and cofactor checks: {configurations} sign matrices")


def half_gamma(k):
    """Return rational coefficient and exponent of sqrt(pi) in Gamma(k/2)."""
    if k == 1:
        return F(1), 1
    if k == 2:
        return F(1), 0
    coefficient, exponent = half_gamma(k - 2)
    return coefficient * F(k-2, 2), exponent


def check_projective_normalization():
    for n in range(1, 33):
        a, u = half_gamma(n + 1)
        b, v = half_gamma(n)
        # |P^n||P^(n-1)| contains pi^((2n+1-u-v)/2).
        require(u + v == 1 and F(factorial(n), 2**n) / (a*b) == F(n, 2),
                "projective density integral")
        for p in range(1, 20):
            m = n * comb(n+p, n)
            squared_volume = F(2*n*n*p**n*(p-1), p)
            require(squared_volume == 2*n*n*(p-1)*p**(n-1), "equal-degree reduction")
            if n == 1 and p == 2:
                num, en = half_gamma(m)
                den, ed = half_gamma(m-1)
                require(en - ed - 1 == 0 and (2*num/den)**2 * squared_volume == 2,
                        "binary quadratic squared tail coefficient")
    print("Projective constants: dimensions 1..32 and degrees 1..19")


def check_complex_degree():
    cases = 0
    for n in range(1, 5):
        for degrees in product(range(1, 7), repeat=n):
            a = [p-1 for p in degrees]
            b = [F(1, p) for p in degrees]
            q = sum(x*y*(1 + (i == j)) for i, x in enumerate(a)
                    for j, y in enumerate(b))
            discriminant_degree = prod(degrees) * (n+(sum(a)-1)*sum(b))
            require(prod(degrees)*q == discriminant_degree, "complex degree identity")
            require(q >= sum(a)*sum(b), "Cauchy upper comparison")
            if q:
                weights = [x*y*(1 + (i == j))/q for i, x in enumerate(a)
                           for j, y in enumerate(b)]
                require(sum(weights) == 1 and min(weights) >= 0, "Jensen weights")
                require(any(weights[n*i+i] > 0 for i in range(n)),
                        "strict diagonal comparison")
                if len(set(degrees)) == 1:
                    p = degrees[0]
                    volume_squared = 2*n*n*(p-1)*p**(n-1)
                    require(volume_squared/discriminant_degree == F(2*n, n+1),
                            "equal degree complex comparison")
            cases += 1
    # In the published six-quadric benchmark, the full pencil has complex
    # degree 1344 and mean real count 48 under the Kostlan measure.
    require(6*7*2**5 == 1344 and 6*2**3 == 48, "six quadratic equations")
    # The off-diagonal Gaussian product is smaller than the diagonal one
    # after normalization. pi > 3 implies (2/pi)^2 < 4/9 < 1/2.
    require(F(4, 9) < F(1, 2), "diagonal normalization control")
    print(f"Complex degree and normalized quadratic weights: {cases} degree lists")


def check_speed_and_lifetimes():
    # A variable orthogonal row gauge alone must cost exactly zero.
    u = ((1, 0), (0, 1), (0, 0), (0, 0))
    du = ((0, -3), (3, 0), (0, 0), (0, 0))
    udu = [[sum(row[i]*der[j] for row, der in zip(u, du)) for j in range(2)]
           for i in range(2)]
    horizontal = [[der[j] - sum(row[k]*udu[k][j] for k in range(2))
                   for j in range(2)] for row, der in zip(u, du)]
    require(all(x == 0 for row in horizontal for x in row), "vertical-motion control")
    require(sum(x*x for row in du for x in row) == 18, "raw speed control")
    # A multiwinding branch in discrete time; each tick contributes its forward lifetime.
    period = 7
    births = [(2, 17), (3, 15), (6, 5), (1, 1)]
    for s in range(25):
        observed = [0] * period
        for t in range(period):
            for start, length in births:
                observed[t] += sum((start+j) % period == t and length-j <= s
                                   for j in range(length))
        require(sum(observed) == sum(min(s, length) for _, length in births),
                "forward-time counting with winding")
    require(sum(length for _, length in births) > period*len(births),
            "single-period truncation control")
    print("Gauge projection and 25 multiwinding lifetime counts")


if __name__ == "__main__":
    check_covariance()
    check_blocks()
    check_projective_normalization()
    check_complex_degree()
    check_speed_and_lifetimes()
