"""Finite checks for pencils and support bounds. No third-party packages."""

from itertools import product
from random import Random


def require(test, data):
    if not test:
        raise ArithmeticError(data)


def period():
    count = 0
    for v in range(5, 103):
        for d in range(3, 40):
            m, c = v - 2, (v - 1) // d
            a, sigma = (c + 1) * d - v, v * (d - 2)
            require(0 <= a < d and m > 2 * c, (v, d, c, a))
            require(sigma == 2 * a + (m - 2 * c) * d, (v, d, sigma))
            require(sigma >= max(a + d, d + 1), (v, d))
            count += 1
        for l in range(1, v):
            require(v - l * (v - l) < max(l, v - l), ("eigenspaces", v, l))
    return count


def local_orders():
    count = 0
    for d in range(3, 21):
        for top in range(1, 65):
            for k in range(top + 1):
                count += 1
                value, grad, hess = [j * top - k for j in (d, d - 1, d - 2)]
                require(value >= 2 and grad >= 1, ("values", d, top, k))
                if grad >= 2 and hess > 0:
                    require(not (d == 3 and top == k), ("elimination", d, top, k))
                else:
                    require(d == 3 and top == k, ("residual", d, top, k))
                    if top > 1:
                        require(value >= 4 and grad >= 2, ("higher", top))
    return count


def global_degrees():
    count = 0
    for p in range(3, 101):
        for h in range(1, 401):
            count += 1
            det_degree = 2 * p * h
            common = 3 * h - 1
            require((common * p == det_degree) == (h == 1), ("count", p, h))
    return count


def independent_quadrics():
    """Compare all w_i^2 w_j coefficients for the diagonal regular sequence."""
    count = 0
    for p in range(1, 18):
        # Each monomial's doubled index is unique even for i == j.
        exponents = {tuple(sorted((i, i, j))) for i in range(p) for j in range(p)}
        require(len(exponents) == p * p, ("linear syzygy", p))
        count += p * p
    return count


def pieces(x, y, prime):
    a = sum(u * u * w for u, w in zip(x, y))
    b = sum(u * w * w for u, w in zip(x, y))
    return a % prime, b % prime


def scale(lam, x, prime):
    return [(lam * a) % prime for a in x]


def finite_geometry():
    rng = Random(84039)
    count = open_points = 0
    for prime in [5, 7, 11, 101]:
        for x, y in product(range(prime), repeat=2):
            singular = not ((2 * x * y + y * y) % prime or (x * x + 2 * x * y) % prime)
            require(singular == (x == y == 0), ("binary cubic", prime, x, y))
        for p in range(3, 11):
            for _ in range(90):
                x, y = [[rng.randrange(prime) for _ in range(p)] for _ in range(2)]
                s, t = [rng.randrange(prime) for _ in range(2)]
                a, b = pieces(x, y, prime)
                lhs = sum(pieces(scale(s, x, prime), scale(t, y, prime), prime)) % prime
                require(lhs == s * t * (s * a + t * b) % prime, ("identity", prime, p))
                count += 1
                if a and b:
                    z, w = scale(b, x, prime), scale(-a, y, prime)
                    aa, bb = pieces(z, w, prime)
                    require(aa and bb and (aa + bb) % prime == 0, ("secant", prime, p))
                    # The inverse is unchanged projectively after independent rescalings.
                    l, r = [rng.randrange(1, prime) for _ in range(2)]
                    xx, yy = scale(l, x, prime), scale(r, y, prime)
                    c, d = pieces(xx, yy, prime)
                    require(scale(d, xx, prime) + scale(-c, yy, prime)
                            == scale(l * l * r * r, z + w, prime), ("homogeneity", p))
                    open_points += 1
    require(open_points > 1500, ("open", open_points))
    return count, open_points


if __name__ == "__main__":
    print("Period degree ranges:", period())
    print("Local order triples:", local_orders())
    print("Determinant counts:", global_degrees())
    print("Diagonal syzygy coefficients:", independent_quadrics())
    print("Cubic equations and secant inverses:", finite_geometry())
