"""Verify the two rational nonextension witnesses using exact arithmetic."""

from fractions import Fraction as F

X = (2, 1, -1, -2, -1, 1)
Y = (0, 1, 1, 0, -1, -1)


def sign(value):
    return (value > 0) - (value < 0)


def sign3(a, b):
    """Sign of a + b sqrt(3), for rational a and b."""
    if not a or not b or sign(a) == sign(b):
        return sign(a or b)
    return sign(a) * sign(a * a - 3 * b * b)


def unit(n, d):
    z = d * d + n * n
    return F(d * d - n * n, z), F(2 * d * n, z)


def shift(p, n, d, direction):
    u, v = unit(n, d)
    return p[0] + direction * u, p[1] + direction * v


def squared(p):
    return p[0] ** 2 + p[1] ** 2


def distance_sign(p, j):
    j %= 6
    x, y = p
    return sign3(squared(p) - X[j] * x, -Y[j] * y)


def nominal_sector(p):
    x, y = p
    for j in range(6):
        k = (j + 1) % 6
        if sign3(X[j] * y, -Y[j] * x) > 0 and sign3(-X[k] * y, Y[k] * x) > 0:
            return j
    raise ValueError("Witness is on a sector cut")


def check(actual, expected):
    if actual != expected:
        raise ValueError(f"Expected {expected!r}, got {actual!r}")


def verify_margin(p, j):
    """Exact robustness of the relevant comparisons in a translation ball."""
    x, y = p
    v = (j + 1) % 6
    pairs = [
        (X[j] * y / 2, -Y[j] * x / 2),
        (-X[v] * y / 2, Y[v] * x / 2),
        (squared(p) - 1, 0),
        (squared(p) - 3, 0),
    ]
    for t in range(j, j + 3):
        v = t % 6
        pairs.append((squared(p) - X[v] * x, -Y[v] * y))
    for a, b in pairs:
        s = sign3(a, b)
        check(sign3(s * a - F(1, 10000), s * b), 1)


def verify_inner_and_traces():
    a = F(149, 125), F(-17, 125)
    b = shift(a, 91, 125, 1)
    w = shift(a, -46, 125, -1)
    z = shift(b, -2, 125, -1)
    for p, j, pair in ((a, 5, (1, -1)), (b, 0, (-1, 1))):
        check(1 < squared(p) < 3, True)
        check(nominal_sector(p), j)
        verify_margin(p, j)
        check((distance_sign(p, j), distance_sign(p, j + 1)), pair)
    for p in (w, z):
        check(squared(p) < 1, True)
        check(nominal_sector(p), 0)
        verify_margin(p, 0)
        check(distance_sign(p, 2), -1)


def verify_full_disk():
    q = F(1465, 1000), F(535, 1000)
    for n, d, j, outer, expected in (
        (-1, 3, 0, True, (1, -1)),
        (3, 17, 0, False, (1,)),
        (-3, 37, 0, False, (-1,)),
        (28, 39, 5, True, (-1, -1)),
        (-6, 35, 0, True, (-1, -1)),
        (27, 28, 5, True, (1, -1)),
    ):
        p = shift(q, n, d, -1)
        check(squared(p) < F(22801, 10000), True)
        check(sign(squared(p) - 1), 1 if outer else -1)
        check(nominal_sector(p), j)
        js = (j, j + 1) if outer else (j + 2,)
        check(tuple(distance_sign(p, k) for k in js), expected)


if __name__ == "__main__":
    verify_inner_and_traces()
    verify_full_disk()
    print("Both rational nonextension witnesses verified.")
