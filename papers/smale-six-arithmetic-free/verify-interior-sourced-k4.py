"""Exact finite-field replay of the sourced K4 resultant specialization."""

P = 1009


def inv(x):
    assert x % P
    return pow(x, -1, P)


def trim(a):
    a = [x % P for x in a]
    while a and not a[-1]:
        a.pop()
    return a


def add(a, b, sign=1):
    c = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        c[i] += x
    for i, x in enumerate(b):
        c[i] += sign * x
    return trim(c)


def mul(a, b):
    if not a or not b:
        return []
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return trim(c)


def scale(a, x):
    return trim([x * v for v in a])


def divrem(a, b):
    a = trim(a)
    b = trim(b)
    assert b
    out = [0] * max(0, len(a) - len(b) + 1)
    z = inv(b[-1])
    while len(a) >= len(b):
        d = len(a) - len(b)
        c = a[-1] * z % P
        out[d] = c
        for j, v in enumerate(b):
            a[d + j] = (a[d + j] - c * v) % P
        a = trim(a)
    return trim(out), a


def gcd(a, b):
    while b:
        a, b = b, divrem(a, b)[1]
    return scale(a, inv(a[-1]))


def determinant(a):
    n = len(a)
    det = 1
    for j in range(n):
        row = next((i for i in range(j, n) if a[i][j]), None)
        if row is None:
            return 0
        if row != j:
            a[row], a[j] = a[j], a[row]
            det = -det
        k = a[j][j]
        det = det * k % P
        for i in range(j + 1, n):
            factor = a[i][j] * inv(k) % P
            for l in range(j, n):
                a[i][l] = (a[i][l] - factor * a[j][l]) % P
    return det % P


def cubic_resultant(a, b):
    assert len(a) <= 4 and len(b) <= 4
    a = (a + [0] * (4 - len(a)))[::-1]
    b = (b + [0] * (4 - len(b)))[::-1]
    return determinant(
        [[0] * i + c + [0] * (2 - i) for c in (a, b) for i in range(3)]
    )


def interpolate(values):
    values = list(values)
    poly, term = [], [1]
    for i in range(len(values)):
        poly = add(poly, scale(term, values[0]))
        term = scale(mul(term, [-i, 1]), inv(i + 1))
        values = [(y - x) % P for x, y in zip(values, values[1:])]
    return poly


def evaluate(poly, t):
    v = 0
    for x in reversed(poly):
        v = (v * t + x) % P
    return v


def specialize(t):
    a, b, c = 2, 3, 5
    masses = [b * c * inv(a) % P, a, b, c]
    r = -(a + b * t) * inv(c) % P
    z = [0, 1, t, r]
    d = 3 * (a + b * t * t + c * r * r) % P
    l = 2 * (1 - t - r) % P
    h = d * (t - r) % P
    deg = [
        (n * d - m * zi * l * inv(2)) * (t - r) % P
        for n, m, zi in zip([1, 1, -1, -1], masses, z)
    ]
    x = [0, h]
    y = trim([t * d - (a + b + c) * t * r * l, -t * d * (1 - r)])
    xy = add(x, y)
    edges = [
        (0, 1, x),
        (0, 2, y),
        (0, 3, add([h], xy, -1)),
        (1, 2, add([-deg[3]], xy, -1)),
        (1, 3, add([deg[1] + deg[3]], y)),
        (2, 3, add([deg[2] + deg[3]], x)),
    ]
    rows = [[] for _ in masses]
    for i, j, u in edges:
        coef = (z[i] - z[j]) * inv((masses[i] * masses[j]) ** 2)
        e = scale(mul(mul(u, u), u), coef)
        rows[i] = add(rows[i], e)
        rows[j] = add(rows[j], e, -1)
    return h, [cubic_resultant(rows[0], row) for row in rows[1:]]


def main():
    # The universal Sylvester determinant has t-degree at most 69.
    samples = [specialize(t) for t in range(70)]
    h = interpolate(v[0] for v in samples)
    assert len(h) - 1 == 3
    resultants = [interpolate(v[1][i] for v in samples) for i in range(3)]
    for t in [70, 101, 200, 849]:
        assert [evaluate(r, t) for r in resultants] == specialize(t)[1]
    h9 = [1]
    for _ in range(9):
        h9 = mul(h9, h)
    reduced = []
    for r in resultants:
        assert len(r) - 1 == 69
        q, rem = divrem(r, h9)
        assert not rem and len(q) - 1 == 42
        reduced.append(q)
    for i in range(len(reduced)):
        for j in range(i):
            assert gcd(reduced[i], reduced[j]) == [1]
    print("F_1009: H degree 3, three resultant degrees 69, "
          "three reduced degrees 42, all reduced pairs coprime")


if __name__ == "__main__":
    main()
