"""Angular second derivative times the symbol, in a tensor Bernstein basis."""

from math import prod, comb


def interp(n):
    rows = []
    for j in range(n + 1):
        L = [comb(n, j) * (-1) ** (n - j)]
        for k in range(n + 1):
            if k == j:
                continue
            L = [b - k * a for a, b in zip(L + [0], [0] + L)]
        rows.append(L)
    return list(zip(*rows))


def pieces(t):
    # Return denominator, and numerator of total positive second derivative bound in one angular variable
    x, y, z, w = t

    def vals(x):
        a = 3 - 2 * x
        b = 15 - 15 * x + 2 * x * x
        u = [a * a, -4 * a, 8]
        v = [b, -15 + 4 * x, 4]
        c = [4 * x * a, 12 - 16 * x, -16]
        return u, v, c

    U, V, C = zip(*(vals(j) for j in t))
    K = prod(q[0] for q in U[1:])
    Y = prod(q[0] for q in V[1:])
    L = sum(T[0] * (Y // Q[0]) for T, Q in zip(C[1:], V[1:]))
    l = 4 * sum(t)
    h, i, j = [3**8 * (Y * r + L * s) for r, s in zip(C[0], V[0])]
    a, b, c = [3 * 15**3 * K * r for r in U[0]]
    # W = 1-6/l+6a/h
    # l d^2_theta(1-6/l)=6*(2-4x)/l-12*16x(1-x)/l^2
    # x'²=x(1-x), x''=(1-2x)/2
    u = b * h - a * i
    v = (c * h - a * j) * h - 2 * i * u
    den = l * l * h**3
    num = (6 * (2 - 4 * x) * l - 192 * x * (1 - x)) * h**3 + 3 * l**3 * (
        2 * x * (1 - x) * v + (1 - 2 * x) * u * h
    )
    return den, num


def bern(X, n):
    N = n + 1
    L = interp(n)
    M = [
        [sum(comb(n - i, j - i) * L[i][k] for i in range(j + 1)) for k in range(N)]
        for j in range(N)
    ]
    for _ in range(4):
        X = [
            sum(a * b for a, b in zip(row, X[i : i + N]))
            for row in M
            for i in range(0, len(X), N)
        ]
    return X
