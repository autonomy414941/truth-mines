"""Rational enclosure of the balanced-kernel minimum in Robbins' problem."""
from fractions import Fraction as F
from math import sqrt


def cell_data(u, edges):
    """Prefix integrals of t^2 u(t) and suffix integrals of 1/(t^2 u(t))."""
    prefix = [0]
    for value, a, b in zip(u, edges, edges[1:]):
        prefix.append(prefix[-1] + value * (b**3 - a**3) / 3)
    suffix = [0] * (len(u) + 1)
    for i in range(len(u) - 1, 0, -1):
        suffix[i] = suffix[i + 1] + (1 / edges[i] - 1 / edges[i + 1]) / u[i]
    return prefix, suffix


def kernels(u, edges):
    prefix, suffix = cell_data(u, edges)
    width = edges[1]
    mass = sum(u) * width
    inv_mass = sum(1 / v for v in u) * width
    for i, (v, a, b) in enumerate(zip(u, edges, edges[1:])):
        s = (a + b) / 2
        row = mass + (prefix[i] + v * (s**3 - a**3) / 3) / s**2
        col = inv_mass + s**2 * (suffix[i+1] + (1 / s - 1 / b) / v)
        yield row, col


def trial(n):
    edges = [i / n for i in range(n + 1)]
    u = [1.] * n
    for _ in range(8):
        update = [sqrt(row / col) for row, col in kernels(u, edges)]
        u = [v / update[0] for v in update]
    return [F(round(v * 100000), 100000) for v in u]


def enclose(u):
    n = len(u)
    edges = [F(i, n) for i in range(n + 1)]
    prefix, _ = cell_data(u, edges)
    value = 2 * sum(u) * sum(1 / x for x in u) / n**2
    for i, (v, a, b) in enumerate(zip(u, edges, edges[1:])):
        integral = v * (b*b - a*a) / 6
        if a:
            integral += (prefix[i] - v*a**3/3) * (1/a - 1/b)
        value += 2 * integral / v

    row_pad, col_pad = max(u)/(2*n), 1/(min(u)*n)
    low, high = [], []
    for v, (row, col) in zip(u, kernels(u, edges)):
        if col <= col_pad or row <= row_pad:
            raise ValueError("mesh is too coarse")
        low.append((row - row_pad) / ((col + col_pad)*v**2))
        high.append((row + row_pad) / ((col - col_pad)*v**2))
    spread = max(high)/min(low)
    return value / (1 + spread*(spread-1)**2/2), value


if __name__ == "__main__":
    if enclose([F(1)]*16)[1] != F(7, 3):
        raise ArithmeticError("constant rule has incorrect expected rank")
    lo, hi = enclose([v for v in trial(96) for _ in range(4)])
    if not F(232625, 100000) < lo <= hi < F(232661, 100000):
        raise ArithmeticError("gate interval failed")
    scale = 10**9
    print("Outward enclosure, in units of 1/1000000000:",
          lo*scale//1, -((-hi*scale)//1))
