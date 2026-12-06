"""Exact scalar controls for the weighted bull-free Ramsey bound."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def unit_log(z, terms=10):
    """Bound log z on [1,2] via twice the atanh series."""
    check(1 <= z <= 2, "logarithm outside its reduced interval")
    w = (z - 1) / (z + 1)
    lower = 2 * sum(w ** (2 * k + 1) / (2 * k + 1) for k in range(terms))
    tail = 2 * w ** (2 * terms + 1) / ((2 * terms + 1) * (1 - w * w))
    return lower, lower + tail


@lru_cache(None)
def log_interval(z):
    check(isinstance(z, Q) and z >= 1, "rational log domain")
    shift = z.numerator.bit_length() - z.denominator.bit_length()
    if z < 2 ** shift:
        shift -= 1
    lo, hi = unit_log(z / (2 ** shift))
    lo2, hi2 = unit_log(Q(2))
    return lo + shift * lo2, hi + shift * hi2


def shell_constants():
    # A(j) - A(j+1)/2 = (j+2)^2 is an identity of quadratics.
    def tail(j):
        return 2 * j * j + 12 * j + 22

    for j in range(3):
        check(2 * tail(j) - tail(j + 1) == 2 * (j + 2) ** 2, "dyadic tail")
    check(tail(0) * 4 * 2 == 176, "two-part moment")
    check((2 * 176 + 2) * Q(1, 708) == Q(1, 2), "slack coefficient")
    check(3 * log_interval(Q(2))[0] > 2, "log 8 > 2")
    for j, y in product(range(8), (Q(1), Q(1, 3), Q(5, 8), Q(1, 2**40))):
        r = 2 ** (j + 1)
        b = 2 * r * (j + 2)
        check(2 * r * log_interval(Q(2 * r))[1] < b, "weighted degree cost")
        z = b / y
        shea_lo = (z * log_interval(z)[0] - z + 1) / (z - 1) ** 2
        demand_hi = y * (1 + log_interval(1 / y)[1]) / b
        check(shea_lo > demand_hi, "Shearer marginal underestimate")
        check(Q(b * (j + 2), 4**j) == Q(4 * (j + 2)**2, 2**j), "shell cost")
    # f(z) >= (1+log(z))/z would be an invalid shortcut at z=8.
    z = Q(8)
    lo, hi = log_interval(z)
    check((z * hi - z + 1) / (z - 1)**2 < (1 + lo) / z, "marginal negative control")


def repair_and_substitution():
    eta = Q(1, 708)
    grid = [Q(1), Q(1, 2), Q(2, 3), Q(1, 2**50)]
    grid.extend(1 - Q(1, 2**k) for k in (5, 17, 64))
    for x, y in product(grid, repeat=2):
        m = x * y
        u = log_interval(1 / x)[1]
        v = log_interval(1 / y)[1]
        check(m**2 * (u + v + u * v) <= 2 * (1 - m), "heavy vertex excess")
        check(2 - x - y <= 2 * (1 - m), "two remaining budgets")
        check(((1 - m)**2 + m * (1 - m)) / 2 + m == (1 + m) / 2,
              "induction slack identity")
        check((eta * (u + v) + eta**2 * u * v) <= eta * (u + v + u * v),
              "enriched excess comparison")
        check((1 + eta * u) * (1 + eta * v) - (1 + eta * (u + v)) == eta**2 * u * v,
              "submultiplicative factor")
    # A factor below one fails even on a singleton of unit weights.
    check(Q(1) > 1 - eta, "singleton normalization control")


def cycle_extrema(step):
    """Enumerate all active bases of {z >= 0, z_i+z_{i+step} <= 1}."""
    rows = []
    for i in range(5):
        rows.append(([Q(-int(j == i)) for j in range(5)], Q(0)))
        rows.append(([Q(int(j in (i, (i + step) % 5))) for j in range(5)], Q(1)))
    points = set()
    for basis in combinations(rows, 5):
        matrix = [row + [rhs] for row, rhs in basis]
        for col in range(5):
            pivot = next((j for j in range(col, 5) if matrix[j][col]), None)
            if pivot is None:
                break
            matrix[col], matrix[pivot] = matrix[pivot], matrix[col]
            matrix[col] = [value / matrix[col][col] for value in matrix[col]]
            for j in range(5):
                if j != col:
                    scale = matrix[j][col]
                    matrix[j] = [a - scale * b for a, b in zip(matrix[j], matrix[col])]
        else:
            point = tuple(row[-1] for row in matrix)
            if all(sum(a * b for a, b in zip(row, point)) <= rhs for row, rhs in rows):
                points.add(point)
    return points


def five_cycle():
    # Convexity in each vector makes the extreme pairs sufficient on this graph.
    cliques, stable_sets = cycle_extrema(1), cycle_extrema(2)
    check(len(cliques) == len(stable_sets) == 12, "fractional pentagon vertices")

    def upper(z):
        return z**2 * (1 + log_interval(1 / z)[1] / 708) if z else Q(0)

    maximum = max(sum(upper(a) * upper(b) for a, b in zip(x, y))
                  for x, y in product(cliques, stable_sets))
    check(maximum == 1, "pentagon weighted bound and attainment")
    # All-halves is feasible on both sides but violates the perfect-graph bound.
    half = (Q(1, 2),) * 5
    check(half in cliques and half in stable_sets and sum(z*z for z in half) > 1,
          "perfect-subgraph negative control")


if __name__ == "__main__":
    shell_constants()
    repair_and_substitution()
    five_cycle()
    print("PASS: 144 pentagon extreme pairs, exact dyadic series, 32 marginal bounds, 49 budget pairs and three negative controls")
