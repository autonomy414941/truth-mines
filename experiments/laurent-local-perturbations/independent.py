"""Reconstruct complete characteristic polynomials from traces of matrix powers."""

from fractions import Fraction

BACKWARD = Fraction(1, 4)
PIN = Fraction(9, 8)
X = [Fraction(1), Fraction(0)]  # Polynomial coefficients are in descending order.


def periodic(size, stride, reverse=0):
    matrix = [[Fraction(0)] * size for _ in range(size)]
    for col in range(size):
        row = (col + stride) % size
        matrix[row][col] += 1
        matrix[col][row] += reverse
    return matrix


def product(left, right):
    size = len(left)
    rows = []
    for i in range(size):
        row = [Fraction(0)] * size
        for k, entry in enumerate(left[i]):
            if entry:
                for j in range(size):
                    row[j] += entry * right[k][j]
        rows.append(row)
    return rows


def characteristic(matrix):
    size = len(matrix)
    traces = []
    power = matrix
    coefficients = [Fraction(1)]
    for order in range(1, size + 1):
        traces.append(sum(power[i][i] for i in range(size)))
        term = sum(coefficients[i] * traces[order - i - 1] for i in range(order))
        coefficients.append(-term / order)
        if order < size:
            power = product(power, matrix)
    return coefficients


def polynomial_product(left, right):
    result = [Fraction(0)] * (len(left) + len(right) - 1)
    for i, entry in enumerate(left):
        for j, other in enumerate(right):
            result[i + j] += entry * other
    return result


def path_polynomial(degree):
    previous, current = [Fraction(1)], X
    for _ in range(1, degree):
        following = current + [Fraction(0)]
        for i, coefficient in enumerate(previous):
            following[i + 2] -= BACKWARD * coefficient
        previous, current = current, following
    return current if degree else [Fraction(1)]


def ring_cases(size):
    ring = periodic(size, 1, BACKWARD)
    open_path = [row[:] for row in ring]
    open_path[0][-1] = open_path[-1][0] = Fraction(0)
    yield "open Toeplitz section", characteristic(open_path) == path_polynomial(size)

    isolated = [row[:] for row in ring]
    for i in range(size):
        isolated[1][i] = isolated[i][1] = Fraction(0)
    pinned = polynomial_product([1, -PIN], path_polynomial(size - 1))
    yield "missing pin control", characteristic(isolated) != pinned
    isolated[1][1] = PIN
    yield "isolated and pinned site", characteristic(isolated) == pinned
    yield "intact ring control", characteristic(ring) != pinned

    stride_two = periodic(size, 2)
    cut = [row[:] for row in stride_two]
    cut[2][0] = Fraction(0)
    nilpotent = [1] + [0] * size
    with_cycle = nilpotent[:]
    with_cycle[size // 2] -= 1
    expected, wrong = (nilpotent, with_cycle) if size % 2 else (with_cycle, nilpotent)
    actual = characteristic(cut)
    yield "cut stride-two ring", actual == expected
    yield "altered parity control", actual != wrong
    yield "uncut stride-two control", characteristic(stride_two) != expected

    diagonal = periodic(size, 1)
    diagonal[0][0], diagonal[2][2] = Fraction(-2, 5), Fraction(3, 4)
    opened = [Fraction(1)]
    for i in range(size):
        opened = polynomial_product(opened, [1, -diagonal[i][i]])
    wrapped = opened[:]
    wrapped[-1] -= 1
    actual = characteristic(diagonal)
    yield "two diagonal defects", actual == wrapped
    yield "missing cyclic term control", actual != opened


def confluent_cases():
    for energy in (Fraction(-1), Fraction(1)):
        root = energy / 2
        for power in (1, 2):
            # j=0 is the boundary, so j=1 is the first actual site.
            values = [j ** power * root ** j for j in range(31)]
            def residual(j):
                return values[j + 1] + BACKWARD * values[j - 1] - energy * values[j]

            if power == 1:
                yield "double root recurrence", all(residual(j) == 0 for j in range(1, 30))
            else:
                yield "wrong confluent power at first site control", residual(1) != 0


if __name__ == "__main__":
    cases = [case for size in range(4, 10) for case in ring_cases(size)]
    cases.extend(confluent_cases())
    for label, passed in cases:
        if not passed:
            raise ArithmeticError(label)
    controls = sum("control" in label for label, _ in cases)
    print(f"PASS: {len(cases)} exact checks including {controls} negative controls.")
