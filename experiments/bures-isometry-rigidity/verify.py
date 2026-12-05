"""Exact two-eigenvalue checks for the rigidity argument."""

from fractions import Fraction
from itertools import product
from math import factorial, isqrt


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def angle_coefficient(x, y, p, xp, yp):
    return (x*x - y*y) * (xp - yp) / (p * (xp + yp))


def power_trace_derivative(trace, determinant, trace_derivative, order):
    """Differentiate the trace recurrence at fixed determinant."""
    old, current = 2, trace
    old_derivative, derivative = 0, trace_derivative
    for _ in range(1, order):
        next_derivative = trace_derivative*current + trace*derivative - determinant*old_derivative
        old_derivative, derivative = derivative, next_derivative
        old, current = current, trace*current - determinant*old
    return derivative


def check_rotation_formula():
    count = 0
    for order, roots in product(range(1, 8), [(2, 1), (3, 2), (5, 3)]):
        xp, yp = map(Fraction, roots)
        p = Fraction(1, order)
        x, y = xp**order, yp**order
        trace = xp*xp + yp*yp
        determinant = (xp*yp)**2
        slope = -(xp - yp)**2
        direct = -power_trace_derivative(trace, determinant, slope, order)
        check(direct == angle_coefficient(x, y, p, xp, yp), 'rotation coefficient')
        count += 1
    return count


def check_translations():
    count = 0
    for p, gap, y in product(range(1, 10), range(1, 6), range(1, 5)):
        x = y + gap
        def coefficient(shift):
            a, b = Fraction(x + shift), Fraction(y + shift)
            return angle_coefficient(a, b, p, a**p, b**p)
        first, second = coefficient(0), coefficient(1)
        if p == 1:
            check(first == second == gap**2, 'Hellinger translation')
        else:
            check(first < second < gap**2, 'non-Hellinger translation')
        count += 1
    return count


def check_diagonal_expansion():
    # For x=1+h, y=1-h the normalized angular factor is
    # [((1+h)^p-(1-h)^p)/(p*h)] / [(1+h)^p+(1-h)^p].
    # Its h^2 coefficient extends polynomially to p=0.
    orders = [Fraction(k, 4) for k in range(21)]
    for p in orders:
        numerator_quadratic = (p-1)*(p-2)/factorial(3)
        denominator_quadratic = p*(p-1)/factorial(2)
        check(numerator_quadratic - denominator_quadratic == (1-p*p)/3,
              'translation obstruction at a scalar matrix')
    return len(orders)


def exact_sqrt(value):
    top, bottom = isqrt(value.numerator), isqrt(value.denominator)
    root = Fraction(top, bottom)
    check(root * root == value, 'sample does not have a rational square root')
    return root


def check_finite_rotation():
    # Rotate Y by pi/3. The two eigenvalues of log X + log Y are
    # log(x*y) +/- log(x/y)/2, so K_0=(x+y)*sqrt(x*y).
    # At p=1, K_1=tr(XY) and d_1^2=(x-y)^2 sin(theta)^2.
    squared_distances = []
    for x, y in [(Fraction(9), Fraction(1)), (Fraction(32, 3), Fraction(8, 3))]:
        k_zero = (x+y) * exact_sqrt(x*y)
        k_one = (x*x+y*y)/4 + 3*x*y/2
        squared_distances.append((x*x+y*y-k_zero, x*x+y*y-k_one))
    before, after = squared_distances
    check(before == (52, 48), 'exact distances on the original orbit')
    check(after == (Fraction(448, 9), 48), 'exact distances after scalar translation')
    check(before[0] != after[0] and before[1] == after[1], 'exceptional parameter')
    return 3


def check_minimum_overlap():
    # (a,b) below are the square roots of two eigenvalues of A.
    # The unit-circle parametrization keeps the roots of the test
    # eigenvalues rational and the sum of the eigenvalues exactly one.
    count = 0
    for a, b in [(1, 2), (2, 7), (3, 3)]:
        previous = None
        for k in range(4, 33):
            t = Fraction(1, k)
            u = (1-t*t) / (1+t*t)
            v = 2*t / (1+t*t)
            overlap = a*u + b*v
            check(u*u + v*v == 1 and min(u, v) > 0, 'trace-one test in the open cone')
            check(a < overlap <= a + 2*b*t, 'minimum eigenvalue and error bound')
            check(previous is None or overlap < previous, 'approach to the sharp infimum')
            previous = overlap
            count += 1
    return count


if __name__ == '__main__':
    counts = (check_rotation_formula(), check_translations(), check_diagonal_expansion(),
              check_finite_rotation(), check_minimum_overlap())
    print(f'{sum(counts)} exact checks passed '
          f'(rotation, translation, diagonal expansion, finite orbit, minimum: {counts})')
