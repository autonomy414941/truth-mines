"""Integral cellular witnesses for the Moore torsion and the relative circle slice."""

from fractions import Fraction
from itertools import product
from math import factorial, gcd


def require(condition, message):
    if not condition:
        raise ValueError(message)


def add(total, chain, scale=1):
    for cell, value in chain.items():
        total[cell] = total.get(cell, 0) + scale * value
        if total[cell] == 0:
            del total[cell]
    return total


def boundary(chain, differentials):
    result = {}
    for cell, value in chain.items():
        add(result, differentials[cell], value)
    return result


def circle(size):
    cells = {('v', i): {} for i in range(size)}
    for i in range(size):
        cells['e', i] = {('v', (i + 1) % size): 1, ('v', i): -1}
    return cells


def moore(order, size):
    """Cone a polygon whose boundary wraps order times around the base polygon."""
    cells = circle(size)
    cells['a', 0] = {}
    for i in range(order * size):
        cells['s', i] = {('v', i % size): 1, ('a', 0): -1}
        cells['f', i] = {('e', i % size): 1, ('s', i): 1,
                         ('s', (i + 1) % (order * size)): -1}
    return cells


def exterior(left, right):
    return {(a, b): x * y for a, x in left.items() for b, y in right.items()}


def product_boundaries(base, transverse):
    result = {}
    for a, b in product(base, transverse):
        first = exterior(base[a], {b: 1})
        sign = -1 if a[0] == 'e' else 1
        result[a, b] = add(first, exterior({a: 1}, transverse[b]), sign)
    return result


def slice_chain(chain, last):
    # Cap with the integral circle cocycle carried by the last edge.
    return {b: value for (a, b), value in chain.items() if a == ('e', last)}


def check_moore(order, size):
    base = circle(4)
    trans = moore(order, size)
    table = product_boundaries(base, trans)
    cocycle = {('e', size - 1): 1}
    cocycle.update({('s', i): i // size for i in range(order * size)})
    for cell, face in table.items():
        require(not boundary(face, table), 'product differential does not square to zero')
        sliced_boundary = slice_chain(face, 3)
        require(not add(sliced_boundary, boundary(slice_chain({cell: 1}, 3), trans)),
                'odd circle slice does not anticommute with the differential')
        value = sum(cocycle.get(b, 0) * n for b, n in slice_chain(face, 3).items())
        require(value % order == 0, 'torsion detector is nonzero on a boundary')
    loop = {('e', i): 1 for i in range(4)}
    generator = {('e', i): 1 for i in range(size)}
    filling = {('f', i): 1 for i in range(order * size)}
    cls = exterior(loop, generator)
    require(not boundary(cls, table), 'candidate torsion class is not a cycle')
    require(not add(boundary(exterior(loop, filling), table), cls, order),
            'Moore filling does not kill the asserted multiple')
    require(slice_chain(cls, 3) == generator, 'slice loses the chosen generator')
    value = sum(cocycle.get(b, 0) * n for b, n in slice_chain(cls, 3).items())
    require(value % order == 1, 'class has no primitive residue witness')
    require(not slice_chain(exterior({('v', 0): 1}, generator), 3),
            'base-point slice was not killed')
    wrapped = exterior({edge: order for edge in loop}, generator)
    require(slice_chain(wrapped, 3) == boundary(filling, trans),
            'nonunit winding should slice to the explicit Moore boundary')
    return len(table)


def factorial_coordinate(index, x, y):
    modulus = factorial(index)
    free, torsion = modulus * x, modulus * y
    if free.denominator != 1 or torsion.denominator != 1:
        return 0, 0
    return int(free), int(torsion) % modulus


def check_denominators():
    rationals = [Fraction(a, b) for a in (-2, 1, 3) for b in (2, 3, 5, 7)]
    checks = 0
    for index in (7, 8, 9):
        mod = factorial(index)
        for x, y in product(rationals, repeat=2):
            a, b = factorial_coordinate(index, x, y)
            c, d = factorial_coordinate(index, y, x)
            require(factorial_coordinate(index, x + y, y + x) == (a + c, (b + d) % mod),
                    'factorial coordinates fail additivity on a good tail')
            require(factorial_coordinate(index, x, y + 3) == (a, b),
                    'rational representative changed a torsion coordinate')
            require(mod // gcd(mod, b) == y.denominator,
                    'torsion order changed on the good tail')
            checks += 1
    x = Fraction(1, 5)
    require(factorial_coordinate(2, x, x) == (0, 0)
            and factorial_coordinate(2, 5*x, 5*x) != (0, 0),
            'small coordinates should expose failure of literal product additivity')
    return checks


def main():
    cells = sum(check_moore(m, n) for m in range(2, 16) for n in (3, 4, 5))
    checks = check_denominators()
    print(f'PASS: {cells} cellular product generators and {checks} denominator tests')


if __name__ == '__main__':
    main()
