"""Exact torsion orders and cyclotomic-free progressions for Boyd specializations."""

from functools import cache
from math import gcd, lcm


def require(condition, message):
    if not condition:
        raise ValueError(message)


def divide_monic(dividend, divisor):
    work = list(dividend)
    quotient = [0] * (len(work) - len(divisor) + 1)
    for offset in reversed(range(len(quotient))):
        value = work[offset + len(divisor) - 1]
        quotient[offset] = value
        for index, coefficient in enumerate(divisor):
            work[offset + index] -= value * coefficient
    require(not any(work), "inexact cyclotomic division")
    return tuple(quotient)


@cache
def cyclotomic(order):
    poly = (-1,) + (0,) * (order - 1) + (1,)
    for divisor in range(1, order):
        if order % divisor == 0:
            poly = divide_monic(poly, cyclotomic(divisor))
    return poly


@cache
def powers(order):
    modulus = cyclotomic(order)
    degree = len(modulus) - 1
    vector = (1,) + (0,) * (degree - 1)
    table = []
    for _ in range(order):
        table.append(vector)
        shifted = (0,) + vector[:-1]
        vector = tuple(x - vector[-1] * y for x, y in zip(shifted, modulus))
    require(vector == table[0], "root of unity failed to close")
    return table


def vanishes(order, a, b, center=1):
    exponents = (0, a, b, 2*a+b, a+2*b, 2*(a+b))
    table = powers(order)
    rows = [table[e % order] for e in exponents]
    middle = table[(a+b) % order]
    return all(sum(column) + center*y == 0 for column, y in zip(zip(*rows), middle))


def coordinate_orders():
    possible = []
    for q in range(3, 32):
        cap = 8 if q % 2 else (16 if q % 4 == 0 else 32)
        if q < cap and abs(sum(c*(-1)**i for i, c in enumerate(cyclotomic(q)))) == 1:
            possible.append(q)
    return possible


def signed_generator_orders(orders, center=1):
    result = set()
    for r in orders:
        for s in orders:
            period = lcm(2, r, s)
            a = period // r
            for j in range(1, s):
                b = j * (period // s)
                if gcd(j, s) != 1 or not vanishes(period, a, b, center):
                    continue
                for i in (0, period//2):
                    for k in (0, period//2):
                        result.add(period // gcd(period, a+i, b+k))
    return result


def class_counts(orders):
    period = lcm(*orders)
    units = [a for a in range(period) if gcd(a, period) == 1]
    obstructions = {m: {(a, b) for a in range(m) for b in range(m)
                         if vanishes(m, a, b)} for m in orders}
    return [sum(all((a % m, (n-a) % m) not in pairs
                    for m, pairs in obstructions.items()) for a in units)
            for n in range(period)]


def main():
    orders = coordinate_orders()
    require(orders == [3, 5, 7, 12, 30], "coordinate orders")
    possible = signed_generator_orders(orders)
    require(possible == {7, 12, 14, 15, 30}, "specializing orders")
    counts = class_counts(possible)
    require((len(counts), min(counts), max(counts)) == (420, 32, 96),
            "cyclotomic-free progression census")
    require(vanishes(7, 1, 2) and not vanishes(7, 1, 1), "primitive seventh roots")
    require(signed_generator_orders(orders, center=2) != possible,
            "uncorrected binomial product passed the torsion certificate")
    require(class_counts(possible - {12}) != counts,
            "omitting the twelfth roots passed the class census")
    print("PASS: 5 coordinate orders, 5 signed orders, 420 degree residues,"
          " 32 to 96 free classes, 2 negative controls")


if __name__ == "__main__":
    main()
