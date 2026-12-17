"""Local squareclass sieve for rational squared radii."""
from fractions import Fraction
from itertools import combinations_with_replacement

def two_part(n):
    e = 0
    while n % 2 == 0:
        n //= 2
        e ^= 1
    return e, n

def squareclass(x):
    x = Fraction(x)
    if not x:
        raise ValueError("zero has no squareclass")
    a, u = two_part(x.numerator)
    b, v = two_part(x.denominator)
    unit = (u * pow(v, -1, 8)) % 8
    return (a ^ b) | ({1: 0, 7: 1, 5: 2, 3: 3}[unit] << 1)

def local_signs(squared_radii):
    spectra = []
    for a, b in combinations_with_replacement(map(Fraction, squared_radii), 2):
        if not a or not b:
            continue
        delta = 4*a*b - (a+b-1)**2
        if delta > 0:
            spectra.append(squareclass(-delta))
    return [f for f in range(8)
            if all((f & u).bit_count() % 2 for u in spectra)]

def main():
    assert local_signs([1, 3])
    assert local_signs([0, 1, 3])
    assert not local_signs([2])
    print("Squareclass sieve regression examples passed")

if __name__ == "__main__":
    main()
