"""Generate exact rational points on the unit sphere. The CLI prints x y z per line."""
import argparse
import sys
from fractions import Fraction
from math import isqrt


def floor_root(value, power):
    lo, hi = 0, 1 << ((value.bit_length() + power - 1) // power)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**power <= value:
            lo = mid
        else:
            hi = mid
    return hi if hi**power <= value else lo


def sqrt_floor(q):
    return isqrt(q.numerator // q.denominator)


def arctan_reciprocal(a, scale):
    term = Fraction(1, a)
    total = term
    k = 1
    while abs(term) * scale > 1:
        term *= Fraction(-(2*k-1), a*a*(2*k+1))
        total += term
        k += 1
    return total


def constants(n):
    scale = 1 << (10 * (n+2).bit_length())
    pi = 16*arctan_reciprocal(5, 64*scale) - 4*arctan_reciprocal(239, 64*scale)
    pi = Fraction(int(pi*scale), scale)
    sqrt_three = Fraction(isqrt(3*scale**2), scale)
    return scale, pi, 2*pi*sqrt_three


def half_slabs(limit):
    edges = [limit]
    while edges[-1]:
        edges.append(edges[-1] // 2)
    return list(zip(reversed(edges[1:]), reversed(edges[:-1])))


def ring_plan(n):
    """Yield (left mass edge, population, half-step offset), south to north."""
    if n < 2:
        raise ValueError("at least two points required")
    _, _, target = constants(n)
    south = n // 2
    slabs = half_slabs(south)
    slabs += [(n-b, n-a) for a, b in reversed(half_slabs(n-south))]
    for lo, hi in slabs:
        mass = hi-lo
        blocks = 1 + floor_root(mass-1, 6)
        for j in range(blocks):
            left = lo + mass*j//blocks
            right = lo + mass*(j+1)//blocks
            b = right-left
            center = Fraction(left+right, 2)
            v = center*(1-center/n)
            k = min(b, max(1, sqrt_floor(b*b/(target*v))))
            r, rem = divmod(b, k)
            for population, count in ((r, k-rem), (r+1, rem)):
                for i in range(count):
                    yield left, population, i % 2
                    left += population


def longitude(turns, pi, scale):
    quarter = (4*turns + Fraction(1, 2)) // 1
    a = pi * (turns - Fraction(quarter, 4))
    # tan(a) from Taylor polynomials at |a| <= pi/8.
    sin_term, cos_term = a, Fraction(1)
    s, c = sin_term, cos_term
    k = 1
    while max(abs(sin_term), abs(cos_term))*scale > 1:
        sin_term *= -a*a/((2*k)*(2*k+1))
        cos_term *= -a*a/((2*k-1)*(2*k))
        s += sin_term
        c += cos_term
        k += 1
    t = Fraction(int(scale*s/c), scale)
    h, v = (1-t*t)/(1+t*t), 2*t/(1+t*t)
    return ((h, v), (-v, h), (-h, -v), (v, -h))[quarter % 4]


def points(n):
    scale, pi, _ = constants(n)
    for left, r, offset in ring_plan(n):
        mid2 = 2*left+r
        poleward = min(mid2, 2*n-mid2)
        t = Fraction(isqrt(scale**2*poleward//(2*n-poleward)), scale)
        radius = 2*t/(1+t*t)
        z = (1-t*t)/(1+t*t)
        if mid2 < n:
            z = -z
        for j in range(r):
            c, s = longitude(Fraction(2*j+offset, 2*r), pi, scale)
            yield radius*c, radius*s, z


if __name__ == "__main__":
    # The mathematical CLI accepts arbitrarily large decimal cardinalities.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    for point in points(parser.parse_args().n):
        print(*point)
