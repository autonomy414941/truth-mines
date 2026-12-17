#!/usr/bin/env python3
"""Exact finite sanity checks; the asymptotic theorem is analytic."""

from fractions import Fraction
from itertools import combinations
from math import isqrt
from random import Random


def check_bonami():
    checks = 0
    for sign in range(256):
        w = [sum((-1) ** (((sign >> x) & 1) ^ ((s & x).bit_count() & 1))
                 for x in range(8)) ** 2 for s in range(8)]
        for d in range(3):
            k = 3 - d
            for cell in combinations(range(8), 1 << d):
                if any((x ^ y ^ cell[0]) not in cell for x in cell for y in cell):
                    continue
                mass = sum(w[s] for s in cell)
                if not mass:
                    continue
                for info in range(8):
                    if info.bit_count() != d or len({s & info for s in cell}) != len(cell):
                        continue
                    for a in range(4):
                        terms = [(w[s], (s & info).bit_count()) for s in cell]
                        lhs = sum(weight * a**degree * 4**(d-degree)
                                  for weight, degree in terms)
                        assert lhs**(4+a) * 64**(4-a) <= (
                            (mass * 4**d)**(4+a) * (4**(k-1)*mass)**(4-a))
                        checks += 1
    return checks


def check_modular_syndromes():
    """Artificial coarse-grid payloads, not purported square laws."""
    n, j, b = 9, 8, 14
    width, denominator = n + 4, 2*j + 14
    size = 1 << n
    scale = 1 << (2*j)
    q = [x*x for x in (48, 13, 13, 13, 14, 17, 20, 20)]
    p0 = [3*scale//4-size+1] + [1]*(size-1)
    p1 = [scale-size+1] + [1]*(size-1)
    assert all((value-1) % (1 << (2*j+1-n)) == 0 for value in p0+p1)
    weights = [(s, p0[s]*16384) for s in range(size)]
    weights += [(s+size*i+8*size, p1[s]*q[i]) for s in range(size) for i in range(8)]
    assert sum(weight for _, weight in weights) == 1 << denominator
    rng = Random(617)
    checks, nontrivial = 0, 0
    for blocks in (1, 2):
        for trial in range(22):
            rank = 1 + trial % 5
            syndromes = 1 << rank
            rows = [(1 << i) | (rng.getrandbits(width*blocks) & ~(syndromes-1))
                    for i in range(rank)]
            law = [1] + [0]*(syndromes-1)
            for block in range(blocks):
                marginal = [0]*syndromes
                for s, weight in weights:
                    v = s << (block*width)
                    z = sum(((v & row).bit_count() & 1) << i for i, row in enumerate(rows))
                    marginal[z] += weight
                law = [sum(law[a]*marginal[a ^ z] for a in range(syndromes))
                       for z in range(syndromes)]
            power = blocks*denominator - (blocks*(width+b)+rank-2)
            for total in law:
                checks += 1
                if power > 0:
                    nontrivial += 1
                    assert total % (1 << power) == 0
    return checks, nontrivial


def four_squares(n):
    seen = {}
    for a in range(isqrt(n)+1):
        for b in range(a, isqrt(n-a*a)+1):
            value = a*a+b*b
            if n-value in seen:
                return (a,b,*seen[n-value])
            seen[value] = (a,b)
    raise AssertionError(n)


def check_repair():
    """Synthetic sparse numerators at exact b,d denominators."""
    n, j, k = 24, 14, 4
    beta = Fraction(1, 1 << j)
    delta = Fraction(1, 1 << (n-j-1))
    coarse = [Fraction(i, 1 << k) for i in range(1, 5)]
    original = ((1 << n)-8)*beta**2 + sum(2*beta*a+a*a for a in coarse)
    for mass in (Fraction(1), Fraction(255,256)):
        residue = (mass-original-8*beta**2)/(2*delta**2)
        assert residue.denominator == 1 and residue > 0
        points = [(beta+sign*delta*m)**2 for m in four_squares(residue.numerator)
                  for sign in (-1,1)]
        assert original+sum(points) == mass
        for value in points + [(beta+a)**2 for a in coarse]:
            assert value >= beta**2
            assert ((value-beta**2)*(1 << (n-1))).denominator == 1
    return 2


if __name__ == "__main__":
    print("Necessary Bonami checks:", check_bonami())
    print("Syndrome checks (total, nontrivial):", check_modular_syndromes())
    print("Exact paired four-square repairs:", check_repair())
