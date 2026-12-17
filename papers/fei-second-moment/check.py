#!/usr/bin/env python3
"""Integer checks of derivative and physical restriction identities."""

from random import Random
from fractions import Fraction


def embed(index, positions):
    return sum(((index >> j) & 1) << i for j, i in enumerate(positions))


def weights(f):
    return [sum(value * (-1)**((x & s).bit_count() & 1)
                for x, value in enumerate(f))**2 for s in range(len(f))]


def check(f):
    n = len(f).bit_length()-1
    w = weights(f)
    ds = [s.bit_count() for s in range(1 << n)]
    mean_num = sum(a*d for a, d in zip(w, ds))
    second_num = sum(a*d*d for a, d in zip(w, ds))
    derivative_count = 0
    for i in range(n):
        weighted = [0]*(n+1)
        for s, value in enumerate(w):
            if s & (1 << i):
                weighted[ds[s]] += value
        influence = sum(weighted)
        for d in range(1,n+1):
            assert (weighted[d]**2 * len(f)**2
                    <= 3**(2*d-2) * influence**3)
            derivative_count += 1
    projection_count = 0
    retained_second = 0
    for free_mask in range(1 << n):
        free = [i for i in range(n) if free_mask >> i & 1]
        frozen = [i for i in range(n) if not free_mask >> i & 1]
        combined = [0]*(1 << len(free))
        for z in range(1 << len(frozen)):
            child = [f[embed(x, free) | embed(z, frozen)] for x in range(1 << len(free))]
            combined = [a+b for a,b in zip(combined,weights(child))]
        expected = [0]*len(combined)
        for s, value in enumerate(w):
            label = sum(((s >> i) & 1) << j for j,i in enumerate(free))
            expected[label] += value
        assert expected == [a*(1 << len(frozen)) for a in combined]
        projection_count += len(expected)
        retained_second += (2**len(frozen) *
                            sum(value*k.bit_count()**2 for k,value in enumerate(expected)))
    assert 9*retained_second == (3**n)*(2*mean_num+second_num)
    return derivative_count, projection_count


def check_resolvent(f):
    n = len(f).bit_length()-1
    sensitivity = [sum(f[x] != f[x ^ (1 << j)] for j in range(n))
                   for x in range(len(f))]
    w = weights(f)
    checks = 0
    for t in (Fraction(1,8), Fraction(1,2), Fraction(1), Fraction(5), Fraction(16)):
        lhs = sum(Fraction(a*s.bit_count()**2, len(f)**2)/(t+s.bit_count())
                  for s,a in enumerate(w))
        rhs = sum(Fraction(s*s,len(f))/(t+Fraction(s,2)) for s in sensitivity)
        assert lhs <= rhs
        checks += 1
    return checks


if __name__ == "__main__":
    counts = [0,0,0,0]
    for n in (1,2,3,4,5):
        rng = Random(819+n)
        cases = (range(1 << (1 << n)) if n <= 3
                 else [rng.getrandbits(1 << n) for _ in range(32)])
        for mask in cases:
            f = [(-1)**((mask >> x)&1) for x in range(1 << n)]
            derivative, projection = check(f)
            counts[0] += 1
            counts[1] += derivative
            counts[2] += projection
            counts[3] += check_resolvent(f)
    print("Boolean signs / derivative inequalities / restriction identities / resolvent checks:", *counts)