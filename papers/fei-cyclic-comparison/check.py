#!/usr/bin/env python3
"""Finite checks of the cyclic carry inequality and FFT split."""

from random import Random


def check_carries():
    checks = 0
    for m in range(1, 5):
        n = 1 << m
        mask = (1 << n) - 1
        low_masks = [
            sum(1 << x for x in range(n) if not x & (1 << j))
            for j in range(m)
        ]
        for f in range(1 << n):
            shifts = [
                (f ^ (((f << (1 << j)) | (f >> (n-(1 << j)))) & mask)).bit_count()
                for j in range(m)
            ]
            influence = 2*sum(
                ((f ^ (f >> (1 << j))) & lower).bit_count()
                for j, lower in enumerate(low_masks)
            )
            assert sum(shifts)+shifts[0] <= 2*influence <= 4*sum(shifts)
            checks += 1
        half_interval = (1 << (n//2))-1
        shifts = [
            (half_interval ^ (((half_interval << (1 << j))
                              | (half_interval >> (n-(1 << j)))) & mask)).bit_count()
            for j in range(m)
        ]
        assert sum(shifts) == 2*n-2
    return checks


def root_sum(n, terms):
    """Reduce a polynomial in the primitive n-th root using z^(n/2)=-1."""
    acc = [0]*(n//2)
    for coefficient, exponent in terms:
        where = exponent % n
        if where >= n//2:
            acc[where - n//2] -= coefficient
        else:
            acc[where] += coefficient
    return acc


def check_fft():
    rng = Random(312)
    checks = 0
    for m in range(1, 8):
        n = 1 << m
        for _ in range(12):
            f = [rng.randint(-7, 7) for _ in range(n)]
            for j in range(n//2):
                even = root_sum(n, ((v, -2*j*u) for u, v in enumerate(f)))
                odd = root_sum(n, ((v, -(2*j+1)*u) for u, v in enumerate(f)))
                assert even == root_sum(n, ((f[u]+f[u+n//2], -2*j*u)
                                            for u in range(n//2)))
                assert odd == root_sum(n, ((f[u]-f[u+n//2], -2*j*u-u)
                                           for u in range(n//2)))
                checks += 2
    return checks


if __name__ == "__main__":
    print("All Boolean cyclic-carry checks:", check_carries())
    print("Exact cyclotomic FFT branch checks:", check_fft())
