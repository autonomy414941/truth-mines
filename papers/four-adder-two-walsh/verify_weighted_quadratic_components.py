"""Exact finite sanity checks of a scalar inequality and a weighted consequence."""

from itertools import product
from math import comb


def gaussian_pow(a, b, degree):
    real, imag = 1, 0
    for _ in range(degree):
        real, imag = real * a - imag * b, real * b + imag * a
    return real


def convolve(counts, h, n):
    power = {(0,) * n: 1}
    for _ in range(h):
        acc = {}
        for idx, multiplicity in power.items():
            for point, weight in counts.items():
                key = tuple(i + j for i, j in zip(idx, point))
                acc[key] = acc.get(key, 0) + multiplicity * weight
        power = acc
    return power


def check():
    scalar = 0
    for h, a, b, d in product(range(2, 19), range(-12, 13),
                               range(-12, 13), (1, 2, 3, 5, 8, 13)):
        linear = (a - d) * d ** (2 * h - 1)
        power = (a * a + b * b) ** h - d ** (2 * h) - 2 * h * linear
        residue = gaussian_pow(a, b, h) * d ** h - d ** (2 * h) - h * linear
        if power < 0 or residue < -max(h, 4) * power:
            raise ValueError(("scalar", h, a, b, d))
        scalar += 1
    weighted = 0
    for n, h, seed in product(range(1, 4), range(2, 7), range(1, 13)):
        points = list(product(range(2), repeat=n))
        integers = {point: ((sum(v << i for i, v in enumerate(point)) + 3) ** 3
                             + seed * (1 + 5 * sum(point))) % 31 for point in points}
        total = sum(integers.values())
        p = convolve(integers, h, n)
        norm_p, norm_q = (2 ** n) ** h, total ** h
        for tilt in (1, 2, 3, 7):
            gamma = loss = 0
            for y in product(range(h + 1), repeat=n):
                w = 1
                q = 1
                for k in y:
                    w *= tilt ** k + tilt ** (h - k)
                    q *= comb(h, k)
                a = norm_p * p.get(y, 0)
                b = norm_q * q
                gamma += w * (a * a - b * b)
                loss += w * (a * b - b * b)
            if gamma < 0 or loss < -max(h, 4) * gamma:
                raise ValueError(("weighted", n, h, seed, tilt))
            weighted += 1
    print(f"{scalar} rational complex numbers; {weighted} integer weighted convolutions")


if __name__ == "__main__":
    check()
