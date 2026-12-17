"""Exact finite sanity checks for the analytic mixture criterion and spike rates."""

from fractions import Fraction
from itertools import product
from math import comb, prod


def check():
    mixture_cases = 0
    for n, example in product(range(1, 6), range(24)):
        weights = [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)]
        biases = [[Fraction(((example + 3 * j + i) ** 2 + i * j) % 15 - 7, 7)
                   for i in range(n)] for j in range(3)]
        values = {x: sum(w * prod(1 + b * s for b, s in zip(row, x))
                         for w, row in zip(weights, biases))
                  for x in product((-1, 1), repeat=n)}
        lam = 7
        energy = Fraction(0)
        for s in range(1 << n):
            support = [i for i in range(n) if (s >> i) & 1]
            predicted = sum(w * prod(row[i] for i in support)
                            for w, row in zip(weights, biases))
            direct = sum(value * prod(x[i] for i in support)
                         for x, value in values.items()) / (1 << n)
            if predicted != direct:
                raise ValueError(("mixture Walsh coefficient", n, example, s))
            energy += lam ** len(support) * direct ** 2
        upper = sum(w * prod(1 + lam * b * b for b in row)
                    for w, row in zip(weights, biases))
        if energy > upper:
            raise ValueError(("mixture energy", n, example))
        mixture_cases += 1
    spike_cases = 0
    for h in range(2, 41):
        normalization = comb(2 * h, h)
        for j in range(1, h):
            if comb(2 * (h-j), h-j) ** h >= normalization ** (h-j):
                raise ValueError(("strict spike rate", h, j))
            spike_cases += 1
    print(f"{mixture_cases} rational mixture identities; {spike_cases} strict spike rates")


if __name__ == "__main__":
    check()
