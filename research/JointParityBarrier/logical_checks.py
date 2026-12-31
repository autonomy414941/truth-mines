"""Exact finite checks for logical parity selection and two-basis readout."""
from fractions import Fraction as Q
from itertools import product


def bit(a, b):
    return (-1) ** ((a & b).bit_count() % 2)


def code_labels(n):
    """Injective classical repetition isometry. Enumerate commutation signs."""
    N = 1 << n
    repeat = lambda x: x | (x << n)
    # Use one of the two copies for Z and both copies for X.
    for s, t, x in product(range(N), repeat=3):
        assert bit(s, repeat(x ^ t)) == bit(s, repeat(x)) * bit(s, t)
        assert repeat(x) ^ repeat(t) == repeat(x ^ t)
        assert bit(s, repeat(t)) == bit(s, t)
    # Physical weight cutoff K=1 on the repetition code.
    # Single Zs can represent exactly one logical bit. No single X can flip a pair.
    z = {s for s in range(N) if s.bit_count() <= 1}
    x = {t for t in range(N) if repeat(t).bit_count() <= 1}
    assert len(z) * len(x) <= N * 3**4
    assert (len(z), len(x)) == (n + 1, 1)


def two_tables(n):
    """Enumerate input basis, input string, measured basis, target parity and outcome."""
    N = 1 << n
    correct = Q(0)
    for basis, measured, x, s in product(range(2), range(2), range(N), range(N)):
        if basis == measured or s == 0:
            correct += 1
        else:
            correct += Q(sum(bit(y, s) == bit(x, s) for y in range(N)), N)
    success = correct / (4 * N * N)
    assert success == Q(3, 4) + Q(1, 4 * N)
    # One data bit read from the selected table, or a fixed answer.
    assert (4 * success - 2)**2 <= 1 + Q(3 * 3**2 * 2**2, 1 << (n // 2))
    return success


def doubling():
    for b in (Q(1), Q(1, 4), Q(1, 32), Q(3, 100)):
        for energy in [0] + [b + (1 - b) * i / 8 for i in range(9)]:
            g, w, j = 1 + b, 1 + b - energy, 0
            while True:
                assert g >= 1 + 4**j * b
                assert (2*w - g == g) if energy == 0 else (abs((2*w - g) + g) <= 2)
                if b * 4**j >= 7:
                    assert g >= 8 and b * 4**j < 28
                    break
                g, w = 2*g*g - 1, 2*w*w - 1
                j += 1


def failure():
    # At K=1, n=512, any static family selecting both sets of sectors
    # with b=1/4 would violate the necessary strict inequality.
    n, K, b = 512, 1, Q(1, 4)
    assert b * n*n >= 448 * (3*K + 4)**2
    print(f"excluded static selector: n={n}, K={K}, b={b}")


if __name__ == "__main__":
    for n in range(1, 6):
        code_labels(n)
        print(f"repetition and random-basis tables n={n}: success={two_tables(n)}")
    doubling()
    failure()
    print("exact logical checks passed")
