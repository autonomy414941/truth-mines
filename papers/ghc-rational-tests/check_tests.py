"""Coefficient checks for the rational middle tests, with symbolic Betti slots.

The counters use independent labels for the formal Betti numbers. They verify
the finite expansions, not the geometric assertions. Python 3.9+ suffices.
"""
from collections import Counter
from math import comb


def check(b, data):
    if not b:
        raise ArithmeticError(data)


def exceptional(k, b, degree):
    """The h-th center group in the i-th exceptional summand."""
    return [(i, degree - 2 * i) for i in range(1, 2 * b)
            if 0 <= degree - 2 * i <= 2 * k]


def blowup(k, b):
    degree = 2 * b + k
    steps = []
    expected = Counter(range(k % 2, 2 * k + 1, 2))
    for i, h in exceptional(k, b, degree):
        steps.append((i, i + max(0, h - k)))
    check([i for i, c in steps if c <= b] == [b], (k, b, steps))
    check(min(c for _, c in steps) == b, (k, b))
    u = b - 1 - k // 2
    for j in (degree, degree - 2 * u):
        check(Counter(h for _, h in exceptional(k, b, j)) == expected, (k, b, j))


def primitive_rank(m):
    """Compare the Chern class coefficient with the closed form."""
    d = m + 2
    chi = d * sum(comb(d, i) * (-d)**(m-i) for i in range(m + 1))
    rank = (-1)**m * (chi - (m + 1))
    check(d * rank == (m + 1)**(m + 2) + (-1)**m * (m + 1), m)
    return rank


def positive_center(j, m):
    """Count the primitive Y_m contributions along W in the middle test.

    Write 'M' for dim M^1 of the middle of X. The ordinary integers label
    the unconstrained Betti slots of X. Vary b over both extremes in a window.
    """
    k = j + m
    target = Counter({'M': 1})
    for a in range(1, j // 2 + 1):
        target[j - 2 * a] = 2 * a + 1
    for b in (1 + k // 2, k + 3):
        actual = Counter()
        for i, h in exceptional(k, b, 2 * b + k):
            reduced = min(h, 2 * k - h)
            for x in range(reduced - m, -1, -2):
                p = (reduced - m - x) // 2
                if 0 <= x <= 2 * j and 0 <= p <= k:
                    actual['M' if i == b and p == 0 else x] += 1
        check(actual == target, (j, m, b, actual, target))


if __name__ == "__main__":
    n = 0
    for b in range(2, 101):
        for k in range(3, 2 * b):
            blowup(k, b)
            n += 1
    print(n, "blowup and Lefschetz range checks")
    ranks = [primitive_rank(m) for m in range(1, 101)]
    check(ranks[:4] == [2, 21, 204, 2605], ranks[:4])
    print(len(ranks), "Calabi-Yau rank checks")
    count = 0
    for j in range(3, 44):
        for m in range(1, 51):
            positive_center(j, m)
            count += 2
    print(count, "symbolic predicted-step counts")
