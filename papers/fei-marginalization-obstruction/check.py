"""Exact finite checks for the marginalization obstruction."""
from fractions import Fraction
from itertools import combinations
from math import isqrt


def require(condition, message):
    if not condition:
        raise ValueError(message)


def puncture(x, bits, n):
    return sum(((x >> j) & 1) << i
               for i, j in enumerate(j for j in range(n) if j not in bits))


def signature(points, n):
    values = [sum((-1) ** ((x & s).bit_count() & 1) for x in points)
              for s in range(1 << n)]
    product = 1
    for a in values:
        if a:
            product *= (a * a) ** (a * a)
    require(sum(a*a for a in values) == len(points) * (1 << n), "Parseval")
    return product


def small(points, n, k):
    require(min((a ^ b).bit_count() for a, b in combinations(points, 2)) >= k + 2,
            "minimum distance")
    source = signature(points, n)
    count = 0
    for t in range(1, k + 1):
        for bits in combinations(range(n), t):
            image = [puncture(x, bits, n) for x in points]
            require(len(set(image)) == len(points), "injective")
            target = signature(image, n - t)
            require(target ** (1 << t) > source, "strict entropy decrease")
            count += 1
    return count


def is_prime(p):
    return p > 1 and all(p % q for q in range(2, isqrt(p) + 1))


def circulant(k):
    d = 4 * k
    m = 1 << (1024 * k * k - 1).bit_length()
    p = next(p for p in range(d, 2*d) if is_prime(p))
    ruler = [2*(2*p*j + j*j % p) + (j == d-1) for j in range(d)]
    diffs = {(a - b) % m for a in ruler for b in ruler if a != b}
    require(len(diffs) == d*(d-1), "distinct differences")
    pivots = {}
    for i in range(m-1):
        row = sum(1 << ((x+i) % m) for x in ruler)
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        require(row != 0, "rank")
        pivots[row.bit_length()] = row
    for j in range(d, k*d, 2):
        require(Fraction(j-2, m-j-1) <= Fraction(1, 128), "beta step")
    if k > 1:
        require(16 * (2**k) < 128**(2*k-1), "dominance")


def probability_bounds():
    require(4 * 13**10 < 16**10, "span union bound")
    require(30 * 8192 < 2**18, "subsets union bound")
    require(32769 < 2**32, "polynomial prefactor")
    for m in [32768, 32800, 65536]:
        d, a, k = m//4, 5*m//16, m//16384
        require(d % 4 == 0 and a % 2 == 0, "parity")
        require(k + 1 <= m//8192, "block cutoff")
        require(Fraction(a - 4, m - a + 1) < Fraction(1, 2), "endpoint ratio")
        require(4 + k < m//32, "beta dominates signs")


def main():
    count = small([10, 13, 39, 52, 59, 70, 83, 104, 126], 7, 1)
    count += small([12, 95, 102, 105, 129, 187, 202, 212, 274, 325, 380,
                    399, 424, 437, 473, 483], 9, 2)
    for k in [1, 2, 3]:
        circulant(k)
    probability_bounds()
    print(f"Verified {count} exact entropy comparisons, 3 circulant checks, and probability constants.")


if __name__ == "__main__":
    main()

