"""Exact checks for the incidence proofs on geometric and combinatorial lines."""

from collections import Counter
from itertools import combinations, product
from math import comb, isqrt


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def orbit(letter, n, s):
    return min(letter, n - 1 - letter) if s == 2 else letter


def lines_from_endpoints(n, d, s):
    """Enumerate unoriented lines by choosing two of the actual board points."""
    for left, right in combinations(product(range(n), repeat=d), 2):
        if any(x != y and {x, y} != {0, n - 1} for x, y in zip(left, right)):
            continue
        if s == 1 and any(x > y for x, y in zip(left, right)):
            continue
        step = tuple((y - x) // (n - 1) for x, y in zip(left, right))
        yield tuple(tuple(x + t * h for x, h in zip(left, step)) for t in range(n))


def check_board(n, d, s, a=None, v=None):
    q = (n + s - 1) // s
    b = 2 * s * d // n
    all_lines = list(lines_from_endpoints(n, d, s))
    require(s * len(all_lines) == (n + s) ** d - n ** d, "full line count")
    pair_owner = set()
    slice_degrees = Counter()
    reduced_degrees = Counter()
    reconstructions = set()
    for line in all_lines:
        pairs = set(combinations(sorted(line), 2))
        require(len(pairs) == comb(n, 2) and pair_owner.isdisjoint(pairs), "codegree")
        pair_owner.update(pairs)
        fixed = [j for j, (x, y) in enumerate(zip(line[0], line[-1])) if x == y]
        counts = Counter(orbit(line[0][j], n, s) for j in fixed)
        if a is not None and d - len(fixed) == v and all(counts[c] == a for c in range(q)):
            slice_degrees.update(line)

        retained = 0
        for t, x in enumerate(line):
            c = orbit(t, n, s)
            if counts[c] > b or (s == 2 and 2 * t == n - 1):
                continue
            retained += 1
            reduced_degrees[x] += 1
            fixed_in_orbit = tuple(j for j in fixed if orbit(x[j], n, s) == c)
            key = (x, c, fixed_in_orbit)
            require(key not in reconstructions, "two surviving lines have the same description")
            reconstructions.add(key)
        require(retained >= n // 2 - 1, "too few positions survive")
    degree_bound = q * sum(comb(d, j) for j in range(min(b, d) + 1))
    require(max(reduced_degrees.values(), default=0) <= degree_bound, "truncated degree")
    if a is None:
        return

    require(d == q * a + v, "invalid slice parameters")
    base = comb(a + v, a)
    saw_midpoint_multiplier = False
    for x in product(range(n), repeat=d):
        counts = Counter(orbit(letter, n, s) for letter in x)
        expected = 0
        if sorted(counts[c] for c in range(q)) == [a] * (q - 1) + [a + v]:
            heavy = next(c for c in range(q) if counts[c] == a + v)
            midpoint = s == 2 and 2 * heavy == n - 1
            expected = base * (2 ** (v - 1) if midpoint else 1)
            saw_midpoint_multiplier |= expected > base
        require(slice_degrees[x] == expected, "slice degree at " + str(x))
    require(min(slice_degrees.values()) == base, "minimum slice degree")
    if s == 2 and n % 2 and v > 1:
        require(saw_midpoint_multiplier, "false regularity at the odd geometric midpoint")


def check_midpoint_control():
    # With no fixed coordinates, all sign patterns pass through the middle word.
    n, d = 3, 4
    middle = (1,) * d
    lines = [line for line in lines_from_endpoints(n, d, 2)
             if middle in line and all(x != y for x, y in zip(line[0], line[-1]))]
    require(len(lines) == 2 ** (d - 1) > 1, "midpoint fails unique reconstruction")


def check_maker_witnesses():
    for s, a, v in [(2, 5, 25), (1, 4, 40)]:
        n = 16
        d = ((n + s - 1) // s) * a + v
        threshold = n * 2 ** (n - 3)
        require(comb(a + v, a) > threshold >= comb(a + v - 1, a), "strict density test")
        require((n + s) ** d - n ** d <= s * n ** d * 2 ** (n - 3),
                "full-board test should be inconclusive")
        print(f"Maker: s={s}, n={n}, d={d}, minimum degree={comb(a + v, a)}")


def ceil_div(x, y):
    return (x + y - 1) // y


def ceil_log2(x):
    return (x - 1).bit_length()


def breaker_slack(n, d, s):
    # Integer upper bounds on the binary logarithms in Beck's Theorem 37.5.
    m = n // 2 - 1
    q = ceil_div(n, s)
    b = 2 * s * d // n
    k = 4 * ceil_div(isqrt(m) + 1, 4)
    require(1 <= b <= d // 2 and k >= 8 * ceil_log2(m), "finite certificate hypotheses")
    # sum_{j<=b} C(d,j) <= (b+1)(ed/b)^b, and e < 3.
    degree_bits = ceil_log2(q * (b + 1)) + b * ceil_log2(3 * ceil_div(d, b))
    edge_bits = d * ceil_log2(n + s)
    require(m * m * edge_bits <= 2 ** (k // 4), "edge-family factor exceeds two")
    first = 7 * k // 2 + degree_bits
    second = ceil_log2(m) + 5 * k // 2 + degree_bits + ceil_div(degree_bits, k - 2)
    return m - (1 + max(first, second))


def main():
    for params in [(3, 4, 2, 1, 2), (4, 4, 2, 1, 2), (5, 4, 2, 1, 1),
                   (3, 5, 1, 1, 2), (4, 3, 1), (6, 3, 2), (7, 3, 2),
                   (8, 3, 2), (9, 3, 1)]:
        check_board(*params)
    check_midpoint_control()
    check_maker_witnesses()
    n = 2 ** 24
    d = n * n // (10 * 24)
    slack = breaker_slack(n, d, 2)
    require(slack > 0, "finite Breaker certificate")
    require(breaker_slack(n, n * n // (4 * 24), 2) < 0, "overextended certificate")
    print(f"Breaker: s=2, n={n}, d={d}, slack at least {slack} binary-log units")
    print("PASS: nine complete boards, slice degrees, truncation injectivity and negative controls")


if __name__ == "__main__":
    main()
