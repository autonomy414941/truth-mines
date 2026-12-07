"""Exact finite replays for the two-row construction."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def labels(n, q):
    last = n - 1 if n % 2 == 0 else n - 2
    start = (last - q + 1) // 2
    middle = range(start, start + q)
    alternating = {(2, 2 * j) for j in middle}
    upper = alternating | {(2, e + j) for e in (0, last) for j in middle}
    if n % 2:
        upper.add((2, last))
    holes = {k // 2 for _, k in upper if k % 2 == 0}
    lower = {(1, i) for i in range(last + 1) if i not in holes}
    return lower | upper, alternating


def distinct_rays(points):
    directions = {(r // gcd(r, k), k // gcd(r, k)) for r, k in points}
    return len(directions) == len(points)


def signed_labels(points, alternating, target):
    positive = sorted(points - {target})
    negative = [(-r // 2, -k // 2) for r, k in sorted(alternating - {target})]
    return positive + negative


def residue(point, target):
    """Canonical representative modulo the integer span of a target."""
    a, b = point
    r, k = target
    quotient, remainder = divmod(a, r)
    return remainder, b - quotient * k


def maximum_matching(items, target):
    counts = Counter(residue(point, target) for point in items)
    size = 0
    for (a, b), count in counts.items():
        opposite = residue((-a, -b), target)
        if (a, b) < opposite:
            size += min(count, counts[opposite])
        elif (a, b) == opposite:
            size += count // 2
    return size


def literal_maximum(items, target):
    """Exhaust subsets directly on small controls."""
    r, k = target
    edges = [set() for _ in items]
    for i, j in combinations(range(len(items)), 2):
        a = items[i][0] + items[j][0]
        b = items[i][1] + items[j][1]
        if a % r == 0 and b == (a // r) * k:
            edges[i].add(j)
            edges[j].add(i)

    @lru_cache(None)
    def best(mask):
        if not mask:
            return 0
        first = (mask & -mask).bit_length() - 1
        rest = mask ^ (1 << first)
        result = best(rest)
        for j in edges[first]:
            if rest & (1 << j):
                result = max(result, 1 + best(rest ^ (1 << j)))
        return result

    return best((1 << len(items)) - 1)


def verify_family(n, q):
    points, alternating = labels(n, q)
    require(len(points - alternating) == n and len(alternating) == q, "label counts")
    require(distinct_rays(points), "irrational ratios")
    require(all(r > 0 and k >= 0 for r, k in points), "positivity")
    require(all(r % 2 == k % 2 == 0 for r, k in alternating), "integral half-labels")
    low = {i for r, i in points if r == 1}
    last = max(low)
    for target in points:
        items = signed_labels(points, alternating, target)
        maximum = maximum_matching(items, target)
        require(maximum >= q, f"literal quotient test failed at {n}, {q}, {target}")
        r, k = target
        twice_slope = 2 * k // r
        low_pairs = sum(1 for i in low if 2 * i < twice_slope and twice_slope - i in low)
        if r == 1 and min(k, last - k) < q:
            endpoint = 0 if 2 * k < last else last
            depth = abs(k - endpoint)
            centers = {j // 2 for _, j in alternating}
            common = {k + j for j in centers} & {endpoint + j for j in centers}
            require(len(common) == q - depth, "endpoint overlap")
            require(all((2, b) in points for b in common), "endpoint positive partners")
            require(low_pairs >= depth, "endpoint first-row pairs")
        else:
            require(low_pairs >= q, "interior first-row pairs")

    # At the left endpoint all matches must use a negative half-label.
    endpoint = (1, 0)
    before = maximum_matching(signed_labels(points, alternating, endpoint), endpoint)
    require(before == q, "left endpoint saturation")
    left = min(k // 2 for _, k in alternating)
    damaged = points - {(2, left)}
    after = maximum_matching(signed_labels(damaged, alternating, endpoint), endpoint)
    require(after == q - 1, "deleted endpoint partner")
    require(not distinct_rays(points | {(1, left)}), "restored parallel label")
    return len(points)


def main():
    synthetic = [(1, 2), (2, 2), (3, 2), (-1, -2), (0, 0), (2, 0), (3, 0)]
    for target in [(1, 0), (2, 0), (2, 2), (3, 1)]:
        for size in range(len(synthetic) + 1):
            for items in combinations(synthetic, size):
                require(maximum_matching(items, target) == literal_maximum(items, target),
                        "quotient and literal maximum disagree")
    # The CGG q=1 example, in coordinates for the two independent numbers a,b.
    original = {(1, 0), (1, 1), (1, 2), (-1, 1), (0, 2)}
    for target in original:
        # Change coordinates to ensure a positive first component for divmod.
        def transform(point):
            a, b = point
            return a + 2 * b, b

        new_target = transform(target)
        items = [transform(point) for point in signed_labels(original, {(0, 2)}, target)]
        require(maximum_matching(items, new_target) == literal_maximum(items, new_target) >= 1,
                "published q=1 control")

    parameters = [(11 * q + 4 + extra, q) for q in range(1, 17) for extra in range(6)]
    parameters.extend([(83, 1), (128, 7), (257, 23), (358, 32)])
    targets = sum(verify_family(n, q) for n, q in parameters)
    print(f"PASS: {len(parameters)} families, {targets} target matchings, "
          "endpoint deletions and parallel-ray controls, 512 literal subset tests "
          "and the published q=1 example.")


if __name__ == "__main__":
    main()
