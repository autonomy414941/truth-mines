"""Exact order-37 orbit-block obstructions for two open SRG parameters."""

from itertools import combinations


PRIME = 37
GAPS = range(1, 19)
FULL = (1 << 18) - 1
# Any nonconstant integer vector gives valid Rayleigh tests after centering.
PROFILE = (10000, 9856, 9429, 8730, 7780, 6607, 5243, 3729, 2107, 424,
           -1270, -2928, -4502, -5946, -7220, -8285, -9112, -9677, -9964)


def gap(x):
    x %= PRIME
    return min(x, PRIME - x)


def diagonal_candidates(half_degree):
    profile = [PROFILE[gap(i)] for i in range(PRIME)]
    total = sum(profile)
    test = [PRIME * x - total for x in profile]
    correlation = [sum(x * test[(i - j) % PRIME] for i, x in enumerate(test))
                   for j in range(PRIME)]
    weights = [[0] + [2 * correlation[(a * j) % PRIME] for j in GAPS]
               for a in GAPS]
    bound = 3 * correlation[0]
    return {sum(1 << (j - 1) for j in subset)
            for subset in combinations(GAPS, half_degree)
            if all(sum(row[j] for j in subset) <= bound for row in weights)}


def partitions(candidates):
    for a, b in combinations(sorted(candidates), 2):
        c = FULL ^ a ^ b
        if a & b == 0 and c > b and c in candidates:
            yield a, b, c


def double_covers(candidates):
    for a in candidates:
        partners = sorted(b for b in candidates if b > a and (a & b).bit_count() == 3)
        for b, c in combinations(partners, 2):
            if (b & c).bit_count() != 3 or a & b & c or (a | b | c) != FULL:
                continue
            d = a ^ b ^ c
            if d > c and d in candidates:
                yield a, b, c, d


def connection(mask):
    return {j for j in range(1, PRIME) if mask & (1 << (gap(j) - 1))}


def required_profile(a, b):
    left, right = connection(a), connection(b)
    return [sum((j - i) % PRIME in right for i in left)
            - 3 * (int(j in left) + int(j in right)) for j in GAPS]


def realizes_profile(profile, size):
    # Positive multiplicity at gap one allows the normalization {0, 1}.
    if not profile[0] or sum(profile) != size * (size - 1) // 2:
        raise ValueError("expected a normalized off-diagonal search")
    left = profile.copy()
    left[0] -= 1
    points = [0, 1]

    def extend():
        if len(points) == size:
            return all(x == 0 for x in left)
        last_possible = PRIME - (size - len(points))
        for x in range(points[-1] + 1, last_possible + 1):
            used = []
            for y in points:
                j = gap(x - y) - 1
                if left[j] == 0:
                    break
                left[j] -= 1
                used.append(j)
            else:
                points.append(x)
                if extend():
                    return True
                points.pop()
            for j in used:
                left[j] += 1
        return False

    return extend()


def controls():
    block = (0, 1, 4, 8, 13, 15, 21, 23, 30)
    profile = [0] * 18
    for x, y in combinations(block, 2):
        profile[gap(x - y) - 1] += 1
    if not realizes_profile(profile, len(block)):
        raise ValueError("lost a realizable difference profile")
    if realizes_profile([3] + [0] * 17, 3):
        raise ValueError("three differences of gap one would form a triangle in a cycle")
    # Give each pair of rows its own three columns.
    rows = [0] * 4
    for j, (i, k) in enumerate(combinations(range(4), 2)):
        rows[i] |= 7 << (3 * j)
        rows[k] |= 7 << (3 * j)
    if list(double_covers(set(rows))) != [tuple(sorted(rows))]:
        raise ValueError("lost the planted double cover")
    if list(double_covers(set(rows[:3]))):
        raise ValueError("accepted an incomplete double cover")


def main():
    controls()
    small = diagonal_candidates(6)
    triples = list(partitions(small))
    if len(small) != 75 or len(triples) != 1:
        raise ValueError("unexpected three-orbit diagonal census")
    if any(realizes_profile(required_profile(a, b), 9)
           for a, b in combinations(triples[0], 2)):
        raise ValueError("found a candidate cross block")
    large = diagonal_candidates(9)
    if len(large) != 272 or list(double_covers(large)):
        raise ValueError("unexpected four-orbit diagonal census")
    print("111: 75 candidate diagonals, one partition, zero admissible cross blocks")
    print("148: 272 candidate diagonals, zero compatible quadruples")
    print("Positive and negative controls passed.")


if __name__ == "__main__":
    main()
