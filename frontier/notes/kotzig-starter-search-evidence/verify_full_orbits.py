"""Check the two-full-orbit obstruction for cyclic starters of order 69."""

from itertools import combinations
from math import gcd


MODULUS = 69
HALF = (MODULUS - 1) // 2
MULTIPLIERS = tuple(pow(4, j, MODULUS) for j in range(11))
UNIVERSE = set(range(1, MODULUS)) | set(range(MODULUS + 1, MODULUS + HALF + 1))


def orbit(x, y):
    return tuple(sorted(tuple(sorted((h * x % MODULUS, h * y % MODULUS)))
                        for h in MULTIPLIERS))


def columns(edge):
    x, y = edge
    gap = abs(y - x)
    return x, y, MODULUS + min(gap, MODULUS - gap)


def covered(block):
    return {column for edge in block for column in columns(edge)}


def has_cover(remaining, rows):
    if not remaining:
        return True
    options = {column: [] for column in remaining}
    for row in rows:
        if row <= remaining:
            for column in row:
                options[column].append(row)
    choices = min(options.values(), key=len)
    return any(has_cover(remaining - row, rows) for row in choices)


def verify():
    row = frozenset((1, 2, 3))
    if not has_cover(set(row), [row]) or has_cover(set(row) | {4}, [row]):
        raise ValueError("exact-cover controls failed")

    edges = combinations(range(1, MODULUS), 2)
    blocks = sorted(b for b in {orbit(x, y) for x, y in edges}
                    if len(covered(b)) == 3 * len(MULTIPLIERS))
    labels = {block: i for i, block in enumerate(blocks)}
    actions = []
    for unit in range(1, MODULUS):
        if gcd(unit, MODULUS) == 1:
            actions.append([labels[orbit(unit * b[0][0], unit * b[0][1])]
                            for b in blocks])
    masks = [covered(block) for block in blocks]
    representatives = set()
    for i, j in combinations(range(len(blocks)), 2):
        if masks[i].isdisjoint(masks[j]):
            representatives.add(min(tuple(sorted((a[i], a[j]))) for a in actions))

    with_alternative = 0
    for i, j in representatives:
        remaining = UNIVERSE - masks[i] - masks[j]
        edges = combinations(sorted(x for x in remaining if x < MODULUS), 2)
        rows = {edge: frozenset(columns(edge)) for edge in edges
                if set(columns(edge)) <= remaining}
        # Both full orbits are invariant under multiplication by 4. One
        # representative per orbit of possible difference-23 edges suffices.
        alternatives = [edge for edge in rows if columns(edge)[2] == MODULUS + 23
                        and edge != (23, 46) and edge == orbit(*edge)[0]]
        with_alternative += bool(alternatives)
        for edge in alternatives:
            if has_cover(remaining - rows[edge], rows.values()):
                raise ValueError(f"unexpected completion from {i}, {j}, {edge}")

    patterned = [(x, MODULUS - x) for x in range(1, HALF + 1)]
    if covered(patterned) != UNIVERSE or (23, 46) not in patterned:
        raise ValueError("patterned starter control failed")
    counts = len(blocks), len(representatives), with_alternative
    if counts != (159, 779, 330):
        raise ValueError(f"unexpected orbit counts {counts}")
    print("159 edge orbits, 779 pair classes, 330 with an alternative")
    print("Every completion contains {23,46}; shift 23 closes a 4-cycle.")


if __name__ == "__main__":
    verify()
