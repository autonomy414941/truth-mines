"""Check integer inequalities excluding the balanced array in DistanceNine.lean."""

from itertools import permutations, product


def require(condition, message):
    if not condition:
        raise ValueError(message)


# Binary patterns are four-bit integers. Each tuple gives the multiplicities
# of 0000, 0001, ..., 1111 in that order.
MIXED = (0, 2, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2)
EVEN = (1, 1, 1, 2, 1, 2, 2, 0, 1, 2, 2, 0, 2, 0, 0, 3)
TRIPLE = (0, 2, 2, 1, 2, 1, 1, 1, 1, 2, 2, 0, 2, 0, 0, 3)
BITS = (1, 2, 4, 8)
PATTERNS = range(16)
HALVES = [[p for p in PATTERNS if bool(p & bit) == value]
          for bit in BITS for value in (False, True)]


def binary_tables():
    """Split the counts for two bits twice, maintaining pairwise balance."""
    tables = {(5, 5, 5, 5)}
    for old_bits in ((1, 2), (1, 2, 4)):
        larger = set()
        for counts in tables:
            for low in product(*(range(n + 1) for n in counts)):
                if sum(low) != 10:
                    continue
                if all(sum(n for i, n in enumerate(low) if i & bit) == 5 for bit in old_bits):
                    high = tuple(a - b for a, b in zip(counts, low))
                    larger.add(low + high)
        tables = larger
    return tables


def reorder(perm):
    return [sum(new for old, new in zip(BITS, perm) if p & old) for p in PATTERNS]


def orbit(counts):
    for perm in permutations(BITS):
        order = reorder(perm)
        for flip in PATTERNS:
            yield tuple(counts[p ^ flip] for p in order)


def columns(counts):
    """Enumerate all ternary columns modulo permutations of rows within patterns."""
    blocks = {6: [], 7: [], 8: []}
    for block in product(*(range(n + 1) for n in counts)):
        size = sum(block)
        if size in blocks and all(sum(block[p] for p in half) in (3, 4) for half in HALVES):
            blocks[size].append(block)
    # The three sizes sum to 20 and each lies between 6 and 8.
    for size in (6, 7):
        last = set(blocks[20 - 6 - size])
        for a in blocks[6]:
            for b in blocks[size]:
                if size == 6 and b < a:
                    continue
                c = tuple(n - x - y for n, x, y in zip(counts, a, b))
                if c in last and (size == 6 or b <= c):
                    yield a, b, c


def weights(seeds, fix_high=False):
    """Expand coefficients under bit permutations, optionally fixing bit 8."""
    result = {}
    for perm in permutations(BITS):
        if fix_high and perm[-1] != 8:
            continue
        order = reorder(perm)
        for (i, j), coefficient in seeds.items():
            pair = tuple(sorted((order[i], order[j])))
            require(result.setdefault(pair, coefficient) == coefficient, "inconsistent weights")
    return result


# Each entry weights the number of agreeing unordered row pairs with the
# indicated binary patterns. These four lists are the inequality certificate.
SINGLE = weights({
    (1, 3): -1, (3, 4): -1, (3, 5): -1, (3, 7): -1, (1, 8): 2, (7, 8): 2,
    (8, 8): 4, (1, 9): 1, (2, 9): 1, (7, 9): 1, (8, 9): 2, (9, 10): 1,
    (1, 15): -1, (7, 15): -1, (8, 15): -2, (9, 15): -1, (15, 15): 1,
}, fix_high=True)
TOTAL = weights({
    (1, 1): 1, (1, 2): 1, (1, 7): -1, (7, 8): -1,
    (7, 11): 1, (1, 15): -3, (7, 15): 3, (15, 15): 9,
})
EVEN_BOUND = weights({
    (0, 1): 1, (1, 2): 2, (0, 3): 1, (3, 3): 2,
    (3, 4): -1, (3, 5): 1, (1, 15): -3, (15, 15): 1,
})
TRIPLE_BOUND = weights({(7, 15): 1, (15, 15): 1}, fix_high=True)


def pairs(block, i, j):
    if i == j:
        return block[i] * (block[i] - 1) // 2
    return block[i] * block[j]


def inequality(counts, cols, coeff):
    """Return a lower bound and the linear form to which it applies.

    A pair with a shared bit has distance 9, hence agrees in 1 + binary
    distance ternary coordinates. Keep complementary pairs as variables.
    """
    def value(column):
        return sum(w * sum(pairs(b, i, j) for b in column) for (i, j), w in coeff.items())

    minimum = min(map(value, cols))
    known = 0
    unknown = {}
    for (i, j), w in coeff.items():
        if (i ^ j) == 15:
            unknown[i, j] = w
        else:
            known += w * pairs(counts, i, j) * (1 + (i ^ j).bit_count())
    return 10 * minimum - known, unknown


def verify():
    tables = binary_tables()
    representatives = (MIXED, EVEN, TRIPLE)
    require(tables == set().union(*(set(orbit(c)) for c in representatives)), "binary cover")
    print(f"{len(tables)} binary tables covered")
    for counts, coeff in ((EVEN, EVEN_BOUND), (TRIPLE, TRIPLE_BOUND)):
        cols = list(columns(counts))
        bound, variables = inequality(counts, cols, coeff)
        require(not variables and bound > 0, "missing contradiction")
        print(f"{len(cols)} columns, impossible inequality 0 >= {bound}")

    cols = list(columns(MIXED))
    lower, single = inequality(MIXED, cols, SINGLE)
    neg_upper, total = inequality(MIXED, cols, TOTAL)
    require(single == {(7, 8): 2}, "wrong single pair")
    # Apply the single bound after permuting the distinguished bit to each
    # position. This needs symmetry of the multiplicities only.
    require(all(tuple(MIXED[i] for i in reorder(p)) == MIXED for p in permutations(BITS)),
            "binary multiplicities lack the required symmetry")
    require(total == {tuple(sorted((b, 15 ^ b))): -1 for b in BITS}, "wrong sum")
    each = (lower + 1) // 2
    require(len(total) * each > -neg_upper, "no integer contradiction")
    print(f"{len(cols)} columns, twice each count >= {lower}, sum <= {-neg_upper}")
    print("No balanced array exists.")


if __name__ == "__main__":
    verify()
