"""Small exact direct-enumeration checks for the block-input slice claim."""
from collections import defaultdict
from itertools import product
from math import comb


def weights(blocks):
    return [prod(f[sum(x[j] for j in block)] for block, f in blocks)
            for x in VECTORS]


def prod(values):
    result = 1
    for value in values:
        result *= value
    return result


def rank_slices(rows, target, vectors=None):
    vectors = VECTORS if vectors is None else vectors
    table = defaultdict(lambda: [0] * 5)
    for choices in product(range(len(vectors)), repeat=4):
        mass = prod(rows[r][i] for r, i in enumerate(choices))
        totals = tuple(sum(vectors[i][j] for i in choices) for j in range(len(vectors[0])))
        table[totals[:target] + totals[target+1:]][totals[target]] += mass
    tested = 0
    for rank in table.values():
        supported = [k for k, value in enumerate(rank) if value]
        if not supported:
            continue
        if supported != list(range(supported[0], supported[-1]+1)):
            raise RuntimeError(("support gap", rank))
        for k in range(1, 4):
            if (rank[k]**2 * comb(4, k-1) * comb(4, k+1)
                    < rank[k-1] * rank[k+1] * comb(4, k)**2):
                raise RuntimeError(("ULC failure", rank, k))
            tested += 1
    return tested


def channel(row, matrices):
    return [sum(row[i] * prod(matrices[j][a][b] for j, (a, b)
                             in enumerate(zip(x, y)))
                for i, x in enumerate(VECTORS))
            for y in VECTORS]


def noise(row):
    return [sum(row[i] * 3**sum(a == b for a, b in zip(x, y))
                for i, x in enumerate(VECTORS))
            for y in VECTORS]


def branching_case():
    leaves = list(product(range(2), repeat=4))
    transitions = (((4, 0), (1, 3)), ((1, 3), (4, 0)),
                   ((3, 1), (1, 3)), ((0, 4), (3, 1)))
    profiles = ((1, 3, 2), (2, 4, 1), (1, 2, 1), (1, 2, 0))
    rows = [[sum(f[a+b] * prod(transitions[j][(a, b)[j//2]][y[j]]
                               for j in range(4))
                 for a, b in product(range(2), repeat=2))
             for y in leaves] for f in profiles]
    return sum(rank_slices(rows, j, leaves) for j in range(4))


def stable_root_case():
    leaves = list(product(range(2), repeat=4))
    root_at = (0, 0, 1, 2)
    transitions = (((4, 0), (1, 3)), ((1, 3), (4, 0)),
                   ((3, 1), (1, 3)), ((0, 4), (3, 1)))
    # A positive linear root generating polynomial is real stable.
    profiles = ((1, 3, 2), (2, 4, 1), (1, 2, 1), (1, 2, 5))
    rows = [[sum(f[a] * prod(transitions[j][int(root_at[j] == a)][y[j]]
                             for j in range(4))
                 for a in range(3)) for y in leaves] for f in profiles]
    return sum(rank_slices(rows, j, leaves) for j in range(4))


VECTORS = list(product(range(2), repeat=3))
CASE = (
    (((0, 1), (1, 3, 2)), ((2,), (0, 1))),
    (((1, 2), (0, 3, 1)), ((0,), (2, 1))),
    (((0, 1, 2), (1, 2, 2, 0)),),
    (((0, 2), (1, 3, 2)), ((1,), (1, 0))),
)
if __name__ == "__main__":
    rows = [weights(case) for case in CASE]
    channels = (((4, 0), (1, 3)), ((3, 1), (2, 2)),
                ((2, 2), (0, 4)), ((4, 0), (0, 4)))
    mixed = [channel(row, [channels[(r+2*j) % 4] for j in range(3)])
             for r, row in enumerate(rows)]
    checked = sum(rank_slices(r, j)
                  for r in (rows, list(map(noise, rows)), mixed, list(map(noise, mixed)))
                  for j in range(3))
    checked += branching_case() + stable_root_case()
    print(f"checked {checked} integer ULC comparisons on nonzero slices")
