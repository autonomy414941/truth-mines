"""Finite pebbling tables for the single eight-vertex factor."""
from functools import cache
from itertools import product
from math import prod

EDGES = ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0),
         (2, 5), (2, 7), (3, 6), (4, 6), (4, 7), (6, 7))
ADJ = tuple(tuple(j for j in range(8) if (i, j) in EDGES or (j, i) in EDGES)
            for i in range(8))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def distances(adj, root):
    out = [len(adj)] * len(adj)
    out[root] = 0
    queue = [root]
    for i in queue:
        for j in adj[i]:
            if out[j] == len(adj):
                out[j] = out[i] + 1
                queue.append(j)
    return tuple(out)


DIST = tuple(distances(ADJ, i) for i in range(8))
COST = tuple(tuple(1 << d for d in row) for row in DIST)


@cache
def factor(root):
    """Explore the losing downset, retaining its corners and minimal winners."""
    @cache
    def wins(x):
        if x[root]:
            return True
        for i, n in enumerate(x):
            if n >= 2:
                for j in ADJ[i]:
                    y = list(x)
                    y[i] -= 2
                    y[j] += 1
                    if wins(tuple(y)):
                        return True
        return False

    queue = [(0,) * 8]
    seen = set(queue)
    corners, boundary = [], set()
    for x in queue:
        maximal = True
        for i in range(8):
            y = list(x)
            y[i] += 1
            z = tuple(y)
            if wins(z):
                boundary.add(z)
            else:
                maximal = False
                if z not in seen:
                    seen.add(z)
                    queue.append(z)
        if maximal:
            corners.append(x)
    require(max(map(sum, corners)) == 7, "factor threshold")
    minimal = []
    for x in boundary:
        if all(tuple(a - (j == i) for j, a in enumerate(x)) in seen
               for i, n in enumerate(x) if n):
            minimal.append(x)
    wins.cache_clear()
    return tuple(sorted(corners)), tuple(sorted(minimal))


def budget_orbits(root):
    fixed = [j for j in (3, 5, 7) if j != root]

    def representative(x):
        y = list(x)
        for j, n in zip(fixed, sorted(x[i] for i in fixed)):
            y[j] = n
        return tuple(y)

    return tuple(sorted({representative(x) for x in factor(root)[0]}))


class Residues:
    """Mixed-radix masks. Bit i represents the componentwise residue vector i."""
    def __init__(self, sizes):
        self.sizes = sizes
        self.strides = [prod(sizes[i + 1:]) for i in range(len(sizes))]
        count = prod(sizes)
        self.full = (1 << count) - 1
        # coordinate[j][a] selects all encoded tuples with coordinate j >= a.
        self.coordinate = []
        for d, stride in zip(sizes, self.strides):
            period = stride * d
            repeat = self.full // ((1 << period) - 1)
            self.coordinate.append(tuple((((1 << ((d - a) * stride)) - 1) << (a * stride)) * repeat
                                         for a in range(d)))

    def translation(self, b):
        if any(x >= d for x, d in zip(b, self.sizes)):
            return None
        mask = self.full
        for x, masks in zip(b, self.coordinate):
            mask &= masks[x]
        return sum(x * s for x, s in zip(b, self.strides)), mask


@cache
def bid_table(root, port):
    """Upper bounds for the net port pebbles needed, indexed by other mass and demand."""
    ids = [j for j in range(8) if j != port]
    sizes = [COST[root][j] for j in ids]
    space = Residues(sizes)
    mass_masks = [0] * (1 + sum(d - 1 for d in sizes))
    for i, y in enumerate(product(*(range(d) for d in sizes))):
        mass_masks[sum(y)] |= 1 << i
    moves = []
    for w in factor(root)[1]:
        shift = space.translation([w[j] for j in ids])
        if shift is not None:
            moves.append((w[port], *shift))
    limit = COST[root][port]
    capacity = [[-1] * (8 * limit + 1) for _ in range(9)]
    # previous[e] marks residues that can pack the preceding number of winners.
    previous = [space.full]
    # Eighty covers every line total used in this certificate.
    table = [[0] * 9 for _ in range(81)]
    for t in range(1, 9):
        masks = []
        for coins in range(t * limit + 1):
            accepted = 0
            for price, offset, allowed in moves:
                if price <= coins:
                    start = previous[min(coins - price, len(previous) - 1)]
                    accepted |= (start << offset) & allowed
            masks.append(accepted)
            bad = space.full ^ accepted
            largest = next((j for j in range(len(mass_masks) - 1, -1, -1)
                            if bad & mass_masks[j]), -1)
            capacity[t][coins] = largest
            # Peel off pure packets before testing the remaining stock.
            for packets in range(1, t):
                rem = capacity[t - packets][coins]
                if rem >= 0:
                    capacity[t][coins] = max(capacity[t][coins], packets * max(sizes) + rem)
        # capacity for fewer demands above their pure port price stays at -1.
        previous = masks
        for m, row in enumerate(table):
            row[t] = next(e for e, cap in enumerate(capacity[t]) if cap < m)
    # Each disjoint group of eight off-port pebbles can supply the port itself.
    for m in range(8, len(table)):
        for t in range(9):
            table[m][t] = min(table[m][t], table[m - 8][t] - 1)
    return tuple(map(tuple, table))


@cache
def residue_corners(root):
    sizes = COST[root]
    space = Residues(sizes)
    moves = [z for w in factor(root)[1] if (z := space.translation(w)) is not None]
    previous = space.full
    levels = []
    for _ in range(8):
        accepted = 0
        for offset, mask in moves:
            accepted |= (previous << offset) & mask
        bad = space.full ^ accepted
        maximal = bad
        for d, stride, masks in zip(sizes, space.strides, space.coordinate):
            if d > 1:
                maximal &= ~((bad & masks[1]) >> stride)
        corners = []
        while maximal:
            bit = maximal & -maximal
            i = bit.bit_length() - 1
            corners.append(tuple(i // s % d for s, d in zip(space.strides, sizes)))
            maximal ^= bit
        levels.append(tuple(corners))
        previous = accepted
        if not accepted:
            break
    return tuple(levels)


@cache
def native_price(root, h, prices):
    """Maximum price after extracting disjoint pure packets and residual winners."""
    require(all(p >= 0 for p in prices), "native price sign")
    packet = max(x * d for x, d in zip(prices, COST[root]))
    return max((h - j) * packet + max(sum(a * b for a, b in zip(prices, y)) for y in corners)
               for j, corners in enumerate(residue_corners(root)[:h + 1]))
