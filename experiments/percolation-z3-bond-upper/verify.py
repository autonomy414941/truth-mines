#!/usr/bin/env python3
"""Exact domination test for three-vertex cells in the triangular lattice."""

import argparse
from collections import defaultdict, deque
from fractions import Fraction
import sys


VILLAGES = (15, 240, 3840)
ALL = 4095


def bernoulli_weights(a, d, trials):
    return [a**k * (d - a)**(trials - k) for k in range(trials + 1)]


def ordinary(a, d):
    """Count boundary partitions with denominator d**18."""
    core = bernoulli_weights(a * a, d * d, 3)
    leaf = bernoulli_weights(a, d, 12)
    patterns = [(VILLAGES, core[0])]
    for isolated in VILLAGES:
        patterns.append(((isolated, ALL ^ isolated), core[1]))
    patterns.append(((ALL,), 3 * core[2] + core[3]))
    counts = defaultdict(int)
    for groups, weight in patterns:
        for leaves in range(ALL + 1):
            partition = tuple(sorted(
                group & leaves for group in groups if (group & leaves).bit_count() >= 2
            ))
            counts[partition] += weight * leaf[leaves.bit_count()]
    return counts


def spare_counts(a, d, walk):
    """Count the reached prefixes of a spare walk with denominator d**6."""
    p_num, p_den = a * a, d * d
    counts = {}
    mask = 0
    for k, vertex in enumerate(walk):
        counts[mask] = p_num**k * (p_den - p_num) * p_den**(2 - k)
        mask |= 1 << vertex
    counts[mask] = p_num**3
    return counts


def augmented(a, d):
    """Count partitions at the first entry, with denominator d**52."""
    counts = {state: count * d**34 for state, count in ordinary(a, d).items()}
    plus = spare_counts(a, d, (2, 0, 1))
    minus = spare_counts(a, d, (1, 0, 2))
    bonus_counts = defaultdict(int)
    for x, nx in plus.items():
        for y, ny in minus.items():
            levels = tuple(((x >> i) & 1) + ((y >> i) & 1) for i in range(3))
            bonus_counts[levels] += nx * ny * a**4 * d**2

    for middle, end in ((1, 2), (2, 1)):
        for mask, weight in spare_counts(a, d, (0, middle, end)).items():
            levels = tuple((mask >> i) & 1 for i in range(3))
            bonus_counts[levels] += weight * a**4 * (d**2 - a**2) * d**6

    def leaf_weights(trials, copies):
        closed = (d - a)**copies * d**(3 - copies)
        return bernoulli_weights(d**3 - closed, d**3, trials)

    weights = [[leaf_weights(trials, copies) for copies in (1, 2, 3)]
               for trials in (3, 4, 4)]
    del bonus_counts[0, 0, 0]
    for other_leaves in range(1 << 11):
        group = (other_leaves << 1) | 1
        state = (group,) if other_leaves else ()
        k0 = (group & 14).bit_count()
        k1 = (group & 240).bit_count()
        k2 = (group & 3840).bit_count()
        baseline = weights[0][0][k0] * weights[1][0][k1] * weights[2][0][k2]
        for (i, j, k), weight in bonus_counts.items():
            boosted = weights[0][i][k0] * weights[1][j][k1] * weights[2][k][k2]
            counts[state] += a * weight * (boosted - baseline)
    return counts


def refinements(state):
    """Local splits that generate the refinement order on the support."""
    for i, group in enumerate(state):
        others = state[:i] + state[i + 1:]
        bits = group
        while bits:
            bit = bits & -bits
            bits -= bit
            remainder = group ^ bit
            parts = (remainder,) if remainder.bit_count() >= 2 else ()
            yield tuple(sorted(others + parts))
        for village in VILLAGES:
            left = group & village
            right = group ^ left
            if left.bit_count() >= 2 and right.bit_count() >= 2:
                yield tuple(sorted(others + (left, right)))


class Flow:
    def __init__(self, size):
        self.arcs = [[] for _ in range(size)]

    def connect(self, u, v, capacity):
        self.arcs[u].append([v, capacity, len(self.arcs[v])])
        self.arcs[v].append([u, 0, len(self.arcs[u]) - 1])

    def route(self, source, sink, demand):
        arcs = self.arcs
        while demand:
            levels = [-1] * len(arcs)
            levels[source] = 0
            queue = deque([source])
            while queue:
                u = queue.popleft()
                for v, capacity, _ in arcs[u]:
                    if capacity and levels[v] == -1:
                        levels[v] = levels[u] + 1
                        queue.append(v)
            if levels[sink] == -1:
                return demand, sum(level >= 0 for level in levels) - 1
            cursor = [0] * len(arcs)

            def send(u, amount):
                if u == sink:
                    return amount
                while cursor[u] < len(arcs[u]):
                    edge = arcs[u][cursor[u]]
                    v, capacity, reverse = edge
                    if capacity and levels[v] == levels[u] + 1:
                        sent = send(v, min(amount, capacity))
                        if sent:
                            edge[1] -= sent
                            arcs[v][reverse][1] += sent
                            return sent
                    cursor[u] += 1
                return 0

            while demand:
                sent = send(source, demand)
                if not sent:
                    break
                demand -= sent
        return 0, 0


def compare(a, b, d):
    supply = ordinary(b, d)
    capacity = augmented(a, d)
    total = d**52
    if (supply.keys() != capacity.keys() or sum(supply.values()) * d**34 != total
            or sum(capacity.values()) != total or min(capacity.values()) <= 0):
        raise ValueError("inconsistent partition counts")
    index = {state: i for i, state in enumerate(supply)}
    source, sink = len(index), len(index) + 1
    flow = Flow(sink + 1)
    demand = 0
    for state, i in index.items():
        diff = supply[state] * d**34 - capacity[state]
        if diff > 0:
            demand += diff
            flow.connect(source, i, diff)
        elif diff < 0:
            flow.connect(i, sink, -diff)
        for finer in sorted(set(refinements(state))):
            flow.connect(index[finer], i, total)
    remaining, cut_size = flow.route(source, sink, demand)
    return len(index), remaining, cut_size, total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, help="numerator of the cubic half-edge probability")
    parser.add_argument("b", type=int, help="numerator of the triangular half-edge probability")
    parser.add_argument("d", type=int, help="common denominator")
    args = parser.parse_args()
    a, b, d = args.a, args.b, args.d
    if not 0 < a < b < d:
        parser.error("need 0 < a < b < d")

    def threshold_polynomial(n):
        return n**6 - 3 * n**2 * d**4 + d**6

    if threshold_polynomial(b) >= 0:
        parser.error("triangular bond probability must be strictly supercritical")
    if threshold_polynomial(a) <= 0:
        parser.error("cubic probability must be strictly below the triangular threshold")
    sys.setrecursionlimit(30000)
    size, remaining, cut_size, total = compare(a, b, d)
    if remaining:
        print(f"REFUTED: an up-set with {cut_size} states has deficit {Fraction(remaining, total)}")
        return 1
    print(f"CERTIFIED: {size} states, p_c <= {Fraction(a * a, d * d)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
