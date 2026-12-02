"""Check the reverse charges on finite rotation chains with distinct partners."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations
import json
from pathlib import Path


def histories(events):
    ranks, cones, first = [], [], []
    degree = Counter()
    past = {}
    for group in events:
        cone = group.union(*(past.get(person, set()) for person in group))
        cones.append(len(cone) // 2)
        first.append({person for person in group if not degree[person]})
        degree.update(group)
        ranks.append({person: degree[person] for person in group})
        for person in group:
            past[person] = cone
    return ranks, cones, first, degree


def exercise(n, exchanges, h, counts):
    wives = list(range(n, 2 * n))
    edges = set(enumerate(wives))
    events, after = [], []
    for cycle in exchanges:
        before = [wives[i] for i in cycle]
        for i, wife in zip(cycle, before[1:] + before[:1]):
            assert (i, wife) not in edges
            wives[i] = wife
            edges.add((i, wife))
        events.append(set(cycle) | set(before))
        couples = {i: wives[i] for i in cycle}
        after.append(couples | {v: k for k, v in couples.items()})

    ranks, support, first, degree = histories(events)
    reverse, sizes, _, _ = histories(events[::-1])
    reverse, sizes = reverse[::-1], sizes[::-1]
    for i, event in enumerate(events):
        for v in event:
            assert reverse[i][v] == degree[v] + 1 - ranks[i][v]
            assert sizes[i] >= reverse[i][v] + 1
    blocks = defaultdict(list)
    for b, event in enumerate(events):
        if support[b] == 3 and len(first[b]) == 2:
            old = event - first[b]
            predecessor, = [i for i in range(b) if old & events[i]]
            assert len(events[predecessor]) == 4 and first[predecessor] == events[predecessor]
            blocks[predecessor].append(b)

    def reserve(i, person):
        r = reverse[i][person]
        return max(0, sizes[i] - max(6, r + 1)) * h[r] / (2 if r == 1 else 1)

    spent = set()
    for a, bs in blocks.items():
        assert 1 <= len(bs) <= 2
        for men in (True, False):
            def in_sex(person):
                return (person < n) == men
            T = max(degree[v] for v in events[a] if in_sex(v))
            C, b, x = min((degree[v], i, v) for i in bs for v in first[i] if in_sex(v))
            y = after[b][x]
            u = degree[y]
            entries = [(a, y), (b, x)]
            assert y in events[a] and not in_sex(y)
            assert ranks[b][y] == 2 and sizes[a] >= T + 1
            if C == 1:
                assert u == 2
            else:
                next_x = next(i for i in range(b + 1, len(events)) if x in events[i])
                next_y = next(i for i in range(b + 1, len(events)) if y in events[i])
                assert next_x == next_y and ranks[next_y][y] == 3
                entries.append((next_x, x))
            assert not spent.intersection(entries)
            spent.update(entries)
            actual = sum(reserve(i, v) for i, v in entries)
            if T >= 3:
                child = h[C] / (2 if C == 1 else 1)
                prev = max(1, C - 1)
                prev_weight = h[prev] / (2 if prev == 1 else 1)
                guaranteed = min(
                    max(0, T + 1 - max(6, t + 1)) * h[t]
                    + max(0, t - max(6, C + 1)) * child
                    + max(0, t - 1 - max(6, prev + 1)) * prev_weight
                    for t in range(2, T + 1)
                )
                assert actual >= guaranteed
                counts["positive fees"] += guaranteed > 0
            counts["selected exceptional people"] += 1
    counts["chains"] += 1


def enumerate_chains(n):
    cycles = [(part[0], *tail) for length in range(2, n + 1)
              for part in combinations(range(n), length) for tail in permutations(part[1:])]

    def extend(wives, seen, chain):
        yield chain
        for cycle in cycles:
            new = tuple((man, wives[cycle[(i + 1) % len(cycle)]]) for i, man in enumerate(cycle))
            if any(pair in seen for pair in new):
                continue
            updated = list(wives)
            for man, woman in new:
                updated[man] = woman
            yield from extend(updated, seen.union(new), chain + [cycle])

    yield from extend(tuple(range(n)), set(enumerate(range(n))), [])


def main():
    if not __debug__:
        raise RuntimeError("run with Python assertions enabled")
    data = json.loads(Path(__file__).with_name("weights.json").read_text())
    h = [Fraction(0), *map(Fraction, data["h"])]
    counts = Counter()
    for n in (2, 3, 4):
        for chain in enumerate_chains(n):
            exercise(n, chain, h, counts)
    assert counts["positive fees"] == 0
    for n in (9, 15, 25):
        star = [(0, i) for i in range(1, n)]
        exercise(n, star, h, counts)
        exercise(n, star[::-1], h, counts)
    assert counts["positive fees"] > 0
    print(dict(counts))


if __name__ == "__main__":
    main()
