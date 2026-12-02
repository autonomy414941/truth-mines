"""Find an alternate Hamiltonian cycle using a chord matching outside an interval."""

import argparse
from functools import cache
from itertools import pairwise

from verify_exchanges import FixedCycle


def interval_matching(chord_neighbours):
    """Return an interval and a perfect chord matching on its complement, or None."""
    n = len(chord_neighbours)
    full = (1 << n) - 1

    @cache
    def match(vertices):
        if not vertices:
            return ()
        v = (vertices & -vertices).bit_length() - 1
        rest = vertices ^ (1 << v)
        for w in chord_neighbours[v]:
            if rest & (1 << w):
                tail = match(rest ^ (1 << w))
                if tail is not None:
                    return ((v, w),) + tail
        return None

    for size in range(n % 2, n - 3, 2):
        for start in range(n if size else 1):
            interval = tuple((start + offset) % n for offset in range(size))
            removed = sum(1 << v for v in interval)
            matching = match(full ^ removed)
            if matching is not None:
                return interval, matching
    return None


def alternate_cycle(n, interval, matching):
    start = (interval[-1] + 1) % n if interval else 0
    original = tuple((start + offset) % n for offset in range(n - len(interval)))
    path_edges = list(pairwise(original))
    neighbours = [[] for _ in range(n)]
    for u, v in path_edges + list(matching):
        neighbours[u].append(v)
        neighbours[v].append(u)
    end = original[-1]
    remaining = sum(1 << v for v in original[1:])

    def visit(path, unused):
        if not unused:
            return path if path != original else None
        for v in neighbours[path[-1]]:
            bit = 1 << v
            if unused & bit and (v != end or unused == bit):
                result = visit(path + (v,), unused ^ bit)
                if result is not None:
                    return result
        return None

    path = visit((start,), remaining)
    if path is None:
        raise ValueError("no alternate path for the given interval and matching")
    return path + interval


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("chords", type=int, nargs="+")
    args = parser.parse_args()
    if args.order < 5:
        parser.error("the order must be at least five")
    fixed = FixedCycle(args.order)
    if len(set(args.chords)) != len(args.chords) or any(
        not 1 <= chord < len(fixed.chords) for chord in args.chords
    ):
        parser.error("invalid or duplicate chord ID")
    neighbours = [[] for _ in fixed.vertices]
    for chord in args.chords:
        u, v = fixed.chords[chord]
        neighbours[u].append(v)
        neighbours[v].append(u)
    if any(len(adjacent) != 2 for adjacent in neighbours):
        parser.error("each vertex must have two incident chords")

    result = interval_matching(neighbours)
    if result is None:
        print("No interval with a perfect chord matching outside it")
        return 1
    interval, matching = result
    print("Interval:", *interval)
    print("Matching:", *matching)
    print("Alternate cycle:", *alternate_cycle(args.order, interval, matching))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
