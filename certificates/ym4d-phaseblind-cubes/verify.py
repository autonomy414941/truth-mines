#!/usr/bin/env python3
"""Exact open-box hard-core partition signs.

The integer DP is a replay of the certificate's vertex elimination,
not a table of unverified graph values. It uses only Python integers.
"""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys


def cube_graph(box, k):
    """Same coordinates and boundary-cell predicate as OpenCubeGraph.lean."""
    incidence = defaultdict(list)
    count = 0
    for omit in range(4):
        directions = tuple(i for i in range(4) if i != omit)
        for x in product(*(range(box[d] + int(d == omit)) for d in range(4))):
            cells = set()
            for face in combinations(directions, k):
                other = tuple(i for i in directions if i not in face)
                for side in product((0, 1), repeat=len(other)):
                    y = list(x)
                    for d, t in zip(other, side):
                        y[d] += t
                    cells.add((tuple(y), face))
            if len(cells) != {1: 12, 2: 6}[k]:
                raise ValueError("wrong boundary-cell count")
            for cell in cells:
                incidence[cell].append(count)
            count += 1
    adj = [0] * count
    for touches in incidence.values():
        m = sum(1 << i for i in touches)
        for i in touches:
            adj[i] |= m ^ (1 << i)
    if any((adj[i] >> i) & 1 for i in range(count)):
        raise ValueError("self-loop")
    return adj


def exact_integer_partition(adj, p, q):
    """Return q^n Xi(-p/q).

    At stage i a key is the mask of later vertices adjacent to an
    occupied earlier vertex. Its weight is the sum over all independent
    choices in the first i vertices with exactly that key, of
    (-p)^number_occupied * q^number_unoccupied. Skip multiplies by
    q and drops the first bit; occupancy, allowed only if that bit is
    clear, multiplies by -p and marks all future neighbours.
    """
    remaining = set(range(len(adj)))
    frontier = done = 0
    order = []
    while remaining:
        v = min(remaining, key=lambda i: (
            0 if not frontier or (frontier >> i) & 1 else 1,
            (adj[i] & ~frontier & ~done).bit_count(), i))
        order.append(v)
        remaining.remove(v)
        done |= 1 << v
        frontier = (frontier | adj[v]) & ~done
    pos = {v: i for i, v in enumerate(order)}
    states = {0: 1}
    for i, v in enumerate(order):
        mask = sum(1 << pos[t] for t in range(len(adj))
                   if (adj[v] >> t) & 1) >> (i + 1)
        nxt = {}
        for key, weight in states.items():
            t = key >> 1
            nxt[t] = nxt.get(t, 0) + q * weight
            if not (key & 1) and p:
                t2 = t | mask
                nxt[t2] = nxt.get(t2, 0) - p * weight
        states = nxt
    if list(states) != [0]:
        raise ValueError("bad terminal elimination state")
    return states[0]


def brute(adj, p, q):
    n = len(adj)
    return sum((-p)**S.bit_count() * q**(n-S.bit_count())
               for S in range(1 << n)
               if not any((S >> i) & 1 and adj[i] & S for i in range(n)))


def check_small_graphs():
    """Every labelled simple graph on four vertices, three signed weights."""
    edges = list(combinations(range(4), 2))
    for bits in range(1 << len(edges)):
        adj = [0]*4
        for i, (a, b) in enumerate(edges):
            if (bits >> i) & 1:
                adj[a] |= 1 << b
                adj[b] |= 1 << a
        for p, q in [(0, 1), (1, 3), (2, 1)]:
            if exact_integer_partition(adj, p, q) != brute(adj, p, q):
                raise ValueError("small graph replay differs from subset sum")


def verify(path):
    spec = json.loads(Path(path).read_text(encoding="utf-8"))
    if set(spec) != {"box", "cell_dimension", "p", "q", "vertices", "integer_sha256"}:
        raise ValueError("unexpected certificate schema")
    box, k, p, q, n = (spec[k] for k in
                       ("box", "cell_dimension", "p", "q", "vertices"))
    if (not isinstance(box, list) or len(box) != 4 or
            any(type(d) is not int or not 1 <= d <= 12 for d in box) or
            any(type(a) is not int for a in (k, p, q, n)) or
            k not in (1, 2) or not 0 <= p < q or n > 536):
        raise ValueError("invalid finite open-box parameters")
    check_small_graphs()
    adj = cube_graph(tuple(box), k)
    if len(adj) != n:
        raise ValueError("open-box vertex count mismatch")
    value = exact_integer_partition(adj, p, q)
    if value >= 0:
        raise ValueError("integer partition is not negative")
    digest = sha256(str(value).encode("ascii")).hexdigest()
    if digest != spec["integer_sha256"]:
        raise ValueError("exact signed integer digest mismatch")
    print(f"CERTIFIED: {n} open cubes, cell dimension {k}, Xi(-{p}/{q}) < 0; "
          f"numerator SHA256 {digest}")


if __name__ == "__main__":
    try:
        if len(sys.argv) != 2:
            raise ValueError("expected one pinned JSON input")
        verify(sys.argv[1])
    except (OSError, ValueError, TypeError) as exc:
        print(f"FAILED: {exc}", file=sys.stderr)
        raise SystemExit(1)
