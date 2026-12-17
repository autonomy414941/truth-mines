import os
#!/usr/bin/env python3
"""Validate heuristic + SAT stack on graphs with known graceful status."""
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from graceful import heuristic, solve_sat, check_labeling


def path(n):
    return n, [(i, i + 1) for i in range(n - 1)]


def cycle(n):
    return n, [(i, (i + 1) % n) for i in range(n)]


def star(n):
    return n, [(0, i) for i in range(1, n)]


def complete(n):
    return n, [(i, j) for i in range(n) for j in range(i + 1, n)]


def caterpillar(spine, legs):
    edges = [(i, i + 1) for i in range(spine - 1)]
    nxt = spine
    for s in range(spine):
        for _ in range(legs[s % len(legs)]):
            edges.append((s, nxt))
            nxt += 1
    return nxt, edges


CASES = [
    # (name, (n, edges), expected_graceful)
    ('P12', path(12), True),
    ('star15', star(15), True),
    ('caterpillar', caterpillar(9, [2, 0, 3, 1]), True),
    ('C4', cycle(4), True),    # n = 0 mod 4
    ('C7', cycle(7), True),    # n = 3 mod 4
    ('C8', cycle(8), True),
    ('C5', cycle(5), False),   # n = 1 mod 4: non-graceful (Rosa)
    ('C6', cycle(6), False),   # n = 2 mod 4: non-graceful (Rosa)
    ('C9', cycle(9), False),
    ('K4', complete(4), True),
    ('K5', complete(5), False),  # K_n graceful iff n <= 4
    ('K6', complete(6), False),
]

ok = True
for name, (n, edges), expected in CASES:
    f = heuristic(n, edges, time_budget=3.0, seed=1)
    hres = f is not None
    if hres:
        assert check_labeling(n, edges, f)
    status, sf = solve_sat(n, edges)
    sres = status == 'SAT'
    agree = (sres == expected) and (hres == expected or not expected)
    # heuristic may fail on graceful instances by timeout; SAT is decisive.
    line = f'{name:14s} n={n:3d} m={len(edges):3d} expected={expected} heuristic={hres} SAT={status} {"OK" if sres == expected else "MISMATCH"}'
    print(line)
    if sres != expected:
        ok = False
print('ALL OK' if ok else 'FAILURES PRESENT')
