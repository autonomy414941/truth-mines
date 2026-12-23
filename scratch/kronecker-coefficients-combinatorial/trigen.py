# General format a x b x c: search for triples of column orders (one per direction) such that the number of
# tables that are highest weight for the three matrix crystals equals the Kronecker coefficient, all dominant weights.
import itertools, sys, time
from kron import *

def all_tables(dims, n):
    a, b, c = dims
    cells = [(i, j, k) for i in range(1, a + 1) for j in range(1, b + 1) for k in range(1, c + 1)]
    N = len(cells)
    def rec(idx, rem, acc):
        if idx == N - 1:
            yield tuple(acc + [rem]); return
        for x in range(rem + 1):
            yield from rec(idx + 1, rem - x, acc + [x])
    return cells, rec(0, n, [])

def margins(cells, t, dims):
    ms = []
    for d in range(3):
        m = [0] * dims[d]
        for cell, v in zip(cells, t):
            m[cell[d] - 1] += v
        ms.append(tuple(m))
    return tuple(ms)

def is_partition(m):
    return all(m[i] >= m[i + 1] for i in range(len(m) - 1))

def strip(m):
    return tuple(x for x in m if x > 0)

def hw(Td, d, order, dims):
    # Td: dict cell -> count
    rows = dims[d]
    for r in range(1, rows):
        s1 = 0; s2 = 0
        for c in order:
            cell2 = list(c); cell2.insert(d, r + 1)
            s2 += Td[tuple(cell2)]
            if s2 > s1: return False
            cell1 = list(c); cell1.insert(d, r)
            s1 += Td[tuple(cell1)]
    return True

def colpairs(dims, d):
    other = [dims[e] for e in range(3) if e != d]
    return [(x, y) for x in range(1, other[0] + 1) for y in range(1, other[1] + 1)]
