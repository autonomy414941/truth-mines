"""Check small spanning-tree switches and exact threshold arithmetic."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from sys import argv

def reachable(edges, root):
    seen = {root}
    while True:
        nxt = seen | {b for a, b in edges if a in seen} | {a for a, b in edges if b in seen}
        if nxt == seen:
            return seen
        seen = nxt

r = 4
E = list(product(range(r), range(r, 2*r)))
trees = switches = 0
corrupt = argv[1:] == ['--test-bad-switch']
if argv[1:] and not corrupt:
    raise SystemExit('unknown argument')
for tree in combinations(E, 2*r-1):
    deg = Counter(v for e in tree for v in e)
    if max(deg.values()) > 3 or len(reachable(tree, 0)) != 2*r:
        continue
    trees += 1
    for f in tree:
        u, v = f
        retained = set(tree) - {f}
        A = reachable(retained, u)
        count = 0
        left = Counter()
        right = Counter()
        for e in retained:
            x, y = e
            rem = retained - {e}
            if y in reachable(rem, u) if x in A else x in reachable(rem, v):
                continue
            es = {(u, y), (x, v)} if not corrupt else {(u, v), (x, v)}
            q = rem | es
            if len(q) != 2*r-1 or len(reachable(q, 0)) != 2*r:
                raise ValueError('switch is not a spanning tree')
            if Counter(a for g in q for a in g) != deg:
                raise ValueError('switch changed degree')
            count += 1
            switches += 1
            left[x] += 1
            right[y] += 1
        if count != sum((j in A) == (j >= r) for j in range(2*r)):
            raise ValueError('candidate characterization')
        if count < (2*r)//3 or max(left.values()) > 2 or max(right.values()) > 2:
            raise ValueError('choice cap')
if (trees, switches) != (3600, 86400):
    raise ValueError('finite switch coverage')
for h in range(1, 201):
    for delta in range(11):
        r = 24*h+4+delta
        c = (2*r)//3-4*(h-1)
        cap = F(2,r-1)+F(8*h,(r-1)*c)+F(1,r*(r-h))
        if cap > F(4*(2*r-1),3*r*(r-h)):
            raise ValueError('threshold arithmetic')
for r in range(23,500):
    if F(2,r-1)+F(8,(r-1)*((2*r)//3))+F(1,r*(r-1)) > F(4*(2*r-1),3*r*(r-1)):
        raise ValueError('single-matching bound')
print('PASS 3600 trees, 86400 repair switches, and exact deletion thresholds')
