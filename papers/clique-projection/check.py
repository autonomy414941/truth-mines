"""Finite tests of clique projections. Standard library only."""

from collections import Counter
from itertools import combinations, product
from math import comb


def require(test, data):
    if not test:
        raise ValueError(data)


def compare(shape, relax=False):
    """Enumerate all inputs, and enumerate cliques by their compulsory colors."""
    a, c, p, h, g, q, b = shape
    width = 1 << (g * b)
    mask = (1 << b) - 1
    require(h <= g * q * b, shape)
    groups = [[(d, v, i, s) for i in range(a) for s in range(p)]
              for d in range(2) for v in range(g)]
    groups += [[(z, j, w) for j in range(c) for w in range(width)]
               for z in range(q)]
    require(sum(map(len, groups)) == 2*g*a*p + q*c*width, shape)

    def value(x, i, j, s):
        return (x >> (((i*c+j)*p+s)*h)) & ((1 << h)-1)

    def adj(x, u, v):
        if len(u) == len(v) == 4:
            d, r, i, s = u
            e, t, n, l = v
            return (d, r) != (e, t) and i == n and (
                (relax and d == e) or (d == e) == (s == l))
        if len(u) == len(v) == 3:
            return u[0] != v[0] and u[1] == v[1]
        if len(u) == 3:
            u, v = v, u
        _, r, i, s = u
        z, j, w = v
        zbit = (value(x, i, j, s) >> ((z*g+r)*b)) & mask
        return zbit == ((w >> (r*b)) & mask)

    def cliques(x, chosen):
        if len(chosen) == len(groups):
            return 1
        return sum(cliques(x, chosen + (v,)) for v in groups[len(chosen)]
                   if all(adj(x, u, v) for u in chosen))

    n = 1 << (a*c*p*h)
    hits = errors = 0
    first = None
    for x in range(n):
        target = 2 * sum(value(x, i, j, s) == value(x, i, j, t)
                         for i in range(a) for j in range(c)
                         for s, t in combinations(range(p), 2))
        y = cliques(x, ())
        hits += y > 0
        if relax:
            if bool(y) != bool(target):
                errors += 1
                if first is None:
                    first = (x, y, target)
        else:
            require(y == target, (shape, x, y, target))
    if relax:
        require(errors > 0, shape)
        return errors, first
    return n, hits



def weights():
    cases = 0
    for k in range(1, 17):
        for u in range(2, 9):
            w = 1 << (u-1)
            lim = k*w//2
            for m in sorted({0, lim//3, lim-1, lim}):
                actual = sum(comb(m, i)*w**(k-i)
                             for i in range(min(m, k)+1))
                require(actual*w**m <= w**k*(w+1)**m <
                        (1 << (u*k))*w**m, (k, u, m))
                cases += 1
    return cases


def signatures():
    """Fix two records, let them vary together. Use all sample cutoffs."""
    cases = words = nontrivial = 0
    for g, q, b in [(1, 3, 1), (2, 3, 1), (3, 3, 1), (2, 2, 3),
                    (1, 5, 2), (4, 3, 1)]:
        h = g*q*b
        width = 1 << (g*b)
        # For every column choice, its neighbors include g variable
        # first-record rows. Their incident tests are block equalities.
        for d in sorted({1, g, g+1, q*width, q*width+1}):
            hist = Counter()
            for z in range(1 << h):
                chosen = tuple((j, (z >> (j*g*b)) & (width-1))
                               for j in range(q))
                high_rows = g if d <= q*width else 0
                sig = chosen if d <= g else ()
                hist[sig] += 1
            for sig, size in hist.items():
                lost = 2*g+q-len(sig)-high_rows
                require(size <= 1 << (lost*(d-1)*b), (g,q,b,d,sig))
            nontrivial += max(hist.values()) > 1
            words += 1 << h
            cases += 1
    return cases, words, nontrivial


def partners():
    # Enumerate all supports on three edges with four records and r = 2.
    allowed = [frozenset(s) for r in range(3) for s in combinations(range(4), r)]
    mixed = covered = 0
    for support in product(allowed, repeat=3):
        cost = [2*sum(i in z for z in support) for i in range(4)]
        require(sum(cost) <= 12, support)
        for i in range(4):
            others = set().union(*(z for z in support if i in z))-{i}
            require(2*len(others) <= cost[i], (support,i))
            if len(others) == 3:
                covered += 1
            else:
                mixed += 1
                j = min(set(range(4))-{i}-others)
                require(all(len(z & {i,j}) < 2 for z in support), (support,i,j))
    return mixed, covered


def main():
    shapes = [(1,1,3,3,2,2,1), (1,1,2,4,2,2,1), (1,1,2,3,1,2,2),
              (2,1,2,3,2,2,1), (1,2,2,2,2,1,1), (2,2,2,1,1,1,1),
              (1,1,2,4,2,1,2), (1,1,3,2,1,1,2)]
    out = [compare(shape) for shape in shapes]
    print('inputs and positive cases', tuple(map(sum, zip(*out))))
    print('relaxed row errors and first witness', compare((1,1,3,2,2,1,1), True))
    print('separable and covered record cases', partners())
    print('weight checks', weights())
    print('signature tests, words, nonsingleton cases', signatures())


if __name__ == '__main__':
    main()
