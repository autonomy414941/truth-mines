"""Check the computations behind the dominated-vertex theorem in isolated-leafless-vertex.md.

Let C be a cluster of leafless vertices with a vertex w such that N[w] lies
in N[w'] for every w' in C.  Then w is adjacent to the other c = |C| - 1
vertices of C, and the cluster factor is a product over vertices outside
N[w] times the factor of w alone, with its leafless neighbours counted as
neighbours that carry no leaf:

    g(x) = (1+x)^(1+c) prod_v f_{m_v}(x) - x^K,   K = sum_v (m_v - 1),

where v runs over the neighbours of w that carry m_v >= 1 leaves.  The
script checks, with exact arithmetic in PARI:
1. that g divides D(G,x) on random graphs with such a cluster, against a
   direct count of dominating sets;
2. for odd leaf counts, that g has exactly one real root in (-1, 0), at most
   2T + 1 below -1 (2T - 1 when c is even or 1 is a leaf count), where T is
   the number of distinct leaf counts, and fewer real roots than its degree;
3. for leaf counts in {1, 2, 3}, that g has at most 9 real roots without a
   3 and 13 with one, and a non-real root in every case of degree at most 13.

    python3 dominated_leafless_vertex.py
"""
import functools
import itertools
import operator
import random

from isolated_leafless_vertex import domination_polynomial, f, pari, real_roots_with_multiplicity, x


def g(c, ms):
    product = functools.reduce(operator.mul, [f(m) for m in ms], pari(1))
    return (1 + x) ** (1 + c) * product - x ** sum(m - 1 for m in ms)


def real_roots_between(p, lo, hi):
    """Real roots of p in the open interval (lo, hi) with multiplicity; None is infinite."""
    total, q = 0, p
    while pari.poldegree(q) >= 1:
        n = int(pari.polsturm(q, ["-oo" if lo is None else lo, "+oo" if hi is None else hi]))
        n -= sum(1 for end in (lo, hi) if end is not None and pari.subst(q, x, end) == 0)
        total += n
        q = pari.gcd(q, pari.deriv(q, x))
    return total


def random_graph(rng):
    """A graph whose cluster {w} + others has N[w] inside N[w'] for every other member w'."""
    c = rng.randint(1, 2)
    carriers = rng.randint(1, 4)
    extra = rng.randint(0, 3)
    r = 1 + c + carriers + extra
    w, members, near = 0, list(range(1, 1 + c)), list(range(1 + c, 1 + c + carriers))
    rest = list(range(1 + c + carriers, r))
    mult = [0] * (1 + c) + [rng.choice((1, 1, 2, 3, 5)) for _ in range(carriers + extra)]
    n = r + sum(mult)
    if n > 17:
        return None
    adj = [set() for _ in range(n)]

    def join(a, b):
        adj[a].add(b)
        adj[b].add(a)

    for a in [w] + members:
        for b in [w] + members:
            if a < b:
                join(a, b)
        for v in near:
            join(a, v)
    for v in rest:
        join(v, rng.choice(near + members))
    for a in near + rest:
        for b in near + rest:
            if a < b and rng.random() < 0.3:
                join(a, b)
    nxt = r
    for v in range(r):
        for _ in range(mult[v]):
            join(v, nxt)
            nxt += 1
    return n, adj, c, [mult[v] for v in near]


def check_divisibility(trials, rng):
    checked = 0
    while checked < trials:
        made = random_graph(rng)
        if made is None:
            continue
        n, adj, c, ms = made
        D = domination_polynomial(n, adj)
        factor = g(c, ms)
        assert D % factor == 0, (c, ms)
        checked += 1
    print("g divides D on", checked, "random graphs with a dominated leafless vertex")


def check_odd(max_leaves, max_neighbours, max_c):
    count = 0
    for c in range(1, max_c + 1):
        for k in range(1, max_neighbours + 1):
            for ms in itertools.combinations_with_replacement(range(1, max_leaves + 1, 2), k):
                p = g(c, ms)
                T = len(set(ms))
                inside = real_roots_between(p, -1, 0)
                below = real_roots_between(p, None, -1)
                bound = 2 * T - 1 if c % 2 == 0 or 1 in ms else 2 * T + 1
                assert pari.subst(p, x, -1) != 0 and real_roots_between(p, -1, None) == inside, (c, ms)
                assert inside == 1 and below <= bound, (c, ms, inside, below)
                assert inside + below < pari.poldegree(p), (c, ms)
                count += 1
    print(f"odd leaf counts: {count} cases, one real root in (-1,0) and the bound below -1")


def check_small(max_c):
    worst = {False: 0, True: 0}
    for c in range(1, max_c + 1):
        for a in range(13):
            for b in range(9):
                for t in range(6):
                    if a + b + t == 0:
                        continue
                    roots = real_roots_with_multiplicity(g(c, [1] * a + [2] * b + [3] * t))
                    assert roots <= (13 if t else 9), (c, a, b, t, roots)
                    worst[t > 0] = max(worst[t > 0], roots)
    print("leaf counts 1 to 3: most real roots", worst[False], "without threes and", worst[True], "with")
    open_cases = 0
    for c in range(1, 13):
        for t in range(5):
            for b in range(7):
                for a in range(13):
                    if a + b + t == 0 or 1 + c + a + 2 * b + 3 * t > 13:
                        continue
                    p = g(c, [1] * a + [2] * b + [3] * t)
                    assert real_roots_with_multiplicity(p) < pari.poldegree(p), (c, a, b, t)
                    open_cases += 1
    print("g has a non-real root in all", open_cases, "cases of degree at most 13")


def main():
    check_divisibility(400, random.Random(3))
    check_odd(21, 4, 3)
    check_small(6)


if __name__ == "__main__":
    main()
