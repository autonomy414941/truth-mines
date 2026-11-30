"""Search clusters of two leafless vertices for a factor with only real roots.

By the cluster factorization in isolated-leafless-vertex.md, a cluster
C = {w1, w2} contributes the factor

    P = A*B*I - A - B + 1,

where A, B and I are the products of (1 + t_u) over N[w1] - N[w2],
N[w2] - N[w1] and N[w1] & N[w2].  Here 1 + t_u = 1 + x for a leafless vertex
and f_m(x) / x^(m-1) for a vertex that carries m leaves, with
f_m = (1+x)^m + x^(m-1).  So P depends only on whether w1 and w2 are
adjacent and on how many private and common neighbours carry m leaves.

The script enumerates these counts for m in {1, 2, 3}, clears the powers of x
from P, and tests the result exactly with PARI.  A result with only real
roots would give a counterexample to Oboudi's conjecture.  With --check it
first compares P against a direct count of dominating sets on small cases.

    python3 leafless_pairs.py --check
    python3 leafless_pairs.py BOUND [MAX_THREES [PART PARTS]]

BOUND caps the number of neighbours with one leaf and with two leaves in
each of the three regions (private to w1, private to w2, common), and
MAX_THREES caps those with three leaves.  PART and PARTS split the cases
into PARTS shares and test share PART.
"""
import itertools
import sys

import cypari2

pari = cypari2.Pari()
x = pari("x")


def f(m):
    return (1 + x) ** m + x ** (m - 1)


def one_plus_t(m):
    return f(m) / x ** (m - 1)


def cluster_factor(adjacent, private1, private2, common):
    """private1, private2, common: leaf counts (m >= 1) of the neighbours."""
    A = pari(1)
    B = pari(1)
    I = pari(1)
    for m in private1:
        A *= one_plus_t(m)
    for m in private2:
        B *= one_plus_t(m)
    for m in common:
        I *= one_plus_t(m)
    if adjacent:
        I *= (1 + x) ** 2
    else:
        A *= 1 + x
        B *= 1 + x
    P = A * B * I - A - B + 1
    numerator = pari.numerator(P)
    while pari.polcoef(numerator, 0) == 0:
        numerator = numerator / x
    return numerator


def real_rooted(p):
    squarefree = p / pari.gcd(p, p.deriv())
    return int(pari.polsturm(p)) == int(squarefree.poldegree())


def domination_polynomial(n, adj):
    closed = [(1 << v) | sum(1 << w for w in adj[v]) for v in range(n)]
    full = (1 << n) - 1
    coeffs = [0] * (n + 1)
    for s in range(1 << n):
        covered = 0
        for v in range(n):
            if s >> v & 1:
                covered |= closed[v]
        if covered == full:
            coeffs[bin(s).count("1")] += 1
    return pari.Pol(list(reversed(coeffs)))


def build(adjacent, private1, private2, common):
    """The graph N[C] with its leaves: w1 = 0, w2 = 1, then the neighbours."""
    adj = [set(), set()]

    def add(u, v):
        adj[u].add(v)
        adj[v].add(u)

    def new_vertex():
        adj.append(set())
        return len(adj) - 1

    if adjacent:
        add(0, 1)
    for owners, counts in (((0,), private1), ((1,), private2), ((0, 1), common)):
        for m in counts:
            v = new_vertex()
            for w in owners:
                add(w, v)
            for _ in range(m):
                add(v, new_vertex())
    return adj


def check():
    checked = 0
    for adjacent in (True, False):
        for k1, k2, kc in itertools.product(range(3), range(3), range(3)):
            for ms in itertools.product((1, 2, 3), repeat=k1 + k2 + kc):
                p1, p2, pc = ms[:k1], ms[k1:k1 + k2], ms[k1 + k2:]
                if not adjacent and not pc:
                    continue
                if len(p1) + len(pc) + adjacent < 2 or len(p2) + len(pc) + adjacent < 2:
                    continue
                adj = build(adjacent, p1, p2, pc)
                if len(adj) > 15:
                    continue
                D = domination_polynomial(len(adj), adj)
                P = cluster_factor(adjacent, p1, p2, pc)
                quotient = D / P
                assert quotient == x ** pari.poldegree(quotient), (adjacent, ms)
                checked += 1
    print("cluster factor agrees with direct counts on", checked, "graphs")


def search(bound, max_threes, part=0, parts=1):
    tested = 0
    found = 0
    index = -1
    for adjacent in (True, False):
        for counts in itertools.product(range(bound + 1), repeat=6):
            a1, b1, a2, b2, ac, bc = counts
            for c1, c2, cc in itertools.product(range(max_threes + 1), repeat=3):
                p1 = [1] * a1 + [2] * b1 + [3] * c1
                p2 = [1] * a2 + [2] * b2 + [3] * c2
                pc = [1] * ac + [2] * bc + [3] * cc
                if not adjacent and not pc:
                    continue
                if len(p1) + len(pc) + adjacent < 2 or len(p2) + len(pc) + adjacent < 2:
                    continue
                index += 1
                if index % parts != part:
                    continue
                P = cluster_factor(adjacent, p1, p2, pc)
                tested += 1
                if real_rooted(P):
                    found += 1
                    print("REAL-ROOTED", adjacent, p1, p2, pc, P, flush=True)
    print("tested", tested, "real-rooted", found)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--check"]:
        check()
    else:
        args = [int(a) for a in sys.argv[1:]]
        search(*args)
