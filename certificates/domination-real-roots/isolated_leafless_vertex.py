"""Check the computations for an isolated leafless vertex with leaf counts <= 3.

A vertex is leafless when its degree is at least two and it carries no
leaf. For a leafless vertex w whose neighbours carry m_v >= 1 leaves each,
let

    h_w(x) = (1+x) prod_{v in N(w)} f_{m_v}(x) - x^{sum_{v in N(w)} (m_v - 1)},
    f_m(x) = (1+x)^m + x^(m-1).

If no other leafless vertex lies within distance 2 of w, then h_w divides
D(G,x). If w is the only leafless vertex, then

    D(G,x) = prod_{v not in N[w]} x f_{m_v}(x) * x^d * h_w(x).

The script checks, with exact arithmetic in PARI:
1. the formula for one leafless vertex against a direct count of dominating
   sets on random graphs;
2. that h_w divides D(G,x) on random graphs with several leafless vertices,
   for every leafless w at distance at least 3 from the others;
3. that f_m violates Newton's inequalities for 3 <= m <= 60;
4. that h has no more real roots than the Rolle/logarithmic-derivative proof
   in README.md allows (9 without m = 3, 13 with it) for every multiset of 1s,
   2s and 3s with at most 20 of each value and at most 6 threes;
5. that h is not real-rooted for every multiset that the bound leaves open:
   1 + a + 2b + 3c <= 13 with a + b + c >= 2 and c <= 4, where a, b and c
   count the neighbours of w with one, two and three leaves.

    python3 isolated_leafless_vertex.py
"""
import functools
import operator
import random

import cypari2

pari = cypari2.Pari()
x = pari("x")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def f(m):
    return (1 + x) ** m + x ** (m - 1)


def h(ms):
    product = functools.reduce(operator.mul, [f(m) for m in ms], pari(1))
    return (1 + x) * product - x ** sum(m - 1 for m in ms)


def real_roots_with_multiplicity(p):
    factors = pari.factor(p)
    return sum(int(pari.polsturm(factors[0][i])) * int(factors[1][i]) for i in range(len(factors[0])))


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


def check_formula(trials, rng):
    checked = 0
    for _ in range(trials):
        r = rng.randint(2, 5)
        mult = [rng.randint(1, 3) for _ in range(r)]
        neighbours = [v for v in range(r) if rng.random() < 0.6]
        if len(neighbours) < 2:
            neighbours = [0, 1]
        n = 1 + r + sum(mult)
        if n > 16:
            continue
        adj = [set() for _ in range(n)]
        w = r
        for v in neighbours:
            adj[w].add(v)
            adj[v].add(w)
        for u in range(r):
            for v in range(u + 1, r):
                if rng.random() < 0.4:
                    adj[u].add(v)
                    adj[v].add(u)
        nxt = r + 1
        for v in range(r):
            for _ in range(mult[v]):
                adj[v].add(nxt)
                adj[nxt].add(v)
                nxt += 1
        outside = functools.reduce(
            operator.mul, [x * f(mult[v]) for v in range(r) if v not in neighbours], pari(1))
        formula = outside * x ** len(neighbours) * h([mult[v] for v in neighbours])
        require(domination_polynomial(n, adj) == formula, f"formula mismatch: {(mult, neighbours)}")
        checked += 1
    print("formula agrees with direct counts on", checked, "random graphs")


def distances(n, adj, source):
    dist = {source: 0}
    frontier = [source]
    while frontier:
        nxt = []
        for u in frontier:
            for v in adj[u]:
                if v not in dist:
                    dist[v] = dist[u] + 1
                    nxt.append(v)
        frontier = nxt
    return dist


def check_divisibility(trials, rng):
    """Random graphs with several leafless vertices: h_w divides D for isolated w."""
    checked = 0
    for _ in range(trials):
        r = rng.randint(5, 9)
        leafless = set(rng.sample(range(r), rng.randint(2, 3)))
        mult = [0 if v in leafless else rng.choice((1, 1, 2, 3)) for v in range(r)]
        n = r + sum(mult)
        if n > 16:
            continue
        adj = [set() for _ in range(n)]
        order = list(range(r))
        rng.shuffle(order)
        for i in range(1, r):
            u, v = order[i], order[rng.randrange(i)]
            adj[u].add(v)
            adj[v].add(u)
        for u in range(r):
            for v in range(u + 1, r):
                if rng.random() < 0.1:
                    adj[u].add(v)
                    adj[v].add(u)
        for w in leafless:
            while len(adj[w]) < 2:
                v = rng.choice([u for u in range(r) if u != w and u not in adj[w]])
                adj[w].add(v)
                adj[v].add(w)
        nxt = r
        for v in range(r):
            for _ in range(mult[v]):
                adj[v].add(nxt)
                adj[nxt].add(v)
                nxt += 1
        D = domination_polynomial(n, adj)
        for w in leafless:
            dist = distances(n, adj, w)
            if any(dist[u] <= 2 for u in leafless if u != w):
                continue
            hw = h([mult[v] for v in adj[w]])
            require(pari.polcoef(hw, 0) != 0, "hw vanished at 0")
            require(D % hw == 0, f"hw does not divide D: {(mult, sorted(leafless), w)}")
            checked += 1
    print("h_w divides D for", checked, "isolated leafless vertices in random graphs")


def newton_fails(p):
    e = int(p.poldegree())
    c = [int(pari.polcoef(p, k)) for k in range(e + 1)]
    return any(c[k] * c[k] * k * (e - k) < c[k - 1] * c[k + 1] * (k + 1) * (e - k + 1)
               for k in range(1, e))


def main():
    check_formula(300, random.Random(1))
    check_divisibility(3000, random.Random(2))
    require(all(newton_fails(f(m)) for m in range(3, 61)), "Newton inequality check failed for f_m")
    print("f_m violates Newton's inequalities for 3 <= m <= 60")
    worst = {False: 0, True: 0}
    for a in range(21):
        for b in range(21):
            for c in range(7):
                if a + b + c < 2:
                    continue
                roots = real_roots_with_multiplicity(h([1] * a + [2] * b + [3] * c))
                bound = 13 if c else 9
                require(roots <= bound, f"real-root bound exceeded: {(a, b, c, roots)}")
                worst[c > 0] = max(worst[c > 0], roots)
    print("largest number of real roots of h: without threes", worst[False], "with threes", worst[True])
    open_cases = 0
    for c in range(5):
        for b in range(7):
            for a in range(13):
                if a + b + c < 2 or 1 + a + 2 * b + 3 * c > 13:
                    continue
                p = h([1] * a + [2] * b + [3] * c)
                require(real_roots_with_multiplicity(p) < int(p.poldegree()),
                        f"unexpected real-rooted open case: {(a, b, c)}")
                open_cases += 1
    print("h has a non-real root in all", open_cases, "cases that the bound leaves open")


if __name__ == "__main__":
    main()
