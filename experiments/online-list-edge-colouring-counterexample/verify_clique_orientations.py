"""The kernel method cannot reach K_4, K_6 or G8.

Galvin's kernel method proves that a k-regular graph G is k-edge-choosable (and edge k-paintable) by orienting
L(G) kernel-perfectly with out-degrees at most k-1.  A kernel-perfect orientation makes every clique of L(G)
transitive.  The cliques of the line graph of a simple graph are the stars at vertices and the triangles of G.
A transitive orientation of the star at v is a ranking r_v of the edges at v (e -> f when r_v(e) > r_v(f)), and
the out-degree of e = uv is r_u(e) + r_v(e).  Summing over edges forces r_u(e) + r_v(e) = k - 1 for every edge.
This script searches exhaustively for rankings with that property in which every triangle of G is transitive.

Checks:
  1. calibration: K_{3,3} and the cube Q_3 (bipartite, so Galvin's orientation exists) have such rankings;
  2. K_4, K_6, K_8 and G8 have none, so no kernel-perfect orientation of L(K_n) (n = 4, 6, 8) has out-degrees
     below n - 1, and none of L(G8) has out-degrees below 3.  For K_n this strengthens, at n = 4, 6, 8,
     McDonald's result that L(K_n), n >= 4, has no proper Galvin orientation (arXiv:1508.01820, Theorem 5).
     K_8 takes about 10 s.
Run: python3 -E -B -O verify_clique_orientations.py"""

import itertools

G8 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 6), (6, 7), (5, 7)]


def fail(message):
    raise RuntimeError(message)


def has_ranking(n, E):
    adj = {v: set() for v in range(n)}
    for u, v in E:
        adj[u].add(v); adj[v].add(u)
    k = len(adj[0])
    if any(len(adj[v]) != k for v in adj):
        fail("graph is not regular")
    tris = [t for t in itertools.combinations(range(n), 3)
            if t[1] in adj[t[0]] and t[2] in adj[t[0]] and t[2] in adj[t[1]]]
    rank = {v: {} for v in range(n)}
    used = {v: set() for v in range(n)}
    order = [frozenset(e) for e in E]

    def arc(v, e, f):
        return rank[v][e] > rank[v][f]

    def triangle_ok(a, b, c):
        ab, bc, ca = frozenset((a, b)), frozenset((b, c)), frozenset((c, a))
        need = ((b, ab), (b, bc), (c, bc), (c, ca), (a, ca), (a, ab))
        if not all(e in rank[v] for v, e in need):
            return True
        x1, x2, x3 = arc(b, ab, bc), arc(c, bc, ca), arc(a, ca, ab)
        return not (x1 == x2 == x3)   # equal directions around the triangle form a directed 3-cycle

    def rec(i):
        if i == len(order):
            return True
        e = order[i]
        u, v = sorted(e)
        for ru in range(k):
            rv = k - 1 - ru
            if ru in used[u] or rv in used[v]:
                continue
            rank[u][e] = ru; rank[v][e] = rv
            used[u].add(ru); used[v].add(rv)
            if all(triangle_ok(*t) for t in tris if u in t or v in t) and rec(i + 1):
                return True
            del rank[u][e]; del rank[v][e]
            used[u].discard(ru); used[v].discard(rv)
        return False

    return rec(0)


def main():
    cube = [(a, b) for a in range(8) for b in range(a + 1, 8) if bin(a ^ b).count("1") == 1]
    for name, n, E, expected in (
        ("K_{3,3}", 6, [(i, 3 + j) for i in range(3) for j in range(3)], True),
        ("Q_3", 8, cube, True),
        ("K_4", 4, list(itertools.combinations(range(4), 2)), False),
        ("K_6", 6, list(itertools.combinations(range(6), 2)), False),
        ("K_8", 8, list(itertools.combinations(range(8), 2)), False),
        ("G8", 8, G8, False),
    ):
        if has_ranking(n, E) != expected:
            fail(name + ": unexpected answer")
        print("%s: %s" % (name, "transitive-clique orientation with out-degree k-1 exists" if expected
                          else "no orientation with transitive cliques and out-degrees below k"))
    print("all checks passed")


if __name__ == "__main__":
    main()
