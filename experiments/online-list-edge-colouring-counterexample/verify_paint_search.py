"""The paint game on L(G8) and on L(G8 - e), by a self-contained exhaustive search (no certificate).

The solver plays the paint game on a graph H with token function t: Lister marks a nonempty set M of uncoloured
vertices and each loses a token; Painter colours an independent subset of M; Lister wins when an uncoloured
vertex has no token.  Reductions used: a vertex with more tokens than uncoloured neighbours is deleted (it can be
coloured last); components are played separately; Painter only answers with maximal independent subsets of M.

Checks:
  1. calibration: C_5 and theta_{2,2,4} are not 2-paintable, C_6 and theta_{2,2,2} are 2-paintable,
     K_4 is not 3-paintable, L(K_4) and L(K_{3,3}) are 3-paintable;
  2. L(G8) is not 3-paintable (about 25-45 s) and is 4-paintable, so chi'_P(G8) = 4;
  3. for one edge e in each orbit of Aut(G8) on edges, L(G8 - e) is 3-paintable.
Run: python3 -E -B -O verify_paint_search.py"""

import itertools, sys

sys.setrecursionlimit(10000)
G8 = [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 6), (6, 7), (5, 7)]


def fail(message):
    raise RuntimeError(message)


def line_graph(E):
    return len(E), [(i, j) for i, j in itertools.combinations(range(len(E)), 2) if set(E[i]) & set(E[j])]


def paintable(m, edges, tokens):
    adj = [0] * m
    for a, b in edges:
        adj[a] |= 1 << b; adj[b] |= 1 << a
    memo = {}

    def maximal_independent(M):
        out = []
        def rec(avail, I):
            if not avail:
                rest = M & ~I
                r = rest
                while r:
                    v = (r & -r).bit_length() - 1; r &= r - 1
                    if not adj[v] & I:
                        return
                out.append(I)
                return
            v = (avail & -avail).bit_length() - 1
            a2 = avail & ~(1 << v)
            rec(a2 & ~adj[v], I | 1 << v)
            rec(a2, I)
        rec(M, 0)
        return out

    def win(U, t):
        changed = True
        while changed:
            changed = False
            r = U
            while r:
                v = (r & -r).bit_length() - 1; r &= r - 1
                if t[v] > bin(adj[v] & U).count("1"):
                    U &= ~(1 << v); changed = True
        if not U:
            return True
        seen = 0; comps = []
        r = U
        while r:
            v = (r & -r).bit_length() - 1; r &= r - 1
            if seen >> v & 1:
                continue
            c = 1 << v; fr = c
            while fr:
                x = (fr & -fr).bit_length() - 1; fr &= fr - 1
                nbx = adj[x] & U & ~c
                c |= nbx; fr |= nbx
            seen |= c; comps.append(c)
        if len(comps) > 1:
            return all(win(c, t) for c in comps)
        key = (U, tuple(t[v] if U >> v & 1 else 0 for v in range(m)))
        if key in memo:
            return memo[key]
        res = True
        M = U
        while M:
            ok = False
            for I in maximal_independent(M):
                rest = M & ~I
                if any(t[v] == 1 for v in range(m) if rest >> v & 1):
                    continue
                t2 = list(t)
                for v in range(m):
                    if rest >> v & 1:
                        t2[v] -= 1
                if win(U & ~I, t2):
                    ok = True
                    break
            if not ok:
                res = False
                break
            M = (M - 1) & U
        memo[key] = res
        return res

    return win((1 << m) - 1, list(tokens))


def main():
    cases = [
        ("C_5, 2 tokens", 5, [(i, (i + 1) % 5) for i in range(5)], 2, False),
        ("C_6, 2 tokens", 6, [(i, (i + 1) % 6) for i in range(6)], 2, True),
        ("theta_{2,2,2}, 2 tokens", 5, [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1)], 2, True),
        ("theta_{2,2,4}, 2 tokens", 7, [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 1)], 2, False),
        ("K_4, 3 tokens", 4, list(itertools.combinations(range(4), 2)), 3, False),
    ]
    m, H = line_graph(list(itertools.combinations(range(4), 2)))
    cases.append(("L(K_4), 3 tokens", m, H, 3, True))
    m, H = line_graph([(i, 3 + j) for i in range(3) for j in range(3)])
    cases.append(("L(K_{3,3}), 3 tokens", m, H, 3, True))
    for name, m, H, k, expected in cases:
        if paintable(m, H, [k] * m) != expected:
            fail("calibration failed: " + name)
        print("calibration: %s is %spaintable" % (name, "" if expected else "not "))
    m, H = line_graph(G8)
    if paintable(m, H, [3] * m):
        fail("L(G8) is 3-paintable")
    print("L(G8) is not 3-paintable: G8 is not edge 3-paintable")
    if not paintable(m, H, [4] * m):
        fail("L(G8) is not 4-paintable")
    print("L(G8) is 4-paintable: chi'_P(G8) = 4")
    # orbits of Aut(G8) on edges: u_i w_j, w_j t_j, t_i t_j
    for e in [(0, 2), (2, 5), (5, 6)]:
        E = [f for f in G8 if f != e]
        m, H = line_graph(E)
        if not paintable(m, H, [3] * m):
            fail("G8 - %s is not edge 3-paintable" % (e,))
        print("G8 minus edge %s is edge 3-paintable" % (e,))
    print("all checks passed")


if __name__ == "__main__":
    main()
