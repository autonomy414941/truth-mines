"""window_chi.py Q N [KMAX]: the window form of the shift model for x + y = u z over F_Q (SHIFT-MODEL.md, section 2).
Vertices: words (x_0, ..., x_N) over Z_Q. Edges: X, Y, Z with Z_{t+1} = X_t + Y_t for t = 0..N-1 (Z_0 free).
Words with x_{t+1} = 2 x_t for all t are loops (X = Y = Z is an edge) and are left out.
Prints the least number of colours of the remaining words with no monochromatic edge."""
import sys, itertools
from pysat.solvers import Cadical153
Q, N = int(sys.argv[1]), int(sys.argv[2]); KMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 40
words = list(itertools.product(range(Q), repeat=N + 1))
loop = lambda w: all(w[t + 1] == (2 * w[t]) % Q for t in range(N))
V = [w for w in words if not loop(w)]; idx = {w: i for i, w in enumerate(V)}
edges = set()
for X in V:
    for Y in V:
        if idx[Y] < idx[X]: continue
        tail = tuple((X[t] + Y[t]) % Q for t in range(N))
        for z0 in range(Q):
            Z = (z0,) + tail
            if Z in idx: edges.add(frozenset((idx[X], idx[Y], idx[Z])))
print("q", Q, "n", N, "words", len(V), "loops", len(words) - len(V), "edges", len(edges), flush=True)
# order the words by their first position t with x_{t+1} != 2 x_t, deepest first, for symmetry breaking
first = lambda w: next(t for t in range(N) if w[t + 1] != (2 * w[t]) % Q)
order = sorted(range(len(V)), key=lambda i: -first(V[i]))
lo = 1
for K in range(1, KMAX + 1):
    s = Cadical153(); var = lambda i, k: i * K + k + 1
    for j, i in enumerate(order):
        s.add_clause([var(i, k) for k in range(K)])
        for k in range(1, K): s.add_clause([-var(i, k)] + [var(order[m], k - 1) for m in range(j)])
    for e in edges:
        for k in range(K): s.add_clause([-var(i, k) for i in e])
    ok = s.solve()
    if ok:
        model = set(l for l in s.get_model() if l > 0); col = {V[i]: next(k for k in range(K) if var(i, k) in model) for i in range(len(V))}
        by = {}
        for w, k in col.items(): by.setdefault(k, []).append(first(w))
        print("least number of colours", K, "| classes by first good position:", {k: sorted(set(v)) for k, v in sorted(by.items())}, flush=True)
        s.delete(); break
    s.delete(); print("  not colourable with", K, flush=True)
