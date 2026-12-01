"""field_chi.py Q N [KMAX]: for every monic irreducible f of degree N over F_Q (Q prime), the least number of colours
of the non-zero elements of F_Q[u]/(f) with no monochromatic solution of x + y = u z."""
import sys, itertools
from pysat.solvers import Cadical153
Q, N = int(sys.argv[1]), int(sys.argv[2]); KMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 30
def mulu(x, f):            # multiply by u modulo f = u^N + f[N-1] u^(N-1) + ... + f[0]; x[i] is the coefficient of u^i
    top = x[-1]; y = (0,) + x[:-1]
    return tuple((y[i] - top * f[i]) % Q for i in range(N))
def irreducible(f):
    # no root and no factor of degree <= N/2: test by trial division with all monic polynomials of lower degree
    def rem(a, b):
        a = list(a)
        while len(a) >= len(b):
            c = a[-1]
            if c:
                for i in range(len(b)): a[len(a) - len(b) + i] = (a[len(a) - len(b) + i] - c * b[i]) % Q
            a.pop()
        return a
    full = list(f) + [1]
    for d in range(1, N // 2 + 1):
        for g in itertools.product(range(Q), repeat=d):
            if not any(rem(full, list(g) + [1])): return False
    return True
els = [x for x in itertools.product(range(Q), repeat=N) if any(x)]; idx = {x: i for i, x in enumerate(els)}
for f in itertools.product(range(Q), repeat=N):
    if f[0] == 0 or not irreducible(f): continue
    edges = set()
    for z in els:
        w = mulu(z, f)
        for x in els:
            y = tuple((w[i] - x[i]) % Q for i in range(N))
            if any(y): edges.add(frozenset((idx[x], idx[y], idx[z])))
    order = list(range(len(els))); o = 1; x = tuple([1] + [0] * (N - 1)); n_ord = 0
    y = x
    while True:
        y = mulu(y, f); n_ord += 1
        if y == x: break
    for K in range(1, KMAX + 1):
        s = Cadical153(); var = lambda i, k: i * K + k + 1
        for j, i in enumerate(order):
            s.add_clause([var(i, k) for k in range(K)])
            for k in range(1, K): s.add_clause([-var(i, k)] + [var(order[m], k - 1) for m in range(j)])
        for e in edges:
            for k in range(K): s.add_clause([-var(i, k) for i in e])
        ok = s.solve(); s.delete()
        if ok: print("q", Q, "n", N, "f", f, "order of u", n_ord, "colours", K, flush=True); break
