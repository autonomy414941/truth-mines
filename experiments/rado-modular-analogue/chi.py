"""chi.py P [KMAX]: for the prime P and every admissible triple (1, b, c) mod P (no non-empty subset of the
coefficients sums to 0 mod P), up to permuting the variables, the least number of colours of the non-zero
residues with no monochromatic solution of x + b y + c z = 0. One line per class; then the maximum."""
import sys, time
from pysat.solvers import Cadical153
P = int(sys.argv[1]); KMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 12
KMIN = int(sys.argv[3]) if len(sys.argv) > 3 else 1   # KMIN > 1 reports "at most KMIN" as KMIN
inv = lambda a: pow(a, P - 2, P)
def canon(t):
    best = None
    for i, j, k in ((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)):
        a, b, c = t[i], t[j], t[k]; s = inv(a); u = (1, b * s % P, c * s % P)
        if best is None or u < best: best = u
    return best
def chi(b, c):
    edges = set()
    for y in range(1, P):
        for z in range(1, P):
            x = (-(b * y + c * z)) % P
            if x: edges.add(frozenset((x, y, z)))
    for K in range(KMIN, KMAX + 1):
        v = lambda n, k: (n - 1) * K + k + 1
        s = Cadical153()
        for n in range(1, P): s.add_clause([v(n, k) for k in range(K)])
        # colours are named in order of first appearance along 1, 2, ..., P-1 (any colouring can be renamed so)
        for n in range(1, P):
            for k in range(1, K): s.add_clause([-v(n, k)] + [v(i, k - 1) for i in range(1, n)])
        for e in edges:
            for k in range(K): s.add_clause([-v(n, k) for n in e])
        ok = s.solve(); s.delete()
        if ok: return K
    return None
seen = {}; hist = {}
for b in range(1, P):
    for c in range(1, P):
        if (1 + b) % P == 0 or (1 + c) % P == 0 or (b + c) % P == 0 or (1 + b + c) % P == 0: continue
        t = canon((1, b, c))
        if t in seen: continue
        t0 = time.time(); seen[t] = chi(t[1], t[2]); hist[seen[t]] = hist.get(seen[t], 0) + 1
        if seen[t] is None or seen[t] > KMIN or time.time() - t0 > 60:
            print("  p", P, "triple", t, "chi", seen[t], "sec %.0f" % (time.time() - t0), flush=True)
m = max(v for v in seen.values() if v is not None) if any(seen.values()) else None
print("p", P, "classes", len(seen), "max", m, "histogram", dict(sorted(hist.items())), "worst", [t for t, k in seen.items() if k == m][:6], flush=True)
