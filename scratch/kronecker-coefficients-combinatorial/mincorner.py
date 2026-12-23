# Is the minimum, over the symmetries of the triple, of the sign-free part of the corner recursion equal to g?
# Symmetries: the 6 orderings of (lam, mu, nu) and conjugation of any two of the three partitions.
# Usage: python3 mincorner.py nmax
import sys, itertools, runpy
sys.argv = [sys.argv[0], "0"] + sys.argv[1:]
mod = runpy.run_path("corner.py")            # runs its (empty) main loop for nmax = 0
corner = mod["corner"]; partitions = mod["partitions"]; kron = mod["kron"]
from kron import conj
nmax = int(sys.argv[2])
for n in range(1, nmax + 1):
    P = list(partitions(n))
    tested = 0; exact = 0; fails = []
    for a in range(len(P)):
        for b in range(a, len(P)):
            for c in range(b, len(P)):
                tri = (P[a], P[b], P[c])
                g = kron(*tri)
                best = None
                variants = set()
                for cj in ((0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)):
                    t2 = tuple(conj(p) if f else p for p, f in zip(tri, cj))
                    for perm in itertools.permutations(t2):
                        variants.add(perm)
                for v in variants:
                    k0 = corner(*v)[1]
                    assert k0 >= g
                    best = k0 if best is None else min(best, k0)
                tested += 1
                if best == g: exact += 1
                else: fails.append((tri, g, best))
    print("n", n, "triples", tested, "min equals g in", exact, "fails", len(fails), fails[:4], flush=True)
