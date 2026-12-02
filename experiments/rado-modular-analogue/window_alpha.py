"""window_alpha.py Q CELLS [BUDGET]: the largest solution-free set of patterns on a finite window, in the model of
arrays w on Z^2 with solutions X(q) + Y(q + e1) + Z(q + e2) = 0 (two free coefficients in general position).
CELLS is a list of positions "i,k;i,k;...". An anchor is a position q with q, q + e1, q + e2 all in the window.
Patterns X, Y, Z form an edge when the relation holds at every anchor. Prints the largest number of patterns with
no edge inside (X, Y, Z not necessarily distinct), its density, and the reciprocal of the density."""
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
Q = int(sys.argv[1]); cells = [tuple(int(t) for t in c.split(",")) for c in sys.argv[2].split(";")]
BUDGET = int(sys.argv[3]) if len(sys.argv) > 3 else 2000000
pos = {c: n for n, c in enumerate(cells)}; n = len(cells)
anchors = [c for c in cells if (c[0] + 1, c[1]) in pos and (c[0], c[1] + 1) in pos]
pats = list(itertools.product(range(Q), repeat=n)); idx = {p: i + 1 for i, p in enumerate(pats)}
free = [m for m, c in enumerate(cells) if (c[0], c[1] - 1) not in anchors]      # cells of Z not fixed by a relation
edges = set()
for X in pats:
    for Y in pats:
        fixed = {pos[(a[0], a[1] + 1)]: (-X[pos[a]] - Y[pos[(a[0] + 1, a[1])]]) % Q for a in anchors}
        for vals in itertools.product(range(Q), repeat=len(free)):
            Z = [0] * n
            for m, v in zip(free, vals): Z[m] = v
            for m, v in fixed.items(): Z[m] = v
            edges.add(tuple(sorted({idx[X], idx[Y], idx[tuple(Z)]})))
loops = sum(1 for e in edges if len(e) == 1)
print("cells", n, "anchors", len(anchors), "patterns", len(pats), "edges", len(edges), "patterns that solve alone", loops, flush=True)
lo, hi, k = 0, len(pats) - loops, max(1, len(pats) * 2 // 27)
while True:
    cnf = CardEnc.atleast(lits=list(range(1, len(pats) + 1)), bound=k, top_id=len(pats), encoding=EncType.seqcounter)
    s = Cadical153(bootstrap_with=cnf.clauses)
    for e in edges: s.add_clause([-v for v in e])
    s.conf_budget(BUDGET); r = s.solve_limited(); s.delete()
    if r is True: lo = k; k += 1
    elif r is False: hi = k - 1; break
    else: break
size = str(lo) if lo == hi else "%d..%d" % (lo, hi)
print("largest solution-free set", size, "| density at least %.4f" % (lo / len(pats)), "| reciprocal at most %.2f" % (len(pats) / max(lo, 1)), flush=True)
