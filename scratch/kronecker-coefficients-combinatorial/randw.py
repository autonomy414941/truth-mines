# Refinements d(M, nu) for arbitrary generic weights (no modularity assumed): how many distinct ones, and which of
# them consist only of pieces that are skew Specht modules with rows the cells of M.
# Usage: python3 randw.py "(4,2)" "(4,2)" samples
import sys, random, ast
from qm import refine, fmt_dec
from skewfit import fits
lam = ast.literal_eval(sys.argv[1]); mu = ast.literal_eval(sys.argv[2]); N = int(sys.argv[3])
seen = {}
for s in range(N):
    rnd = random.Random(s)
    tab = {}
    def om(i, j):
        if (i, j) not in tab: tab[(i, j)] = rnd.randrange(10**9)
        return tab[(i, j)]
    try:
        r = refine(lam, mu, om)
    except AssertionError as e:
        if 'generic' in str(e): continue
        raise
    key = tuple(sorted((M, tuple(sorted(d.items()))) for M, d in r.items()))
    seen.setdefault(key, []).append(s)
print(lam, mu, "distinct refinements:", len(seen))
for key, ss in sorted(seen.items(), key=lambda kv: -len(kv[1])):
    allfit = True; lines = []
    for M, d in key:
        f = fits(M, dict(d))
        allfit &= bool(f)
        lines.append("    %s : %s %s" % (M, fmt_dec(dict(d)), "" if f else "   [not skew]"))
    print("  refinement seen %d times, all pieces skew: %s" % (len(ss), allfit))
    for l in lines: print(l)
