import pickle, sys, random
from cone import *
dims = (2, 2, 3); N = 8
a, b, c = dims
cells = [(i, j, k) for i in range(a) for j in range(b) for k in range(c)]
seen = pickle.load(open('gensets_2x2x3.pkl', 'rb'))
name = lambda t: "+".join(("%d*" % x if x > 1 else "") + "".join(str(u + 1) for u in cells[i]) for i, x in enumerate(t) if x)
items = sorted(seen.items(), key=lambda kv: (len(set(i for g in kv[0] for i, x in enumerate(g) if x)), -len(kv[1])))
out = []
for gens, pats in items:
    sup = sorted(set(i for g in gens for i, x in enumerate(g) if x))
    rank, fac, lin = facets_of_cone(list(gens))
    maxcoef = max(abs(x) for f in fac for x in f)
    out.append((len(sup), len(fac), maxcoef, gens, pats, fac, rank))
out.sort(key=lambda x: (x[1], x[2], x[0]))
print("(support, #facets, max |coef|, rank) over the 135 semigroups:")
from collections import Counter
print(sorted(Counter((o[0], o[1], o[2], o[6]) for o in out).items()))
for o in out[:3]:
    sup, nf, mc, gens, pats, fac, rank = o
    print("=" * 70)
    print("example order (cells with weight 1):", [("".join(str(u + 1) for u in cells[i])) for i in range(len(cells)) if pats[0][i]], " (#orders giving it: %d)" % len(pats))
    for g in gens: print("  deg %d: %s" % (sum(g), name(g)))
    print("rank", rank + 1, "facets", nf)
    for f in fac:
        pos = " + ".join(("%d*" % f[i] if f[i] != 1 else "") + "t" + "".join(str(u + 1) for u in cells[i]) for i in range(len(cells)) if f[i] > 0)
        neg = " + ".join(("%d*" % -f[i] if f[i] != -1 else "") + "t" + "".join(str(u + 1) for u in cells[i]) for i in range(len(cells)) if f[i] < 0)
        print("   %s >= %s" % (pos or "0", neg or "0"))
