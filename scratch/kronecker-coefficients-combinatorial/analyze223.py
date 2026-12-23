import pickle, sys, random
from cone import *
dims = (2, 2, 3); N = 8
data = precompute(dims, N)
a, b, c = dims
cells = [(i, j, k) for i in range(a) for j in range(b) for k in range(c)]
res = pickle.load(open('scan_2x2x3_binary.pkl', 'rb'))
good = [r for r in res if r[0] == 0]
name = lambda t: "+".join(("%d*" % x if x > 1 else "") + "".join(str(u + 1) for u in cells[i]) for i, x in enumerate(t) if x)
seen = {}
for (viol, sup, pat, tb) in good:
    S = in_R(data, pat, tb)
    gens = tuple(sorted(indecomposables(S, N)))
    seen.setdefault(gens, []).append(pat)
print("distinct generator sets among %d zero-violation orders: %d" % (len(good), len(seen)))
stats = sorted(((len(g), max(sum(x) for x in g), len(v)) for g, v in seen.items()))
print("(#gens, max degree, #orders):", stats[:60])
pickle.dump(seen, open('gensets_2x2x3.pkl', 'wb'))
