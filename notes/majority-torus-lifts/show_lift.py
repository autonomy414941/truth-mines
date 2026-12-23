import itertools, sys
import numpy as np
from math import comb
from l2min import solve
k, d, r = map(int, sys.argv[1:4])
res, H, a, v0, y = solve(k, d, r, tl=600)
high = [S for m in range(d+1, k+1) for S in itertools.combinations(range(k), m)]
anf = lambda t: comb(t-1, r-1) % 2 if t >= r else 0
c = {S: anf(len(S)) + 2*int(y[i]) for i,S in enumerate(high)}
print("min sum a^2 =", int((a*a).sum()), " no-lift =", int((v0*v0).sum()))
for m in range(d+1, k+1):
    vals = sorted(int(a[i]) for i,S in enumerate(high) if len(S)==m)
    cs = sorted(c[S] for S in high if len(S)==m)
    print(f"level {m}: a_S multiset {dict((v, vals.count(v)) for v in sorted(set(vals)))}   c_T multiset {dict((v, cs.count(v)) for v in sorted(set(cs)))}")
# the lift with zero low Moebius coefficients except the ANF parity: z(x) = sum_{T<=x,|T|>d} c_T + [low ANF part]
byw = {}
for x in itertools.product([0,1], repeat=k):
    supp = [i for i in range(k) if x[i]]
    zval = sum(c[T] for m in range(d+1, len(supp)+1) for T in itertools.combinations(supp, m))
    zval += sum(anf(m)*comb(len(supp), m) for m in range(0, d+1))
    byw.setdefault(sum(x), []).append(zval)
for w in sorted(byw):
    vals = byw[w]
    print(f"weight {w}: z (mod deg<= {d} integer polys) values {dict((v, vals.count(v)) for v in sorted(set(vals)))}")
