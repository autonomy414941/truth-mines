# For each 0/1 sequence s of exact F_2-degree a (periodic with period P = least power of 2 exceeding a), compute
#   delta(s) = max over n in [P, nmax] of (n + 1 - deg_3(s restricted to [0,n]))     (the sum inequality says delta <= a)
#   nu(s)    = number of non-trivial P-th roots of unity in the Fourier support of s (the period lemma gives delta <= nu)
import sys, cmath
from math import comb
def stats(a, nmax):
    P = 1
    while P <= a: P *= 2
    out = {}
    for cbits in range(1 << a):
        coef = [(cbits >> j) & 1 for j in range(a)] + [1]
        per = [sum(coef[j] * comb(w, j) for j in range(a + 1)) & 1 for w in range(P)]
        nu = 0
        for t in range(1, P):
            z = sum(per[w] * cmath.exp(-2j * cmath.pi * t * w / P) for w in range(P))
            if abs(z) > 1e-9: nu += 1
        seq = [per[w % P] for w in range(nmax + 1)]
        # Newton coefficients mod 3 at 0
        cur = seq[:]; c = []
        for j in range(nmax + 1):
            c.append(cur[0] % 3)
            cur = [(cur[i + 1] - cur[i]) % 3 for i in range(len(cur) - 1)]
        delta = 0
        for n in range(P, nmax + 1):
            b = max(j for j in range(n + 1) if c[j])
            delta = max(delta, n + 1 - b)
        out[(nu, delta)] = out.get((nu, delta), 0) + 1
    return P, out
for a in range(1, int(sys.argv[1]) + 1):
    P, out = stats(a, int(sys.argv[2]))
    print(f"deg_2 = {a} (period {P}): counts by (nu, delta): {dict(sorted(out.items()))};  max delta = {max(d for (_, d) in out)}", flush=True)
