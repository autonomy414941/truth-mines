# weight independence of the refinement d(M, nu) across strictly supermodular weights (S_n form, all nu)
import sys, random
from qm import refine
from kron import partitions
def mk(kind, seed):
    def om(i, j):
        rnd = random.Random(seed * 1000003 + i * 1009 + j)
        eps = rnd.randrange(1000)
        K = 10**7
        if kind == 'prod': return K * i * j + eps
        if kind == 'sq': return K * (i + j) ** 2 + eps
        if kind == 'exp': return K * 3 ** (i + j) + eps
        if kind == 'min': return K * (10 * min(i, j) + i * j) + eps
        if kind == 'i2j': return K * i * i * j + eps
        if kind == 'negsq': return K * (-(i - j) ** 2 * 3 + 20 * (i + j)) + eps
    return om
kinds = ['prod', 'sq', 'exp', 'min', 'i2j', 'negsq']
nmax = int(sys.argv[1]); maxrows = int(sys.argv[2])
bad = 0; tot = 0
for n in range(2, nmax + 1):
    parts = [p for p in partitions(n) if len(p) <= maxrows]
    for lam in parts:
        for mu in parts:
            if mu > lam: continue
            ref = None
            for kind in kinds:
                for seed in (1, 2):
                    try:
                        r = refine(lam, mu, mk(kind, seed))
                    except AssertionError as e:
                        if 'generic' in str(e): continue
                        raise
                    if ref is None: ref = (kind, seed, r)
                    elif r != ref[2]:
                        bad += 1
                        print("DIFF", lam, mu, kind, seed, "vs", ref[0], ref[1])
                        for M in sorted(set(r) | set(ref[2])):
                            if r.get(M) != ref[2].get(M): print("    ", M, r.get(M), ref[2].get(M))
            tot += 1
    print("n", n, "pairs", tot, "diffs", bad, flush=True)
