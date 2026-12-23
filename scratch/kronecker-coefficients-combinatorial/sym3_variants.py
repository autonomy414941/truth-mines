import sys
from kron import partitions, kron
import funcN, sym3
nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
for n in range(nmin, nmax + 1):
    N = n
    funcN.setN(N); sym3._mats.clear(); sym3._sw.clear()
    PN = [l for l in partitions(n) if len(l) <= N]
    adj = [(i, i + 1) for i in range(N - 1)]
    cnt = {"adjacent-only != full": 0, "no-stabiliser != full": 0, "adjacent,no-stab != full": 0}
    tot = 0; ex = []
    for a, lam in enumerate(PN):
        for b, mu in enumerate(PN[:a + 1]):
            for nu in PN[:b + 1]:
                L, Mu, Nu = [x + (0,) * (N - len(x)) for x in (lam, mu, nu)]
                full = adjo = nost = adjnost = 0
                for kap in PN:
                    K = kap + (0,) * (N - len(kap))
                    full += sym3.Gsym_dim(L, Mu, Nu, K)
                    adjo += sym3.Gsym_dim(L, Mu, Nu, K, pairs=adj)
                    nost += sym3.Gsym_dim(L, Mu, Nu, K, use_stab=False)
                    adjnost += sym3.Gsym_dim(L, Mu, Nu, K, pairs=adj, use_stab=False)
                tot += 1
                g = kron(lam, mu, nu)
                assert full == g, (lam, mu, nu, full, g)
                if adjo != full:
                    cnt["adjacent-only != full"] += 1
                    if len(ex) < 6: ex.append((lam, mu, nu, "g", g, "adjacent-only", adjo))
                if nost != full: cnt["no-stabiliser != full"] += 1
                if adjnost != full: cnt["adjacent,no-stab != full"] += 1
    print("n=%d: triples %d" % (n, tot), cnt, flush=True)
    for e in ex: print("   ", e)
