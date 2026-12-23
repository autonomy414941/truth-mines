# Two-row check with the fast three-factor code (all pairs + stabiliser): for nu with at most two rows,
# sum_kappa dim G_kappa(lam,mu,nu) == g(lam,mu,nu) for all lam >= mu.
import sys
from kron import partitions, kron
import sym3gt
n = int(sys.argv[1]); maxrows = int(sys.argv[2]) if len(sys.argv) > 2 else n
parts = [p for p in partitions(n)]
two = [p for p in parts if len(p) <= 2]
big = [p for p in parts if len(p) <= maxrows]
bad = tot = 0
for a, lam in enumerate(big):
    for mu in big[:a + 1]:
        for nu in two:
            g = kron(lam, mu, nu)
            model = 0
            for kap in parts:
                if len(kap) < max(len(lam), len(mu)): continue
                if kap == (1,) * n:
                    if sym3gt.content_sum(lam) + sym3gt.content_sum(mu) + sym3gt.content_sum(nu) == -n * (n - 1) // 2: model += g
                    continue
                model += sym3gt.G_dim(lam, mu, nu, kap)
            tot += 1
            if model != g:
                bad += 1
                if bad <= 8: print("  MISMATCH", lam, mu, nu, "model", model, "g", g, flush=True)
    print("   lam", lam, "done; so far", tot, "triples,", bad, "mismatches", flush=True)
print("n=%d (lam,mu up to %d rows, nu two-row): triples %d, mismatches %d" % (n, maxrows, tot, bad))
