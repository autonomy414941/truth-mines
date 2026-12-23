# Test: ch G_kappa(lam,mu)  ==  sum over M (margins lam,mu, conjectural 3x3 rule) with shell sums kappa of piece_char(M)
import sys
from kron import partitions
from supp_test import contingency
from rule33 import piece, piece_char
from funcmodel import G_char
def shells(M):
    return tuple(sum(M[i][j] for i in range(3) for j in range(3) if max(i, j) == k) for k in range(3))
nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
for n in range(nmin, nmax + 1):
    P3 = [l for l in partitions(n) if len(l) <= 3]
    bad = tot = 0
    for lam in P3:
        for mu in P3:
            L = lam + (0,) * (3 - len(lam)); Mu = mu + (0,) * (3 - len(mu))
            by = {}
            for M in contingency(L, Mu):
                if piece(M) is None: continue
                ch = piece_char(M, n)
                k = shells(M)
                cur = by.setdefault(k, [0] * (n + 1))
                for x in range(n + 1): cur[x] += ch[x]
            for kap in P3:
                K = kap + (0,) * (3 - len(kap))
                g = G_char(L, Mu, K)
                r = by.pop(K, [0] * (n + 1))
                tot += 1
                if list(g) != list(r):
                    bad += 1
                    if bad <= 6: print("  MISMATCH", lam, mu, "kappa", K, "G", g, "rule", r)
            if by:
                bad += 1
                print("  non-partition shells present", lam, mu, by)
    print("n=%d: (lam,mu,kappa) triples %d, mismatches %d" % (n, tot, bad), flush=True)
