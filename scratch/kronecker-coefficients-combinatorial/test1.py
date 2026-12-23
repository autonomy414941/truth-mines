from kron import *
import itertools, sys
n = int(sys.argv[1])
perms = list(itertools.permutations(range(1, n + 1)))
sh = {p: shape(p) for p in perms}
cnt = Counter()
for s in perms:
    for t in perms:
        cnt[(sh[s], sh[t], sh[compose(s, t)])] += 1
bad = 0
for lam in partitions(n):
    for mu in partitions(n):
        for nu in partitions(n):
            exp = kron(lam, mu, nu) * dimf(lam) * dimf(mu) * dimf(nu)
            if cnt[(lam, mu, nu)] != exp:
                bad += 1
                if bad <= 10: print("MISMATCH", lam, mu, nu, cnt[(lam, mu, nu)], exp)
print("n=", n, "bad=", bad)
