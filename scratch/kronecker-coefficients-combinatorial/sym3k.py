# Per-kappa organisation of the three-factor model: for each partition kappa of n use N = len(kappa) points.
# Reports, for each n: (1) sum_kappa dim G_kappa vs g for all triples; (2) per-kappa comparison of variants:
#   full = all pairs + stabiliser,  adj = adjacent pairs + stabiliser,  fullns/adjns = same without stabiliser,
#   crys = number of triples of semistandard tableaux of content kappa with sum of eps_i <= kappa_{i+1} for all i.
import sys, itertools
from collections import defaultdict
from kron import partitions, kron
import funcN, sym3

def ssyt(shape, content):
    """all SSYT of given shape and content, as tuple of rows"""
    shape = [x for x in shape if x]
    N = len(content)
    res = []
    rows = [[0] * r for r in shape]
    cells = [(i, j) for i in range(len(shape)) for j in range(shape[i])]
    left = list(content)
    def rec(idx):
        if idx == len(cells):
            res.append(tuple(tuple(r) for r in rows)); return
        i, j = cells[idx]
        lo = 1
        if j > 0: lo = max(lo, rows[i][j - 1])
        if i > 0: lo = max(lo, rows[i - 1][j] + 1)
        for v in range(lo, N + 1):
            if left[v - 1] > 0:
                left[v - 1] -= 1; rows[i][j] = v
                rec(idx + 1)
                left[v - 1] += 1; rows[i][j] = 0
    rec(0)
    return res

def eps(T, i):
    """eps_i(T) = number of unmatched (i+1)'s in the reading word (rows bottom to top, left to right)"""
    word = [x for row in reversed(T) for x in row]
    # signature rule: i+1 -> '+'(needs a later i to cancel?)  Use standard convention: read word, i+1 is '(' ... 
    # e_i acts on unmatched i+1's where an (i+1) is matched with an i to its RIGHT in this reading word.
    unmatched_ip1 = 0; open_ip1 = 0
    for x in word:
        if x == i + 1: open_ip1 += 1
        elif x == i:
            if open_ip1 > 0: open_ip1 -= 1
    return open_ip1

if __name__ == "__main__":
    nmin, nmax = int(sys.argv[1]), int(sys.argv[2])
    maxlen = int(sys.argv[3]) if len(sys.argv) > 3 else 99
    for n in range(nmin, nmax + 1):
        parts = list(partitions(n))
        total = defaultdict(int)
        stats = defaultdict(int); examples = defaultdict(list)
        skipped = []
        for kap in parts:
            N = len(kap)
            if N > maxlen: skipped.append(kap); continue
            funcN.setN(N); sym3._mats.clear(); sym3._sw.clear()
            PN = [l for l in parts if len(l) <= N]
            adj = [(i, i + 1) for i in range(N - 1)]
            strict = len(set(kap)) == len(kap)
            tabs = {l: ssyt(l, kap) for l in PN}
            epsv = {l: [tuple(eps(T, i) for i in range(1, N)) for T in tabs[l]] for l in PN}
            for a, lam in enumerate(PN):
                for b, mu in enumerate(PN[:a + 1]):
                    for nu in PN[:b + 1]:
                        L, Mu, Nu = [x + (0,) * (N - len(x)) for x in (lam, mu, nu)]
                        full = sym3.Gsym_dim(L, Mu, Nu, kap)
                        total[(lam, mu, nu)] += full
                        adjo = sym3.Gsym_dim(L, Mu, Nu, kap, pairs=adj)
                        fullns = sym3.Gsym_dim(L, Mu, Nu, kap, use_stab=False)
                        adjns = sym3.Gsym_dim(L, Mu, Nu, kap, pairs=adj, use_stab=False)
                        crys = 0
                        for e1 in epsv[lam]:
                            for e2 in epsv[mu]:
                                for e3 in epsv[nu]:
                                    if all(e1[i] + e2[i] + e3[i] <= kap[i + 1] for i in range(N - 1)): crys += 1
                        stats["cases"] += 1
                        for name, x, y in (("adj!=full", adjo, full), ("adjns!=fullns", adjns, fullns), ("crys!=adjns", crys, adjns)):
                            if x != y:
                                stats[name] += 1
                                if strict: stats[name + " (strict kappa)"] += 1
                                if len(examples[name]) < 4: examples[name].append((kap, lam, mu, nu, x, y))
                        if strict and crys != full:
                            stats["strict: crys!=full"] += 1
                            if len(examples["strict: crys!=full"]) < 4: examples["strict: crys!=full"].append((kap, lam, mu, nu, crys, full))
        bad = 0
        if not skipped:
            for a, lam in enumerate(parts):
                for b, mu in enumerate(parts[:a + 1]):
                    for nu in parts[:b + 1]:
                        if total[(lam, mu, nu)] != kron(lam, mu, nu):
                            bad += 1
                            if bad <= 5: print("  TOTAL MISMATCH", lam, mu, nu, total[(lam, mu, nu)], kron(lam, mu, nu))
        print("n=%d: total mismatches %s; skipped kappa %s; stats %s" % (n, bad if not skipped else "n/a", skipped, dict(stats)), flush=True)
        for k, v in examples.items(): print("    ex", k, v)
