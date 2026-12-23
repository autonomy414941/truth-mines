# Compare, pair by pair, the multiset of terms of the reported fermionic formula with the multiset of characters of
# the COMPUTED degeneration pieces A_0[M] (from a structure pickle), for formats beyond three rows.
import pickle, sys
from collections import Counter, defaultdict
from rule33 import qbinom, pmul, exact_char
from lp_compare import lp_terms
res = pickle.load(open(sys.argv[1], 'rb'))
def char(entry, n):
    br, left, blocks, dim, status = entry
    nbr = sum(b[-1] for b in br)
    poly = [1]
    for blk in blocks:
        m = left[blk[0][0]][blk[0][1]]
        poly = pmul(poly, qbinom(m + len(blk), len(blk)))
    out = [0] * (n + 1)
    for i, cf in enumerate(poly): out[i + nbr] += cf
    return tuple(out)
by = defaultdict(list)
for M, e in res.items():
    n = sum(map(sum, M))
    lam = tuple(x for x in (sum(r) for r in M) if x)
    mu = tuple(x for x in (sum(M[i][j] for i in range(len(M))) for j in range(len(M[0]))) if x)
    by[(lam, mu)].append(char(e, n))
same = tot = 0
for (lam, mu), mine in sorted(by.items()):
    terms = lp_terms(lam, mu)
    tot += 1
    if Counter(terms) == Counter(mine): same += 1
    elif tot - same <= 3: print("  differ", lam, mu, sorted(Counter(terms).items()), sorted(Counter(mine).items()))
print(sys.argv[1], ": pairs with pieces", tot, "| identical multisets of terms", same)
