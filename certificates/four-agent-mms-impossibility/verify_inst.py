"""Independent check of an n-agent MMS-impossibility instance.
Input: JSON list of n valuation rows (ints), T, theta.
Checks: (a) each agent has a partition into n bundles each worth >= T;
        (b) no allocation gives every agent >= theta (exhaustive subset DP)."""
import sys, json
from functools import lru_cache
V = json.loads(sys.argv[1]); T = int(sys.argv[2]); TH = int(sys.argv[3])
n = len(V); m = len(V[0]); F = 1 << m; FULL = F - 1
val = [[0]*F for _ in range(n)]
for i in range(n):
    for S in range(1, F):
        low = S & -S; j = low.bit_length()-1
        val[i][S] = val[i][S ^ low] + V[i][j]
def can_partition(i, k, thr):
    # can FULL be split into k bundles each worth >= thr for agent i?
    @lru_cache(maxsize=None)
    def f(mask, k):
        if k == 0: return mask == 0  # leftover must be empty? no: leftover can join any bundle
        if k == 1: return val[i][mask] >= thr
        # choose bundle containing lowest item of mask
        low = mask & -mask; rest = mask ^ low; S = rest
        while True:
            B = S | low
            if val[i][B] >= thr and f(mask ^ B, k-1): return True
            if S == 0: break
            S = (S-1) & rest
        return False
    return f(FULL, k)
okA = all(can_partition(i, n, T) for i in range(n))
# (b) DP: reach[k] = set of masks usable by agents 0..k-1 each getting a bundle >= TH (bundles disjoint)
acc = [[S for S in range(F) if val[i][S] >= TH] for i in range(n)]
# minimal acceptable sets suffice
def minimal(lst):
    s = set(lst); out = []
    for S in lst:
        if all(not ((S ^ (1<<j)) in s) for j in range(m) if S >> j & 1): out.append(S)
    return out
mins = [minimal(a) for a in acc]
cur = {0}
for i in range(n):
    nxt = set()
    for used in cur:
        for S in mins[i]:
            if S & used == 0: nxt.add(used | S)
    cur = nxt
    if not cur: break
print('partitions_ok', okA, 'allocation_exists', bool(cur), 'n', n, 'm', m, 'T', T, 'theta', TH,
      'ratio_bound', (TH-1)/T if okA and not cur else None)
