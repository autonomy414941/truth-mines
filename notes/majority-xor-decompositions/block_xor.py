# Block-symmetric XOR decompositions: variables split into blocks of sizes n_i; a depends on (w_i mod 2^t_i), b on (w_i mod 3^s_i).
# Feasible iff bipartite labelled graph (u-node, v-node, label=MAJ) has no odd cycle. Degrees: d<=sum(2^t_i-1) capped by n_i, D<=sum(3^s_i-1) capped by n_i.
import itertools, sys
def feasible(sizes, ts, ss, thr):
    parent = {}; par = {}
    def find(x):
        if parent.setdefault(x, x) == x:
            par.setdefault(x, 0); return x, 0
        r, p = find(parent[x]); p ^= par[x]; parent[x] = r; par[x] = p; return r, p
    for ws in itertools.product(*[range(s+1) for s in sizes]):
        u = ('u',) + tuple(w % (2**t) for w, t in zip(ws, ts))
        v = ('v',) + tuple(w % (3**s) for w, s in zip(ws, ss))
        lab = 1 if sum(ws) >= thr else 0
        ru, pu = find(u); rv, pv = find(v)
        if ru == rv:
            if pu ^ pv != lab: return False
        else:
            parent[ru] = rv; par[ru] = pu ^ pv ^ lab
    return True
def degs(sizes, ts, ss):
    d = sum(min(2**t - 1, s) for t, s in zip(ts, sizes))
    D = sum(min(3**s_ - 1, s) for s_, s in zip(ss, sizes))
    return d, D
def partitions(n, maxparts, minpart=1):
    if maxparts == 0:
        if n == 0: yield ()
        return
    if n == 0: yield (); return
    for first in range(minpart, n+1):
        for rest in partitions(n-first, maxparts-1, first):
            yield (first,) + rest
def run(n, maxparts=3):
    thr = (n+1)//2
    best = {}
    for sizes in partitions(n, maxparts):
        k = len(sizes)
        tr = [range(0, (s).bit_length()+1) for s in sizes]
        sr = [range(0, 1 + next(e for e in range(10) if 3**e > s)) for s in sizes]
        for ts in itertools.product(*tr):
            for ss in itertools.product(*sr):
                d, D = degs(sizes, ts, ss)
                if d in best and best[d][0] <= D: continue
                if feasible(sizes, ts, ss, thr):
                    best[d] = (D, sizes, ts, ss)
    front = []; last = None
    for d in sorted(best):
        if last is None or best[d][0] < last: front.append((d,)+best[d]); last = best[d][0]
    return front
if __name__ == '__main__':
    for n in [int(a) for a in sys.argv[2:]]:
        print(n, flush=True)
        for row in run(n, int(sys.argv[1])): print('   d2,D3 =', row[0], row[1], ' blocks', row[2], ' t', row[3], ' s', row[4], flush=True)
