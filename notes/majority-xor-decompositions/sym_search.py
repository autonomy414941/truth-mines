# XOR decompositions of MAJ_n invariant under a given permutation group (generators), CP-SAT.
import sys, itertools, time
from ortools.sat.python import cp_model
def solve(n, d, D, gens, tl=120.0, workers=2, thr=None):
    h = (n+1)//2 if thr is None else thr
    N = 1 << n
    wt = [bin(x).count('1') for x in range(N)]
    tgt = [1 if wt[x] >= h else 0 for x in range(N)]
    # orbits
    rep = list(range(N))
    def find(x):
        while rep[x] != x:
            rep[x] = rep[rep[x]]; x = rep[x]
        return x
    for g in gens:
        for x in range(N):
            y = 0
            for i in range(n):
                if x >> i & 1: y |= 1 << g[i]
            a, b_ = find(x), find(y)
            if a != b_: rep[a] = b_
    m = cp_model.CpModel()
    var = {}
    b = []
    for x in range(N):
        r = find(x)
        if r not in var: var[r] = m.NewBoolVar(f'b{r}')
        b.append(var[r])
    for (deg, mod) in ((d, 2), (D, 3)):
        if deg + 1 > n: continue
        for I in itertools.combinations(range(n), deg+1):
            mask = sum(1 << i for i in I)
            subs = []; s = 0
            while True:
                subs.append(s); s = (s - mask) & mask
                if s == 0: break
            for base in range(N):
                if base & mask: continue
                pts = [base | s for s in subs]
                if mod == 2:
                    par = 0
                    for p in pts: par ^= tgt[p]
                    # count multiplicity of each var mod 2
                    cnt = {}
                    for p in pts: cnt[b[p].Index()] = cnt.get(b[p].Index(), 0) ^ 1
                    lits = [v for v in set(b[p] for p in pts) if cnt[v.Index()]]
                    if not lits:
                        if par: m.Add(0 == 1)
                        continue
                    m.AddBoolXOr(lits + [True]) if par == 0 else m.AddBoolXOr(lits)
                else:
                    half = 1 << deg
                    k = m.NewIntVar(-(half//3) - 1, half//3 + 1, '')
                    m.Add(sum((1 if wt[s] % 2 == 0 else -1) * b[base | s] for s in subs) == 3 * k)
    sol = cp_model.CpSolver(); sol.parameters.max_time_in_seconds = tl; sol.parameters.num_workers = workers
    t0 = time.time(); st = sol.Solve(m)
    name = {cp_model.OPTIMAL:'FEASIBLE', cp_model.FEASIBLE:'FEASIBLE', cp_model.INFEASIBLE:'INFEASIBLE'}.get(st, 'UNKNOWN')
    return name, time.time() - t0, ([sol.Value(v) for v in b] if name == 'FEASIBLE' else None), len(var)
def young(parts):
    gens = []; n = sum(parts); off = 0
    for p in parts:
        if p >= 2:
            g = list(range(n)); g[off], g[off+1] = g[off+1], g[off]; gens.append(g)
            g = list(range(n))
            for i in range(p): g[off+i] = off + (i+1) % p
            gens.append(g)
        off += p
    return gens
if __name__ == '__main__':
    n = int(sys.argv[1]); d = int(sys.argv[2]); D = int(sys.argv[3]); tl = float(sys.argv[4])
    for spec in sys.argv[5:]:
        if spec == 'cyc': gens = [[(i+1) % n for i in range(n)]]
        elif spec == 'none': gens = []
        else: gens = young([int(t) for t in spec.split('+')])
        name, t, bt, nv = solve(n, d, D, gens, tl)
        print(f'n={n} (d2,D3)=({d},{D}) sym={spec} orbits={nv}: {name} ({t:.1f}s)', flush=True)
