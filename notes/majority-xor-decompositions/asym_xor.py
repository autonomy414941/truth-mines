# Asymmetric XOR decompositions MAJ_n = a (+) b with deg_2(a) <= d, deg_3(b) <= D (b Boolean). CP-SAT feasibility.
import sys, itertools, time
from ortools.sat.python import cp_model
def solve(n, d, D, tl=120.0, target=None, workers=2):
    h = (n+1)//2
    N = 1 << n
    wt = [bin(x).count('1') for x in range(N)]
    tgt = target if target is not None else [1 if wt[x] >= h else 0 for x in range(N)]
    m = cp_model.CpModel()
    b = [m.NewBoolVar(f'b{x}') for x in range(N)]
    # F2: XOR of (b + tgt) over every (d+1)-dim subcube is 0
    if d + 1 <= n:
        for I in itertools.combinations(range(n), d+1):
            mask = sum(1 << i for i in I)
            subs = []
            s = 0
            while True:
                subs.append(s)
                s = (s - mask) & mask
                if s == 0: break
            for base in range(N):
                if base & mask: continue
                pts = [base | s for s in subs]
                par = 0
                for p in pts: par ^= tgt[p]
                lits = [b[p] for p in pts]
                if par == 0:
                    m.AddBoolXOr(lits + [True])   # XOR(lits) = 0  <=> XOR(lits, True) = 1
                else:
                    m.AddBoolXOr(lits)
    # F3: alternating sum of b over every (D+1)-dim subcube is 0 mod 3
    if D + 1 <= n:
        for I in itertools.combinations(range(n), D+1):
            mask = sum(1 << i for i in I)
            subs = []
            s = 0
            while True:
                subs.append(s)
                s = (s - mask) & mask
                if s == 0: break
            half = 1 << D
            for base in range(N):
                if base & mask: continue
                k = m.NewIntVar(-(half//3) - 1, half//3 + 1, '')
                m.Add(sum((1 if wt[s] % 2 == 0 else -1) * b[base | s] for s in subs) == 3 * k)
    m.Add(b[0] == 0) if False else None
    sol = cp_model.CpSolver()
    sol.parameters.max_time_in_seconds = tl
    sol.parameters.num_workers = workers
    t0 = time.time()
    st = sol.Solve(m)
    name = {cp_model.OPTIMAL:'FEASIBLE', cp_model.FEASIBLE:'FEASIBLE', cp_model.INFEASIBLE:'INFEASIBLE', cp_model.UNKNOWN:'UNKNOWN'}.get(st, str(st))
    bt = [sol.Value(v) for v in b] if name == 'FEASIBLE' else None
    return name, time.time() - t0, bt
if __name__ == '__main__':
    n = int(sys.argv[1]); tl = float(sys.argv[2])
    pairs = [tuple(int(t) for t in p.split(',')) for p in sys.argv[3:]]
    for d, D in pairs:
        name, t, bt = solve(n, d, D, tl)
        print(f'n={n} d2={d} D3={D}: {name} ({t:.1f}s)', flush=True)
