"""First pass: for each non-regular triple (a, b, c), a x + b y = c z, find the largest N in a
ladder for which a 4-colouring of {1..N} without a monochromatic solution is found, or UNSAT."""
import sys, time, math, itertools, multiprocessing as mp
from pysat.solvers import Cadical153

K = int(sys.argv[1]); B = int(sys.argv[2]); LIMIT = float(sys.argv[3]); PROCS = int(sys.argv[4])
LADDER = [25, 50, 100, 200, 400, 800, 1600]

def solutions(a, b, c, N):
    out = []
    for x in range(1, N + 1):
        ax = a * x
        for y in range(1, N + 1):
            s = ax + b * y
            if s % c == 0:
                z = s // c
                if z <= N:
                    out.append((x, y, z))
                else:
                    break
    return out

def solve(a, b, c, N, limit):
    var = lambda n, k: (n - 1) * K + k + 1
    with Cadical153() as s:
        for n in range(1, N + 1):
            s.add_clause([var(n, k) for k in range(K)])
        s.add_clause([var(1, 0)])
        for x, y, z in solutions(a, b, c, N):
            for k in range(K):
                s.add_clause(list({-var(x, k), -var(y, k), -var(z, k)}))
        t = time.time()
        # Cadical153 in pysat has no interrupt; bound the work by conflicts instead
        s.conf_budget(int(limit * 20000)) if hasattr(s, "conf_budget") else None
        r = s.solve_limited(expect_interrupt=False) if hasattr(s, "solve_limited") else s.solve()
        return r, time.time() - t

def run(triple):
    a, b, c = triple
    best = 0; verdict = "sat-to-top"; spent = 0.0
    for N in LADDER:
        try:
            r, dt = solve(a, b, c, N, LIMIT)
        except Exception as e:
            verdict = "error:" + type(e).__name__; break
        spent += dt
        if r is True: best = N
        elif r is False: verdict = f"UNSAT at N={N}"; break
        else: verdict = f"unknown at N={N}"; break
    return a, b, c, best, verdict, round(spent, 1)

def triples(B):
    for c in range(1, B + 1):
        for a in range(1, B + 1):
            for b in range(a, B + 1):
                if math.gcd(math.gcd(a, b), c) != 1: continue
                if a == c or b == c or a + b == c: continue     # partition regular
                yield a, b, c

if __name__ == "__main__":
    todo = list(triples(B))
    print("triples", len(todo), "K", K, "B", B, flush=True)
    with mp.Pool(PROCS) as pool:
        for row in pool.imap_unordered(run, todo, chunksize=1):
            print(*row, sep="\t", flush=True)
    print("done", flush=True)
