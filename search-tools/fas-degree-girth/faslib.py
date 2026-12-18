import subprocess, os, random, itertools, sys
from collections import defaultdict

TMP = "/tmp/fas/work"
os.makedirs(TMP, exist_ok=True)

def run_cadical(clauses, nvars, tag="x", timeout=120):
    path = f"{TMP}/{tag}_{os.getpid()}.cnf"
    with open(path, "w") as f:
        f.write(f"p cnf {nvars} {len(clauses)}\n")
        for c in clauses:
            f.write(" ".join(str(x) for x in c) + " 0\n")
    try:
        r = subprocess.run(["cadical", "-q", path], capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, None
    out = r.stdout
    if "s SATISFIABLE" in out:
        model = []
        for line in out.splitlines():
            if line.startswith("v "):
                model += [int(x) for x in line[2:].split() if x != "0"]
        return True, model
    if "s UNSATISFIABLE" in out:
        return False, None
    return None, None

def directed_cycles(n, arcs, maxlen=None):
    """Enumerate simple directed cycles as tuples of arc indices. Canon: start = min vertex."""
    adj = defaultdict(list)
    for i, (u, v) in enumerate(arcs):
        adj[u].append((v, i))
    cycles = []
    for s in range(n):
        # DFS paths starting at s visiting vertices >= s, closing back to s
        stack = [(s, [s], [])]
        while stack:
            u, path, aidx = stack.pop()
            for (v, i) in adj[u]:
                if v == s and len(path) >= 3:
                    cycles.append(tuple(aidx + [i]))
                elif v > s and v not in path:
                    if maxlen is None or len(path) < maxlen:
                        stack.append((v, path + [v], aidx + [i]))
    return cycles

def directed_girth(n, arcs):
    # BFS from each vertex for shortest cycle through it
    adj = defaultdict(list)
    for (u, v) in arcs:
        adj[u].append(v)
    best = 10**9
    for s in range(n):
        dist = {s: 0}
        from collections import deque
        q = deque([s])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if v == s and dist[u] + 1 >= 3:
                    best = min(best, dist[u] + 1)
                elif v not in dist:
                    dist[v] = dist[u] + 1
                    q.append(v)
    return best

def rainbow_sat(n, arcs, k, cycles=None, tag="rb", timeout=120):
    """Exists arc k-coloring such that every directed cycle sees all k colors?"""
    a = len(arcs)
    if cycles is None:
        cycles = directed_cycles(n, arcs)
    # var(e,c) = e*k + c + 1
    def var(e, c): return e * k + c + 1
    clauses = []
    for e in range(a):
        clauses.append([var(e, c) for c in range(k)])
        for c1, c2 in itertools.combinations(range(k), 2):
            clauses.append([-var(e, c1), -var(e, c2)])
    for cyc in cycles:
        if len(cyc) < k:
            return False, None, cycles  # too short to see all colors (shouldn't happen if girth>=k... cycles of len<k can't)
        for c in range(k):
            clauses.append([var(e, c) for e in cyc])
    sat, model = run_cadical(clauses, a * k, tag=tag, timeout=timeout)
    if sat:
        pos = set(x for x in model if x > 0)
        col = [next(c for c in range(k) if var(e, c) in pos) for e in range(a)]
        return True, col, cycles
    return sat, None, cycles

def fas_le(n, arcs, k, cycles=None, tag="fas", timeout=120):
    """Exists feedback arc set of size <= k? Ranking encoding: order vars o(v,i) v before-level i.
    Arc (u,v) backward iff not (pos u < pos v). Count backward <= k via sequential counter on backward vars.
    Use level encoding: L[v][t] = pos(v) <= t, t=0..n-2. pos u < pos v iff exists t: L[u][t] & !L[v][t].
    Simpler: pairwise vars b(u,v) meaning u before v, total order via transitivity -- O(n^3) clauses, ok n<=32."""
    a = len(arcs)
    # pairwise var index
    idx = {}
    nv = 0
    for u in range(n):
        for v in range(n):
            if u < v:
                nv += 1
                idx[(u, v)] = nv  # true: u before v
    def before(u, v):
        if u < v: return idx[(u, v)]
        return -idx[(v, u)]
    clauses = []
    # transitivity
    for u, v, w in itertools.permutations(range(n), 3):
        clauses.append([-before(u, v), -before(v, w), before(u, w)])
    # backward vars for each arc: bw_e true iff arc u->v is backward (v before u) i.e. in FAS
    bw = []
    for e, (u, v) in enumerate(arcs):
        nv += 1
        bw.append(nv)
        # bw <-> before(v,u)
        b = before(v, u)
        clauses.append([-nv, b]); clauses.append([nv, -b])
    # cardinality bw count <= k : sequential counter
    if k == 0:
        for b in bw: clauses.append([-b])
    elif k < a:
        # s[i][j] for i in 0..a-2, j in 0..k-1
        sidx = {}
        for i in range(a - 1):
            for j in range(k):
                nv += 1; sidx[(i, j)] = nv
        clauses.append([-bw[0], sidx[(0, 0)]])
        for j in range(1, k): clauses.append([-sidx[(0, j)]])
        for i in range(1, a - 1):
            clauses.append([-bw[i], sidx[(i, 0)]])
            clauses.append([-sidx[(i - 1, 0)], sidx[(i, 0)]])
            for j in range(1, k):
                clauses.append([-bw[i], -sidx[(i - 1, j - 1)], sidx[(i, j)]])
                clauses.append([-sidx[(i - 1, j)], sidx[(i, j)]])
            clauses.append([-bw[i], -sidx[(i - 1, k - 1)]])
        clauses.append([-bw[a - 1], -sidx[(a - 2, k - 1)]])
    sat, model = run_cadical(clauses, nv, tag=tag, timeout=timeout)
    if sat:
        pos = set(x for x in model if x > 0)
        F = [e for e in range(a) if bw[e] in pos]
        return True, F
    return sat, None

def fas_exact(n, arcs, tag="fas", timeout=300):
    lo, hi = 0, len(arcs)
    # find min feasible
    best = None
    while lo <= hi:
        mid = (lo + hi) // 2
        sat, F = fas_le(n, arcs, mid, tag=tag, timeout=timeout)
        if sat is None: return None, None
        if sat:
            best = F; hi = mid - 1
        else:
            lo = mid + 1
    return (len(best) if best is not None else None), best

def verify_rainbow(n, arcs, col, k):
    cycles = directed_cycles(n, arcs)
    for cyc in cycles:
        if set(col[e] for e in cyc) != set(range(k)):
            return False
    return True

def verify_fas(n, arcs, F):
    F = set(F)
    rem = [arcs[i] for i in range(len(arcs)) if i not in F]
    return directed_girth(n, rem) == 10**9
