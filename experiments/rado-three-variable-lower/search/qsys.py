"""Digit-class colourings in a (possibly composite) base q for a x + b y = c z.

class(n) = (j mod m, n0 mod q^k) where n = q^j n0, q does not divide n0
("number of trailing zeros in base q mod m, and the last k digits above them").

Soundness of the constraint set (no density argument needed): let (x, y, z) be a solution in
positive integers and j = min(v_q x, v_q y, v_q z). Then (x, y, z)/q^j is a solution, not all
of its entries are divisible by q, and its class triple is that of (x, y, z) shifted by -j in the
first coordinate. Reduce it modulo Q = q^E. A residue r with v_q(r) <= E - k determines the class
of every integer in it; other residues are wildcards (any class). So every realised class triple
is, up to a shift, among the patterns produced by residue triples (X, Y, Z) mod Q with
a X + b Y = c Z (mod Q), not all divisible by q. Patterns are closed under multiplying all three
residues by a unit, which multiplies every n0 by that unit; we enumerate X over orbit
representatives only.
"""
import sys, json, math, itertools, time


def factor(n):
    out = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1; n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def default_E(a, b, c, q, k):
    fq = factor(q)
    extra = 0
    for co in (a, b, c):
        for p, e in fq.items():
            v = 0
            while co % p == 0:
                co //= p; v += 1
            extra = max(extra, -(-v // e))
    return k + 1 + extra


def patterns(a, b, c, q, m, k, E=None):
    """Returns set of patterns ((jx, nx), (jy, ny), (jz, nz)) with entries None for wildcards;
    j are true v_q of the normalised residues (not reduced mod m)."""
    if E is None:
        E = default_E(a, b, c, q, k)
    Q = q ** E
    qk = q ** k
    fq = factor(q)
    # class info per residue
    info = [None] * Q
    for r in range(1, Q):
        j = 0; n = r
        while n % q == 0:
            n //= q; j += 1
        if j <= E - k:
            info[r] = (j, n % qk)
    # orbit representatives of Z/Q under units: products of prime powers (0 allowed per prime via CRT)
    comps = []
    for p, e in fq.items():
        pe = p ** (e * E)
        other = Q // pe
        # CRT idempotent-like lift: residue = p^i mod pe, 1 mod other
        lifts = []
        for i in range(e * E + 1):
            target = (p ** i) % pe
            lifts.append((p, pe, target))
        comps.append(lifts)
    reps = []
    for combo in itertools.product(*comps):
        r = 0; M = 1
        for p, pe, target in combo:
            # combine r mod M with target mod pe
            inv = pow(M, -1, pe)
            r = r + M * (((target - r) * inv) % pe)
            M *= pe
        reps.append(r % Q)
    g = math.gcd(c, Q)
    Qg = Q // g
    cinv = pow(c // g, -1, Qg) if Qg > 1 else 0
    units_k = [u for u in range(1, qk) if math.gcd(u, q) == 1]
    base = set()
    for X in reps:
        aX = a * X
        xdiv = X % q == 0
        for Y in range(Q):
            s = (aX + b * Y) % Q
            if s % g:
                continue
            z0 = (s // g) * cinv % Qg
            ydiv = xdiv and Y % q == 0
            for i in range(g):
                Z = z0 + i * Qg
                if ydiv and Z % q == 0:
                    continue
                base.add((info[X], info[Y], info[Z]))
    out = set()
    for tr in base:
        for u in units_k:
            out.add(tuple(None if t is None else (t[0], t[1] * u % qk) for t in tr))
    return out, E


def constraints(a, b, c, q, m, k, E=None):
    """Clauses over class ids: list of tuples of class ids that must not be monochromatic
    (length 3, or length 2 when the third entry is a wildcard). Returns None if some pattern has
    two wildcards or forces a single class (no colouring can pass this test)."""
    pats, E = patterns(a, b, c, q, m, k, E)
    qk = q ** k
    cl = set()
    for tr in pats:
        det = [t for t in tr if t is not None]
        if len(det) <= 1:
            return None, E
        for s in range(m):
            ids = tuple(sorted({((t[0] + s) % m) * qk + t[1] for t in det}))
            if len(ids) == 1:
                return None, E
            cl.add(ids)
    return cl, E


def cls(n, q, m, k):
    j = 0
    while n % q == 0:
        n //= q; j += 1
    return (j % m) * q ** k + n % q ** k


def colour(clauses, K=4, budget=200000):
    from pysat.solvers import Cadical153
    used = sorted({x for t in clauses for x in t})
    idx = {x: i for i, x in enumerate(used)}
    var = lambda n, c: idx[n] * K + c + 1
    with Cadical153() as s:
        for n in used:
            s.add_clause([var(n, c) for c in range(K)])
        s.add_clause([var(used[0], 0)])
        for t in clauses:
            for c in range(K):
                s.add_clause([-var(n, c) for n in t])
        s.conf_budget(budget)
        r = s.solve_limited(expect_interrupt=False)
        if r is None:
            return "unknown"
        if not r:
            return None
        model = set(l for l in s.get_model() if l > 0)
        return {n: next(c for c in range(K) if var(n, c) in model) for n in used}


def brute(a, b, c, q, m, k, col, N):
    cl = [None] + [col.get(cls(n, q, m, k), 0) for n in range(1, N + 1)]
    cnt = 0
    for x in range(1, N + 1):
        for y in range(1, N + 1):
            s = a * x + b * y
            if s > c * N:
                break
            if s % c == 0:
                z = s // c
                cnt += 1
                assert not (cl[x] == cl[y] == cl[z]), (a, b, c, x, y, z)
    return cnt


def candidates(a, b, c, maxsize, maxQ, qmax):
    prs = sorted(set(factor(a)) | set(factor(b)) | set(factor(c)) | {2, 3, 5, 7})
    out = []
    for q in range(2, qmax + 1):
        if not set(factor(q)) <= set(prs) | {11, 13}:
            continue
        for k in (1, 2):
            for m in (1, 2, 3, 4, 5, 6):
                E = default_E(a, b, c, q, k)
                size = m * q ** k
                if size <= maxsize and q ** E <= maxQ:
                    out.append((size, q ** E, q, m, k))
    out.sort()
    return [(q, m, k) for _, _, q, m, k in out]


def run(job):
    (a, b, c), maxsize, maxQ, qmax = job
    t0 = time.time()
    tried = 0; unknown = []
    for q, m, k in candidates(a, b, c, maxsize, maxQ, qmax):
        tried += 1
        cl, E = constraints(a, b, c, q, m, k)
        if cl is None:
            continue
        col = colour(cl)
        if col == "unknown":
            unknown.append((q, m, k)); continue
        if col is not None:
            nsol = brute(a, b, c, q, m, k, col, 500)
            return {"abc": [a, b, c], "systems": [["q", q, m, k]], "E": E, "nclauses": len(cl),
                    "col": {str(n): v for n, v in sorted(col.items())}, "tried": tried,
                    "secs": round(time.time() - t0, 1), "brute500": nsol}
    return {"abc": [a, b, c], "systems": None, "tried": tried, "unknown": unknown,
            "secs": round(time.time() - t0, 1), "limits": [maxsize, maxQ, qmax]}


if __name__ == "__main__":
    import multiprocessing as mp
    procs, maxsize, maxQ, qmax, outf = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    todo = []
    for arg in sys.argv[6:]:
        if arg.startswith("@"):
            todo += [tuple(map(int, l.split(","))) for l in open(arg[1:]).read().split()]
        elif arg.startswith("ALL="):
            import filter as flt
            todo += list(flt.triples(int(arg[4:])))
        else:
            todo.append(tuple(map(int, arg.split(","))))
    with mp.Pool(procs) as pool, open(outf, "a") as f:
        for res in pool.imap_unordered(run, [(t, maxsize, maxQ, qmax) for t in todo], chunksize=1):
            f.write(json.dumps(res) + "\n"); f.flush()
            print(res["abc"], res["systems"], res.get("E"), res["tried"], res["secs"], res.get("unknown"), flush=True)
    print("done", flush=True)
