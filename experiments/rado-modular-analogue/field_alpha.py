"""field_alpha.py Q N SAMPLE BUDGET [KIND]: the largest subset of F_{Q^N} minus 0 without a solution of x + b y + c z = 0
(x, y, z in the subset, not necessarily distinct), by a SAT solver with a cardinality constraint, for SAMPLE classes of
pairs (b, c). KIND as in field_sls.py. Prints the size, or a range when a call reaches BUDGET conflicts, and the
quotient (Q^N - 1) / size, a lower bound for the number of colours."""
import sys, itertools, random, subprocess, os
Q, N, SAMPLE, BUDGET = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
KIND = sys.argv[5] if len(sys.argv) > 5 else ""
START = int(os.environ.get("START", "10"))
q = Q ** N
def dig(a): return [(a // Q ** i) % Q for i in range(N)]
def num(d): return sum(v * Q ** i for i, v in enumerate(d))
def irreducible(f):
    def rem(a, b):
        a = list(a)
        while len(a) >= len(b):
            c = a[-1]
            if c:
                for i in range(len(b)): a[len(a) - len(b) + i] = (a[len(a) - len(b) + i] - c * b[i]) % Q
            a.pop()
        return a
    full = list(f) + [1]
    return not any(not any(rem(full, list(g) + [1])) for d in range(1, N // 2 + 1) for g in itertools.product(range(Q), repeat=d))
f = next(g for g in itertools.product(range(Q), repeat=N) if g[0] and irreducible(g))
def mul(a, b):
    r = [0] * (2 * N - 1); A, B = dig(a), dig(b)
    for i in range(N):
        if A[i]:
            for j in range(N): r[i + j] = (r[i + j] + A[i] * B[j]) % Q
    for k in range(2 * N - 2, N - 1, -1):
        c = r[k]
        if c:
            for i in range(N): r[k - N + i] = (r[k - N + i] - c * f[i]) % Q
    return num(r[:N])
D = [dig(a) for a in range(q)]
def add(a, b): return num([(x + y) % Q for x, y in zip(D[a], D[b])])
NEG = [num([(-x) % Q for x in D[a]]) for a in range(q)]
# multiplication through logarithms to a generator
gen = next(g for g in range(2, q) if len({1} | set(itertools.accumulate([g] * (q - 2), mul))) == q - 1)
EXP = [1]
for _ in range(q - 2): EXP.append(mul(EXP[-1], gen))
LOG = {a: i for i, a in enumerate(EXP)}
def M(a, b): return 0 if a == 0 or b == 0 else EXP[(LOG[a] + LOG[b]) % (q - 1)]
def inv(a): return EXP[(-LOG[a]) % (q - 1)]
def frob(a): return 0 if a == 0 else EXP[(LOG[a] * Q) % (q - 1)]
def degree(a):
    x, d = frob(a), 1
    while x != a: x, d = frob(x), d + 1
    return d
def canon(b, c):
    best = None
    for t in itertools.permutations((1, b, c)):
        i = inv(t[0]); bb, cc = M(t[1], i), M(t[2], i)
        for _ in range(N):
            bb, cc = frob(bb), frob(cc)
            if best is None or (bb, cc) < best: best = (bb, cc)
    return best
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
random.seed(2); classes = set(); tries = 0
while len(classes) < SAMPLE and tries < 200000:
    tries += 1; b, c = random.randrange(1, q), random.randrange(1, q)
    if 0 in (add(1, b), add(1, c), add(b, c), add(add(1, b), c)): continue
    if KIND and "/".join(str(degree(t)) for t in (b, c, M(b, inv(c)))) != KIND: continue
    classes.add(canon(b, c))
print("field", q, "polynomial", f, "classes", len(classes), flush=True)
for b, c in sorted(classes):
    ic = inv(c); edges = set()
    for x in range(1, q):
        for y in range(1, q):
            z = M(NEG[add(x, M(b, y))], ic)
            if z: edges.add(tuple(sorted({x, y, z})))
    lo, hi = 1, q - 1; k = max(2, (q - 1) // 14)
    while True:
        cnf = CardEnc.atleast(lits=list(range(1, q)), bound=k, top_id=q, encoding=EncType.seqcounter)
        s = Cadical153(bootstrap_with=cnf.clauses)
        for e in edges: s.add_clause([-v for v in e])
        s.conf_budget(BUDGET); r = s.solve_limited(); s.delete()
        if r is True: lo = k; k += 1
        elif r is False: hi = k - 1; break
        else: break
    kind = "/".join(str(degree(t)) for t in (b, c, M(b, inv(c))))
    size = str(lo) if hi == lo else "%d..%d" % (lo, hi)
    print(b, c, "|", kind, "| largest solution-free set", size, "| (q-1)/size at most %.2f" % ((q - 1) / lo), flush=True)
