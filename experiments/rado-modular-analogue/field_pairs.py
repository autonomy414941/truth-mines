"""field_pairs.py Q N [SAMPLE] [BUDGET]: least number of colours of the non-zero elements of F = F_{Q^N} without a
monochromatic solution of x + b y + c z = 0, for admissible pairs (b, c) of F (no non-empty subset of 1, b, c sums
to 0). One pair is taken from each class under permuting the variables, scaling, and the Frobenius map; with SAMPLE
only that many classes, chosen at random. A SAT call that reaches BUDGET conflicts leaves the value as a range.
Each line: b c | kind | least number (or range). kind says which of b, c, b/c lie in the prime field or a proper subfield."""
import sys, itertools, random
from pysat.solvers import Cadical153
Q, N = int(sys.argv[1]), int(sys.argv[2]); SAMPLE = int(sys.argv[3]) if len(sys.argv) > 3 else 0
BUDGET = int(sys.argv[4]) if len(sys.argv) > 4 else 300000
q = Q ** N
def dig(a): return [(a // Q ** i) % Q for i in range(N)]
def num(d): return sum(v * Q ** i for i, v in enumerate(d))
def irreducible(f):                                   # f: low coefficients of a monic polynomial of degree N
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
MUL = [[mul(a, b) for b in range(q)] for a in range(q)]
ADD = [[num([(x + y) % Q for x, y in zip(dig(a), dig(b))]) for b in range(q)] for a in range(q)]
NEG = [num([(-x) % Q for x in dig(a)]) for a in range(q)]
INV = [0] * q
for a in range(1, q):
    for b in range(1, q):
        if MUL[a][b] == 1: INV[a] = b; break
def frob(a):
    r = 1
    for _ in range(Q): r = MUL[r][a]
    return r
def subfield_degree(a):                               # least d with a^(Q^d) = a
    x, d = frob(a), 1
    while x != a: x, d = frob(x), d + 1
    return d
def canon(b, c):
    best = None
    for t in itertools.permutations((1, b, c)):
        i = INV[t[0]]; bb, cc = MUL[t[1]][i], MUL[t[2]][i]
        for _ in range(N):
            bb, cc = frob(bb), frob(cc)
            if best is None or (bb, cc) < best: best = (bb, cc)
    return best
classes = set()
for b in range(1, q):
    for c in range(1, q):
        if 0 in (ADD[1][b], ADD[1][c], ADD[b][c], ADD[ADD[1][b]][c]): continue
        classes.add(canon(b, c))
classes = sorted(classes)
if SAMPLE and SAMPLE < len(classes): random.seed(1); classes = sorted(random.sample(classes, SAMPLE))
import os
if os.environ.get("PAIR"): classes = [tuple(int(t) for t in os.environ["PAIR"].split(","))]   # one given pair
print("field", q, "polynomial", f, "classes", len(classes), flush=True)
def chi(b, c):
    ic = INV[c]; edges = set()
    for x in range(1, q):
        for y in range(1, q):
            z = MUL[NEG[ADD[x][MUL[b][y]]]][ic]
            if z: edges.add(frozenset((x, y, z)))
    lo = 2
    for K in range(2, 40):
        s = Cadical153(); var = lambda v, k: (v - 1) * K + k + 1
        for v in range(1, q):
            s.add_clause([var(v, k) for k in range(K)])
            for k in range(1, K):
                if k >= v: s.add_clause([-var(v, k)])          # colour k first appears at a vertex above k
        for e in edges:
            for k in range(K): s.add_clause([-var(v, k) for v in e])
        s.conf_budget(BUDGET); r = s.solve_limited(); s.delete()
        if r is True: return (lo, K)
        if r is False: lo = K + 1
    return (lo, 40)
hist = {}
for b, c in classes:
    kind = "/".join(str(subfield_degree(t)) for t in (b, c, MUL[b][INV[c]]))
    lo, hi = chi(b, c)
    val = str(hi) if lo == hi else "%d..%d" % (lo, hi)
    hist[(kind, val)] = hist.get((kind, val), 0) + 1
    print(b, c, "|", kind, "|", val, flush=True)
print("degrees of b, c, b/c over the prime field | colours | classes")
for (kind, val), n in sorted(hist.items()): print(kind, "|", val, "|", n)
