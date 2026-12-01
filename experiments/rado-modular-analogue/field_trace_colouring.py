"""field_trace_colouring.py Q N [SAMPLE]: check the colouring with N Q^2 (Q - 1) colours of the non-zero elements of
F = F_{Q^N} for x + b y + c z = 0, for SAMPLE random pairs (b, c) with 1 + b + c != 0 (default 20).
With s = 1 + b + c and g_1, ..., g_N a basis of F over the prime field, put T_i = g_i / s. The colour of w is
(i, tr(T_i w), tr(T_i b w), tr(T_i c w)) for the least i with tr(g_i w) != 0. A solution has
tr(T x) + tr(T b y) + tr(T c z) = 0 for every T, and in one colour class this sum is tr(g_i w) != 0."""
import sys, itertools, random
Q, N = int(sys.argv[1]), int(sys.argv[2]); SAMPLE = int(sys.argv[3]) if len(sys.argv) > 3 else 20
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
gen = next(g for g in range(2, q) if len({1} | set(itertools.accumulate([g] * (q - 2), mul))) == q - 1)
EXP = [1]
for _ in range(q - 2): EXP.append(mul(EXP[-1], gen))
LOG = {a: i for i, a in enumerate(EXP)}
def M(a, b): return 0 if a == 0 or b == 0 else EXP[(LOG[a] + LOG[b]) % (q - 1)]
def inv(a): return EXP[(-LOG[a]) % (q - 1)]
def trace(a):                                   # a + a^Q + ... + a^(Q^(N-1)), an element of the prime field
    t, x = 0, a
    for _ in range(N):
        t = add(t, x); x = 0 if x == 0 else EXP[(LOG[x] * Q) % (q - 1)]
    assert t < Q
    return t
TR = [trace(a) for a in range(q)]
basis = [Q ** i for i in range(N)]              # 1, u, ..., u^(N-1)
random.seed(3); worst = 0; pairs = 0
while pairs < SAMPLE:
    b, c = random.randrange(1, q), random.randrange(1, q); s = add(add(1, b), c)
    if s == 0: continue
    pairs += 1; T = [M(g, inv(s)) for g in basis]
    def colour(w):
        i = next(i for i, g in enumerate(basis) if TR[M(g, w)])
        return (i, TR[M(T[i], w)], TR[M(T[i], M(b, w))], TR[M(T[i], M(c, w))])
    col = [None] + [colour(w) for w in range(1, q)]
    ic = inv(c); bad = 0
    for x in range(1, q):
        for y in range(1, q):
            z = M(NEG[add(x, M(b, y))], ic)
            if z and col[x] == col[y] == col[z]: bad += 1
    used = len(set(col[1:])); worst = max(worst, used)
    if bad: print("b", b, "c", c, "MONOCHROMATIC SOLUTIONS", bad, flush=True)
print("field", q, "pairs checked", pairs, "most colours used", worst, "bound", N * Q * Q * (Q - 1), flush=True)
