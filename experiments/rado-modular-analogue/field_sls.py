"""field_sls.py Q N SAMPLE SECONDS [KIND]: upper bounds, by the local search slshyper, for the least number of colours of
F_{Q^N} minus 0 without a monochromatic solution of x + b y + c z = 0. Classes of pairs (b, c) as in field_pairs.py;
KIND keeps the classes whose degrees of b, c, b/c over the prime field equal it, for example 4/4/4.
For each class the number of colours goes down from START until the search fails within SECONDS."""
import sys, itertools, random, subprocess, os
Q, N, SAMPLE, SECONDS = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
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
random.seed(2); classes = set(); tries = 0
while len(classes) < SAMPLE and tries < 200000:
    tries += 1; b, c = random.randrange(1, q), random.randrange(1, q)
    if 0 in (add(1, b), add(1, c), add(b, c), add(add(1, b), c)): continue
    if KIND and "/".join(str(degree(t)) for t in (b, c, M(b, inv(c)))) != KIND: continue
    classes.add(canon(b, c))
print("field", q, "polynomial", f, "classes", len(classes), "seconds per try", SECONDS, flush=True)
here = os.path.dirname(os.path.abspath(__file__))
for b, c in sorted(classes):
    ic = inv(c); edges = set()
    for x in range(1, q):
        for y in range(1, q):
            z = M(NEG[add(x, M(b, y))], ic)
            if z: edges.add(tuple(sorted({x, y, z})))
    text = "%d %d\n" % (q - 1, len(edges)) + "".join(" ".join(map(str, e + (0,) * (3 - len(e)))) + "\n" for e in edges)
    best = None
    for K in range(START, 2, -1):
        out = subprocess.run([os.path.join(here, "slshyper"), str(K), "1", SECONDS], input=text, capture_output=True, text=True).stdout
        if "best 0 recheck_bad 0" not in out: break
        best = K
    kind = "/".join(str(degree(t)) for t in (b, c, M(b, inv(c))))
    print(b, c, "|", kind, "| colouring found with", best, flush=True)
