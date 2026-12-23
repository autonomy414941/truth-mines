import sys, io, contextlib, itertools, collections
from or_canon import run, canon
d, D, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
with contextlib.redirect_stdout(io.StringIO()):
    sols = run(d, D, k, k - 1)
N = 1 << k
pc = [bin(v).count('1') for v in range(N)]
def anf(bits, p=2):
    f = [(bits >> v) & 1 for v in range(N)]
    for i in range(k):
        for v in range(N):
            if v >> i & 1: f[v] = (f[v] - f[v ^ (1 << i)]) % p
    return f
def perm_apply(bits, perm):
    out = 0
    for v in range(N):
        w = 0
        for i in range(k):
            if v >> i & 1: w |= 1 << perm[i]
        if bits >> w & 1: out |= 1 << v
    return out
print("extensions:", len(sols))
seen = {}
for b in sols:
    orbit = set(); aut = 0
    for perm in itertools.permutations(range(k)):
        g = perm_apply(b, perm); orbit.add(g)
        if g == b: aut += 1
    key = min(orbit)
    if key in seen: continue
    seen[key] = aut
    c2 = anf(b, 2); c3 = anf(b ^ 1, 3)
    prof2 = [sum(1 for v in range(N) if c2[v] and pc[v] == j) for j in range(d + 1)]
    prof3 = [(sum(1 for v in range(N) if c3[v] == 1 and pc[v] == j), sum(1 for v in range(N) if c3[v] == 2 and pc[v] == j)) for j in range(D + 1)]
    wt = [sum(1 for v in range(N) if (b >> v & 1) and pc[v] == j) for j in range(k + 1)]
    print("class: |Aut|=%d orbit=%d  F2 monomials by degree %s  F3 coefficients (+1,-1) by degree %s  ones by level %s" % (aut, len(orbit), prof2, prof3, wt))
print("classes:", len(seen))
