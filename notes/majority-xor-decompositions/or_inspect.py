import sys, collections, itertools
from or_ext import run
d, D, k = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    sols = run(d, D, k)
N = 1 << k
pc = [bin(v).count('1') for v in range(N)]
def anf(bits):
    f = [(bits >> v) & 1 for v in range(N)]
    for i in range(k):
        for v in range(N):
            if v >> i & 1: f[v] ^= f[v ^ (1 << i)]
    return f
def walsh(vals):
    w = [1 - 2 * t for t in vals]
    for i in range(k):
        for v in range(N):
            if not v >> i & 1:
                a, b = w[v], w[v | (1 << i)]
                w[v], w[v | (1 << i)] = a + b, a - b
    return w
spec = collections.Counter(); degprof = collections.Counter()
for bits in sols:
    f = [(bits >> v) & 1 for v in range(N)]
    at = [f[v] ^ (pc[v] & 1) for v in range(N)]       # a + sum x_i
    w = walsh(at)
    spec[tuple(sorted(collections.Counter(abs(t) for t in w).items()))] += 1
    c = anf(bits)
    degprof[tuple(sum(1 for v in range(N) if c[v] and pc[v] == j) for j in range(1, d + 1))] += 1
print("solutions", len(sols))
print("abs Walsh spectra of a+parity:", spec.most_common(6))
print("monomial counts by degree (top 8):", degprof.most_common(8), "distinct", len(degprof))
