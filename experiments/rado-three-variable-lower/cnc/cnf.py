"""cnf.py a b c K N TRIPLES OUT.cnf [SYM]: DIMACS for "K-colouring of {1..N} with no monochromatic
triple of TRIPLES". Each triple is checked to be a solution of a x + b y = c z in {1..N}.
Variable (n-1)*K + k + 1 (k = 0..K-1): "n has colour k".
Clauses, in this order: for n = 1..N the clause "n has some colour"; symmetry clauses; for each
triple in file order and each k the clause "not all of x, y, z have colour k" (literals sorted
by variable, duplicates merged).
SYM = s1,s2,...,sm (numbers): colours are named in order of first appearance along s1, s2, ...:
  s1 has colour 0, and for i >= 2, k >= 1: s_i has colour k only if some s_j, j < i, has colour k-1.
Soundness: the constraints are invariant under renaming colours; rename the colours of any valid
colouring in order of first appearance in the sequence s1, s2, ...; the result satisfies SYM."""
import sys
a, b, c, K, N = map(int, sys.argv[1:6])
sym = [int(t) for t in sys.argv[8].split(",")] if len(sys.argv) > 8 and sys.argv[8] else []
var = lambda n, k: (n - 1) * K + k + 1
cl = [[var(n, k) for k in range(K)] for n in range(1, N + 1)]
for i, s in enumerate(sym):
    assert 1 <= s <= N and s not in sym[:i]
    for k in range(1, K):
        cl.append([-var(s, k)] + [var(sym[j], k - 1) for j in range(i)])
nt = 0
for line in open(sys.argv[6]):
    x, y, z = map(int, line.split())
    assert 1 <= x <= N and 1 <= y <= N and 1 <= z <= N and a * x + b * y == c * z
    nt += 1
    for k in range(K):
        cl.append(sorted({-var(x, k), -var(y, k), -var(z, k)}, key=abs))
with open(sys.argv[7], "w") as f:
    f.write("p cnf %d %d\n" % (N * K, len(cl)))
    f.write("".join(" ".join(map(str, c_)) + " 0\n" for c_ in cl))
print("triples", nt, "clauses", len(cl), "sym", sym)
