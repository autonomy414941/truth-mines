"""cnf2.py a b c K N SYM [EXPR]: second, independent CNF writer (stdout), straight from the definition.
"n has colour k" is variable K*(n-1)+k+1. Output must equal the file made by gen.py + cnf.py
(or sub.py + cnf.py when EXPR restricts the numbers that may occur in a triple)."""
import sys
a, b, c, K, N = (int(t) for t in sys.argv[1:6])
S = [int(t) for t in sys.argv[6].split(",")] if sys.argv[6] else []
expr = sys.argv[7] if len(sys.argv) > 7 else "True"
def v(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
inside = {n for n in range(1, N + 1) if eval(expr, {"n": n, "v": v})}
lines = []
for n in range(1, N + 1):
    lines.append(" ".join(str(K * (n - 1) + k + 1) for k in range(K)))
for i in range(len(S)):
    for k in range(1, K):
        lines.append(" ".join([str(-(K * (S[i] - 1) + k + 1))] + [str(K * (S[j] - 1) + k) for j in range(i)]))
for x in range(1, N + 1):
    for y in range(1, N + 1):
        for z in ([(a * x + b * y) // c] if (a * x + b * y) % c == 0 else []):
            if z <= N and x in inside and y in inside and z in inside:
                for k in range(K):
                    lits = sorted({K * (m - 1) + k + 1 for m in (x, y, z)})
                    lines.append(" ".join(str(-l) for l in lits))
print("p cnf %d %d" % (N * K, len(lines)))
for l in lines: print(l + " 0")
