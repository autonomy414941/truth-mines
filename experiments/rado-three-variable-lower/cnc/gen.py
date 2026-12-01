"""gen.py a b c N [P]: all (x, y, z) in {1..N}^3 with a x + b y = c z, one per line, by the
definition (double loop over x, y). With P: only triples whose members are all P-smooth."""
import sys
a, b, c, N = map(int, sys.argv[1:5])
P = int(sys.argv[5]) if len(sys.argv) > 5 else 0
def smooth(n):
    for p in range(2, P + 1):
        while n % p == 0: n //= p
    return n == 1
ok = [True] * (N + 1) if not P else [False] + [smooth(n) for n in range(1, N + 1)]
out = []
for x in range(1, N + 1):
    if not ok[x]: continue
    for y in range(1, N + 1):
        t = a * x + b * y
        if t % c == 0 and t // c <= N and ok[y] and ok[t // c]:
            out.append("%d %d %d\n" % (x, y, t // c))
sys.stdout.write("".join(out))
