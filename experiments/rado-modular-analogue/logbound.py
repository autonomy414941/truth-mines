"""logbound.py P [SAMPLES] [SEED]: builds the colouring of the proposition "at most 512 (1 + ceil(log2(P/4)))
colours" for random admissible triples mod P and checks by brute force that no solution is monochromatic.

Colour of x: scale t = least t >= 0 with 2^t |x| >= P/4, where |x| is the least absolute residue of x; then
the three arc indices floor(8 * frac(b_j 2^t x / P)) with b_j = a_j / (a1 + a2 + a3); the colour is (t, arcs)."""
import sys, random
P = int(sys.argv[1]); NS = int(sys.argv[2]) if len(sys.argv) > 2 else 5; random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
M = 8
def colouring(a):
    s = pow(sum(a) % P, P - 2, P); b = [x * s % P for x in a]          # b1 + b2 + b3 = 1 mod P
    col = {}
    for x in range(1, P):
        ax = min(x, P - x); t = 0
        while (ax << t) * M < 2 * P: t += 1                             # 2^t |x| >= 2P/M, and 2^t |x| < P/2 for t > 0
        u = (x << t) % P
        col[x] = (t,) + tuple((M * (bj * u % P)) // P for bj in b)
    return col
done = 0
while done < NS:
    a = [random.randrange(1, P) for _ in range(3)]
    sums = [a[0], a[1], a[2], a[0] + a[1], a[0] + a[2], a[1] + a[2], sum(a)]
    if any(v % P == 0 for v in sums): continue
    done += 1; col = colouring(a); bad = 0
    inv3 = pow(a[2], P - 2, P); classes = {}
    for x, c in col.items(): classes.setdefault(c, []).append(x)
    for members in classes.values():                                   # every solution inside one class
        for x in members:
            for y in members:
                z = (-(a[0] * x + a[1] * y) * inv3) % P
                if z and col[z] == col[x]: bad += 1
    ncol = len(set(col.values())); tmax = max(c[0] for c in col.values())
    print("p", P, "a", a, "colours used", ncol, "scales", tmax + 1, "bound", M ** 3 * (tmax + 1), "monochromatic solutions", bad, flush=True)
