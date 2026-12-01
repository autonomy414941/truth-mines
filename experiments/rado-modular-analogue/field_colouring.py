"""field_colouring.py Q N: for every monic irreducible f of degree N over F_Q (Q an odd prime) check the colouring (SHIFT-MODEL.md, Proposition 3) of the
non-zero elements of F_Q[u]/(f) with Q + 4 colours: e_j(x) = constant coefficient of (u - 2)^j x;
colour e_0 if e_1 != 0, otherwise (parity of v, half of e_v) with v the least j >= 2 with e_j != 0.
Counts the monochromatic solutions of x + y = u z."""
import sys, itertools
Q, N = int(sys.argv[1]), int(sys.argv[2])
def mulu(x, f):                      # x[i] is the coefficient of u^i; f = u^N + f[N-1] u^(N-1) + ... + f[0]
    top = x[-1]; y = (0,) + x[:-1]
    return tuple((y[i] - top * f[i]) % Q for i in range(N))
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
els = [x for x in itertools.product(range(Q), repeat=N) if any(x)]
fields = worst = 0
for f in itertools.product(range(Q), repeat=N):
    if f[0] == 0 or not irreducible(f): continue
    if N == 1 and f[0] == Q - 2: continue        # u = 2, where x = y = z is a solution
    col = {}
    for x in els:
        e, y = [], x
        for j in range(N + 2):
            e.append(y[0]); uy = mulu(y, f); y = tuple((uy[i] - 2 * y[i]) % Q for i in range(N))
        if e[1]: col[x] = e[0]
        else:
            v = next(j for j in range(2, N + 2) if e[j])
            col[x] = Q + 2 * (v % 2) + (1 if e[v] > Q // 2 else 0)
    bad = 0
    for z in els:
        w = mulu(z, f)
        for x in els:
            if col[x] != col[z]: continue
            y = tuple((w[i] - x[i]) % Q for i in range(N))
            if any(y) and col[y] == col[z]: bad += 1
    fields += 1; worst = max(worst, len(set(col.values())))
    if bad: print("q", Q, "n", N, "f", f, "MONOCHROMATIC SOLUTIONS", bad, flush=True)
print("q", Q, "n", N, "polynomials checked", fields, "most colours used", worst, flush=True)
