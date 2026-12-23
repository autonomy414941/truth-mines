# Symmetric pairs: a(w), w=0..k, with (d+1)-st differences 0 mod 2, a(0)=0; a' = a with the value at 0 flipped,
# (D+1)-st differences 0 mod 3.  kappa_sym(d,D) = largest such k.
import sys
from math import comb
def kappa_sym(d, D, kmax):
    best = 0
    # a determined by a(1..d); extend by the F_2 recurrence
    alive = []
    for bits in range(1 << d):
        a = [0] + [(bits >> i) & 1 for i in range(d)]
        ok = True
        for j in range(0, d - D):          # windows j..j+D+1 inside 0..d
            s = 0
            for i in range(D + 2):
                val = a[j + i] if (j + i) else 1 - a[0]
                s += (-1) ** (D + 1 - i) * comb(D + 1, i) * val
            if s % 3: ok = False; break
        if ok: alive.append(a)
    k = d
    best = D if D >= d else d   # trivial
    res = 0
    while alive and k < kmax:
        k += 1
        nxt = []
        for a in alive:
            # a(k) from Delta^{d+1} a (k-d-1) = 0 mod 2
            v = sum(comb(d + 1, i) * a[k - d - 1 + i] for i in range(d + 1)) & 1
            a2 = a + [v]
            # check Delta^{D+1} a'(j) = 0 mod 3 for the window ending at k
            ok = True
            if k >= D + 1:
                j = k - D - 1
                s = 0
                for i in range(D + 2):
                    val = a2[j + i] if (j + i) else 1 - a2[0]
                    s += (-1) ** (D + 1 - i) * comb(D + 1, i) * val
                ok = (s % 3 == 0)
            if ok: nxt.append(a2)
        alive = nxt
        if alive: res = k
    return res if (res or not alive) else res
N = int(sys.argv[1])
print("rows d=1..%d, cols D=1..%d; entry = kappa_sym - (d+D)" % (N, N))
worst = -99
for d in range(1, N + 1):
    row = []
    for D in range(1, N + 1):
        ks = kappa_sym(d, D, d + D + 6)
        ks = max(ks, d, D)
        row.append(ks - d - D); worst = max(worst, ks - d - D)
    print("d=%2d " % d + " ".join("%2d" % t for t in row), flush=True)
print("max of kappa_sym - (d+D):", worst)
