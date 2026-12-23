import itertools, numpy as np
from math import comb
def table(k, fn):
    return np.array([fn([(v >> i) & 1 for i in range(k)]) for v in range(1 << k)], dtype=np.int64)
def mobius(vals, k, p):
    f = vals.copy() % p
    for i in range(k):
        for v in range(1 << k):
            if v >> i & 1: f[v] = (f[v] - f[v ^ (1 << i)]) % p
    return f
def deg(vals, k, p):
    c = mobius(vals, k, p)
    return max([bin(v).count('1') for v in range(1 << k) if c[v]], default=-1)
# (a) MAJ_7 = sum x_i x_{i+3} XOR b, deg_3 b = 4
k = 7
maj = table(k, lambda x: int(sum(x) >= 4))
cyc = table(k, lambda x: sum(x[i] * x[(i + 3) % 7] for i in range(7)) % 2)
b = maj ^ cyc
print("(a) deg2(cyc) =", deg(cyc, k, 2), " deg3(MAJ7 xor cyc) =", deg(b, k, 3), " deg3(MAJ7) =", deg(maj, k, 3))
# (c) OR_6 = (x1x2+x3x4+x5x6 + sum x_i) XOR b with deg_3 b = 4
k = 6
orf = table(k, lambda x: int(sum(x) > 0))
a = table(k, lambda x: (x[0]*x[1] + x[2]*x[3] + x[4]*x[5] + sum(x)) % 2)
print("(c) deg2(a) =", deg(a, k, 2), " deg3(OR6 xor a) =", deg(orf ^ a, k, 3))
# (d) weak instance: v = 1 + sum_j OR(pair j) over F_3 vanishes exactly where u xor [x=0] = 0, u = a above
v = table(k, lambda x: (1 + sum(x[2*j] + x[2*j+1] - x[2*j]*x[2*j+1] for j in range(3))) % 3)
d0 = table(k, lambda x: int(sum(x) == 0))
print("(d) deg3(v) =", deg(v, k, 3), " supp(v) == a xor delta0:", bool(np.all((v != 0).astype(int) == (a ^ d0))))
# (b) kappa(4,2) >= 6 by a symmetric pair; kappa(2,2)>=4, kappa(3,2)>=5 by elementary symmetric polynomials
def sym(k, seq): return table(k, lambda x: seq[sum(x)])
for (k, d, D) in [(4, 2, 2), (5, 3, 2), (6, 4, 2), (9, 7, 2), (10, 7, 3), (11, 3, 8)]:
    best = None
    for bits in itertools.product([0, 1], repeat=k + 1):
        if bits[0]: continue
        f = sym(k, bits); f2 = f.copy(); f2[0] ^= 1
        if deg(f, k, 2) <= d and deg(f2, k, 3) <= D: best = bits; break
    print(f"(b) symmetric pair for (d,D,k)=({d},{D},{k}):", best)
