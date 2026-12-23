# Exact check of the "balanced parities + modulus amplification" torus polynomial for OR.
import itertools, random
from fractions import Fraction
from math import comb

def A(k, m):
    # modulus amplifier: A(m) = m^k * sum_{j<k} C(k+j-1,j) (1-m)^j ; A(m) = m mod 2 (mod 2^k)
    return m**k * sum(comb(k+j-1, j) * (1-m)**j for j in range(k))

for k in range(1, 9):
    assert all((A(k, m) - (m % 2)) % 2**k == 0 for m in range(-40, 41)), k
print("amplifier property verified for k<=8 on |m|<=40; degree 2k-1")

def run(u, k, seed):
    rng = random.Random(seed)
    t = 2**k
    forms = [[rng.randrange(2) for _ in range(u)] for _ in range(t)]
    worst = Fraction(0); ident_ok = True
    for x in itertools.product([0,1], repeat=u):
        Ls = [sum(a*b for a,b in zip(f,x)) for f in forms]
        N = sum(L % 2 for L in Ls)
        P = Fraction(sum(A(k, L) for L in Ls), t)          # real polynomial of degree 2k-1 in x
        if (P - Fraction(N, t)).denominator != 1: ident_ok = False
        target = Fraction(1,2) if any(x) else Fraction(0)
        r = (P - target) % 1
        r = min(r, 1-r)
        worst = max(worst, r)
    return ident_ok, float(worst)

for (u,k) in [(8,5),(10,6),(12,6),(14,7)]:
    best = min((run(u,k,s) for s in range(3)), key=lambda z: z[1])
    print(f"u={u} forms={2**k} degree={2*k-1} identity_mod1={best[0]} torus_error={best[1]:.4f}")
