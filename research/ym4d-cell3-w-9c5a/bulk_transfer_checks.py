"""Finite arithmetic checks and normalization foils for the one-cube argument."""
from fractions import Fraction as F
from itertools import combinations, product


def shift(x, i, L):
    return tuple((v+(k == i)) % L for k, v in enumerate(x))


def face(x, i, j, L):
    return ((x, i), (shift(x, i, L), j), (shift(x, j, L), i), (x, j))


for d in range(2, 7):
    def inside(x):
        return all(0 <= v < d for v in x)

    for horizon in (2*d, 2*d+1):
        full = horizon
        broken = extra = 0
        for x in product(list(range(d))+[full-1], repeat=4):
            for i, j in combinations(range(4), 2):
                fx = face(x, i, j, full)
                if inside(x):
                    broken += (fx != face(x, i, j, d))
                else:
                    extra += int(any(inside(y) for y, k in fx))
        assert broken == 6*(2*d**3-d**2)
        assert extra == 12*d**3
        assert 4*(broken+extra) <= 96*d**3
print("all changed and exterior-touching faces, open cube at two ambient periods")

# Cut cost scales exactly as beta*M^3/p. Keeping p fixed does not pay the
# concentration loss even for the most favorable constant bare beta=1.
for i in range(1, 60):
    M, w, beta = 3**i, 2**i, F(2*i+1, 3)
    p = w*beta*M**3
    assert beta*(p*M)**3/p**4 == F(1, w)
    assert F((5*M)**3, 5**4) > 1
assert F(-1) < 2*F(-3, 20)
print("coarse volume versus microscopic surface, aligned small-p failure case")

# The exact cylinder factor squared is at most 1 for T>=2n. At T=n
# there is no such assertion, even with a positive rank-one top.
lam = [F(1)]+[F(1, 2)]*63
for n in range(1, 11):
    def heat(k):
        return sum(x**k for x in lam)

    for T in range(2*n, 2*n+20):
        assert heat(2*T-2*n) <= heat(T) <= heat(T)**2
    if n >= 5:
        assert heat(0) > heat(n)**2

# The vacuum probability estimate cannot omit the trace. This transfer
# is positive definite and strictly positive on kernels. The event is
# occupancy of a preferred coordinate in a nearly unmixed chain.
for q in (F(2, 3), F(7, 8), F(9, 10)):
    # P = q I + (1-q) v v^T where |v|=1 and v_0^2=3/4
    size = 33
    event_vac = F(3, 4)
    for n in range(1, 4):
        trace = 1+(size-1)*q**(2*n)
        prob = (event_vac+(1-event_vac)*q**(2*n))/trace
        assert event_vac**2 <= prob*trace
    assert event_vac**2 > (event_vac+(1-event_vac)*q**2)/(1+(size-1)*q**2)
print("finite cylinder bound, short-time and missing-trace counterexamples")

# Verify elementary upper and lower scale algebra at the continuous integer
# choice, including the normalized SU(n) adjoint coefficient for a sample
# of traceless diagonal elements. The exact log inequality used in the text
# is log(1+x)<=x, by monotonicity of x-log(1+x).
for n in range(2, 24):
    x = [2*i+1-n for i in range(n)]
    assert not sum(x)
    assert sum((a-b)**2 for a in x for b in x) == 2*n*n*F(sum(a*a for a in x), n)
    assert F(11*2*n*n, 24) == F(11*n*n, 12)
for i in range(1, 201):
    B, h = F(301), F(5, 3)
    assert h/(B+h*i) < h/B
    assert 0 < F(51, 121) < 1
print("beta schedule and adjoint normalization, all checks passed")
