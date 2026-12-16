"""Exact Tomar §7.3 projective witness and Chang--Chen No. 7 locus."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod

idx = range(4)
pairs = tuple(combinations(idx, 2))
triples = tuple(combinations(idx, 3))
P = dict(zip(pairs, map(Q, (1, -2, 0, -2, 0, 0))))
s, t, drift = Q(4), Q(-4), Q(0)

def rows(fourth_mass):
    m = (Q(1), Q(1), Q(1, 4), fourth_mass)
    x = (m[2]*s, m[2]*t, -m[0]*s-m[1]*t, Q(0))
    def p(i, j):
        return P[tuple(sorted((i, j)))]
    def a(i, j):
        return p(i, j)**2*(x[i]-x[j])
    force = [sum(m[j]*p(i, j)**3*(x[i]-x[j]) for j in idx if j!=i)
             for i in idx]
    drift_rows = [
        sum(m[j]*p(i, j)*prod(x[i]-x[k] for k in idx if k not in (i,j))
            for j in idx if j!=i)
        - drift*prod(x[i]-x[j] for j in idx if j!=i)
        for i in range(3)
    ]
    cocycles = [a(j,k)*a(k,i)+a(i,j)*a(k,i)+a(i,j)*a(j,k)
                for i,j,k in triples]
    if x != (1,-1,0,0) or not any(P.values()) or not (s or t):
        raise SystemExit("Malformed projective witness")
    return (*force,*drift_rows,*cocycles)

# Every row depends linearly on the fourth mass. Checking 0 and 1
# suffices for its constant and linear coefficients exactly.
if any(rows(Q(0))) or any(rows(Q(1))):
    raise SystemExit("Tomar projective equation failed")
print("Tomar §7.3: 4+3+4 equations vanish identically in the fourth mass")

a,b,c = Q(1),Q(1),Q(1,4)
if (a*b+b*c+c*a)**2 - 4*a*b*c*(a+b+c):
    raise SystemExit("Chang–Chen square-root factor failed")
print("Chang–Chen No. 7: symmetric polynomial square-root factor equals zero")
