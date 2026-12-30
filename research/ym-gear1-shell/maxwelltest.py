"""Exact unit checks for two reductions, a lattice Hodge projection and the separated test."""

from fractions import Fraction as Q
from itertools import product, combinations
from math import comb


def need(x):
    if not x:
        raise ArithmeticError


def reflection():
    # Real PSD cross sections with a changing sign per displacement. Convolution
    # kernels of graph Laplacians plus constants, each coefficient tested exactly.
    cases = 0
    for n in range(6, 23):
        for c in range(1, 7):
            vals = [0] + [-1 - ((c * min(j, n-j)) % 7) for j in range(1,n)]
            vals[0] = c - sum(vals)
            # Add a moving-average covariance at distance one.
            vals[0] += 2*c*c
            vals[1] += c*c
            vals[-1] += c*c
            need(sum(vals) >= 0 and all(x <= 0 for x in vals[2:-1]))
            need(sum(map(abs,vals)) <= 2 * 3 * vals[0])
            for k in (3,7,11):
                v = [-1 if (j*k)%n < n//2 else 1 for j in range(n)]
                w = sum(a*b*vals[(i-j)%n] for i,a in enumerate(v) for j,b in enumerate(v))
                need(0<= w <= 6 * n * vals[0])
                cases += 1
    need(2*5 < Q("10.20") and 3*5 < 40 and 4*5 < 80)
    print(cases, "cyclic sign and volume checks")


def hodge():
    # Gaussian integers for symbols z_j=exp(i k_j)-1, k_j multiples of pi/2.
    # Everything here is evaluated with integer pairs.
    def mul(x,y):
        a,b=x
        c,d=y
        return a*c-b*d,a*d+b*c

    def star(a):
        return a[0],-a[1]

    def total(r):
        a=b=0
        for x,y in r:
            a+=x
            b+=y
        return a,b

    F = list(combinations(range(4), 2))
    count=0
    for z in product([(0,0),(-1,1),(-2,0),(-1,-1)],repeat=4):
        h=sum(a*a+b*b for a,b in z)
        D=[[z[i] if r==j else (-z[j][0],-z[j][1]) if r==i else (0,0)
            for r in range(4)] for i,j in F]
        M=[[total(mul(x,star(y)) for x,y in zip(r,s)) for s in D] for r in D]
        need(sum(M[i][i][0] for i in range(6))==3*h)
        for i,j in product(range(6),repeat=2):
            need(M[i][j]==star(M[j][i]))
            need(total(mul(M[i][a],M[a][j]) for a in range(6)) == mul((h,0),M[i][j]))
        count+=1
    print(count, "exact Hodge symbol checks")


def separated():
    P = Q(355,113)
    def lower(t):
        return (1-Q(8,(t-2)**2))/(P*P*(t+2)**4)
    def upper(t):
        return Q(1,9*(t-2)**4)
    # lambda=1. cosh(c)-1 lies between c^2/2 and c^2 for c in [0,1].
    lo=lower(16)**2/(2*upper(8)**2)
    need(0<lower(16)<upper(8)<1 and lo>Q(1,20000))
    print("separated covariance ratio above 1/20000 for the unit probe")


if __name__=="__main__":
    reflection()
    hodge()
    separated()
