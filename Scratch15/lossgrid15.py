"""Exact stress tests for stair15.md.  These are scalar adversaries.
The inputs (9) from the arithmetic section calculus are assumed.
Full grid checks choose the largest volume consistent with initial data
and both directional upper bounds, without assuming a product model.
"""
from fractions import Fraction as F
from random import Random

rng = Random(355271)
rand = rng.randint
def rat(u=15):
    return F(rand(1, u), rand(1, u))

def trial():
    n = rand(1, 9)
    K0, a, t0, q = (rat() for _ in range(4))
    y, p, f, g, e = rat(), rat(), rat()/16, rat(), rat()/16
    if rand(0,4) == 0:
        p = F(0)
    if rand(0,3) == 0:
        f = F(0)
    Y, w = y+p, y+p+e*f
    x = [K0+i*a for i in range(n+1)]
    t = [t0+i*q for i in range(n+2)]
    # Include atoms at and between the staircase points.
    def atoms(grid):
        return [rng.choice(grid), F(0), rat(), rat(), rat()*rng.choice(grid)]
    ax, az = atoms(x), atoms(t)
    def L(k):
        return y*sum(min(k,u) for u in ax) / len(ax)
    v = [k*y-L(k) for k in x]
    # Optional extra slope at the increased width
    theta = rng.choice([F(0), rat(), rat(80)])
    def A(k):
        return k*y-L(k)+e*f*max(0,k-theta)
    A1 = [A(k+e*g) for k in x]
    A0 = [A(k) for k in x]
    h = [Y/e*sum(min(u,r) for u in az)/len(az) for r in t]
    B = [r*Y/e-hi for r,hi in zip(t,h)]
    slope = F(rand(0,5),5)
    # Bellman upper envelope of all paths, not just the proof's path
    U = [[None]*(n+1) for _ in range(n+1)]
    for i in range(n+1):
        for j in range(n+1):
            caps = [t[j]*v[i]/e]
            if i:
                caps.append(U[i-1][j]+(A1[i]-A1[i-1])*B[j]/w)
            if j:
                caps.append(U[i][j-1]+(B[j+1]-B[j])*A0[i]/w)
            if not i and not j:
                caps.append(slope*caps[0])
            U[i][j] = min(caps)
            assert U[i][j]>=0
    def Z(i,j):
        return t[j]*v[i]/e-U[i][j]-v[i]*h[j+1]/Y
    def D(i):
        return (L(x[i]+e*g)-L(x[i]))/e
    def R(i):
        return (A1[i]-v[i])/e-g*y+D(i)
    for i in range(n):
        weight=e*B[i]/w
        assert Z(i+1,i)-Z(i,i) >= -a*(h[i+1]-h[i])+weight*(D(i+1)-D(i)-R(i+1)+R(i))
        assert Z(i+1,i+1)-Z(i+1,i) >= -x[i+1]*f*q
        assert q*D(i+1) <= (q/a)*g*(L(x[i+1])-L(x[i]))
    charges = [a*(h[n]-h[0]), t0*g*y, (q/a)*g*L(x[n]), (2*x[n]+e*g)*f*t[n]]
    slack = Z(n,n)-Z(0,0)+sum(charges)
    assert slack>=0
    return n, int(Z(n,n)<Z(0,0)), [int(slack<c) for c in charges]

def recurrence():
    # Exact lower-envelope sequence including negative endpoint errors.
    n = rand(1,30)
    k,b,c,m,eta = (rat(9) for _ in range(5))
    a = b+rat()
    ratio_error = c/(n*m+c)
    M,Y = k*m,m
    for i in range(n):
        M = M*(1+c/(n*Y))+(b*Y-eta*m)/n
        Y += c/n
    assert (k+a)*Y-M <= (a-b+b*ratio_error+eta)*Y

if __name__=='__main__':
    cnt,neg,mut = 0,0,[0]*4
    for _ in range(1200):
        n,d,r = trial()
        cnt += n
        neg += d
        mut = [a+b for a,b in zip(mut,r)]
        recurrence()
    print("1200 exact grids and recurrences;",cnt,"horizontal/vertical pairs")
    print("negative Z increment in",neg,"examples; violations after deleting single charges",mut)
