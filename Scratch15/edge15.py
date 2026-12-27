"""Exact stress tests for edge15.md.  These are scalar adversaries.
The inputs (9) from the arithmetic section calculus are assumed.
Full grid checks choose the largest volume consistent with initial data
and both directional upper bounds, without assuming a product model.
"""
from fractions import Fraction as F
from random import Random

rng = Random(322087)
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
        return A0[i]/w*(t[j]*Y/e-h[j+1])-U[i][j]
    def L1(k):
        return k*(y+e*f)-A(k)
    def D(i):
        return (L1(x[i]+e*g)-L1(x[i]))/e
    for i in range(n):
        weight=e*B[i]/w
        assert Z(i+1,i)-Z(i,i)>=-a*(h[i+1]-h[i])+weight*(D(i+1)-D(i))
        assert Z(i+1,i+1)>=Z(i+1,i)
        assert a*D(i+1)<=g*(L1(x[i+1])-L1(x[i]))
    K=x[n]
    S=t[n]*v[n]/e-U[n][n]
    charges=[a*(h[n]-h[0]),t0*g*y,(q/a)*g*L1(K),
             t[n]*f*(L(K)+K*p)/y]
    slack=S-(Z(0,0)+A0[n]/w*h[n+1]-sum(charges))
    assert slack>=0
    return n,[int(slack<z) for z in charges]

def flow():
    y,a,b,c=(rat(10) for _ in range(4))
    n=rand(1,20)
    r=F(0)
    for j in range(n):
        m=y+a*j/n
        r=(1+a/m/n+c/n)*r+b*m/n
        assert r<=(y+a*(j+1)/n)*(1+c/n)**(j+1)*(j+1)*b/n

def obstruction():
    # A(k) is concave, nondecreasing, zero at 0.
    # The factor exp(g*t/k) is bounded from below by 1+g*t/k.
    u=[(rat(),rat()) for _ in range(5)]
    def A(k): return sum(weight*min(k,v) for weight,v in u)
    t,k,g=rat(),rat(),1+rat()
    q=1+rat()
    assert A(k) <= (1+g*t/k)*(k*q/t)*A(t)
    Y=rat()
    assert A(k) <= (Y+A(t))*(1+g*t/k)*(k*q/t)*A(t)/Y

if __name__=='__main__':
    steps,hits=0,[0]*4
    for _ in range(1500):
        j,u=trial()
        steps+=j
        hits=[x+y for x,y in zip(hits,u)]
        flow()
        obstruction()
    print('1500 exact grids, steps:',steps,'failed omissions:',hits)
    print('1500 recurrences and 1500 scalar obstruction trials passed')
