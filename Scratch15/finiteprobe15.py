"""Finite probe algebra; no realization of the artificial flags is assumed."""
from fractions import Fraction as Q
from random import Random
rng=Random(119209)
def num():
    return Q(rng.randint(1,50),rng.randint(1,50))
def trial():
    n=rng.randint(1,12)
    # arms may have exponentially different scales
    y,p,f,q,g,t0,a=[num()*2**rng.randint(0,9) for _ in range(7)]
    if rng.randrange(2)==1:
        p=t0=Q(0)
    w=y+p+f
    Y=y+p
    x=[a*i for i in range(n+1)]
    t=[t0+q*i for i in range(n+2)]
    X,T=x[n],t[n]
    K=X+g
    def atoms(grid):
        return [rng.choice(grid), Q(0),num(),num()*rng.choice(grid)]
    G,F=atoms(x),atoms(t)
    theta=rng.choice([num(), Q(0),rng.choice(x)])
    l=lambda s:y*sum(min(s,r) for r in G)/len(G)
    v=lambda s:s*y-l(s)
    A=lambda s:v(s)+f*max(0,s-theta)
    l1=lambda s:l(s)+f*min(s,theta)
    h=lambda s:Y*sum(min(s,r) for r in F)/len(F)
    B=lambda s:s*Y-h(s)
    U=[[None]*(n+1) for _ in range(n+1)]
    for i,k in enumerate(x):
        for j,r in enumerate(t[:-1]):
            caps=[r*v(k)]
            if i:
                caps+=[U[i-1][j]+B(r)/w*(A(k+g)-A(k-a+g))]
            if j:
                caps+=[U[i][j-1]+A(k)/w*(B(r+q)-B(r))]
            U[i][j]=min(caps)
            assert U[i][j]>=0
    def Z(i,j):
        return A(x[i])/w*(t[j]*Y-h(t[j]+q))-U[i][j]
    d=lambda i:l1(x[i]+g)-l1(x[i])
    for i in range(n):
        assert Z(i+1,i)-Z(i,i)>=-a*(h(t[i+1])-h(t[i]))+B(t[i])/w*(d(i+1)-d(i))
        assert Z(i+1,i+1)>=Z(i+1,i)
    costs=[B(t0)/w*d(0),a*(h(T)-h(t0)),q*g/a*l1(X)]
    slack=Z(n,n)+sum(costs)-B(T)/w*d(n)
    assert slack>=0
    r=A(X)/w
    assert T*(r*Y-v(X))<=T*f*(l(X)+X*p)/y
    U0=max(0,(T+q)*v(K)-K*h(T+q))
    D=U0-U[-1][-1]
    e=num()
    u=q*K+T*g+e
    assert y*u-D<=q*l(K)+T*(l(K)-l(X))+y*e+(K-r)*h(T+q)+T*f*(l(X)+X*p)/y+sum(costs)-B(T)/w*d(n)
    return n,[int(slack<c) for c in costs]
def tail(j):
    # width increment mean e=0. Nonnegativity of truncated loss would
    # be false for the raw law. The rank on the exceptional part is tiny.
    D=Q(2**j)
    law=[(Q(1,D+1),1-D),(D/(D+1),1+1)]
    first=sum(p*k for p,k in law)
    neg=sum(p*max(0,-k) for p,k in law)
    assert first==1 and neg==(D-1)/(D+1)
    return float(neg)
if __name__=='__main__':
    N=0
    counts=[0]*3
    for _ in range(1200):
        n,c=trial()
        N+=n
        counts=[x+y for x,y in zip(counts,c)]
    print('1200 exact grids',N,'path pairs',counts,'single-charge deletions fail')
    print('negative tail at 2^j, j=1,5,12,24,90',*[tail(j) for j in [1,5,12,24,90]])
