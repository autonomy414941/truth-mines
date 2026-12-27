"""Marked Yun integral over a monic family and over an elliptic linear system.
All checks below are exact enumerations over finite rings."""
from hilb15 import *
import sympy as sp
from collections import Counter
X,Y=sp.symbols('X Y')
def prod(it):
    r=1
    for i in it:r*=i
    return r
def poch(a,n):
    return prod(1-a*Y**k for k in range(n))
def coeffs(g,N,M):
    num,den=sp.fraction(sp.together(g))
    p=sp.Poly(num,X,Y);q=sp.Poly(den,X,Y)
    D={i:v for i,v in q.terms() if i!=(0,0)}
    A={}
    assert q.nth(0,0)
    for a in range(M+1):
        for b in range(N+1):
            A[a,b]=Q(p.nth(a,b)-sum(A.get((a-i,b-j),0)*v for (i,j),v in D.items()),q.nth(0,0))
    return A
def vcap(x,p,m):
    n=0
    while n<=m and x%p==0:n+=1;x//=p
    return n
def mono(p,N,M):
    q=sp.Rational(1,p)
    for j in range(N+1):
        n=max(N,M+1,j); modulus=p**n
        if j>=2:
            # Directly count only the zero-frequency cell and its first difference
            # to project onto the *average* primitive additive character.
            tr=[b for b in range(0,modulus,p**(j-1))]
        else:tr=range(modulus)
        D=Counter()
        for u in range(modulus):
            r=vcap(u,p,M)
            if r>M:continue
            for v in range(modulus):
                for a in tr:
                    w=1 if not j or not a%p**j else -Q(1,p-1)
                    f=(u,v,a)
                    for k in range(N+1):D[(r,k)]+=w*count(p,k,f)
        F=poch(q,3)/(poch(q*X,3)*poch(Y,3)) if j==0 else (
            -q**(3*j)*X**(3*(j-1))*Y**(3*(2*j-1))*poch(X,3)/(poch(q*X,3)*poch(Y,3)))
        for key,A in coeffs(F,N,M).items():
            assert Q(D[key],modulus**3)==A,(p,j,key,Q(D[key],modulus**3),A)
        print('monic cubic',p,j,N,M,'ok',flush=True)
def section(p,w,N,M,points):
    q=sp.Rational(1,p)
    n=max(N,M+1);modulus=p**n
    h=sum(pol(w,x)%p==0 for _,x in projective(3,p,1))
    c=h*q
    from qflag15 import polynomial
    A=lambda k:c/(1-q)*polynomial(k,p,h,Y)/poch(Y,k)
    B=lambda k:(-q)**k*Y**(k*(k-1)//2)*poch(X,k)/(poch(Y,k)*poch(q*X,k))
    R=(q*X)**3*Y**6
    D=[Counter() for x,e in points]
    for i,(x,e) in enumerate(points):assert not pol(w,x)%modulus
    l=0
    for j,y in projective(3,p,n):
        l+=1
        f=cubic(w,p,n,j,y)
        V=[count(p,k,f) for k in range(N+1)]
        for i,(x,e) in enumerate(points):
            r=vcap(sum(a*b for a,b in zip(y,x)),p,M)
            if r<=M:
                for k,v in enumerate(V):D[i][(r,k)]+=v
    for i,(x,e) in enumerate(points):
        H=1/(1-p*R) if e==None else sum((p*R)**j for j in range(e))
        F=sum(A(k)*B(3-k) for k in range(1,4))+B(3)*h*(1-R)*H
        F=F*(1-q)/c/(1-q**3)
        for key,C in coeffs(F,N,M).items():
            assert Q(D[i][key],l)==C,(p,w,x,e,key,Q(D[i][key],l),C)
    print('section',p,w,N,M,len(points),l,'ok',flush=True)
if __name__=='__main__':
    for p,N,M in [(2,5,3),(3,3,2),(5,2,1)]:mono(p,N,M)
    O=(0,1,0)
    for p,n,m in [(5,4,2),(7,3,2),(11,2,1)]:
        section(p,(0,0,0,-34**2,0),n,m,[(O,None),((34,0,1),0),((-2,48,1),0)])
        section(p,(0,0,1,-1,0),n,m,[(O,None),((0,0,1),0)])
