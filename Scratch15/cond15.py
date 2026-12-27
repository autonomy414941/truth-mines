"""Finite Fourier checks for the conductor trace."""
from math import gcd,pi,exp
from fractions import Fraction as Q
from itertools import product
from collections import Counter
def plus(A,B,p,n):
    if A==None:return B
    if B==None:return A
    x,y=A;u,v=B
    if x==u:
        if (v+y)%p==0:return None
        s=(3*x*x-n*n)*pow(2*y,-1,p)
    else:s=(v-y)*pow(u-x,-1,p)
    z=(s*s-x-u)%p
    return z,(s*(x-z)-y)%p
def allpoints(p,n):
    return [None]+[(x,y) for x in range(p) for y in range(p) if not (y*y-x*(x*x-n*n))%p]
def subgroup(n,primes,basis):
    def add(P,Q):return tuple(plus(Pi,Qi,p,n) for Pi,Qi,p in zip(P,Q,primes))
    O=(None,)*len(primes)
    H={O}
    for x,y in basis:
        assert y*y==x*(x*x-n*n)
        P=tuple((x%p,y%p) for p in primes)
        U=P
        H0=list(H)
        while U not in H:
            H.update(add(U,w) for w in H0)
            U=add(U,P)
    return list(H)
def iso(n,moduli,vals,pts,basis):
    H=subgroup(n,moduli,basis)
    m=1;size=1
    for p in moduli:
        m*=p
        size*=len(pts[p])
    assert size%len(H)==0
    index=size//len(H)
    # Compute the average over reductions of the full conductor row
    f=0
    for x in H:
        v=1
        for a,p in zip(x,moduli):
            v*= 1+(len(pts[p]) if a==None else 0)-1
        f+=v
    assert f==size
    fourier=0
    for x in H:
        v=1
        for a,p in zip(x,moduli):
            v*= (len(pts[p]) if a==None else 0)-1
        fourier+=v
    assert fourier%len(H)==0
    exact=fourier//len(H)
    assert exact>=0
    vals[m]=(index,exact,len(H))
    assert index==sum(cc for t,(ii,cc,l) in vals.items() if m%t==0)
    return (len(H),index,exact)
def test():
    for n,pts0 in ((34,[(-2,48),(-16,-120)]),(3026,[(5202,305184),(12274,1317840)])):
        basis=pts0+[(0,0),(-n,0)]
        primes=[p for p in range(3,82,2) if n%p and all(p%l for l in range(2,p))]
        pts={p:allpoints(p,n) for p in primes}
        vals={1:(1,1,1)}
        print(n,'p, group, image, index, new characters')
        for p in primes:
            print(p,len(pts[p]),*iso(n,[p],vals,pts,basis))
        for i,p in enumerate(primes):
            for q in primes[:i]:
                if p*q<=2000:iso(n,[p,q],vals,pts,basis)
        print(len(vals),'moduli, largest index',max(vals.items(),key=lambda v:v[1][0]))
if __name__=='__main__':test()
