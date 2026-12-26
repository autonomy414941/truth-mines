"""Finite consistency checks, not a certificate of analytic estimates."""
from itertools import product
from math import gcd
from fractions import Fraction as Q
from collections import Counter
import cmath

def lattice():
    count = 0
    for D, p, a in [(-1, 5, 2), (2, 7, 3)]:
        for exponent in [1, 2]:
            m = p ** exponent
            root = next(i for i in range(a, m, p) if (i*i-D)%m == 0)
            for swap in range(1 + int(D == 2)):
                n = m * (1 + swap)
                lam = next(i for i in range(n)
                           if (i + root if swap else 1 + root*i)%m == 0
                           and (not swap or i%2 == 0))
                for r,s in product(range(1, 25), range(-24,25)):
                    if gcd(r,s)!=1: continue
                    for g in [1,2,p,2*p,p*p,2*p*p]:
                        x,y = (g*s,g*r) if swap else (g*r,g*s)
                        valid = (x+y*root)%m == 0 and (not swap or x%2==0)
                        q = n//gcd(n,g)
                        assert valid == ((s-lam*r)%q==0)
                        if valid: assert gcd(r,q)==1
                        count+=1
    print("primitive-vector congruences", count)

def local():
    count=0
    for p in [2,5,7,13,17]:
        for e in [1,2]:
            for t in [Q(1,3),Q(2,5),Q(1)]:
                x=t/p
                direct=sum(x**a*p**min(e,a)*(Q(p,p+1) if a<e else 1)
                           for a in range(e+4))+p**e*x**(e+4)/(1-x)
                extracted=(1-x)*Q(p,p+1)*sum(t**a for a in range(e))+t**e
                assert direct*(1-x)==extracted
                count+=1
    print("gcd Euler factors",count)
    terms=Counter()
    for a,b,c,d in product(range(3),range(3),[-1,0,1],[-1,0,1]):
        if a+b+abs(c)+abs(d)!=2: continue
        for l in range(-a,a+1,2):
            for h in range(-b,b+1,2):
                if l+h+c+d==0:
                    terms[a,b,abs(c),abs(d)]+=(-1)**(abs(c)+abs(d))
    assert terms=={(2,0,0,0):1,(0,2,0,0):1,(1,1,0,0):2,
                  (0,0,1,1):2,(1,0,1,0):-2,(1,0,0,1):-2,
                  (0,1,1,0):-2,(0,1,0,1):-2}
    print("diagonal quadratic coefficients",len(terms))

def dual():
    count=0
    err=0
    def E(x):
        return cmath.exp(2j*cmath.pi*x)
    for r,q,j,l,h in product(range(2,21),[1,2,5,7,14],[-2,1],[0,1,-2],[0,-1,3]):
        if gcd(r,q)>1: continue
        b=3*r
        actual=sum(E(l*s/(q*r)+h*((-j*pow(s,-1,r))%r)/r)
                   for s in range(q*r) if gcd(s,r)==1 and (s-b)%q==0)
        predicted=E(l*(b*pow(r,-1,q)%q)/q)*sum(
            E((l*pow(q,-1,r)*s-h*j*pow(s,-1,r))/r)
            for s in range(r) if gcd(s,r)==1)
        err=max(err,abs(actual-predicted))
        assert err<1e-10
        count+=1
    print("complete sums",count,"max discrepancy",err)
if __name__ == "__main__":
    lattice()
    local()
    dual()

