from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt, gcd
import json,subprocess
gp = 'pari11/usr/bin/gp'
def run_gp(code):
    res = subprocess.run([gp,'-fq'], input=code, capture_output=True, text=True, check=True)
    assert not res.stderr,res.stderr
    return res.stdout
def curves():
    V=open('heat14.gp').read().split('V=')[1].split(';')[0]
    more='[[0,-1,0,-4,-1],[0,0,0,0,1],[1,1,1,-2,0],[1,-1,0,-2,-1],[1,0,0,4,0],[1,0,1,4,3],[0,-1,1,-7820,-263580],[0,0,0,-5^2,0],[0,0,0,-1,0],[0,0,0,-2,0],[0,0,1,0,0]]'
    code=f'V=concat({V},{more});\n'
    code+='for(i=1,#V,my(E=ellinit(V[i]));if(#E,E=ellminimalmodel(E); print([E[1..5],E.disc,apply(p->[p,ellap(E,p),elllocalred(E,p)[4]],Set(concat(primes(6),factor(abs(E.disc))[,1]~))) ])))\n'
    return [json.loads(x) for x in run_gp(code).splitlines()]
def residual(W):
    a1,a2,a3,a4,a6=W
    return -a6,-a4,a3,-a2,a1,1,-1
def translate(h,a,b,p):
    c,x,y,r,s,t,u=h
    return (c+a*(x+a*(r+u*a))+b*(y+b*t+a*s),p*(x+2*r*a+s*b+3*u*a*a),p*(y+2*t*b+s*a),p*p*(r+3*u*a),p*p*s,p*p*t,p**3*u)
def masses(h,p,depth=0):
    """M_k=p^{-k} #{solutions mod p^k} for k>=1, returning only up to stabilization."""
    c,x,y,r,s,t,u=h
    assert depth<=90 and any(v%p for v in h)
    smooth=0
    branches=[]
    for a in range(p):
        j=(y+a*s)%p
        m=(c+a*(x+a*(r+u*a)))%p
        if p==2:
            candidates=[b for b in range(2) if not (m+b*(j+t*b))%2]
        elif t%p:
            D=(j*j-4*t*m)%p
            if D:
                if pow(D,(p-1)//2,p)==1:smooth+=2
                continue
            candidates=[(-j*pow(2*t,-1,p))%p]
        elif j:smooth+=1;continue
        elif m:continue
        else:candidates=range(p)
        for b in candidates:
            if (x+2*r*a+s*b+3*u*a*a)%p or (y+2*t*b+s*a)%p:
                smooth+=1;continue
            g=translate(h,a,b,p)
            d=0
            while all(n%p==0 for n in g):
                g=tuple(n//p for n in g);d+=1
            assert d>=1
            rest=masses(g,p,depth+1)
            branches.append([Q(p)**(k-2) for k in range(1,d+1)]+[Q(p)**(d-2)*v for v in rest])
    m=[Q(smooth,p)+sum(v[min(k,len(v)-1)] for v in branches) for k in range(max([1]+list(map(len,branches))))]
    while len(m)>1 and m[-1]==m[-2]:m.pop()
    return m
def F(W,a,b):
    a1,a2,a3,a4,a6=W
    return (b*(a1*a+a3*b))**2+4*b*(a**3+b*(a2*a*a+b*(a4*a+b*a6)))
def rho(D,q):
    return sum((i*i-D)%(4*q)==0 for i in range(2*q))
def average(W,p,k):
    q=p**k
    return Q(sum(rho(F(W,a,1),q) for a in range(q))+
             sum(rho(F(W,1,b),q) for b in range(0,q,p)),q+q//p)
def test():
    n,bad,exact=0,0,0
    for W,D,P in curves():
        print(W,D,flush=True)
        for p,ap,cp in P:
            if p>5000: continue
            t=masses(residual(W),p)
            M=[(p*v+1)/(p+1) for v in t] # include the infinity chart
            n+=1
            if D%p==0:
                bad+=1
                print('  bad',p,ap,cp,tuple(str(x*(p+1)) for x in M))
                assert M[-1]==Q(cp*(p-ap),p+1),(W,p,M,ap,cp)
            else:
                assert M==[Q(p+1-ap,p+1)],(W,p,M,ap,cp)
            for k in range(1,9):
                if p**k>192:break
                assert average(W,p,k)==M[min(k,len(M))-1],(W,p,k)
                exact+=1
    print(n,'local',bad,'bad',exact,'exact')
if __name__=='__main__':test()
