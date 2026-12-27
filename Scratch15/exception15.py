"""Finite monodromy and the exceptional projection |4O| -> conic."""
from itertools import permutations
from functools import cache
from collections import Counter
import sympy as s
from math import sqrt
Y=s.Symbol('Y')
@cache
def poly(d,cycle):
    U=s.prod(1-Y**j for j in range(1,d+1))
    for f,e in cycle:
        U/=s.prod(1-Y**(j*f) for j in range(1,e+1))
    F=s.Poly(s.cancel(U),Y)
    return tuple(int(F.nth(i)) for i in range(d*(d-1)//2+1))
def cyc(p):
    z=set();C=[]
    for v in p:
        n=0
        while v not in z:
            n+=1;z.add(v);v=p[v]
        if n:C.append((n,1))
    return tuple(sorted(C))
def test(d):
    A=[];B=[];C=[]
    for g in permutations(range(d)):
        F=poly(d,cyc(g));A.append(F)
        if g[0]==0:B.append(F)
        if (d==3 and g[1]==(g[0]+1)%3) or (d==4 and g[0]//2==g[1]//2):
            C.append(F)
    def verify(T,D):
        M=[sum(w) for w in zip(*T)]
        assert M==[len(T)*int(i in D) for i in range(len(M))]
    verify(A,[0]);verify(B,range(d))
    if C:verify(C,[0,3] if d==3 else [0,2,4])
def chi(a,p):return 0 if a%p==0 else (1 if pow(a,(p-1)//2,p)==1 else -1)
def quartic(p,n):
    # Take all effective degree two divisors on P1(Fp), then pull back under x.
    assert p%2 and n%p
    def typ(x,e):
        a=0 if x==p else chi(x**3-n*n*x,p)
        return [(1,2*e)] if a==0 else [(2,e)] if a==-1 else [(1,e)]*2
    ct=Counter()
    for x in range(p+1):
        ct[tuple(typ(x,2))]+=1
        for y in range(x):ct[tuple(sorted(typ(x,1)+typ(y,1)))]+=1
    for b in range(p):
        for c in range(p):
            if chi(b*b-4*c,p)==-1:
                t=chi(c*(c+b*n+n*n)*(c-b*n+n*n),p)
                ct[((2,1),(2,1)) if t==1 else ((4,1),)]+=1
    m=p*p+p+1
    assert sum(ct.values())==m
    H=[sum(n*poly(4,v)[i] for v,n in ct.items()) for i in range(7)]
    err=max(abs(a-m*int(i in (0,2,4))) for i,a in enumerate(H))/(p**1.5)
    print(p,H,'normalized error',round(err,4))
    assert err<8
if __name__=='__main__':
    for d in range(3,9):test(d)
    print('all symmetric, point-stabilizer and exceptional cycle checks passed')
    for p in [7,11,13,19,41,101,223,449]:quartic(p,34)
