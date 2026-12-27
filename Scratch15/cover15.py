from weyl15 import *
from loc15 import F,rho
from fractions import Fraction as Q
from math import gcd
def D(d,a,c,n=3026):
    N=n//d
    return d*(a**4+6*N*a*a*c*c+N*N*c**4)
def cover_test():
    assert pow(2,8,17)==pow(89,8,17)==pow(-1,8,17)==1
    assert pow(3,8,17)==pow(6,8,17)==16
    assert D(89,21,1)%89==0 and 89*(4*21**3+12*34*21)%89**2
    for d in (1,17,89,1513):
        for p in [2,17,89]:
            if d%p: # unramified class covers both parity types
                if p==2:
                    for i in range(32):
                        assert D(d,1,i)%8==1
                        assert D(d,2*i,1)%32==4
                else:
                    assert pow(d,(p-1)//2,p)==1
                    for i in range(p):
                        assert pow(D(d,1,i),(p-1)//2,p)==1
                        assert pow(D(d,p*i,1)//p**2,(p-1)//2,p)==1
            else:
                assert p!=2
                roots=[r for r in range(p) if D(d,r,1)%p**2==0]
                assert len(roots)==4
                m=n0=3026//d
                assert all((4*r**3+12*m*r)%p!=0 for r in roots)
        print(d,'mod 2, 17, 89 checked')
    for a in range(17):
        W=2*a*a
        if a:
            assert (-7*a*a+5*W)%17
            assert pow(-7*a*a+5*W,8,17)==16
        else:
            assert (-7*2+5*4)%17==6
def bad(p,delta):
    b=m.mpf(1)/m.sqrt(p);t=b*b;r=m.mpf(p)**(-delta)
    def ff(x):
        return m.qp(r,r)*m.qp(t*r,r)/(m.qp(b*x,r)*m.qp(b*r/x,r))
    def cell(x):return (ff(x),ff(x)*x/(b*r))
    def trace(x):
        a,c=cell(x)
        return (1-t*r*r/x**2)*(a+t*c)/(1+t)
    x=m.mpc('1.03','.2');y=r*r/x
    def chk(a,c):assert abs(a-c)/(1+abs(a)+abs(c))<m.mpf('1.e-32')
    chk(trace(x),trace(y))
    a,c=cell(x);d,e=cell(y)
    chk(x*(d-e),y*(a-c))
    d,e=cell(1/x)
    chk((1-b/x)*d,(1-b*x)*a)
    chk((1-b/x)*e*x*x,(1-b*x)*c)
    chk(trace(r/b),2)
def ram_check(p,j):
    d=p
    if p==89: n=3026
    else:n=34
    q=p**j;lines=[(a,1) for a in range(q)]+[(1,c) for c in range(0,q,p)]
    # Known formula for rho versus a literal square count via the histogram
    from collections import Counter
    roots=Counter(i*i%(4*q) for i in range(2*q))
    M=Q(sum(roots[D(d,a,c,n)%(4*q)] for a,c in lines),len(lines))
    assert M== (1 if j==1 else Q(4*p,p+1)),(p,j,M)
if __name__=='__main__':
    cover_test()
    for p in (2,17,89):
        for z in [m.mpf('.07'),m.mpf('.31'),m.mpf('1.4')]:bad(p,z)
    for p in (17,89):
        for j in range(1,4):ram_check(p,j)
    print('split factors and ramified counts checked')
