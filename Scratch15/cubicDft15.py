"""Direct tests on the primitive angular levels of a smooth ternary cubic."""
from fractions import Fraction as Q
from itertools import product
from random import Random
from math import isclose
from collections import Counter
def directions(p,n):
    N=p**n
    for j in range(3):
        yield from product(*([range(0,N,p)]*j+[[1]]+[range(N)]*(2-j)))
def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def mod(a,n):
    return tuple(x%n for x in a)

def check(F,p,k):
    rng=Random(1904)
    m=None;nr=0;nt=0
    for j in range(1,k+1):
        N=p**j
        V=list(directions(p,j))
        E=[v for v in V if not F(*v)%N]
        if j==1:
            m=Q(len(E),len(V))
            prior={mod(y,1):m*(p+1) for y in V}
        else:
            assert len(E)==h*N//p
        rho={y:sum(dot(z,y)%N==0 for z in E) for y in V}
        assert sum(rho.values())==len(V)*m*(p+1)
        pure={y:r-prior[mod(y,N//p)] for y,r in rho.items()}
        assert sum(pure.values())==0
        sel=V if len(V)<650 else rng.sample(V,380)+E
        terms=[(y,t) for y,t in pure.items() if t]
        for x in sel:
            val=sum(t*((N if dot(x,y)%N==0 else 0)-(N//p if dot(x,y)%(N//p)==0 else 0)) for y,t in terms)
            assert val==N*N*(int(F(*x)%N==0)-(m if j==1 else Q(int(F(*x)%(N//p)==0),p)))
            nt+=1
        if j==1:h=len(E)
        prior=rho
        nr+=len(V)
    # DFT of the full homogeneous sum on test cells with nonzero cubic value
    Y=p**(-1/3)
    Z=Y**(-2)
    for i in range(k):
        z=Z**i
        sh=1+Y**2+Y*((p+1)*m-1)
        tot=sh/(1+1/p)+Z*(int(i>=1)-m)
        for j in range(2,i+2):
            tot+=Z**j*(int(i>=j)-1/p)
        assert isclose((1+Y)*tot,z,abs_tol=1e-11)
    return nr,nt

if __name__=='__main__':
    A=lambda x,y,z:y*y*z+y*z*z-x**3+x*z*z # 37a1
    B=lambda x,y,z:y*y*z-x**3+34**2*x*z*z
    C=lambda x,y,z:x**3+2*y**3+3*z**3
    sets=[(A,2,6),(A,3,4),(A,5,3),(B,3,4),(B,5,3),(B,7,2),(B,11,2),(C,5,3),(C,7,2)]
    cases=[check(*r) for r in sets]
    print(len(sets), "good pairs,",sum(a for a,b in cases),"modular lines,",sum(b for a,b in cases),"character tests")
    try:check(B,17,2)
    except AssertionError:print("bad place 17: expected failure of smooth lifting")
    else:raise AssertionError("bad reduction negative control")
    def V(p,h,Y):
        q=Q(1,p);R=q/Y;Z=R/Y
        C=(Y-R**2)/(Y*(1+R)*(1-q));m=Q(h,p*p+p+1)
        mu=(1-Z*q*q/Y)/(1-q*Y/Z)
        D=mu*(1+C*Y*((p+1)*m-1))-C*(1+Z*(m-q))
        return 1+D/C*(1-Z)/(1-q*Z)
    p=5;h=sum(B(*x)%p==0 for x in directions(p,1));assert h==8
    a,b=V(p,h,Q(1,2)),V(p,h,Q(2,5))
    print("other reflection",a,b,a*b)
    assert a*b!=1
