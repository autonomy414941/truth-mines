"""Compare a direct flag sum with the degree generating function and leading factors."""
from fractions import Fraction as Q
from itertools import product
from hilb15 import flagged
from functools import cache
@cache
def ordered(d):
    if d==0:return [()]
    return [(i,)+c for i in range(1,d+1) for c in ordered(d-i)]
def flagmean(d,p,m,Y):
    q=Q(1,p);c=m*q
    out=0
    for f in ordered(d):
        z=(1-q)/c;j=d
        for i in f:
            z*=c*(1-q**i)/(1-q)
            j-=i
            if j:z*=Y**j/(1-Y**j)
        out+=z
    return out/((1-Y**d)*(1-q**d))

def ratio(d,p,m,Y):
    """(1-q^d)J_d = (1-q)/c * [Z^d] product_{j>=0}Z(E,p^{-1} Y^j Z)."""
    if d==0:return 1
    q=Q(1,p);a=(p+1-m)*q
    B=[1]
    for n in range(1,d+1):
        B.append(((1+q-a*Y**(n-1))*B[-1]-(q*B[-2]*(1-Y**(n-2)) if n>=2 else 0))/(1-Y**n))
    return (1-q)*B[-1]/(m*q*(1-q**d))
def polynomial(d,p,m,Y):
    q=Q(1,p);a=(p+1-m)*q;T=m*q
    if d==1:return 1-q
    S=[1-q,(1-q)*(1+q-a*Y)]
    for j in range(2,d):
        S.append((1+q-a*Y**j)*S[-1]-q*(1-Y**j)*(1-Y**(j-1))*S[-2])
    return S[-1]
def test():
    cnt=0
    for p,m in [(2,5),(3,4),(7,3),(11,12),(17,24),(73,59)]:
        for d in range(1,12):
            assert polynomial(d,p,m,Q(1))==(1-Q(1,p))*Q(m,p)**(d-1)
            for Y in [Q(1,5),Q(3,11),Q(51,52)]:
                z=flagmean(d,p,m,Y)
                assert ratio(d,p,m,Y)==z
                for i in range(1,d+1):z*=1-Y**i
                assert z*(1-Q(1,p)**d)==polynomial(d,p,m,Y)
                cnt+=1
    print('degree and flag tests',cnt)
    # As univariate power series in Y against independent counts by length.
    for d in range(1,10):
        for p,m in [(2,1),(3,7),(23,19)]:
            L=20
            F=[flagged(p,k,m,d)*(1-Q(1,p)**d) for k in range(L+1)]
            for i in range(1,d+1):
                F=[y-(F[k-i] if k>=i else 0) for k,y in enumerate(F)]
            import sympy as sp
            Y=sp.Symbol('Y')
            y=sp.Poly(polynomial(d,p,m,Y),Y)
            assert all(v==y.nth(i) for i,v in enumerate(F))
    print('length tests',9*3*21)
def low():
    import sympy as sp
    b,Y,L=sp.symbols('b Y L')
    def cut(A):return sp.series(A,b,0,3).removeO().expand()
    U=1-b**2
    V=cut(U*(1+b**2-L*b*Y))
    E=1-L*b*Y+b**2*Y**2
    for k in range(1,15):
        R=sum(Y**j for j in range(1,k))-sum(Y**j for j in range(k+1,2*k+1))
        assert (V-cut(E*(1+R*b**2))).expand()==0
        U,V=V,cut((1+b**2-L*b*Y**(k+1))*V-b**2*(1-Y**k)*(1-Y**(k+1))*U)
        E=cut(E*(1-L*b*Y**(k+1)+b**2*Y**(2*k+2)))
    print('Euler expansion d=2..15')
if __name__=='__main__':test();low()
