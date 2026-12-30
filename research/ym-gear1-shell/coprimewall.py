"""Arithmetic of the collar test. No computation of Wilson roots is assumed.
Exact integer / rational inequalities. Run with ordinary Python 3."""
from fractions import Fraction as F
from math import gcd
def verify(q):
    if not q: raise ArithmeticError
def ceil(x):
    return -((-x.numerator)//x.denominator)
def up(x):
    x=F(x)
    k=max(0,x.numerator.bit_length()-x.denominator.bit_length())
    return k+(1 if x>1<<k else 0)
def control(D):
    d=4*(2*D-3);N=12*d+6
    a=F(1,N-1);w=F(1,2*(d+1))
    verify((1-w)**(d+1)>=F(1,2) and 8*d*a<1 and 2*a/(1-8*d*a)<w)
    for n in range(5,64):
        for m in range(n+1,3*n+1):
            g=gcd(n,m);l=n*m//g
            verify(gcd((l//n)**D,(l//m)**D)==1)
            c=max(1,F(m,2*(m-n)))
            if m<2*n:
                verify((1+ (F(1,m)-F(1,2*n))/(F(1,n)-F(1,m)))==c)
            else: verify(c==1)
            # Equality of normalized conjugate-pair counts.
            for k in (1,2,3):
                u=2*k*(n//g)**D;v=2*k*(m//g)**D
                verify(F(u,n**D)==F(v,m**D)==F(2*k,g**D))
    return N
def example(group,D,r,k):
    B=8;R=B+2*r;A=D*(D-1)//2;N=control(D)
    pi,Pi=F("3.1415926"),F("3.1415927")
    verify(2*A*r<pi)
    J=ceil(32*(B/r+1+Pi))
    # One example n and m=n+1 with a conditional upper budget on the pole count
    n=1<<(J+k);m=n+1;q=1<<(k-2)
    t=up(4*A*R*m**D/pi)
    M=6*A*(3+t+16*R/r)
    W=up(24*R/r)
    # H <= 2^(-E), e<3, log(x)<=log_2(x) for x>=1.
    E=((4*n-1)*2>>J)-q*W-up(M)
    verify(E>up((B/pi+r)*(n*m)**D/2))
    u=F(B,2)*F(n*m,2)**D
    verify(u==F(B,2)*n**D*F(m,2)**D)
    verify(E>up(u*10**6))
    if r<F(1,300):verify(F(5,4)*r<=F(1,N))
    print(group,D,"r",r,"spoke-free up to radius",F(1,N),
          "J <=",J,"log2(n)",J+k,"poles <=",q,"log2(H) <=",-E)
def small(D):
    # Coarse binary propagation for the higher-dimensional foil
    d=F(1,10**6)
    b=F(0)
    for i in range(D):
        a=2**i*(d+b/2)
        verify(a<F(1,8))
        b+=F(4,2**i)*a**2
    K=1<<14
    verify(2**(D-1)*b<=K*d*d and K*d<1)
    verify(2**(D-1)*(d+b/2)<F(1,4))
    verify(4*2**(D-1)*(d+b/2)<K*d)
if __name__=="__main__":
    for group,D in (("U1",4),("SU2",5),("SU2",4)):
        example(group,D,F(1,4)if D==4 else F(3,20),15)
        example(group,D,F(1,500),22)
        small(D)
