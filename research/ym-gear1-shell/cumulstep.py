"""Exact scalar checks for Signed Replica XIII. Standard Python."""
from fractions import Fraction as F
from math import comb, factorial
def need(truth):
    if not truth:raise ArithmeticError
C=F(1,100000)
def theta(k):return C/3**k
def bounds():
    d=F(".01981");rho=26*d
    need(6*32**4*F(1,10**9)<=d)
    need(rho<F(3,5) and rho**4<F(1,3))
    need(F(3,5)**256<26*theta(48) and 256<2**(48-5))
    need(F(23*16,15)<25)
    need(26*C< F(1,9) and C<d)
    k=48
    s=F(9,4*192);need(3*16*s==F(9,16))
    A=128*F(3,2)*25*3**k*theta(k)**2/theta(k+2)
    E=128*16**k*3*s**(k-1)/theta(k+2)
    need(A==F(432,1000) and E<F(30,1000))
    need(F(34,47)<1)
    print("normalized input",A,"error below 3/100 at k=48")
    for k in (48,49,64,97,252):
        for q in [k-1,k,k+4]:
            # Jensen + Hadamard bound for oscillation of derivative q / q!.
            need(2*34<=2*(q-1))
        need(128*(F(3,2)*25*3**k*theta(k)**2+16**k*3*s**(k-1))<theta(k+2))
def cheb():
    t,u=F(1),F(5,3)
    for k in range(1,801):
        need(2*u==3**k+F(1,3**k))
        need(2*F(3,4)**k*u<=2*F(9,4)**k)
        t,u=u,F(10,3)*u-t
    print("Chebyshev values and products through order 800")
def dd(xs,f):
    y=list(map(f,xs))
    for k in range(1,len(xs)):
        y=[(y[i+1]-y[i])/(xs[i+k]-xs[i]) for i in range(len(xs)-k)]
    return y[0]
def oriented():
    # For f(x)=x^p/p!, test the two endpoint subtractions and
    # the positive-increment bound after varying the other nodes.
    for k in range(2,15):
        xs=[F(i*i,k*k) for i in range(k+1)]
        for p in range(0,2*k+5):
            for sign in [-1,1]:
                def f(x):return sign*x**p/factorial(p)
                e=dd(xs,f)
                need(e*(xs[-1]-xs[0])==dd(xs[1:],f)-dd(xs[:-1],f))
                sup=F(1,factorial(p-k+1)) if p>=k and sign>0 else F(0)
                need(e*(xs[-1]-xs[0])*factorial(k-1)<=sup)
    print("signed divided differences on rational nodes verified")
if __name__=="__main__":
    bounds()
    cheb()
    oriented()
