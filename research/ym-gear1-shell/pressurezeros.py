"""Rational checks for Signed Replica XI. No Wilson zero locations are assumed."""
from fractions import Fraction as F
from math import factorial
def need(t):
    if not t:raise ArithmeticError
d=F('.01981');rho=26*d
def constants():
    need(23*16**2< F(2,3)*15*26**2)
    need(24*F(2,3)+F(306,24)<29)
    need(24*rho**5<1 and rho<F('.52'))
    # log 2 by 2 atanh(1/3), and e by the exponential series.
    u=2*sum(F(1,(2*i+1)*3**(2*i+1)) for i in range(4))
    need(F('.69')<u<u+2*F(1,3**9)*F(9,8)<F('.70'))
    need(6*(sum(F(1,factorial(i))for i in range(7))+F(8,7*factorial(7)))<17)
    need(F(7,16)*34<15 and 12+F(7,16)*34+7*68<504)
    need(1+14*F('.69')<16*F('.69'))
    # At y=3, interpolation growth and the nodal product estimates.
    # T_k<=6^k, U_(k-1)<=6^k/(2 sqrt(8)).
    # Check constants used analytically for the product.
    need(8*8*16<=12*12*8)
    need(533+15*9*F('.70')<628)
    need(8*F('.69')>5)
    cost=F(16,3)*rho**256+F(32*628,2**25)
    need(cost<F('.001')<d)
    print("finite criterion upper below 0.001",cost<F('.001'))
def nodes():
    a,b,c,e=1,3,0,1
    for k in range(1,2501):
        need(b<=6**k)
        # prod(x-x_j) at c+h after scaling by (6h)^(k+1)
        need(8*e*4**(k+1)<=2**(k-1)*12**(k+1))
        a,b=b,6*b-a
        c,e=e,6*e-c
    print("Chebyshev recurrence checked through degree 2500")
def fixture():
    # Exact log derivative of Z_n - (1/16) log derivative of Z_(2n).
    # Three pairs of roots, one fully cancelled, one with multiplicity change.
    roots=[(2,1,16),(3,7,32),(5,2,16)]
    residue=[(a,F(i)-F(j,16))for a,i,j in roots if 16*i!=j]
    need(len(residue)==2 and sum(r for a,r in residue)==6)
    for x in (F(0),F(7,13),F(22,7)):
        for z in (F(-3),F(5,2),F(7)):
            def g(t):return sum(2*t*(i-F(j,16))/(t*t+a*a)for a,i,j in roots)
            rhs=sum(2*r*(x-z)*(a*a-x*z)/((x*x+a*a)*(z*z+a*a))for a,r in residue)
            need(g(x)-g(z)==rhs)
    print("simple poles and cancellation fixture passed")
if __name__=='__main__':
    constants();nodes();fixture()
