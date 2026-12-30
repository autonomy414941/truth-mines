"""Exact scalar checks for Signed Replica XIV. No finite-size Wilson data."""
from fractions import Fraction as F
from math import factorial
def need(t):
    if not t:raise ArithmeticError
def constants():
    elo=sum(F(1,factorial(j))for j in range(10))
    ehi=elo+F(11,10*factorial(10))
    need(elo**3>12 and ehi<3)
    rho=26*F('.01981')
    need(ehi*rho**2<1) # -log rho > 1/2
    # 1/sinh x <= (1+sqrt(17)/4) exp(-x) if sinh x >= 4.
    need(17*4*4<17**2)
    need(16*F(33,16)*F(11,7)<80)
    need(16*F(11,7)<80)
    need(4+F(17,4)<9 and 2*4*9<80)
    need(4*F(1,16)<=F(1,4) and 80*ehi<=240)
    print("slit potential, angular bound, seed and truncation constants pass")
    return ehi
def primitives(ehi):
    # Check the polynomial identities for vertical Taylor extension.
    for m in [1,3,5,12,53]:
        for p in [0,1,m,m+1,m+8]:
            for x in [F(-3,7),F(2,5),F(4)]:
                for w in [F(1,8),F(3,8)]:
                    def d(k):return x**(p-k)/factorial(p-k) if k<=p else F(0)
                    # 2 dbar is d_x - d_w after formal substitution w=i*y.
                    dx=sum(d(k+1)*w**k/factorial(k) for k in range(m))
                    dw=sum(d(k)*w**(k-1)/factorial(k-1) for k in range(1,m))
                    need(dx-dw==d(m)*w**(m-1)/factorial(m-1))
    # 0<=u<=1, e^(A*(1-u)) u^A <= 1 follows from log u<=u-1.
    # Check transfer of the ceiling including the factor u on each seam.
    for n in [1,17,612,1048576]:
        for nu in [F(1,1024),F(1),F(7,3)]:
            for e1 in [F(1),F(1,2),F(1,65536)]:
                e2=e1/ehi
                def order(z):return 2-((-nu*n*z)//1)
                m=order(e2)
                need(m-2>=80*(nu/240)*n*e1)
                need(order(e1)>=m)
    print("truncated derivative and seam identities pass")
if __name__=="__main__":
    upper=constants()
    primitives(upper)
