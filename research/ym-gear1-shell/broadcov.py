"""Lower bound from one compact momentum annulus, using rational arithmetic."""
from fractions import Fraction as F
from math import comb, factorial
def check(c,*v):
    if not c:
        raise ArithmeticError(v)
def proof():
    # pi lies in (3,4), e lies in (2.7,3), all coarse.
    check(sum(F(1,factorial(i)) for i in range(6))>F(27,10))
    check(sum(comb(8,i)**2 for i in range(9))==comb(16,8))
    # exp(-4) < (10/27)^4, spatial ball of radius 1/4.
    v=comb(16,8)*F(1,4)*F(4,3)*4*F(1,4)**3*F(10,27)**4
    check(v<6)
    # integral of time bump >= 1/8 * exp(-4/3) > 1/72,
    # spatial integral with cos on radius 1/8 > (1/2)*(1/9)*4 /8^3.
    ht=F(1,72)
    hx=F(1,2)*F(1,9)*4*F(1,8)**3
    # 1 - exp(-u) > 1/4 on [2/5,1/2].
    check(1-1/(1+F(2,5))>F(1,4))
    c=F(1,6*4**2)*F(1,10)*F(2,5)**3*F(1,3)**16*F(1,4)**16*ht**2*hx**2
    check(c>F(1,10**34))
    lower=6*c*c/13**5
    print('variance <',float(v),'c >',float(c),'cov >',float(lower))
    check(lower>F(1,10**72))
    # log(1e73) / 11 < 16 using log(10) < 12/5
    check(sum(F(12,5)**i/factorial(i) for i in range(7))>10)
    check(73*F(12,5)/11<16)
if __name__=='__main__':
    proof()
