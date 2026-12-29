"""Analytic plaquette trial in three spatial dimensions. Exact arithmetic
for all the uniform constants. Python 3, no optional imports."""
from fractions import Fraction as Q
from math import factorial
def need(ok):
    if not ok:raise ArithmeticError
def expbelow(x,n=80):
    return sum(x**i/factorial(i)for i in range(n+1))
def constants():
    # |H| <= 10 b on w^2. Failure of the lower variance estimate
    # would contradict the integration-by-parts inequalities.
    t=10
    k=3+2*t
    j=(4+t)*k
    need((k,j)==(23,322))
    # Bound (2h+6)*V + 3 delta E f by P*(V+delta^2).
    P=34
    need(4*(P-2*t-6)*P>=3*j)
    e=4*Q(P+15,2)
    need(e==98)
    cost=e*Q(2,3)
    # Bessel lower via arcsinh and sum_{r=1}^j(r+1).
    # j(j+3)/2 <= (2/3) j(j+2), 6 times the difference is j(j-1).
    need([4-3,8-9]==[1,-1])
    # Kinetic difference at f^2=0 and 1.
    # 8*(3/2)-12 = 0, so the remaining first-order term is
    # 12*(1-q)/b. 3*binom(4,2)*4^2/4=72.
    need(8*Q(3,2)==12)
    err=12*Q(3,2)+72
    D=1+(4*k+err*Q(j,3))/2
    need(err==90 and D==4877)
    need(expbelow(74-cost)>D)
    print('Dirichlet ratio at most',e,'times b')
    print('heat exponent',cost,'denominator',D,'physical gap at most 74 for b >= 1')
if __name__=='__main__':constants()
