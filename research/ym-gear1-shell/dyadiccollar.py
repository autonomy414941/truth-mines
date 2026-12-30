"""Two nested collar estimates, exact rational and integer tests."""
from fractions import Fraction as F
def check(ok):
    if not ok:raise ArithmeticError
def interval(j):
    b=F(1,4<<j)
    return F(1,2)-b,1+b
def log2up(x):
    x=F(x)
    t=max(0,x.numerator.bit_length()-x.denominator.bit_length())
    return t+int(x>1<<t)
def sums(D):
    q=F(1,2**(D-1))
    for j in range(100):
        a,b=interval(j);c,d=interval(j+1)
        check(F(1,4)<=a<c<F(1,2) and 1<d<b<=F(5,4))
        check(c-a==b-d==F(1,8<<j))
        check((b-d)/3==F(1,24<<j))
        check(2*q**j/2**D==q**(j+1))
        for i in range(j):
            u,v=interval(i+1)
            check(a+(c-a)/3-u>=F(1,48<<i))
            check(v-(b-(b-d)/3)>=F(1,48<<i))
        # cost layers telescope, coefficients in base 2
        check(sum((i+1)*(q**i-q**(i+1))for i in range(j))
              +j*q**j == (1-q**j)/(1-q))
    for k in range(1024):
        h=F(1,2*(k+1)*(k+2))
        check(h==F(1,2*(k+1))-F(1,2*(k+2)))
        check(4/h<=8*(k+2)**2)
def budget(D,group):
    # B=8, r=1/500, M(E)<=n. J chosen with pi<22/7, radius step r/64.
    Rr=4002
    J=64*4006
    K=J+30
    # Q <= 2^-K n, M(E)<=n. Cut sum at I so 3*(2^(1-D))^I<=2^-K.
    I=(K+2+D-2)//(D-1)
    q=F(1,2**(D-1))
    check(3*q**I<=F(1,2**K))
    # 1+ln(96R/r)+ln(2)*(I+1/(1-q)) < 2^30.
    C=1+log2up(96*Rr)+I+1/(1-q)
    check(C<2**30)
    print(group,D,"J upper",J,"K",K,"tail starts",I,
          "loss coefficient times 2^K at most",int(C)+1)
if __name__=="__main__":
    for group,D in (("U1",4),("SU2",5),("SU2",4)):
        sums(D)
        budget(D,group)
