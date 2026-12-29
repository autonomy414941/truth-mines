"""Packing exponents and a finite Markov-channel entropy check."""
from decimal import Decimal, getcontext
getcontext().prec=80
def dec(x):
    return Decimal(x.numerator)/x.denominator
from itertools import product
from fractions import Fraction as F
def check(c,*vs):
    if not c:
        raise ArithmeticError(vs)
def scales():
    # R exponent one. h exponent 7/5. Ignore logs in negative-power terms.
    h=F(7,5)
    eps=-2*h
    err2=-h
    check(2+8*(1-h)<0)
    check(2+eps<0 and F(3,2)+eps<0)
    check(4+err2+eps<0 and 5+2*eps<0)
    check(F(7,2)+err2/2+eps==0)
    check(10>3 and 12>3)
    for n in range(1,101):
        check((2*n+1)**3-(2*n-1)**3==24*n*n+2)
    print('worst b/log b power in R',4*h,'shell count 24n^2+2')
def sample():
    # Product of independent symmetric binary kernels. Check the exact
    # information inequality against the squared Hilbert-Schmidt trace.
    for step in (1,3,9):
        for rho in (F(1,10),F(3,5),F(9,10)):
            r=rho**step
            joint={(a,b): (1+(1 if a==b else -1)*r)/4
                    for a,b in product(range(2),repeat=2)}
            cov=joint[1,1]-F(1,4)
            hs=sum(p*p*4 for p in joint.values())
            check(hs==1+r*r)
            info=sum(dec(p)*dec(4*p).ln() for p in joint.values())
            check(2*cov**2<=info<=dec(hs).ln())
    # Arbitrary common binary past: lower bound via conditional covariance.
    for p in (F(1,8),F(1,3),F(1,2)):
        for q in (F(1,16),F(1,2),F(7,8)):
            a=[p,1-p]; b=[q,1-q]
            for d in (F(1,8),F(1,2),F(3,4)):
                u=min(a)*min(b)*d
                cond={(i,j):a[i]*b[j]+(-1)**(i+j)*u for i,j in product(range(2),repeat=2)}
                inf=sum(dec(z)*dec(z/(a[i]*b[j])).ln() for (i,j),z in cond.items())
                check(2*u*u<=inf)
    print('finite entropy checks passed')
if __name__=='__main__':
    scales(); sample()
