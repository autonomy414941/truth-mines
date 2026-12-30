"""Rational lower bounds for the continuous capped quotient, in R^4."""
from fractions import Fraction as Q
from math import comb,isqrt
def atan(t,n):
    return sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(n))
pi=Q('3.14159266')
assert pi>16*atan(Q(1,5),13)-4*atan(Q(1,239),12)
w=32
B=10**9
def proposal(c,m,r):
    """This floating-point step only proposes knots."""
    def right(r,u,v):
        return (v,m*u-1.5*u*u-2*c*u**3-3*v/r)
    u=1.
    v=0.
    a=[]
    for k in range(20*w):
        d=k/w
        while d>r:
            h=min(1/(8*w),d-r)
            x,y=right(r,u,v)
            p,q=right(r+h/2,u+h*x/2,v+h*y/2)
            s,t=right(r+h/2,u+h*p/2,v+h*q/2)
            g,j=right(r+h,u+h*s,v+h*t)
            u+=h*(x+2*p+2*s+g)/6
            v+=h*(y+2*q+2*t+j)/6
            r+=h
        a.append(min(B,max(0,round(B*u))))
    return a+[0]
def check(ck,mu,R,lower):
    a=proposal(ck/1000,mu,R)
    assert a[-1]==0 and max(a)==B and min(a)==0
    def integ(j):
        total=0
        for k,(u,v) in enumerate(zip(a,a[1:])):
            for i in range(4):
                x=comb(3,i)*k**(3-i)
                if not j:
                    total+=x*(v-u)**2*(840//(i+1))
                else:
                    for p in range(j+1):
                        total+=x*comb(j,p)*u**(j-p)*(v-u)**p*(840//(i+p+1))
        return Q(total,840*w**4*B**j) if j else Q(total,840*w**2*B**2)
    e,n,j,q=map(integ,(0,2,3,4))
    v=(j+Q(ck,1000)*q)**2/(2*pi*pi*n*e*e)
    assert v>Q(lower,10**6)**2
    print(ck,isqrt(10**18*v.numerator//v.denominator))
if __name__=='__main__':
    for row in [(100,.220063459943,.723080059064,78310),
                (160,.238491012260,.802606308396,80970),
                (220,.255666645871,.854128935242,83710),
                (260,.266705282717,.879189634479,85570),
                (300,.277514920762,.899047259342,87450),
                (350,.290784019566,.918329315469,89820)]:
        check(*row)
