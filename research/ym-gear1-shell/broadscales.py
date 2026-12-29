"""Exponent and axial-strip checks for weak Wilson probes, no simulation."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
def check(c,*v):
    if not c:
        raise ArithmeticError(v)
def rates():
    # Powers of b and log b ignoring fixed constants.
    h=(Q(1,4),-Q(1,4)); t=(0,Q(1,2)); eps=(-Q(1,2),0)
    def prod(*a):
        return tuple(map(sum,zip(*a)))
    def power(x,m):
        return tuple(v*m for v in x)
    err2=prod(power(t,2),power(h,-1))
    check(prod(h,h,t,eps)==(0,0)) # coefficient made small with h's prefactor
    check(prod(h,h,h,h,t,t,eps,eps)==(0,0))
    check(prod(eps,h,t,t)<=err2)
    m2=prod(h,t,t)
    check(prod(m2,eps,t)==err2 and prod(m2,eps,eps,h,h,t,t)==err2)
    check(prod(eps,h,h)<=power(m2,Q(1,2)))
    print('h, cutoff, final M^2, error^2:',h,t,m2,err2)
def step(x,i,k=1):
    return tuple(v+(j==i)*k for j,v in enumerate(x))
def strip(x,i):
    for j in reversed(range(i+1,len(x))):
        while x[j]:
            x=step(x,j,-1)
            yield x,i,j
def axial(d,h):
    count=0
    def contribution(y,i):
        return Counter() if not any(y[i+1:]) else Counter({(y,i):1})
    for x in product(range(h),repeat=d):
        for i in range(d):
            if x[i]+1==h:
                continue
            z=list(strip(x,i)); y=Counter()
            check(len(set(z))==len(z)==sum(x[i+1:]))
            for p,a,k in z:
                check(not any(p[k+1:]))
                y.update(contribution(step(p,k),a))
                y.subtract(contribution(p,a))
                check(not contribution(p,k) and not contribution(step(p,a),k))
            check(+y==contribution(x,i) and not -y,x,i,y)
            count+=1
    print('tree',d,h,'positive edges',count)
if __name__=='__main__':
    rates()
    for d,h in ((4,7),(5,5)):
        axial(d,h)
