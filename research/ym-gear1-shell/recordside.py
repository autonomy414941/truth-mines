"""Real record test for periodic Wilson boxes. Uses python-flint.
The thermal thresholds are independent of any numerical extrapolation."""
from flint import arb,ctx
from fractions import Fraction as Q
from math import comb
ctx.prec=192
def need(x):
    if not x:raise ArithmeticError
def odds(d):
    a=(2*d).exp()-1
    need(a>=0 and a<1)
    return a/(1+(1-a*a).sqrt())
def step(d,y):
    x=odds(d);b=arb(0)
    for i in range(4):
        z=odds(y**i*(d+b/2))
        b+=((1+z*z).log()-(1+z**(2*y)).log()/y)/y**i
    return y**3*((1+x**y).log()-y/2*(1+x*x).log())+y**4*b/2
def two():
    a=11/(3*arb.pi()**2)
    delta=a*arb(2).log()
    y=arb(2).root(4)
    d=arb('.0172')
    need(d<arb('.01981') and 26*d<1 and delta*3<1)
    x=d
    for i in range(4):x=step(x,y)
    tail=(26*d)**8/26
    change=(d-x)/delta-tail/(1-3*delta)
    need(change>arb('.03974'))
    print('J^4',x.str(13),'eightfold',tail.str(13),'upward',change.str(13))
    print('rate',(6*arb.pi()/11).str(13))
    need(arb('1.32')< -2*(26*d).log())
    need(8192*arb(1)/16384<1)
def check_poly():
    # Coarsening a (p-1)st backward difference and taking the final step.
    def prod(a,b):
        t=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):t[i+j]+=x*y
        return t
    for p in range(2,17):
        for m in range(1,9):
            unit=[1,-1];long=[1]+[0]*(m-1)+[-1]
            a=b=[1]
            for _ in range(p):a=prod(a,long)
            for _ in range(p-1):b=prod(b,[1]*m)
            need(sum(b)==m**(p-1) and min(b)>=0)
            for _ in range(p-1):b=prod(b,unit)
            b=prod(b,long)
            need(a==b and sum(abs(x)for x in a if x<0)==2**(p-1))
    print('backward differences and positive coarsening passed')
def foils():
    # The bounds for w are PRIOR finite-volume electric-column comparisons.
    for tag,w in [('4D U(1), 1.04','.0249'),('5D SU(2), 2.03','.0207'),
                  ('4D SU(2), 2.48','.0207')]:
        lower=(1+arb(w)).log()
        need(lower>arb('.01981'))
        print(tag,'D4 > log(1+w)',lower.str(10))
    rho=(-arb.pi()).exp()
    for d,p,h in [(4,1,'.208'),(5,2,'.222')]:
        r=2*(d-1)*(d-2)
        count=r if p==1 else comb(r+1,2)
        need((1+count*rho**p).log()>2*arb(h))
        print('spin waves',d,'D >',h)
    need(Q('.105')>Q('.01981'))
    print('Wilson U(1) at 8 excluded by the prior Ward bound')
if __name__=='__main__':
    foils()
    check_poly()
    two()
