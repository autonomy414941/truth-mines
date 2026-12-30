"""Explicit pole of the scalar example. Requires python-flint.
The numerator equation is exact by the selected branch, not inferred
from a small value of an integral."""
from flint import arb,acb,ctx
def check(q):
    if not q: raise ArithmeticError
def one(k,m,r):
    ctx.prec=k+256
    n=1<<k
    p=2*n//m
    check(p*m==2*n and p%2==0)
    a=arb(2).log()/8
    h=r/(k*m)
    t=(arb(2).log()/p).expm1()
    v=(acb(t.log(),arb.pi())/k).exp()
    y=1/v-1
    w=-r*(-y.log()/(2*m)).exp()
    x=(2-w)/(1-w)
    z=x.log()/a
    Y=(r*(x-1)/(x-2))**(2*m)
    B=p*(1-(1+Y)**(-k)).log()
    check(abs(B-arb(2).log())<arb("1e-30"))
    check(y.real>arb(".85")and y.real<arb("1.01"))
    check(z.real<8 and z.real>arb("7.7"))
    ratio=abs(z.imag)/h
    check(15<ratio and ratio<22)
    print(k,m,"pole",z.real.str(14),abs(z.imag).str(12),"|Im|/h",ratio.str(10))
if __name__=="__main__":
    for k,m in [(256,128),(512,128),(1024,256),(2048,512),(4096,1024)]:
        one(k,m,arb(1)/64)
