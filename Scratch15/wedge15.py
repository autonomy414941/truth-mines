"""Outward integer interval bounds for the completed L-series on
|s-1|<=.75 via exact Weierstrass coefficients and the Fricke integral.
Costs no L-value oracle.  Inputs of modularity, conductor, central
vanishing and sign are separate mathematical steps."""
from math import isqrt
S=10**21
N=1024
def ceildiv(x,y):return -((-x)//y)
def coeffs(m):
    a=[None,1]+[0]*(N-1)
    for i in range(2,N+1):
        for p in range(2,isqrt(i)+1):
            if i%p==0:
                j=i//p
                a[i]=a[j]*a[p]-(p*a[j//p] if j%p==0 and p not in (2,17) else 0)
                break
        else:
            a[i]=0 if i in (2,17) else -sum((lambda y:y if y<2 else -1)(pow(x**3-m*x,(i-1)//2,i)) for x in range(i))
    return a
def exp_bound(x,up):
    # x>=0 in units 1/S. Taylor after halving 8 times, then eight squarings.
    assert 0<=x<128*S
    v=S
    sm=S
    div=ceildiv if up else int.__floordiv__
    for j in range(1,33):
        v=div(v*x,256*j*S)
        sm+=v
    # for reduced argument at most 1/2 the omitted absolute tail is < 1/S
    if up:sm+=1
    for j in range(8):sm=div(sm*sm,S)
    return sm
def check(m,H0,H1,w=200):
    a=coeffs(m)
    bottom=top=err=0
    # x = log(t) on [0,7].
    for j in range(7*w):
        x=j*S//w;y=ceildiv((j+1)*S,w)
        t=exp_bound(x,False);u=exp_bound(y,True)
        q0=S*S//exp_bound(ceildiv(H1*u,S),True)
        q1=ceildiv(S*S,exp_bound(H0*t//S,False))
        assert q1*1000<956*S
        # geometric tail using |a_n|<=2n and a worst-case base .956
        B=956;D=1000
        cut=ceildiv(2*S*B**(N+1)*((N+1)*D-N*B),D**N*(D-B)**2)
        lo=-cut;hi=cut
        v=z=S
        for b in a[1:]:
            v=(v*q0)//S;z=ceildiv(z*q1,S)
            lo+=b*(v if b>0 else z);hi+=b*(z if b>0 else v)
        bottom+=lo*(x*x*t if lo>=0 else y*y*u)
        top+=hi*(y*y*u if hi>=0 else x*x*t)
        # bound 2(cosh(rx)-1)/r^2 - x^2 at right end, r=3/4
        er=exp_bound(ceildiv(y*3,4),True)
        em=ceildiv(S*S,exp_bound(y*3//4,False))
        z=ceildiv(16*S*(er+em-2*S),9)-y*y
        assert z>0
        err+=max(abs(lo),abs(hi))*z*u
    # e^7>1000. For t>1000, |f|<=3 exp(-.045t) and each kernel <=4t.
    assert exp_bound(7*S,False)>1000*S and H0*1000>45*S
    assert 12*(1000*1000*45+1000**2)*S*10**8 < 45**2*exp_bound(45*S,False)
    tail=S**4*w//10**8
    unit=S**4*w//1000
    print("D",m,"H(0) in", (bottom-tail)//unit,"..",ceildiv(top+tail,unit),
          "variation <=",ceildiv(err+tail,unit),"in thousandths")
    assert bottom-tail>err+tail
if __name__=="__main__":
    # Fricke rates 2*pi/sqrt(N). N=9248,18496 respectively.
    for D,lo,hi,Nc in [(17,653365137,653365139,9248),(34**2,461998919,461998921,18496)]:
        assert lo**2*Nc < 4*31415926535**2 and hi**2*Nc > 4*31415926536**2
        check(D,lo*(S//10**10),hi*(S//10**10))
