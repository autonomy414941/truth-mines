"""Fourier loss and radial certificate. Run with radialgreen.py. Standard library."""
from fractions import Fraction as F
from itertools import product,combinations
from math import comb,prod,isqrt
from radialgreen import S,rows,poly,sqceil,ceil
def need(x):
    if not x:raise ArithmeticError
def mixed():
    # Unnormalized tensor Bernstein coefficients (the binomial factors are included).
    # Each product in x of degree d is represented by (1+x)^d P(x/(1+x)).
    X=list(product(range(5),repeat=4))
    def mul(a,b):
        t=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):t[i+j]+=x*y
        return t
    # 4x, a=(1-2x/3), a^2, 15m=15-15x+2x^2. x ranges over the unit interval.
    # D uses l_i a_i and 3 copies of m, giving a common denominator 3*15^3
    # a^2 product uses denominator 3^8
    den=3*15**3*3**8
    base=[0]*len(X)
    def index(a,b,c,d):return 125*a+25*b+5*c+d
    # Use ordinary power coefficients first, then transform every axis by the indicated rule.
    def append(g,factors):
        for e in product(*(range(len(a))for a in factors)):
            if max(e)>4:raise ArithmeticError
            base[index(*e)]+=g*prod(a[j]for a,j in zip(factors,e))
    def times(f,ids):
        r=f.copy()
        for j in ids:r[j]=[0]+[4*y for y in r[j]]
        return r
    R=range(4)
    for i in R:
        d=[([0,12,-8] if j==i else [15,-15,2]) for j in R]
        for j in R:
            append(-180*3**8,times(d,[j]))
            for k in R:append(30*3**8,times(d,[j,k]))
        for j,k in combinations(R,2):
            append(-30*3**8,times(d,[j,k]))
            for a in R:append(-3**8,times(d,[a,j,k]))
    for j,k in product(R,repeat=2):
        append(180*3*15**3,times([mul([3,-2],[3,-2])]*4,[j,k]))
    for d in range(4):
        out=base.copy()
        for e in X:
            g=e[d]
            out[index(*e)]=sum(comb(4-j,g-j)*base[index(*(e[:d]+(j,)+e[d+1:]))]for j in range(g+1))
        base=out
    need(min(base)==0 and base.count(0)==63)
    print("Bernstein",len(base),base.count(0),min(x for x in base if x>0),den)
def cone():
    # y = sum(other lambdas)/largest. The squared loss on y <= 1/4.
    T=F(4,25)
    X=[T,2*T-1,T]
    Y=[0,F(2,15),F(2,15)]
    # square of X-z^2 Y against the z^3 weighted sine moments
    def integ(l):
        return sum(F((-1)**j*comb(3+j,3)*2,(2*(l+j)+3)*2**(2*(l+j)+3))for j in range(15))
    D=sum((F(4,3)*X[i]*X[j]-F(32,15)*X[i]*Y[j]+F(32,35)*Y[i]*Y[j])*
           (integ(i+j)+F(5,8)*integ(i+j+1)) for i,j in product(range(3),repeat=2))
    up=8*D/F("3.14159")**3
    need(1/(1-F(1,4))<=(1+F(5,32))**2)
    need(up<F(".010126")**2)
    need(up*F(16,6)*F(24,11)*F("3.14160")**2/36<F(".01280")**2)
    print("angular",sqceil(up*10**18),"/ 1e9")
def bell():
    # radialgreen.py, with coefficient +q on z^2. The constant charge stays B.
    m=F(".3195");J=F(59,50)
    p=F("0.1618854")
    a=m/2;b=F(".049354")
    need(4*p*p*(1-p*p)>m*m and 2*p<=m*(1-p)*(1+a+b))
    k=ceil(S*(2*m/3*F(21,25)+a/J**2))
    rho=m*m/4;A=F(8,11)/(1+rho)
    B=sqceil(S**2*F(6,11)*(rho/2)**2)
    q=ceil(S*b/J**2)-B
    need(q>0 and k>0)
    vec=next(r for t,j,r in rows() if t==F(".45"))
    n=len(vec)-1
    sub=2
    den=n*n*sub
    total=0
    for j in range(n):
        dp=2*(n-j)-1
        for h in range(sub):
            lo=j*(2*n-j)*sub+h*dp
            for x in (lo,lo+dp):
                mid=F(2*lo+dp,2*den)
                w=sqceil(A*S**2*(mid+F(x,den))**2/(4*mid))
                diff=vec[j+1]-vec[j]
                need(diff%sub==0)
                coef=vec[j]+diff//sub*(h+int(x>lo))
                slope=ceil(F(diff*x,dp*sub))
                need(coef>=0)
                c,_=poly(w,coef,slope,k,-q,12000)
                total+=dp*c
    D=F(total+2*den*B,2*den*S)+F(".01280")
    gain=2*J-1-J*J*D
    need(gain>F('.01645'))
    print("coefficients",k,q,B,"upper",D,"margin",gain)
if __name__=="__main__":
    mixed();cone();bell()
