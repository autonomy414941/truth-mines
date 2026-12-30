"""High-precision and combinatorial checks for the critical-width example.
No sampled Wilson configurations enter. Requires mpmath and numpy.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb
import mpmath as mp
import numpy as np

mp.mp.dps=62
c=mp.mpf(11)/(3*mp.pi**2)
alpha=mp.mpf(51)/121
width=mp.pi*c/4
K=mp.mpf('0.734')
ell=3*K/(2*mp.gamma(mp.mpf('1.5')))
d=mp.mpf(1)
d0=mp.quad(lambda u:mp.sqrt(u)/(d-mp.log(u)),[0,1])
d2=mp.quad(lambda u:mp.sqrt(u)*(1-u)**2/(d-mp.log(u)),[0,1])

def require(ok,*message):
    if not ok:
        raise ArithmeticError(message)

def sheet(t):
    return (2*t+t*t)/3

def aparam(n):
    return c*mp.exp(mp.log(3*n/2)/n)/(4*(1-ell*d0/(n*(1+d0))))

def real_DC(x):
    # Integrate after t=x*u. Beyond 160 the exponential is immaterial
    # at the precision used in the real-axis checks.
    if x==0:
        return d0
    if x<2:
        return mp.quad(lambda u:mp.sqrt(u)*mp.cosh((1-u)*x)/(d-mp.log(u)),
                       [0,1])/mp.cosh(x)
    def integrand(t):
        return (mp.sqrt(t)*(mp.exp(-t)+mp.exp(-2*x+t))
                /(d+mp.log(x)-mp.log(t)))
    top=min(x,mp.mpf(160))
    pts=[t for t in (0,1,8,32,80) if t<top]+[top]
    return mp.quad(integrand,pts)/(x**mp.mpf('1.5')*(1+mp.exp(-2*x)))

def real_q(n,x):
    x=mp.mpf(x)
    a=aparam(n)
    dc=real_DC(x)
    g=mp.exp(-2*x/c)
    # Do not round tanh(x/c) to one before raising to the n-th power.
    logv=n*(mp.log1p(-g)-mp.log1p(g)
         +mp.log1p(-(1-a)*4*g/(1+g)**2)
         +mp.log1p(-ell/n*dc/(1+dc)))
    v=mp.exp(logv)
    return sheet(v)/(1+sheet(v))

def sheet_expansion():
    # The Z2 sheet has one uniform bit per edge. Check all 256 fields
    # at side two against the exact even/odd transfer for both powers.
    for s in (1,2):
        B=Q(5,7)**s
        for twist in (1,-1):
            total=0
            for u in product((-1,1),repeat=8):
                w=1
                for x in range(4):
                    g=u[2*x]*u[2*x+1]*u[2*(x^1)+1]*u[2*(x^2)]
                    w*=1+B*g*(twist if x==0 else 1)
                total+=w
            require(total/256==1+twist*B**4)
    # Laurent expansions of cosh^3 +/- sinh cosh^2 and cosh^3 +/- sinh^3.
    for k,s in product((1,3),(-1,1)):
        coeff=[]
        for j in range(4):
            r=sum(comb(k,i)*(-1)**i*comb(3-k,j-i)
                  for i in range(k+1) if 0<=j-i<=3-k)
            coeff.append(comb(3,j)+s*r)
        require(min(coeff)>=0 and sum(coeff)==8,coeff)
    print("sheet enumeration and positive exponential coefficients passed")

def local_data():
    for L in [28,36,100,400,1024]:
        n=mp.mpf(L)**2
        a=aparam(n)
        logA2=3/c**2+(1+d2)/(1+d0)
        target=(mp.mpf('1.5')*n*n-2*n*logA2)/(6*n*n)
        edge=1-(3/c+1)/(3*n)
        kappa=(9*n*n-3)/(12*n*n)
        require(0<target<mp.mpf('.25')<(edge*3/4)**2<1)
        require(abs(6*n*n*edge+2*n*(3/c+1)-6*n*n)<mp.mpf('1e-41'))
        require(0<kappa<1 and abs(6*n*n*kappa-(9*n*n-3)/2)<mp.mpf('1e-41'))
        require(0<a<.11)
        u1=a*(1-ell*d0/(n*(1+d0)))/c
        require(abs(mp.mpf(2)/3*(4*u1)**n/n-1)<mp.mpf('1e-49'))
    n=mp.mpf(28)**2
    x=mp.mpf('1e-12')
    require(abs(real_q(n,x)/(n*(x/4)**int(n))-1)<mp.mpf('1e-15'))
    print("leading coefficient, support, variance and edge-power tests passed")

def complex_grid():
    # Gauss-Legendre integration with the substitution u=y^2.
    y,wt=np.polynomial.legendre.leggauss(160)
    y=(y+1)/2
    u=y*y
    p=wt*y*y/(1-np.log(u))
    X,Y=np.meshgrid(np.linspace(-10,10,240),np.linspace(-1.,1.,59))
    z=X.ravel()+1j*float(width)*Y.ravel()
    C=np.cosh(z)
    D=np.cosh(z[:,None]*(1-u))@p
    require((C*D.conjugate()).real.min()>0)
    require(abs(float(d0)-sum(p))<1e-12)
    t=np.tanh(z/float(c))
    largest=0
    for L in (28,36,50,100,200,500,1000):
        n=L**2
        a=float(aparam(mp.mpf(n)))
        U=t*(a+(1-a)*t**2)*(1-float(ell)/n*D/(C+D))
        v=U**n
        R=sheet(v)
        require(np.max(abs(U))<1)
        require(np.min(abs(1+R))**2>=8/27-1e-10)
        require(np.min(abs(1-R))>0)
        largest=max(largest,np.max(abs(R/(1+R))))
    # Negative control. The unmodified critical tanh sheet has a pole
    # already at the boundary point t=exp(i*pi/n).
    n=784
    t=mp.exp(mp.j*mp.pi/n)
    z=c*mp.atanh(t)
    require(abs(mp.im(z)-width)<mp.mpf('1e-58'))
    require(abs(1+t**n)<mp.mpf('1e-58'))
    require(abs(1+sheet(t**n))>mp.mpf('.6'))
    print(X.size*7,"strip grid values checked, max |q|",format(largest,'.9g'))
    print("single-power critical boundary pole reproduced")

def asymptotics():
    n=mp.mpf(28)**2
    for x in map(mp.mpf,("1000","1e8","1e18","1e40")):
        q=real_q(n,x)
        if x<mp.mpf("1e30"):
            test=(1-2*q)*x**mp.mpf('1.5')*mp.log(x)
            require(0<test<K and K-test<2/mp.log(x))
            print("fixed-L edge, log-corrected coefficient",mp.nstr(test,12))
    b=1-mp.digamma(mp.mpf("1.5"))
    for x in map(mp.mpf,("1e8","1e18")):
        q=real_q(n,x)
        delta=K/((1-2*q)*x**mp.mpf("1.5"))-mp.log(x)-b
        require(abs(delta)<2/mp.log(x))
    c1=mp.mpf('.4')
    v=mp.exp(-2*(3-c/2)*mp.exp(2*c1/c))
    limit=sheet(v)/(1+sheet(v))
    vals=[]
    for t in (10,100,10**3,10**4,10**6,10**9):
        # L=2^t is even and log L is exact to the working precision.
        l=t*mp.log(2)
        n=mp.exp(2*l)
        q1=real_q(n,c*l-c1)
        q2=real_q(n,c*l+alpha*c*mp.log(l)-c1)
        vals.append(q2)
        require(0<q1<mp.mpf(".01981") and q1<q2<mp.mpf(".5"))
        print("log2 L",t,"one loop",mp.nstr(q1,8),"two loops",mp.nstr(q2,10))
    require(all(x<y for x,y in zip(vals,vals[1:])))
    require(vals[-1]>mp.mpf('.49999'))
    require(abs(q1/limit-1)<mp.mpf('1e-12'))

if __name__=="__main__":
    sheet_expansion()
    local_data()
    complex_grid()
    with mp.workdps(92):
        asymptotics()
    print("CRITICAL_STRIP_CHECKS_OK")
