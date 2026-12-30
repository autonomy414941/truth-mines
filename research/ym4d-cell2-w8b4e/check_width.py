"""Diagnostics for the two-loop complex channel and the growth budget.
The extremal functions are analytic examples, not lattice observations.
"""
import mpmath as m
import numpy as np

m.mp.dps=100
c=m.mpf(11)/(3*m.pi**2)
alpha=m.mpf(51)/121
H=m.pi/4

def require(ok,*message):
    if not ok:
        raise ArithmeticError(message)

def psi(w,lam):
    return c*(w+lam*m.asinh(w/2))

def preimage(x,lam):
    w=x/c
    for _ in range(12):
        w-=(w+lam*m.asinh(w/2)-x/c)/(1+lam/m.sqrt(4+w*w))
    require(abs(psi(w,lam)-x)<m.mpf('1e-53'))
    return w

def test_map():
    for lam in [0,alpha/2,alpha,alpha+m.mpf('.5'),1]:
        for x in [m.mpf('1e2'),m.mpf('1e4'),m.mpf('1e8')]:
            t=preimage(x,lam)
            require(abs(t-x/c+lam*m.log(x/c))<2*m.log(x)/x)
            upper=psi(t+1j*H,lam)
            y=m.im(upper)
            require(abs(y/(c*H)-1-lam*c/x)<8*m.log(x)/x**2)
    # Merely converting the coupling to b=beta/2 halves all heights.
    require(abs(c*H-11/(12*m.pi))<m.mpf('1e-67'))
    print("map inverse, height and normalized coupling checks passed")

def harmonic():
    y=np.linspace(-np.pi/4,np.pi/4,601)
    side=np.cos(2*y)+np.cos(6*y)
    require(np.max(side[np.abs(y)>np.pi/8+1.e-10])<=1.e-12)
    require(max(side)<=2+1.e-13)
    # The first mode alone would need the bound on the full left edge.
    require(np.cos(2*.6)>.1 and np.cos(2*.6)+np.cos(6*.6)<0)
    # With band data of height one near the center compare the two-mode
    # minorant to the Poisson solution by separated modes.
    for x in (.6,1.,3.,7.):
        A=9
        modes=np.arange(1,30,2)
        kk=2*modes
        coeff=4*np.sin(modes*np.pi/4)/(modes*np.pi)
        q=np.sinh(kk*(A-x))/np.sinh(kk*A)
        solution=np.sum((coeff*q)[:,None]*np.cos(kk[:,None]*y),axis=0)
        minor=.5*(q[0]*np.cos(2*y)+q[1]*np.cos(6*y))
        require(np.min(solution-minor)>-1.e-11)
    print("harmonic comparison and missing-left-edge counterexample passed")

def master():
    for lam in (alpha/2,alpha,alpha+m.mpf('.2'),alpha+m.mpf('.5')):
        # At the target x, -n log(tanh w) is the available exponent.
        for t in (100,10**4,10**7):
            t=m.mpf(t)
            w=preimage(c*t+c*alpha*m.log(t)-m.mpf('.2'),lam)
            arg=m.exp(-2*w)
            budget=m.exp(2*t)*2*m.atanh(arg)
            pred=2*m.exp(m.mpf('.4')/c)*t**(2*(lam-alpha))
            require(abs(budget/pred-1)<5*m.log(t)/t)
            # Shrinking width by O(1/log L) costs a bounded factor.
            beta=1/(1-1/t)
            eff=m.exp(2*t)*2*m.atanh(m.exp(-2*w*beta))
            require(m.mpf('.09')<eff/budget<m.mpf('.19'))
        print("lambda",m.nstr(lam,8),"Schwarz exponent",m.nstr(budget,10))
    # Control upper and lower regimes for the two analytic examples.
    for shift in (-m.mpf('.08'),0,m.mpf('.08')):
        for degree in (0,1):
            lam=alpha+m.mpf('.5')*degree+shift
            t=m.mpf(10**20)
            off=m.mpf('.55')
            w=preimage(c*(t+alpha*m.log(t))-off,lam)
            g=m.exp(-2*w)
            n=m.exp(2*t)
            a=c*(1+lam/2)/4
            if degree==0:
                a*=m.exp(m.log(3*n/2)/n)
            logv=n*(m.log1p(-g)-m.log1p(g)+m.log1p(-4*(1-a)*g/(1+g)**2))
            if degree==0:
                v=m.exp(logv)
                P=(2*v+v*v)/3
                value=P/(1+P)
                require((value>m.mpf(".001"))==(shift<0),value)
            else:
                logf=m.log(2*n)+logv
                require((logf>0)==(shift<0),logf)
                if shift<0:
                    # This side of the limiting threshold can still look
                    # suppressed at a very large but finite cutoff.
                    t0=m.mpf(10**8)
                    w0=preimage(c*(t0+alpha*m.log(t0))-off,lam)
                    g0=m.exp(-2*w0)
                    n0=m.exp(2*t0)
                    b0=n0*(m.log1p(-g0)-m.log1p(g0)+m.log1p(-4*(1-a)*g0/(1+g0)**2))
                    require(m.log(2*n0)+b0<0<logf)
                    print("preasymptotic sign reversal reproduced")
    # With only two nonzero traces the analytic example permits the
    # even projection to vanish strictly inside the disk.
    n=784
    t=m.exp((m.log(m.pi/(2*n))+m.j*m.pi/2)/n)
    f=2*n*t**n
    require(abs(t)<1 and abs(1+m.exp(-f))<m.mpf('1e-63'))
    for L in (28,64,2**16,2**24,2**48):
        n=m.mpf(L)**2
        for lam in (0,alpha,alpha+m.mpf('.35')):
            a=c*(1+lam/2)/4
            y=m.exp((m.log(m.pi/(2*n))+m.j*m.pi/2)/n)
            u=m.findroot(lambda x:x*(a+(1-a)*x*x)-y,1)
            w=m.atanh(u)
            f=2*n*(u*(a+(1-a)*u*u))**int(n)
            require(abs(1+m.exp(-f))<m.mpf('1e-60'))
            require(abs(u)<1 and 0<m.im(w)<H)
            if L>=2**16:
                diff=m.re(w)-preimage(c*(m.log(L)+alpha*m.log(m.log(L))),lam)
                require((diff>0)==(lam>alpha and L<=2**24),diff)
    print("growth and projection negative controls passed")

if __name__=="__main__":
    test_map()
    harmonic()
    master()
    print("WIDTH_CHECKS_OK")
