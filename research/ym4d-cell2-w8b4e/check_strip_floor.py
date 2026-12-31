"""Analytic channel tests. Only mpmath is needed.
The comparison functions here are not Wilson partition functions.
"""
import mpmath as mp
import random

mp.mp.dps=90
pi=mp.pi
M=mp.mpf
rng=random.Random(851406)
def need(ok,*args):
    if not ok:
        raise ArithmeticError(args)

def close(x,y,tol='1e-47'):
    need(abs(x-y)<M(tol)*(1+abs(x)+abs(y)),x,y)

def phi(z,T,m0):
    return 4*m0*z/(T+z)

def comp(s,z,T,m0,ell):
    return (mp.re(s*(ell+phi(z,T,m0)))-pi/2*4*m0/T*mp.im(s)
            -(1-2*mp.arg(s)/pi))

def geom():
    n=0
    fails=0
    for T in map(M,[100,1000,10**6,10**14]):
        for rho in map(M,['.125','1','4','400']):
            zmin=4
            m0=mp.sqrt(T)
            ell=-m0
            # w=rho*exp(t+i theta), s=w-rho^2/w. Divide by
            # rho*exp(t) so the test also works at a huge outer arc.
            for _ in range(80):
                theta=M(rng.random())*pi/2
                t=M(rng.random())*T
                for h,a in [(t,pi/2),(0,theta),(T,theta),(t,theta)]:
                    z=T+zmin-h-a*1j
                    S=mp.exp(1j*a)-mp.exp(-2*h-1j*a)
                    need(S.real>=-M('1e-60') and S.imag>=-M('1e-60'))
                    need(abs(phi(z,T,m0).imag)<=pi/2*4*m0/T)
                    r=mp.exp(-h)/rho
                    C=mp.re(S*(ell+phi(z,T,m0)))-pi/2*4*m0/T*S.imag
                    B=C-r*(1-2*mp.arg(S)/pi)
                    if a==pi/2 or h==0 or h==T:
                        need(B<=M('1e-45'),a,h,B)
                        # Omitting the imaginary linear term can break
                        # the boundary inequality even at the inner arc.
                        fails+=int(B+pi/2*4*m0/T*S.imag>M('1e-30'))
                    n+=1
    need(fails>200)
    print(n,'scaled boundary and interior checks, failures after deleting compensator',fails)

def contact():
    n=0
    for T in map(M,[100,1000,10**6,10**12]):
        for rho in map(M,['.25','1','4','16']):
            # Harmonic trial u=mu Re s with an exact real contact
            # at w*.  The model is regular on the test annulus.
            mu=M(2)
            w0=T*2
            m0=mu+1/(w0-rho*rho/w0)
            def s(w):
                return w-rho*rho/w
            def z(w):
                return T+mp.log(w0/w)
            def objective(w):
                return mu+1/s(w)-phi(z(w),T,m0)
            def eq(w):
                return -w*(1+rho*rho/w**2)/s(w)**2+4*m0*T/(T+z(w))**2
            lo=rho*(1+M('.0001'));hi=w0
            need(eq(lo)<0 and eq(hi)>0)
            for _ in range(250):
                mid=(lo+hi)/2
                if eq(mid)>0:
                    hi=mid
                else:
                    lo=mid
            w=hi
            m=mu+1/s(w)
            ell=objective(w)
            need(ell<=-m0 and z(w)>T/3 and m<=3*m0)
            gamma=4*m0/T
            need(s(w)>=4/(pi*pi*gamma))
            def G(r):
                v=(r+mp.sqrt(r*r+4*rho*rho))/2
                return comp(r,z(v),T,m0,ell)
            close(G(s(w)),mu*s(w))
            dp=mp.diff(lambda y:G(s(w)+1j*y),M(0))
            close(dp,2/(pi*s(w))-pi/2*gamma)
            need(dp<=0)
            for _ in range(30):
                a=M(rng.random())*pi/2
                v=mp.exp(1j*a)*rho*mp.exp(M(rng.random())*20)
                need(G(s(v))<=mu*s(v).real+M('1e-45'))
                n+=1
            for j in range(1,10):
                k=M(2)**(-j)
                close(s(k*w)-k*s(w),-(1/k-k)*rho*rho/w)
                need(m/s(w)<=3*pi*pi*m0*m0/T)
    print(n,'harmonic comparisons, real minima and inward derivatives')

def u(t,w,p,rho=M(1)):
    # -log of tanh(z/2)^L exp[-t^p s]. Here t=log L and
    # z=t-log w. Evaluate the first term without losing w/L.
    x=w*mp.exp(-t)
    return w*(mp.log1p(x)-mp.log1p(-x))/x + t**p*(w-rho*rho/w)

def models():
    n=0
    for p in map(M,['.1','.4214876','.5','.54','.9']):
        vals=[]
        for t in map(M,[100,10**4,10**8,10**16,10**24,10**44]):
            ell=mp.log(2)
            diff=(t+ell)**p-t**p
            correction=2*t**p-(t+ell)**p/2
            w=mp.sqrt(correction/(2*diff))
            # The one-step price at its exact minimizing w.
            gap=u(t+ell,2*w,p)-2*u(t,w,p)
            close(gap,2*mp.sqrt(2*diff*correction),'1e-26')
            need(gap>0 and w>1)
            vals.append(gap)
            for j in range(1,8):
                k=M(2)**(-j)
                x=mp.sqrt(t)
                delta=k*u(t,x,p)-u(t-j*ell,k*x,p)
                D=k*x*(t**p-(t-j*ell)**p)+((t-j*ell)**p/k-k*t**p)/x
                close(delta,D,'1e-26')
                if p<=M('.5'):
                    need(delta<2**j+j+1)
                n+=1
        if p<M('.5'):
            need(vals[-1]<vals[0]/1000)
        elif p==M('.5'):
            need(M('1')<min(vals)<=max(vals)<M(3))
        else:
            need(vals[-1]>20*vals[0])
        print('p',float(p),'minimal doubling losses',*[mp.nstr(x,6) for x in vals])
    for _ in range(1000):
        t=M(50)
        z=mp.mpc(rng.uniform(-.1,49.99),rng.uniform(-1.57079,1.57079))
        w=mp.exp(t-z)
        need(abs(mp.tanh(z/2))<1 and (w-1/w).real>0)
    # A single transfer family consistent with the scalar bounded
    # analytic estimate may have d_L=tanh(z/2)^L at a real point.
    for b in map(M,[1,5,10,50]):
        close(mp.log(mp.tanh(b/2)),-2*mp.atanh(mp.exp(-b)))
    print(n,'dyadic price checks, plus bounded analytic scalar foils')

def channel():
    n=0
    for lam in map(M,['-.9','-.2','-.07851239669','0','.4214876','.9']):
        for t in map(M,[20,40,1000,10**5]):
            z=t+pi/2*1j
            f=z+lam*mp.log(z)
            need(abs(f.imag/(pi/2)-1-lam/t)<3/t**3)
            need(1+lam*(1/z).real>0)
            close(mp.exp(-t),mp.exp(-t-lam*mp.log(t))*t**lam)
            for r in [M('.5'),M('1.'),M(4)]:
                end=t+r+10
                x=t+r
                # exp(t) rescales the propagation on the real axis.
                H=mp.exp(end)*mp.sinh(end-x)/mp.sinh(end-t)
                s=mp.exp(end-x)-mp.exp(x-end)
                close(H*mp.exp(-t)*(1-mp.exp(-2*(end-t))),s)
                n+=1
    print(n,'curved-channel, exact cap and two-loop scaling tests')

if __name__=='__main__':
    geom()
    contact()
    models()
    channel()
