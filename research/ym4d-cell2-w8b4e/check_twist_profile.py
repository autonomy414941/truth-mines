"""Twisted flat pins. Checks of the limiting determinant profile,
the shift sectors on the twisted cover, and true-likelihood constraints.
Requires NumPy and mpmath. Run with one BLAS thread.
"""
from itertools import product
from math import log,pi,fsum
from functools import lru_cache
import numpy as np
import mpmath as mp
from check_schur_alias import E,alias,h,s
from line_lab import su,star,norm


def need(x,*data):
    if not x:
        raise ArithmeticError(data)


@lru_cache(None)
def line(n,t):
    return 4*np.sin(pi*(np.arange(n)+t)/n)**2


def scalar(n,x):
    a=line(n,0.)
    b=line(n,.5)
    c=(a[:,None]+a[None,:]+(x/n)**2).ravel()
    d0=(a[:,None]+a[None,:]).ravel()
    d1=(a[:,None]+b[None,:]).ravel()
    d2=(b[:,None]+b[None,:]).ravel()
    diff=[]
    for k in range(0,len(c),80):
        t=c[k:k+80,None]
        diff.append(np.sum(2*np.log(t+d1)+np.log(t+d2)-3*np.log(t+d0),
                           dtype=np.longdouble))
    return 1.5*fsum(diff)


def profile(x,r=28):
    # Use direct windings in the small-t integral, its Poisson dual
    # with its constant asymptote subtracted at large t.
    v,w=np.polynomial.legendre.leggauss(r)
    acc=0.
    m=np.arange(-22,23)
    for j in range(-10,5):
        a=.1*np.exp(j+(1+v)*.5)
        if j<0:
            p=np.exp(-m[None,:]**2/(4*a[:,None]))
            E=p[:,m%2==0].sum(1)
            O=p[:,m%2==1].sum(1)
            q=3/(8*pi*pi)*O*(2*E+O)*(E+O)**2/a**2
        else:
            p=np.exp(-pi*pi*a[:,None]*m[None,:]**2)
            P=p.sum(1)
            T=(p**4).sum(1)
            q=6*(T**4-T*T*P*P*.25-.75)
        acc+=.5*w@(np.exp(-x*x*a)*q)
    return acc+4.5*float(mp.e1(.1*x*x))


def heat():
    for x in (.0001,.03,.75,1.,3.,9.,40.):
        v=profile(x)
        need(v>0)
        need(abs(profile(x,19)-v)<1.e-10)
    residual=[profile(x)+9*log(x) for x in (.01,.001,.0001)]
    need(abs(residual[-1]-residual[-2])<1.e-5)
    v=profile(40.)
    main=12/pi**2*40**2*float(mp.besselk(2,40))
    need(abs(v/main-1)<1.e-5,(v,main))
    print("small x constant",residual[-1],"large x ratio",v/main)
    for x in (.12,.75,2.,6.):
        ref=profile(x)
        data=[n**2*(scalar(n,x)-ref) for n in (8,12,20,32,48)]
        need(max(abs(w) for w in data)<100.,data)
        need(abs(data[-2]-data[-1])<.06*abs(data[-1])+.005,data)
        print("x",x,"profile",ref,"scaled errors",*(round(t,6) for t in data))


def holonomies():
    I,X,Y,Z=su(np.eye(4))
    H=[I,X,Y,Z]
    near=lambda a,b:norm(a-b)<1.e-10
    need(near(X@Y,-Y@X))
    need(near(X@Y@star(X)@star(Y),-I))
    # On a 2-plane cover, exchanging shifts gives the twist before
    # conjugation, and exact agreement on all adjoint transports.
    cases=0
    for g in H:
        for m,n in product(range(-3,4),repeat=2):
            P=np.linalg.matrix_power(X,m)
            Q=np.linalg.matrix_power(Y,n)
            need(near(P@Q,(-1.)**(m*n)*Q@P))
            need(near(P@Q@g@star(P@Q),Q@P@g@star(Q@P)))
            cases+=1
    bits=[]
    for A in H[1:]:
        bits.append(tuple(int(near(B@A@star(B),-A)) for B in (X,Y)))
    need(sorted(bits)==[(0,1),(1,0),(1,1)])
    # A common noncentral commuting pair gives only two charged
    # directions. A central one acts trivially.
    need(sum(near(X@A@star(X),-A) for A in H[1:])==2)
    need(all(near((-I)@A@(-I),A) for A in H))
    for i,j in product(range(-6,7),repeat=2):
        z=sum(1-(-1)**(u*i+v*j) for u,v in bits)
        need(z==4*int(bool(i%2 or j%2)))
    print(cases,"projective holonomies, shift labels and scalar weight passed")


def spectrum(n,depth=1):
    # H_ref is evaluated by its exact conserved-current expression.
    # Extra noise with a nontrivial shift covariance shape.
    ev=[]
    for mode in (0,1,2):
        shift=np.array(([.5]*mode+[0.]*(4-mode)))
        P=np.indices((n,)*4).reshape(4,-1).T
        P=((2*pi/n)*(P+shift)+pi)%(2*pi)-pi
        samples=[]
        for j in range(0,len(P),1024):
            p=P[j:j+1024]
            if mode==0 and j==0:
                p=p[1:]
            a=1/E(p,[7.]*depth).real
            v=a*h(p)
            z=np.sum(a*abs(h(p))**2,axis=1)
            M=np.eye(4)*a[:,:,None]-v[:,:,None]*v[:,None,:].conj()/z[:,None,None]
            _,s1,s2=alias(p,2)
            R=np.sqrt(.7+1.2*(s1*s2).sum(axis=1).real)
            eig=np.linalg.eigvalsh(M*R[:,None,:]*R[:,:,None])
            need(np.min(eig[:,1])>0 and max(abs(eig[:,0]))<1.e-10)
            samples.append(eig[:,1:].ravel())
        ev.append(np.concatenate(samples))
    def cost(a):
        S=[np.sum(np.log1p(a*v),dtype=np.longdouble) for v in ev]
        return float((2*S[1]+S[2]-3*S[0])/2)
    return cost


def true_centered():
    vals=[]
    for n in (4,6,8,12):
        C=spectrum(n)
        u=(C(1.e9)-C(1.e6))/log(1000)
        need(abs(u-4.5)<1.e-4)
        x=.74
        vals.append(n*n*(C((n/x)**2)-profile(x)))
    need(max(abs(w) for w in vals)<100.,vals)
    print("centered shape; last slope",u,"scaled errors",vals)


def pins():
    rng=np.random.default_rng(90137)
    trials=0
    for width in (2,4,8):
        for k in (.001,.25,3.,14.):
            M=rng.normal(size=(51,width,4))
            M/=np.maximum(np.linalg.norm(M,axis=-1,keepdims=True),1.)
            V=su(rng.normal(size=(2,width,4)))
            # exp(t)/[2 I1(t)/t] at each link, no zero in these samples.
            rho=k*np.linalg.norm(M,axis=-1)
            z=np.array([float(mp.log(2*mp.besseli(1,t)/t)) for t in rho.ravel()])
            z=z.reshape(rho.shape)
            # Direct normalized log likelihood.
            for U in V:
                v=np.stack([U[:,0,0].real,U[:,0,0].imag,
                            U[:,0,1].real,U[:,0,1].imag],axis=-1)
                scores=k*(M*v).sum(axis=-1)-z
                need(np.max(abs(scores))<=2*k+1.e-12)
                weights=rng.random(len(M))
                weights/=weights.sum()
                near=np.log(weights@np.exp(np.sum(scores,axis=1)))
                need(abs(near)<=2*k*width)
                trials+=1
    # A bounded oscillating likelihood correction need not have
    # summable dyadic changes. The obstruction uses a cumulative slope.
    a=np.arange(1,1001,dtype=float)
    residual=-4.5*np.log(a)+(-1.)**a
    need(np.min(np.diff(residual))<-1. and np.max(np.diff(residual))>1.)
    print(trials,"positive-mixture pin bounds and oscillation foil")


def angular():
    # Exact radial integrals on a four-ball, with radial power D-1.
    # The log at D=6 is real and distinguishes mixing before taking
    # a log from averaging the individual log costs.
    with mp.workdps(40):
        for D in (1,2,4,6,8,12):
            y=[]
            for a in (10**6,10**12,10**18):
                x=mp.mpf(a)
                Z=mp.hyp2f1(3,mp.mpf(D)/2,1+mp.mpf(D)/2,-x)
                y.append(Z*x**min(3,mp.mpf(D)/2)/(mp.log(x) if D==6 else 1))
                need(Z>0 and Z>=(1+x)**(-3))
            if D==6:
                need(abs(y[-1]-3)<.2)
            elif D==4:
                need(abs(y[-1]-1)<1.e-12)
            else:
                need(abs(y[-2]-y[-1])<1.e-4)
        a=10**10
        x=mp.mpf(a)
        # Half an atom plus half a continuous angular law.
        Z=.5+mp.hyp2f1(3,2,3,-x)*.5
        need(abs(mp.log(Z)+mp.log(2))<1.e-12)
    print("six angular weights, the marginal log and zero-mode atom")


def doubled():
    # Common underlying holonomy i on a half period, -1 on its
    # repetition. Charge 2 makes the full adjoint shift trivial.
    I,U=su(np.eye(4)[:2])
    need(norm(U@U+I)<1.e-12)
    n=8
    have=[]
    for H,t in ((n//2,.5),(n//2,0),(n,0),(3*n//2,.5),(3*n//2,0)):
        p=line(H,t)
        s=line(n,0)
        D=p[:,None,None,None]+s[None,:,None,None]+s[None,None,:,None]+s[None,None,None,:]
        have.append([np.sum(np.log1p(a*D),dtype=np.longdouble) for a in (1.e6,1.e10)])
    anti,half,full,anti3,long3=np.asarray(have)
    P=1.5*(1.5*full-half-2*anti)
    C=1.5*(1.5*full-3*half)
    bridge=1.5*(3*full-.5*(half+2*anti+long3+2*anti3))
    slopes=[float((v[1]-v[0])/log(1.e4)) for v in (P,C,bridge)]
    need(abs(slopes[2]+3)<1.e-4)
    need(abs(slopes[0]+.75)<1.e-4 and abs(slopes[1]-2.25)<1.e-4)
    # Test the exact ordinary trace lower bound for any positive list.
    rng=np.random.default_rng(868889)
    for i in range(100):
        w=rng.random(27)**4
        need(w.sum()>=np.linalg.norm(w))
        need(w.sum()*(w**3).sum()>=(w**2).sum()**2)
    print("doubled flat pin, central and convexity slopes",slopes,"and exact heat sign")


if __name__=="__main__":
    holonomies()
    heat()
    true_centered()
    pins()
    angular()
    doubled()
