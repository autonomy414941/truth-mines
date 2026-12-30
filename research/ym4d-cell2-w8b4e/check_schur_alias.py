"""Direct one-step Schur test, composition on conserved currents,
small complex momentum and gauge-dependent counterexamples. NumPy only.
"""
from itertools import product
from functools import lru_cache
import numpy as np
from numpy import pi
rng=np.random.default_rng(166483)


def need(ok,*data):
    if not ok:
        raise ArithmeticError(data)


def maxerr(a,b):
    return np.max(abs(a-b))


def near(a,b,e=1.e-9):
    u=maxerr(a,b)
    need(u<e,u)
    return u


def h(p):
    return np.expm1(1j*p)


def s(p):
    return np.sum(4*np.sin(p/2)**2,axis=-1)


def diag(a):
    return a[...,None,:]*np.eye(4)


def outer(a,b):
    return a[...,None]*b[...,None,:]


def bare(p):
    return s(p)[...,None,None]*np.eye(4)-outer(h(p),h(-p))


def curl(p):
    # Hermitian transverse insertion of first order. The first three
    # coordinates carry the alternating tensor with a fixed fourth axis.
    def raw(v):
        x=h(v)
        a=np.zeros(x.shape+(4,),complex)
        for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
            a[...,i,j]=x[...,k]
            a[...,j,i]=-x[...,k]
        return -np.exp(1j*v)[...,None]*a
    return (raw(p)+raw(-p).swapaxes(-1,-2))/2


@lru_cache(None)
def reps(m):
    return np.array(list(product(range(-(m//2),-(m//2)+m),repeat=4)))


def alias(q,m):
    p=(q[...,None,:]+2*pi*reps(m))/m
    def A(v):
        # Stable also on an axis, using the sine of the full phase.
        t=np.sinc(m*v/(2*pi))/np.sinc(v/(2*pi))
        return t*np.exp(.5j*(m-1)*v)*np.prod(t*t,axis=-1)[...,None]/m
    return p,A(p),A(-p)


def reduction(p,m):
    # The momentum representatives for composing maps must be
    # re-centered above the first step.
    return p-2*pi*np.floor((p.real+pi)/(2*pi))


def E(q,schedule):
    if len(schedule)==0:
        return np.ones_like(q)/s(q)[...,None]
    p,a,b=alias(reduction(q,2),2)
    return 1/schedule[-1]+np.sum(a*b*E(p,schedule[:-1]),axis=-2)


def H(q,schedule):
    k=1/E(q,schedule)
    w=np.sum(k*h(-q)*h(q),axis=-1)
    return diag(k)-outer(k*h(q),k*h(-q))/w[...,None,None]


def direct(q,gamma,D):
    p,a,b=alias(q,2)
    A=np.hstack(diag(a))
    w=h(q)
    all_h=h(p)
    # General connector gradient satisfying the exact Ward identity.
    vals=[]
    for i in range(len(p)):
        x=all_h[i]
        v=rng.normal(size=4)*.2+1j*rng.normal(size=4)*.2
        u=(1-np.prod(np.cos(p[i]/2)**2))/4
        vals.append(v+(u-v@x)*x.conj()/s(p[i]))
    C=A+np.outer(w,np.hstack(vals))
    for i in range(len(p)):
        near(C[:,4*i:4*i+4]@all_h[i],w/4)
    def blocks(B):
        return (B[:, :, None, :]*np.eye(16)[:,None,:,None]).reshape(64,64)
    G=blocks(bare(p))
    M=G+gamma*C.conj().T@C
    B=gamma*np.linalg.pinv(M,rcond=1.e-12,hermitian=True)@C.conj().T
    near(gamma*(np.eye(4)-C@B),H(q,[gamma]))
    return B.conj().T@blocks(D(p))@B


def closed(q,schedule,t,D,seed=()):
    m=2**len(schedule)
    p,a,b=alias(reduction(q,m),m)
    P=H(q,tuple(seed)+tuple(schedule))
    G=E(p,seed)
    weight=outer(a*G,b*G)
    return P@np.sum(weight*D(p),axis=-3)@P/m**(2*t)


def nested(q,schedule,t,D):
    if len(schedule)==0:
        return D(q)
    return closed(q,[schedule[-1]],t,
                  lambda p:nested(p,schedule[:-1],t,D),schedule[:-1])

def comparisons():
    n=0
    worst=0.
    for _ in range(32):
        q=rng.uniform(-pi,pi,size=4)
        gamma=rng.uniform(.1,20.)
        for D in (bare,curl):
            near(D(q)@h(q),0)
            near(h(-q)@D(q),0)
            near(D(q),D(q).conj().T)
            x=direct(q,gamma,D)/4
            y=closed(q,[gamma],1,D)
            worst=max(worst,near(x,y))
            n+=1
    mass=lambda p: np.broadcast_to(np.eye(4),p.shape[:-1]+(4,4))
    x,y=direct(q,gamma,mass)/4,closed(q,[gamma],1,mass)
    need(maxerr(x,y)>1.e-4,x,y)
    print(n,"full Schur derivatives, max discrepancy",worst,
          "mass insertion failure",maxerr(x,y))


def composed():
    n=0
    worst=0.
    for j in (2,3):
        for _ in range(3):
            params=rng.uniform(.1,4.,size=j)
            q=rng.uniform(-pi,pi,size=4)+1j*rng.uniform(-.05,.05,size=4)
            for D in (bare,curl):
                for t in (1,2):
                    x=nested(q,params,t,D)
                    y=closed(q,params,t,D)
                    worst=max(worst,near(x,y))
                    n+=1
    # A nonzero complex denominator zero arbitrarily close to 0.
    aa=.004
    q=np.array([aa,2j*np.arcsinh(np.sin(aa/2)),0.,0.])
    near(s(q),0,1.e-16)
    # The leading odd contribution need only scale with a single
    # inverse power. A mass symbol loses both powers.
    q=np.array([.56+.046j,-.12,-.27,.21])
    ms=[]
    for j in range(1,5):
        a=2**j
        D=closed(q,[7.]*j,1,curl)
        B=closed(q,[7.]*j,1,bare)
        ms.append((a*np.linalg.norm(D),a**2*np.linalg.norm(B)))
    need(np.min(ms)>.1 and np.max(ms)<3.,ms)
    print(n,"complex-momentum compositions",worst,"scaled norms",ms[-1])


def last_precision():
    q=np.array([.43,.15,-1.03,.52])
    n=0
    for j in (1,2,3,4):
        lam=rng.uniform(.2,4.,size=j)
        baseline=4.
        cov=E(q,lam)
        fixed=E(q,[baseline]*j)
        noise=np.zeros(4,complex)
        for k,value in enumerate(reversed(lam)):
            p,a,b=alias(q,2**k)
            noise+=(1/value-1/baseline)*np.sum(a*b,axis=0)
        near(cov-fixed,noise)
        R=H(q,[baseline]*j)
        new=np.linalg.solve(np.eye(4)+R@np.diag(noise),R)
        near(H(q,lam),new)
        n+=1
    print(n,"extra-noise and full transverse precision identities")


if __name__=="__main__":
    comparisons()
    composed()
    last_precision()
