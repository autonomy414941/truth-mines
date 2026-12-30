"""Checks for the velocity current and the last-interval test in timelike.tex."""
import numpy as np
from numpy.polynomial.legendre import leggauss

def pair(a,b):
    return -a[...,0]*b[...,0]+(a[...,1:]*b[...,1:]).sum(axis=-1)

def cutoff(x):
    c=np.clip(x,0,1)
    return c*c*(3-2*c),6*c*(1-c)

def jumps():
    rng=np.random.default_rng(120304)
    n=150000
    T=np.array([1.,0.,0.,0.])
    for alpha in [0.21,0.055,0.007]:
        L=72./alpha
        def shell():
            ang=rng.normal(size=(n,3))
            ang/=np.linalg.norm(ang,axis=1)[:,None]
            m=np.where(rng.random(n)<0.66,1+3*alpha*rng.random(n),
                       1+np.exp(rng.uniform(-18,24,size=n)))
            return np.column_stack([m,ang*np.sqrt((m*m-1))[:,None]])
        a,b=shell(),shell()
        def field(v):
            m=v[:,0]
            f,df=cutoff((m-1)/alpha-1)
            l=L*cutoff(2*(m-1)/alpha-1)[0]
            assert np.min(l-df*(m*m-1)/alpha)>=0
            return f[:,None]*T+l[:,None]*v, f,l
        X,f,l=field(a)
        Y,g,k=field(b)
        D=-pair(a,b)
        rhs=(l+k)*(D-1)-(f-g)*(a[:,0]-b[:,0])
        scale=1+(l+k)*D+abs((f-g)*(a[:,0]-b[:,0]))
        assert np.min(rhs/scale)>-1.e-11
        # Componentwise Minkowski differences lose precision for extreme boosts.
        lhs=pair(X-Y,a-b)
        abscond=(1+(np.abs(X-Y)*np.abs(a-b)).sum(axis=1)+scale+
                 (l+k)*a[:,0]*b[:,0])
        assert np.max(np.abs(lhs-rhs)/abscond)<5.e-14
        # A pair of equal-length Minkowski branches from different sources
        # can give negative jump pairing if the lambda term is left out.
        assert np.min(-(f-g)*(a[:,0]-b[:,0])) < -1.e6
        assert np.count_nonzero((f-g)!=0)>n/3
        print("transition width",alpha, "tested",n, "jumps")

def flat_switch():
    # q=(0,0,0,0), one source z=-V_1, the other z=-V_2.
    # The maximum of their distances has the crease x=ct, c=tanh(a/2).
    for a in (0.8,1.3,2.4,4.1,7.4,10.3):
        v1=np.array([1.,0.,0.,0.])
        v2=np.array([np.cosh(a),np.sinh(a),0.,0.])
        speed=np.tanh(a/2)
        n=np.array([-speed,1.,0.,0.])
        for t in [0,0.05,0.9,1.5]:
            q=t*np.array([1,speed,0,0])
            length=np.sqrt(-pair(q+v1,q+v1))
            assert abs(-pair(q+v2,q+v2)-length**2)<1.e-7
            v=(q+v1)/length
            w=(q+v2)/length
            assert n@(v-w)<0
            # The first distance is larger on the right. Check the flux
            # straight across the crease with smooth transition functions.
            alpha=0.042
            def current(u):
                f=cutoff((u[0]-1)/alpha-1)[0]
                l=72/alpha*cutoff(2*(u[0]-1)/alpha-1)[0]
                return f*v1+l*u
            assert n@(current(v)-current(w))<=1.e-10
            if t==0:
                assert n@(-v1)>0
    print("signed flux at 24 moving Maxwell creases")

def smooth():
    # Direct numerical differentiation at a smooth flat distance sphere.
    rng=np.random.default_rng(144)
    for alpha in [0.05,0.137]:
        for _ in range(80):
            m=1+alpha*rng.uniform(1.05,1.95)
            direction=rng.normal(size=3)
            v=np.r_[m,np.sqrt(m*m-1)*direction/np.linalg.norm(direction)]
            t0=np.array([1.,0.,0.,0.])
            r=rng.uniform(.2,2.)
            q=r*v
            def X(q):
                u=q/np.sqrt(-pair(q,q))
                return cutoff((u[0]-1)/alpha-1)[0]*t0+72/alpha*u
            h=r*1.e-6
            actual=np.trace(np.array([X(q+e*h)-X(q-e*h) for e in np.eye(4)]))/(2*h)
            theory=(3*72/alpha-cutoff((m-1)/alpha-1)[1]*(m*m-1)/alpha)/r
            assert abs(actual/theory-1)<1.e-8
    print("160 smooth current divergence evaluations")

def flat_volume():
    # dH in (t,r,angles) compared with b^3 db dmu_H on b in [2,3],
    # boost in [0,A]. Account separately for t above 3.
    from scipy.integrate import quad
    for A in [.22,.93,1.49,2.6]:
        upper=3*np.cosh(A)
        def integrand(t):
            xmax=min(t*np.tanh(A), np.sqrt(max(0,t*t-4)))
            xmin=np.sqrt(max(0,t*t-9))
            return 4*np.pi/3*max(0,xmax**3-xmin**3)
        v=quad(integrand,2,upper,points=[3,2*np.cosh(A)],epsabs=1.e-9,
               epsrel=1.e-11)[0]
        w=(3**4-2**4)/4*4*np.pi*(np.sinh(2*A)/4-A/2)
        assert abs(v/w-1)<2.e-10
        u,g=leggauss(64)
        for slope in [0.,.8,1-1.e-12,1.]:
            weight=1-slope*u*np.tanh(A)
            assert np.min(weight)>0
            assert abs(weight@g-2)<1.e-14
    print("four independent annular volumes and sixteen incidence integrals")

if __name__=="__main__":
    jumps()
    flat_switch()
    smooth()
    flat_volume()
